import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34305 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 130852890460196) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1080990361923141672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015844192414) (lf 1035947769519194202) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407277777095) (lf 16443621486) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 1026919680147488820) (lf 111063828348996) (lf 221195)) (node (lf 22542605918217) (lf 918833288486420532) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 1130494775330652172) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291503) (lf 6493929530858903093260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 810733699129049116) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 954865381221597242) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1130504671874973722) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 8560009907512451268628) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957988797898440714) (lf 819754091852234792) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135802505322663) (lf 1080983764853276736) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 1130504672948715562) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 91269800181786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3457387) (lf 7010555475006696325162) (lf 1204359)) (node (lf 11476967587) (lf 819749694476828716) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 126451891126374) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266164902) (lf 6789068426640514777096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479126669) (lf 116557292929088) (lf 112710479126669) (lf 112710479126669)) (node (lf 57728185999369) (lf 1035926878798266420) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829040083011) (lf 1103472078591655956) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175136944) (lf 7305631306099873546252) (lf 16175136944) (lf 16175136944))) (node (node (lf 14295474325) (lf 981870486714056732) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 954865383637680186) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 1103483074513403936) (lf 14832804037) (lf 14832804037)) (node (lf 794689) (lf 107762072190996) (lf 794689) (lf 794689))) (node (node (lf 18143888236557) (lf 918834384642424872) (lf 18143888236557) (lf 18143888236557)) (node (lf 35737953542185) (lf 8456585280) (lf 35737953542185) (lf 35737953542185)) (node (lf 8265145767599913156766) (lf 1130512369932877872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244337) (lf 6789167519026456641568) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 8191183127821809025072) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 954857687458938924) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 1103469878763061256) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 7305649318299359805448) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 116557293224020) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 837769594705231926) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 1103503964429336596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 8781415867995595816972) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 963856090218020892) (lf 14429708439) (lf 14429708439)) (node (lf 1387139475112869908) (lf 102263037968442) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798001593970114710) (lf 1103478676735262756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 6125057705276382412822) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 116553870213160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399648923) (lf 954875279242330188) (lf 103916399648923) (lf 103916399648923)) (node (lf 15369789635) (lf 1103503966845255736) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 108862389141536) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 85770967695388) (lf 8191237175415384080440) (lf 319495)) (node (lf 56628540153895) (lf 837768495193604148) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 1103492968507588616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098570) (lf 101164197019656) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731940489) (lf 8456699915) (lf 9731940489) (lf 9731940489)) (node (lf 792728653582860428) (lf 8043744286519220420662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1130507970141470742) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 6051207677487115059220) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220745) (lf 85769960898588) (lf 1220745) (lf 1220745)) (node (lf 34638441930775) (lf 112158642372672) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 1130534359360454692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8781478923887937257494) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 112158642372648) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 116556689244244) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 1130514570432561222) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490125) (lf 7010555471708161441828) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 8560081975002093977638) (lf 548871)) (node (lf 123705863954589) (lf 8053932072) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 119855224127578) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608413863) (lf 1103512766159634536) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 837769590141796359) (lf 8781695121958818873412) (lf 1269899)) (node (lf 57727649128487) (lf 963869284357554228) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512069) (lf 1130507969470382092) (lf 13490512069) (lf 13490512069)) (node (lf 132507192058063) (lf 8781325796003048243212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 6863008536317934354460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 1035930175722225722) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 1130512368456482842) (lf 14430134467) (lf 14430134467)) (node (lf 8523735103) (lf 8560027921910960783380) (lf 8523735103) (lf 8523735103))) (node (node (lf 120407194837147) (lf 954862082686615592) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 1080987063388209216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1103490771766001706) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 101165404979226) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3285391) (lf 7231952432688632627242) (lf 1335435)) (node (lf 12013854883) (lf 918828887084367916) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 131949449314410) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7305586267904576503816) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 8053587979) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 1080962875072053300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1103475377126588436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 6789140486433576091660) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 85769021030428) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 963872583295090746) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1103490771094913056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 127553281785876) (lf 3219847) (lf 3219847))) (node (node (lf 1279039888305635340) (lf 100063611633704) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11511056563710617616424) (lf 918844283200045128) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1004422578034032798) (lf 1130525564072607792) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391797) (lf 7305703374689027883040) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 107763951239216) (lf 10000343173)) (node (lf 125906229502117) (lf 8412724198492798189612) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 1103473177297993736) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642281) (lf 6789149491433807593480) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695883) (lf 119856096591962) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 981884780365217846) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849541) (lf 1103466581167652886) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 981870489130188828) (lf 10805764245) (lf 10805764245)) (node (lf 101716973740197) (lf 954873077803057216) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761481) (lf 1130507971080994852) (lf 1761481) (lf 1761481)) (node (lf 3293453) (lf 91269531746326) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 125351036977192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029098) (lf 112158239965260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1130511271360757822) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8781695102167609573408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 117656804573224) (lf 8781541992974418231352) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 963869282075672628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1103503963624030216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 107761266884616) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 85766202261532) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 981884781439172662) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1130514567211335702) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 6051225691885624573972) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515681) (lf 85770363666460) (lf 1515681) (lf 1515681)) (node (lf 105015777091763) (lf 1026937269984591936) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029675162) (lf 1103483074916057126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 111060741341206) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 117654858416168) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 8486529212276024311894) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1103509465343000646) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7010591500505180471332) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 8560118003799113007142) (lf 548883)) (node (lf 123705863938193) (lf 810742495222071340) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362543153) (lf 123153356243040) (lf 4362543153) (lf 4362543153)) (node (lf 135805726941383) (lf 5903588682303826657288) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 24740152582149) (lf 981884783653765174) (lf 122059079008326) (lf 24740152582149)) (node (lf 31339370061861) (lf 1008905279691817012) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147913) (lf 16845471756) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040902862) (lf 6789095450437302304780) (lf 16040902862) (lf 16040902862))) (node (node (lf 10182836931262867980292) (lf 7527109337371195686940) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91880723694654925561987088) (lf 102263037624378) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8043744303020015894674) (lf 1130525562596212762) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040497) (lf 8781415872393642328084) (lf 1040497) (lf 1040497))) (node (node (lf 120409073868947) (lf 1026919677798285352) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 125352379449408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 16845717546) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 108861986488346) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3391859) (lf 8560172049193664806954) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1026915279751872556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1103458883646619656) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 84671522357256) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046286980976582794) (lf 9329164352) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 837764100167843978) (lf 7527109351664846848054) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113813212455107) (lf 1130504671472320532) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 7231871351402665394188) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 900805694495195164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 8855419042361449857082) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 16845635616) (lf 14430134471) (lf 14430134471)) (node (lf 3285391) (lf 6789095455934860443670) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 981886979388424232) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 8855464086054305038408) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304993) (lf 1103486374658949176) (lf 15101304993) (lf 15101304993)) (node (lf 3522869) (lf 7010591498306157215776) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 9060220939) (lf 8560199074089963962416) (lf 11074117765)) (node (lf 1026919682631049378) (lf 1026915281496997932) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 1103478674856214536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659657) (lf 6789167505832317108232) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 927828394321723526) (lf 125353386246244) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 103915460059301) (lf 1080963973643763766) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960038027460) (lf 1130493676490096662) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007269) (lf 7305793435686459179020) (lf 2007269) (lf 2007269))) (node (node (lf 10805764233) (lf 1008892086894460956) (lf 10805764233) (lf 10805764233)) (node (lf 103915996881045) (lf 1080973869248479296) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843401) (lf 1130512369127571492) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 6789194535126662774806) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 8053588008) (lf 4228128799) (lf 4228128799)) (node (lf 9224227823600260169882) (lf 8855446078252865290324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1603338648727339044) (lf 16845881406) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260743) (lf 7305658340891777351716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061023700435124228) (lf 9060679720) (lf 127555697705016) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 1035926877187342388) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 1130534357481406472) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574823) (lf 127552476479496) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675923) (lf 1026906483658653724) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1035927976967716918) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1130534358420930582) (lf 16040714439) (lf 16040714439)) (node (lf 135805122822326) (lf 7305604288900155785236) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 32437539397651) (lf 963864884028997672) (lf 32437539397651) (lf 32437539397651)) (node (lf 135802505339063) (lf 116556688949312) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305051) (lf 1130514568285077542) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 6125039693076896153626) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 119854821228584) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608856825886) (lf 1035945570495938646) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808136231) (lf 16845979722) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 8781478931584518651940) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3506535) (lf 108862791794726) (lf 1138821)) (node (lf 2617548835) (lf 8855247897879028072492) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8855473108646722584676) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 5682263782215928414216) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 981886982408585274) (lf 127556905664586) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 8855464075059188760628) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 1130485979774369812) (lf 15638012041) (lf 15638012041)) (node (lf 132507192074417) (lf 6051252709085342334988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147925139) (lf 837755301054070812) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833297) (lf 8412616119798322495546) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531270608053633044) (lf 1130493677161185312) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991329) (lf 8560081965106489327636) (lf 991329) (lf 991329))) (node (node (lf 8043618171440365453450) (lf 98964099989544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279136309) (lf 126451891093568) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025195679) (lf 1103512761998884906) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 8560027928508030550048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 130853293113386) (lf 1409359877)) (node (lf 55528894308389) (lf 900814491930394668) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713432342723) (lf 1103464381204840456) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273269289) (lf 87970057289736) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385055) (lf 963886877550231636) (lf 385055) (lf 385055)) (node (lf 102266058326154) (lf 8486340043499488362550) (lf 102266058326154) (lf 102266058326154)) (node (lf 8043708269824413548682) (lf 1130512368053829652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 7231889365801174908940) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 918820094346887196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 8855473085556978401338) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 1130534359092019232) (lf 16577650887) (lf 16577650887)) (node (lf 3211529) (lf 7010483406417541988374) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 102262634922024) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814563866) (lf 1035937873914544200) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181475939) (lf 1130512370469748792) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 104464342564896) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 954848891969896476) (lf 104465953177656) (lf 13221798021)) (node (lf 1026919682631049348) (lf 94566456688684) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47833655337027) (lf 1103486371437723656) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108541542600) (lf 96766150443016) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473613) (lf 9060728938) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 900819989488533558) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960037978252) (lf 1130496975025029142) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523817079) (lf 111060070252556) (lf 8523817079) (lf 8523817079))) (node (node (lf 1515671) (lf 1026906485403975708) (lf 1515671) (lf 1515671)) (node (lf 9002857884217955877012) (lf 981896874993221696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275530) (lf 1103503965503078436) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 8781442895090918227990) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 1080973869248479272) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 1035944470581657684) (lf 12685058221) (lf 12685058221)) (node (lf 128108474425509) (lf 16443277380) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293515) (lf 7010528450110397169700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205152083120300038) (lf 94567329103916) (lf 108864402407486) (lf 9740205152083120300038)) (node (lf 126456052375686) (lf 98964502741044) (lf 126456052375686) (lf 126456052375686)) (node (lf 8486466154191170060422) (lf 1130488178260787212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076833839) (lf 6789068428839538032652) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094675) (lf 8043555121041219354652) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 100063612059702) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1103473178505953306) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 6789122476433113088020) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707987) (lf 1035922479140667432) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841255) (lf 117655797940288) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1103509463195516966) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 87971265249306) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 1080989262411497512) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015844192414) (lf 117656200872022) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407277777123) (lf 16443490398) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 8191237164420267802660) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 6789194543922755797030) (lf 286725)) (node (lf 10625756967207516225552) (lf 126451891093544) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356228145) (lf 119854821359706) (lf 35738356228145) (lf 35738356228145)) (node (lf 131407277777063) (lf 16846274670) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 1035926879402246196) (lf 8560199085085080240196) (lf 352267)) (node (lf 57727112241189) (lf 954862085102796852) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1130496974353940492) (lf 40136939708425) (lf 40136939708425)) (node (lf 110620845065368920025317422) (lf 7231799293808627335180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 963872580610555962) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 1130507970409906202) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 6493992585651732906004) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897410068490) (lf 98960341893160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 119854821228608) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832738461) (lf 1130507971483648042) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 6789194537325686030362) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3506539) (lf 7305703380186586021930) (lf 1335431)) (node (lf 12013838499) (lf 819749698637578284) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1080990362460094566) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 123154362794048) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 98964100431924) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1130493676355878932) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 87970325725196) (lf 974947) (lf 974947))) (node (node (lf 12147925125) (lf 1008892084880932892) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 954865384040333370) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 1130504672277626912) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 108861583835156) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 963870381587218472) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023605) (lf 131949449314368) (lf 66524816023605) (lf 66524816023605)) (node (lf 1008928926708973726) (lf 1130514568956166192) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260721) (lf 8781415878990712094752) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 8560118009296671146032) (lf 2483200005)) (node (lf 99517413499043) (lf 8412679162496524402732) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342661) (lf 1130491476527284232) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738601) (lf 90169080578056) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 1035945568885194763) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 900819985864589366) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1130525562193559572) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 7010555458514021908492) (lf 2056419) (lf 2056419))) (node (node (lf 14429905047) (lf 963856090620674076) (lf 14429905047) (lf 14429905047)) (node (lf 11363446580124630417428) (lf 1080966173606936634) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761493) (lf 1130500274499485732) (lf 1761493) (lf 1761493)) (node (lf 3195149) (lf 6789140491931134230550) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 117653516058664) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399583387) (lf 963882478497087564) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789603) (lf 1130525564609478712) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 122056528871456) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 94560953106443) (lf 8560172056890246201400) (lf 581639)) (node (lf 30239724199971) (lf 900818886352961588) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 1130514566271811592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 8560117987306438590472) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715085) (lf 9329164408) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580123788) (lf 963870383869182006) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 1103489670912180246) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 6493929535256949604372) (lf 8523800663) (lf 8523800663))) (node (node (lf 1515669) (lf 85770363551772) (lf 1515669) (lf 1515669)) (node (lf 31339772698647) (lf 963886874261880896) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 1130496976098770982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 104463671476246) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 116556286296104) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244535) (lf 981902373625217110) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003056068993060733092) (lf 16443293766) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375445) (lf 7305703376888051138596) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 7010591501604692099110) (lf 155659)) (node (lf 15100813471) (lf 8456585256) (lf 15100813471) (lf 15100813471)) (node (lf 4362592305) (lf 8855464099248444571744) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526599) (lf 1130534363923857512) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 837769595577647158) (lf 111063962566726) (lf 1400971)) (node (lf 31338833174537) (lf 963869284760207412) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 1130512367516958732) (lf 110514274869385) (lf 110514274869385)) (node (lf 16108085478) (lf 6051225687487578062860) (lf 16108085478) (lf 16108085478))) (node (node (lf 1220629) (lf 819740898383806492) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 102261695447098) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 1130514567479771162) (lf 14430134419) (lf 14430134419)) (node (lf 8523604031) (lf 91269397528596) (lf 8523604031) (lf 8523604031))) (node (node (lf 120407060603027) (lf 963869282075574312) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 123153356161088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 1130512369530224682) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 8191183115727181119514) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3309935) (lf 7305739408983605051434) (lf 1597579)) (node (lf 15235080355) (lf 954857684640202796) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 131949851967594) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 82472499068936) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 9329115200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 98964503199796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 1130496974890811412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 7010501415318493364236) (lf 811059) (lf 811059))) (node (node (lf 7822230220957683957892) (lf 1080949679992602652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 8265123232001670463546) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672326) (lf 1130512368859136032) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 130851816718356) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 100064014286888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639157) (lf 954873080219074632) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 1103509463866605616) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 96767761055776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 8560172052492199690288) (lf 11074084997)) (node (lf 125905692565637) (lf 1026915280154820652) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 1130494775062216712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129453998121) (lf 7305658325498614562824) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1302663) (lf 123154362990688) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1008906378532094006) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1130488178931875862) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 8781442889593360089100) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 8412724189696705167388) (lf 10134659209) (lf 10134659209)) (node (lf 99517816152213) (lf 963880277192015936) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101239497) (lf 1103489671851704356) (lf 15101239497) (lf 15101239497)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 126450682822696) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 112158642733132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139264581) (lf 1130512370872401982) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162439) (lf 6494001601647080685604) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 123154362794024) (lf 111063023042616) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 981883680853590068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007083520195) (lf 1130525561388253192) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 108860778528776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 900805692213231644) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 981884782378696758) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 16442900502) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 6125012668180596998164) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515657) (lf 94562295316520) (lf 1515657) (lf 1515657)) (node (lf 101717107957927) (lf 1035944469373550656) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1130504672680280102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 127553416003606) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 1080981565829988392) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 1026938370838528086) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 1130531063107223622) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 7305739405685070168100) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 8781478932684030279718) (lf 548899)) (node (lf 15100813457) (lf 7896017206044386557996) (lf 15100813457) (lf 15100813457)) (node (lf 4362543137) (lf 123153758896224) (lf 4362543137) (lf 4362543137)) (node (lf 135805726941351) (lf 6051162634893771505672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 100064887128118) (lf 127556637229126) (lf 42334217805837)) (node (lf 26940786647049) (lf 8855446060660679245876) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012101) (lf 1130525561656688652) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 7010456379322219577356) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 8043618171436002656284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494582086001678942224) (lf 7896107285733515526202) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1744981) (lf 1130531060154433562) (lf 1744981) (lf 1744981)) (node (lf 1040481) (lf 6789194534027151147028) (lf 1040481) (lf 1040481))) (node (node (lf 6862900449933387776138) (lf 1035926877187244072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515577) (lf 125352782102592) (lf 1515577) (lf 1515577)) (node (lf 105785658223678075989245982) (lf 1130525563669954602) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 127553684439066) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 108863060230186) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1035922479140831276) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1130480481410842632) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243881) (lf 6789122469836043321352) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046286980775231620) (lf 109960223457352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 94569476931722) (lf 7896044233139708969014) (lf 94569476931722) (lf 94569476931722)) (node (lf 120410416455883) (lf 1103486372243030036) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056437) (lf 91268860657676) (lf 2056437) (lf 2056437))) (node (node (lf 10256777031044682629126) (lf 8855337961075482624028) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 981886981804605498) (lf 12282388643) (lf 12282388643)) (node (lf 14967038151) (lf 1130525562998865952) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 7010456384819777716246) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1008908577555300392) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 1026930674257133640) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958095008) (lf 1130507972423172152) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178809) (lf 101165807632416) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221601413) (lf 126452897726475) (lf 127555160834096) (lf 13221601413)) (node (lf 1026915284114751620) (lf 1035922480751755308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1130500272620437512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404873) (lf 93467615510536) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 125353654681700) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 100063611715638) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 1103473178237517846) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007253) (lf 107761535320076) (lf 2007253) (lf 2007253))) (node (node (lf 1319063) (lf 1026906484061798428) (lf 1319063) (lf 1319063)) (node (lf 9002857885867424759972) (lf 109959216431168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159665344712) (lf 1130514568150859812) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293455) (lf 7010555464011580047382) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 8456241192) (lf 6375612447) (lf 6375612447)) (node (lf 12685107381) (lf 1008922872817385556) (lf 12685107381) (lf 12685107381)) (node (lf 1603336999258325028) (lf 1130525565012131902) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 91270471270436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 9329115176) (lf 130854232637496) (lf 9740205138888510980100)) (node (lf 100066766635142) (lf 98963160563764) (lf 100066766635142) (lf 100066766635142)) (node (lf 127008023109831) (lf 1130484879725854732) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574799) (lf 130851011411976) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 85769960357916) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 1035927977907241014) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1103469879971020826) (lf 16040845519) (lf 16040845519)) (node (lf 8121032761) (lf 84672327663636) (lf 8121032761) (lf 8121032761))) (node (node (lf 50029725442067) (lf 981879282806915112) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107859607) (lf 981902372551442496) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 16443031590) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 6789122479731647971354) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 1026943867054456872) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608588390430) (lf 117655798104150) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 108203214782563847118798918) (lf 1130525565817438282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473751) (lf 104464611000356) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 8191246172719034187814) (lf 1204357)) (node (lf 2885984291) (lf 810742498980167724) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1035953266674679908) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 5903624711100845686792) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136398098442) (lf 981886982677020730) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339370061833) (lf 1026919679140855860) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044945627757707400) (lf 1130488178797658132) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175186152) (lf 6125039685380314759180) (lf 16175186152) (lf 16175186152))) (node (node (lf 99516339626131) (lf 900805692213428252) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879678096) (lf 900822188109135930) (lf 11879678096) (lf 11879678096)) (node (lf 186922681532436) (lf 1130494776672829472) (lf 186922681532436) (lf 186922681532436)) (node (lf 991297) (lf 8781442893991406600212) (lf 991297) (lf 991297))) (node (node (lf 8043618172539877081226) (lf 98964502642728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737953558569) (lf 126452293746752) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610245099727) (lf 1130534359763107882) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457325) (lf 7010510433512864399392) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 7305739412282139934768) (lf 2483101701)) (node (lf 55528894341157) (lf 918828889097732140) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1130485978969063432) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 6125057697579801018376) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647215) (lf 1026937272333533268) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 837769593363054646) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 1130514567077117972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 7305676342096147333132) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 8855392004271011168284) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 1035930177333149754) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 1103473179177041956) (lf 14430036119) (lf 14430036119)) (node (lf 3227913) (lf 7305631311597431685142) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 102263037575208) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414162721943142426) (lf 109959216709704) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806339) (lf 1130514569493037112) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 8560145022098342395936) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 963856091224653852) (lf 8560145035292481929272) (lf 1105927)) (node (lf 1368103) (lf 819754092523339828) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1130507969201946632) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582792) (lf 8560081958509419560968) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 2214731785) (lf 131950456012912) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511117) (lf 8486421108292781178934) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1130500273559961622) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 122055186694156) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458901) (lf 1035913683316555804) (lf 12416458901) (lf 12416458901)) (node (lf 9002857885867424645268) (lf 1026932871938015296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275482) (lf 1130525563267301412) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 101165136543766) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 109959216431144) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 116556286476372) (lf 12685058205) (lf 12685058205)) (node (lf 125909316706469) (lf 16845930564) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375437) (lf 7231889378995314442276) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13490069641) (lf 98965375156276) (lf 127556100358206) (lf 13490069641)) (node (lf 1035927981061849222) (lf 900818889574252596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489772093574) (lf 1103469879031496716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826438324303) (lf 7010429357724455305228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 8412490002516081475612) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 100064014712886) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 7010483405318030360596) (lf 2056413) (lf 2056413))) (node (node (lf 85231410240267290920763402) (lf 94565113888808) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 117656200593472) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 6789140494130157486106) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 125352379449384) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819316918) (lf 1035947768177016922) (lf 12819316918) (lf 12819316918)) (node (lf 128108608643271) (lf 16846143582) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 108862657576996) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7305703377987562766374) (lf 548869)) (node (lf 10625756967207516209168) (lf 126452293746728) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356228129) (lf 119855224012890) (lf 35738356228129) (lf 35738356228129)) (node (lf 135805324288199) (lf 1130531064717836382) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 98965107064884) (lf 122058944790596) (lf 614411)) (node (lf 31339370061863) (lf 954862085505450036) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259986953) (lf 1130500272888872972) (lf 57729259986953) (lf 57729259986953)) (node (lf 110621361578709332567638062) (lf 82472767504396) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12013756563) (lf 810733702887145500) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 981886979388473402) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 1103489671180615706) (lf 14295916691) (lf 14295916691)) (node (lf 137455329837244) (lf 6789140490831622602772) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 87421711769747) (lf 900818886352863272) (lf 87421711769747) (lf 87421711769747)) (node (lf 135801968320663) (lf 119855223881792) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1103489672254357546) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7010591495007622332442) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3539307) (lf 96768432144426) (lf 1597575)) (node (lf 15235063971) (lf 837764092986343468) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1080990362862747750) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 125353654517824) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 98964503085108) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1103473178103300116) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 8560009903114404757516) (lf 974931) (lf 974931))) (node (node (lf 14295670933) (lf 1026906483658850332) (lf 14295670933) (lf 14295670933)) (node (lf 3959857203) (lf 8043744288718243676218) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 1130507970812559392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 111060607123476) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 981884780365135912) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279119913) (lf 131949851967552) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008928926708908190) (lf 16443113520) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 6789194540624220913696) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 7305766433879904206896) (lf 4630683653)) (node (lf 125905692565667) (lf 963864886713696300) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 1103472077786349576) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139051561) (lf 8560027915313891016712) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695889) (lf 1035947770123173978) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 918834384642506806) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 1103512760522489876) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 118209782210711) (lf 8486484144393913319452) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 102263038083130) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255881) (lf 1103483074781839396) (lf 15101255881) (lf 15101255881)) (node (lf 3244301) (lf 7010501420816051503126) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 119852807749672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911211163) (lf 981896877006602316) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 1103509464403476536) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 127554087092256) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 98965375057960) (lf 108863999754296) (lf 1122439)) (node (lf 56628540203047) (lf 918833285130879028) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 16442785800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545428901930) (lf 8781478916191355863048) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456909) (lf 774704900767809564) (lf 11879456909) (lf 11879456909)) (node (lf 846771849111306380) (lf 963870384271835190) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 1130511268676403222) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 82473304375316) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458889) (lf 1080949680529866780) (lf 12416458889) (lf 12416458889)) (node (lf 30239992635415) (lf 981901273039798336) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 107762206408726) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 116556688949288) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956091) (lf 981902374564741206) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099004218327990436) (lf 16845946950) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 96768029491236) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 7305739406784581795878) (lf 286731)) (node (lf 10805813393) (lf 131949449314344) (lf 10805813393) (lf 10805813393)) (node (lf 4362592289) (lf 1026943868799320160) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526567) (lf 5460866824533992112136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 100059853537291) (lf 8560199086184591867974) (lf 1663115)) (node (lf 57728185999399) (lf 981883682867068980) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012103) (lf 1130514566540247052) (lf 15638012103) (lf 15638012103)) (node (lf 16108085454) (lf 6125012663782550487052) (lf 16108085454) (lf 16108085454))) (node (node (lf 46732801122323) (lf 819740902141902876) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416572945) (lf 1080966172667019322) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569923) (lf 16442933274) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 6494019607249497178132) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073885339) (lf 981883680853491752) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076626847213796245654) (lf 123153758814272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 1130514568553513002) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 8560117997202043240474) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3482023) (lf 101166478721066) (lf 1335443)) (node (lf 12013887651) (lf 963864884029161516) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 8456700010) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498665) (lf 5903651732698609958920) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7526974222789667537028) (lf 9060728896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 837769590544482358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 1130500273425743892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 8560027917512914272268) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 85769960554524) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8486484160886587736122) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1130514567882424352) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3252619) (lf 5903651740395191353366) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305586188) (lf 102258876825640) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416630964) (lf 981894677983346760) (lf 12416630964) (lf 12416630964)) (node (lf 15101321437) (lf 1130531061630828592) (lf 15101321437) (lf 15101321437)) (node (lf 3473717) (lf 8560081971703559094304) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 9060024331) (lf 108863462883376) (lf 13221568645)) (node (lf 125906229436549) (lf 8855464070661142249516) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 1103475376321282056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 91268592222216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695879) (lf 123154363039840) (lf 1695879) (lf 1695879)) (node (lf 103915728511147) (lf 1035927976698970166) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 1103469879702585366) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 101164465455116) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 8855446047466539712540) (lf 12416376981) (lf 12416376981)) (node (lf 103916265447589) (lf 1026930672914726976) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843413) (lf 1130511269615927332) (lf 1843413) (lf 1843413)) (node (lf 3211535) (lf 93468555034646) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 7114063912) (lf 2214846491) (lf 2214846491)) (node (lf 9224227824150619963546) (lf 963886876543598676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 1130514569895690302) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 6789149506826970382372) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 125353654517800) (lf 8560199078488010473528) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 1008905279020466228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393167559) (lf 1103509461182251016) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574827) (lf 111059801817096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 792721505079361672) (lf 954848888546983964) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228259887) (lf 981884782781349942) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 16845553686) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 6789095454835348815892) (lf 16577781943) (lf 16577781943))) (node (node (lf 828750302433935496) (lf 900814488306286632) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091751) (lf 1080980466318344256) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 130851950936086) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 117655797940264) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705583) (lf 1026938371241181270) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029942616103) (lf 1130534361642156102) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 101166076067876) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 8264952087519248678956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 1080987064327864416) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 6789032397843495747592) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 102258876825611) (lf 130855172161606) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 1008905280631341108) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 1130531059214909452) (lf 13490495625) (lf 13490495625)) (node (lf 62129856913457) (lf 7305604284502109274124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981059645083369476) (lf 8412553052910864777244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 91882494649641645491191824) (lf 8043681238323460374586) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 186922681647172) (lf 1130534358689366042) (lf 186922681647172) (lf 186922681647172)) (node (lf 1040449) (lf 7010555462912068419604) (lf 1040449) (lf 1040449))) (node (node (lf 8043492070650799079562) (lf 98963160465448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953558581) (lf 126450951569472) (lf 35737953558581) (lf 35737953558581)) (node (lf 123710025195735) (lf 1103509463463952426) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326251) (lf 6789140497428692369440) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3506547) (lf 8781541985277836836906) (lf 1089541)) (node (lf 29140078370853) (lf 94566053576748) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1103463281693196296) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 7010483398720960593928) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 109960223506504) (lf 253969) (lf 253969)) (node (lf 102266125508746) (lf 8043618185729653817398) (lf 102266125508746) (lf 102266125508746)) (node (lf 120410282221763) (lf 1130507970007253012) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 6494019602851450667020) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238822162438) (lf 900805695434719260) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 1008908579568877626) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 1103509462792863776) (lf 16577716439) (lf 16577716439)) (node (lf 3383707) (lf 6493974572352735019030) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 1035930175722176552) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629418) (lf 8855473093253559795784) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 1103489673193881656) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 8560118000500578123808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 819740903148535836) (lf 130853695766576) (lf 11074183301)) (node (lf 1026919682161262724) (lf 94566053920812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167501956) (lf 1103483072902791176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132506789388489) (lf 6789194527430081380360) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140957193) (lf 126452897874022) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059277) (lf 100064014368822) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960038027404) (lf 1130494776001740822) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007221) (lf 108861046964236) (lf 2007221) (lf 2007221))) (node (node (lf 12416376969) (lf 8855464061865049227292) (lf 12416376969) (lf 12416376969)) (node (lf 9002857885867424759956) (lf 109959619084352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 16443015204) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 96767089967126) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1026930672914726952) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 1008922873220038740) (lf 12685107373) (lf 12685107373)) (node (lf 1603338648727093284) (lf 1130531062570352702) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195211) (lf 8560036937906308562980) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 9060728872) (lf 8781695115361749106744) (lf 79791760605864921497911300)) (node (lf 126455045701766) (lf 1080962874132135988) (lf 126455045701766) (lf 126455045701766)) (node (lf 7896134315035445444742) (lf 1130485979237498892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324327) (lf 6051198665889813790732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 6641602571436743295004) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 1035927978309894198) (lf 7449468971) (lf 7449468971)) (node (lf 1071978770998051014) (lf 1130491477735243802) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693419988264484920) (lf 6051252713483388846100) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 50031738724379) (lf 1008900880973791272) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 1026938369496236096) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853197) (lf 16845684774) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 7010483408616565243930) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843104918) (lf 123153356161064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251522628260181950494) (lf 117656200757334) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 108203214782563847118798886) (lf 1130531063375659082) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 7453367401470543560740) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 127554489745446) (lf 1335429)) (node (lf 2886000675) (lf 810742499382820908) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1080989262948466788) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 6051198663690790535176) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017453136196747268) (lf 102263910383674) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57728186064937) (lf 1026919679543509044) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 1103469879568367636) (lf 1663051) (lf 1663051)) (node (lf 132507124957360) (lf 6789122472035066576908) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 117110136283283) (lf 918820090991345692) (lf 117110136283283) (lf 117110136283283)) (node (lf 16107577516) (lf 900822188511789114) (lf 16107577516) (lf 16107577516)) (node (lf 14295916741) (lf 1130496975696117792) (lf 14295916741) (lf 14295916741)) (node (lf 925793) (lf 101165002326036) (lf 925793) (lf 925793))) (node (node (lf 1286173) (lf 837769590141796392) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 131948912394304) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610245099679) (lf 1130504673351368752) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522861) (lf 91270202834976) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7453313364872084783152) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 918828890439909420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1103466580228128776) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 6493992579054663139336) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8855274924974350483510) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982156300426) (lf 16442884116) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 954848890963263516) (lf 12282159251) (lf 12282159251)) (node (lf 31339638464533) (lf 1080966172667363386) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1130494776941264932) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 87970996813846) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 109955995140136) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 1080973869785677896) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 16443179064) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 7305793446681575456800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 1035913685262712860) (lf 7453367412465659838520) (lf 73735)) (node (lf 30239321546787) (lf 819754096281436212) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630151028807) (lf 1103490769484300296) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957033566408) (lf 7010591485112017682440) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3288473609) (lf 131950456062064) (lf 3288473609) (lf 3288473609)) (node (lf 103915460010125) (lf 918834387595395126) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1103483073842315286) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 127552744914956) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319061) (lf 8855473069064303984668) (lf 1319061) (lf 1319061)) (node (lf 1499191) (lf 1035940071326974016) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1103509463061299236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 8191183113528157863958) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 109959619084328) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 116556689129556) (lf 12684992669) (lf 12684992669)) (node (lf 128108474179749) (lf 1103503967650562116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440973) (lf 8560054952304818077732) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900799099506311300) (lf 954862086109429812) (lf 7453376426261984362564) (lf 900799099506311300)) (node (lf 26940786663461) (lf 900818889976905780) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466157489704943750) (lf 1130491476795719692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324271) (lf 7305577262904345001996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161191059) (lf 774704905868115996) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1080963974583681078) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 7305631310497920057364) (lf 2056381) (lf 2056381))) (node (node (lf 85232590831888008332066826) (lf 94566053412904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 1035947767908483136) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1130500274902138922) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 90170288537626) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808796176) (lf 125352782102568) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819316894) (lf 8855473103149164445786) (lf 12819316894) (lf 12819316894)) (node (lf 128108608643239) (lf 16443572328) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473755) (lf 8191246171619522560036) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 96768163708966) (lf 286727)) (node (lf 10805829789) (lf 131948912394280) (lf 10805829789) (lf 10805829789)) (node (lf 4362592313) (lf 1080983765792981082) (lf 4362592313) (lf 4362592313)) (node (lf 135805324288167) (lf 1130534363252768862) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155211) (lf 98965375615028) (lf 127556503011396) (lf 1155211)) (node (lf 26940786663433) (lf 8412679166894570913844) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 1103483073171226636) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332299202606) (lf 8559964867118130970636) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161240211) (lf 810733703289798684) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 1008908577555349562) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 1130511268944838682) (lf 14698602707) (lf 14698602707)) (node (lf 8523735135) (lf 90169885884436) (lf 8523735135) (lf 8523735135))) (node (node (lf 102815008792731) (lf 918833285130780712) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 123152416636992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 1130511270018580522) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 7231952423892539605018) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3244399) (lf 8560081977201117233194) (lf 1204363)) (node (lf 11476983971) (lf 8043618180232095678508) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 126452293894246) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 6789077433839769534472) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835717) (lf 9060679744) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 1080962874669400116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1130494775867523092) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 6125057699778824273932) (lf 974899) (lf 974899))) (node (node (lf 117110136348821) (lf 1035913683047809052) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 963872582892437562) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1130511269347491872) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 122055723565076) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 1035927976698888232) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524816023593) (lf 8456699968) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008928926440472734) (lf 16845766704) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375413) (lf 7010555469509138186272) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7305793455477668479024) (lf 9463472261)) (node (lf 125906229436579) (lf 981879283881033772) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 1130493675550572552) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 6494001586253917896712) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302667) (lf 119855828156506) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 963870381587300406) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 1130534358286712852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056371) (lf 96766418878476) (lf 2056371) (lf 2056371))) (node (node (lf 7896026205551422750854) (lf 981870488727535644) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387139475112755220) (lf 918844280247222336) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1843415) (lf 1130504672546062372) (lf 1843415) (lf 1843415)) (node (lf 3260685) (lf 90170020102166) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 123151745286184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102816351084699) (lf 1026932873280389196) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 1130531062167699512) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 130852622024736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 9328656424) (lf 8560181064089500958776) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 954862082686713908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 16845438984) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 104462731952136) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715081) (lf 810733698323644444) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580074636) (lf 8486484158687564480566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 1130512368188047382) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 8781325800401094754324) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319049) (lf 1080949680932519964) (lf 1319049) (lf 1319049)) (node (lf 34638307581975) (lf 1008922871206674496) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1130500274633703462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 108861718052886) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 981902372551442472) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956087) (lf 981902374967394390) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099005867796758692) (lf 1130525565549002822) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424597) (lf 8560081973902582349860) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 101166210285606) (lf 286739)) (node (lf 15100813469) (lf 8456699944) (lf 15100813469) (lf 15100813469)) (node (lf 35737953509409) (lf 1080987063388291168) (lf 35737953509409) (lf 35737953509409)) (node (lf 127008828350631) (lf 5682227753418909384712) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 918834388870463542) (lf 8781560015069509140550) (lf 1155085)) (node (lf 57727112241161) (lf 8412724202890844700724) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 16442818572) (lf 13490512009) (lf 13490512009)) (node (lf 131957436235982) (lf 6272586616372495335436) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46732801187861) (lf 819740902544556060) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 102262634971194) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569875) (lf 16845586458) (lf 14698569875) (lf 14698569875)) (node (lf 1040505) (lf 93468420816916) (lf 1040505) (lf 1040505))) (node (node (lf 120409073901723) (lf 1008905279020367912) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651826838) (lf 1080989262411497536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 16443064362) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 107762474844186) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3359091) (lf 8560118005998136262698) (lf 1597587)) (node (lf 15235113123) (lf 981879282807078956) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 131949852033136) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 6789095448238279049224) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 8456241163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 7379535399074901999670) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 1103483073708097556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 8781388846397831544844) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832446984211) (lf 85770363207708) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 981886980462428218) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 16442982432) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 6051225692985136201750) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 954865381221548072) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 8486529204579442917448) (lf 1531963) (lf 1531963)) (node (lf 15101321377) (lf 1130534360165761072) (lf 15101321377) (lf 15101321377)) (node (lf 3506485) (lf 8781442900588476366880) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 102263909990407) (lf 111062486171696) (lf 10000375941)) (node (lf 810742502000967812) (lf 1026915281094344748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 1130496974085505032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 8560036922513145774088) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695903) (lf 123154631475296) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 100062672191542) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1130491477466808342) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 8560117989505461846028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237141) (lf 1008892086491807772) (lf 1237141) (lf 1237141)) (node (lf 101716973625493) (lf 1035937872303685696) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745097) (lf 1103490771363348516) (lf 1745097) (lf 1745097)) (node (lf 3244303) (lf 8781415873493153955862) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 131948912050216) (lf 2214846487) (lf 2214846487)) (node (lf 9224218816401005428890) (lf 981901275053113428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1603338648727339076) (lf 16443228222) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227975) (lf 7010510435711887654948) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 126452897726504) (lf 122058139484216) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 1026919677798383668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 1130531058946473992) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929871) (lf 122054918258696) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 1008892084880736284) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1008906380142968886) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1130525562327777302) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 7010456383720266088468) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 954857684640038952) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 116556286296128) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 1130512369261789222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 6051252716781923729434) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 117656200593448) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1035945570093285462) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273252903) (lf 16443326538) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 8560118002699601379364) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 107763280150566) (lf 1106053)) (node (lf 1335331) (lf 810742498040643628) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 123153759010912) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 76974940848136) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 918836587893719098) (lf 122059347443786) (lf 81000833945388945089052676)) (node (lf 57728185999397) (lf 1008905281033994292) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1130534357749841932) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210993) (lf 84671790792716) (lf 7584210993) (lf 7584210993))) (node (node (lf 10537312403) (lf 837755299711893532) (lf 10537312403) (lf 10537312403)) (node (lf 91882494649641645491159056) (lf 8265042167208377647162) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 186922681647124) (lf 1103472079396962336) (lf 186922681647124) (lf 186922681647124)) (node (lf 991345) (lf 96766955749396) (lf 991345) (lf 991345))) (node (node (lf 8043618172539944263818) (lf 1080962874132037672) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 31339772813353) (lf 1080990361923141696) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025195727) (lf 1130531061228175402) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 90170691190816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3252619) (lf 127554758180906) (lf 872488965)) (node (lf 55528357437477) (lf 94566456229932) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 1130484879457419272) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500754985) (lf 7305631303900850290696) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385035) (lf 112159246712908) (lf 385035) (lf 385035)) (node (lf 837764100167843978) (lf 8264979114614571089974) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 120410416439491) (lf 1103489670777962516) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 7010528436916257636364) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 918820093944234012) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 1035930175990972474) (lf 12550824099) (lf 12550824099)) (node (lf 14967038103) (lf 1130531060557086752) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 6789122477532624715798) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 1080966172666970152) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814629402) (lf 1035937873511891016) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 1103490772705525816) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7305766425083811184672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 85770967187484) (lf 8781695110963702595632) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 1080958476622889004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1130504670667014152) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 7305703361494888349704) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2214731789) (lf 9329115242) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511141) (lf 900819989085880374) (lf 103915728511141) (lf 103915728511141)) (node (lf 990904631520952460) (lf 1103475377260806166) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 8560181039900245147660) (lf 2023543) (lf 2023543))) (node (node (lf 1237129) (lf 1026906485001322524) (lf 1237129) (lf 1237129)) (node (lf 9002839869819446395028) (lf 954875276826345536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 16845668388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 8560081966206000955414) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 1035937872303685672) (lf 4228112411) (lf 4228112411)) (node (lf 12685107357) (lf 1026937271326900308) (lf 12685107357) (lf 12685107357)) (node (lf 128108474425541) (lf 1130534361105285182) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260747) (lf 6789167521225479897124) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205152082650513412) (lf 94562295316487) (lf 107764890763326) (lf 9740205152082650513412)) (node (lf 1035927981061849222) (lf 98964100087860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1103466580496564236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833871) (lf 6124985642184786214924) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10134659219) (lf 774704902110019612) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 1080963973644107830) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1130493676758532122) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 6125039689778361270292) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 1026915279751708712) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802102669463) (lf 1080981565829988416) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 1130525563401519142) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 1035953265466703912) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 1080981566769725526) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214755541699262988326) (lf 1130534361910591562) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 107763145932836) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 6789194546121779052586) (lf 1597573)) (node (lf 11208532131) (lf 6863008545114027376684) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 125352782266468) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 6493920521460625080328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112709673787525) (lf 102263910498362) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727649128457) (lf 1035926878395613236) (lf 57727649128457) (lf 57727649128457)) (node (lf 50032947060803) (lf 1130491477332590612) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175186096) (lf 7010483400919983849484) (lf 16175186096) (lf 16175186096))) (node (node (lf 12147990677) (lf 963856087936139292) (lf 12147990677) (lf 12147990677)) (node (lf 16107577488) (lf 8043699252721969889338) (lf 16107577488) (lf 16107577488)) (node (lf 117112149942421) (lf 1130500274231050272) (lf 117112149942421) (lf 117112149942421)) (node (lf 925761) (lf 8560117993903508357140) (lf 925761) (lf 925761))) (node (node (lf 18143888236565) (lf 100059853537320) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279136297) (lf 8053932096) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008928926708973774) (lf 1130507971886301232) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178801) (lf 6494019613846566944800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 101166881374256) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 954857687056285740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 1130488177992351752) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 6789140484234552836104) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187979) (lf 116557293109332) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 837769594302578742) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 16845537300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635))) (node (node (lf 12282224791) (lf 954848891365916700) (lf 12282224791) (lf 12282224791)) (node (lf 1387139475112869924) (lf 102262635315258) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976533143) (lf 1130496975964553252) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 8781370837496880168982) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 112155286831144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399648939) (lf 109959619477576) (lf 103916399648939) (lf 103916399648939)) (node (lf 15504023779) (lf 16845832248) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 107762877497376) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 85770967646236) (lf 107764488110136) (lf 188423)) (node (lf 30239724216359) (lf 8264979113515059462196) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687899719) (lf 1130512367248523272) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 7305739390291907379208) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 9060728952) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580123812) (lf 918834387998048310) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 1130504671606538262) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 130851279847436) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416360585) (lf 1035913684658733084) (lf 12416360585) (lf 12416360585)) (node (lf 34638441930791) (lf 112158239719488) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066955) (lf 1130531060825522212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 8560117995003019984918) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 112158239719464) (lf 6375858207) (lf 6375858207)) (node (lf 851282596235411612) (lf 1080980467258097748) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1099005867797004484) (lf 1130525565414785092) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457357) (lf 6789194542823244169252) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106507) (lf 963869285364187188) (lf 108864805060676) (lf 106507)) (node (lf 31338833174565) (lf 918833288083767348) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1130493675819008012) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 81373255860236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 774704906270769180) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 100064014827574) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 1130500273828397082) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 87970862596116) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897477251082) (lf 94566456066088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642742935) (lf 119853881704512) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1103483075184492586) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 8560027925209495666714) (lf 3178789) (lf 3178789))) (node (node (lf 10625756950164884652048) (lf 126450951569448) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819284126) (lf 1035947769116541018) (lf 12819284126) (lf 12819284126)) (node (lf 135805726957799) (lf 16846225512) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490139) (lf 127554355527716) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p34305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f23d2c29b053e371a18ac753062a1cce39987a49497337c14d8c3a948f197c5034a19800a118a003c2ef0dee0c4489e879f000e017c031872519b2339c3c590d90552285e32f8ce890ef02040418cfc8f67037463340098df200241fe41b9810e06e489943a980be0cf41d481310f6611ae422875a8013002437e8087233e0b7c0348e030df61b1c36186bb0d66030c0e581f303de07ac0f28a4701060bd4651887704e609d41b683532346011c03e80af0156070c08b8033087211ac2f286190ca6285c15e8da6942f292c11c8a1d142e19b450c4a4b949629443368a4c9947350c6688cf71a32356c06f84e722c2021c0ce819f0156013c651487790ee369a8b0c05f22c1468602f803b01b644de03880bd226e1cda43bce03010e467c0048a47043607940f581ef03e6072c37e82df00d20af44da91a10df20fec1ae8876a343037c698487785ea020c37b887719ea333c69980f500be139c39480bd1a5a1d3c86c872d1a561d7c8bbc529027121de17a808322ee1e7c392874b0f160aa48c6840f10ee28dc33d80bca31b337c6e1805f09ce02f28bbc2f50622103c6df4a4783ca07ac0f781f303961be46be8cfd19b2364c68e82ef010203d402f84e701be02f43a7872d0ebe46341fd49ff80d226d61b6827280131bf4043919f05be380c37d86f7003a00b4018915f136a450c06180cf039607cc0f280af015613040e184c3033a00240f789fe801300b48af82170dfa467c16f808305ea468402f8009148e33fc6d48da301ea139c2ab865f095a45dc0be476d90521db2523c29305220af43948dbb02be318a394c2f501061bdc270865f148e0aa43c687290e9a02f406f8cf50aae34ca004cd4319ee34646ad8d5301ea037c00451a3a346314c14a8d9ca3470a4c1488c56a3431bf48cf82df0df24434200836d06fe337c66d829119a14436016915f00621bdc06781f303de130466d8cd1199633a467782bd0cbe155c52349ffa34233624dac01d0dfa021c8cf82df1c061be4886837f04e225e44ff89b519b245f405784c321fe021c01886f7098200b48af919f19fa075400e8069015603440ce81f303ca46824ffc9ff141619c434f8a069a9b353462384831aa126d637c82a5137619d44da497992f625fc33a8978a34334746be8cfd1b26363406f82ef010203d4004c4e70aae00228cfc6f9044e0ae28cec5e908d1466e0f583fca3331be41b683faa32f126403e51958f0e1cc639887610261464e17580610df202f43a7872d07f61e141ae8266a3230d741fd518f84e646361ae8130a2b345643c1518b83aa04c28c4c1b122d9461e01c8070a30b21143c15183908e1da28c0c6fd22ff1be417182e722f3022c8bc517d8df2446a8bdc2e722f3088415c47d7908a1f2a254c769108e1d32004c17d0ed21db439487310e9a1f5c05e8009095145de3b688290fad45d63bb81fea2e7020c174840f01be45c60fe80bd226e1dda8b7c14b038545b637c86f722d702240cb5135a26a06840438c96a2d30ff48b3c0c30635459637c916383ca0ff28b0c0f5017a1d2c3a6874f0e4a1ca439687770ed21d7c0ff817d0b0e04ca8afc1eb22214576098807122b71d6c8acc8450e6d455e1d5910c8eaf211c3ab5155875609428a9c6f922a3022c15a50c3811a430a3bfc77f229f086c11ec33d008608f28a6c763043a099c3998788a29743642a0481d909220728a4c789017a1ccc3a9513f8df21bdc89f4259841e1692128c251003a09628a3c6f906de0fea8a2c1cb22871be41fe5141843a099a89fc0ff033544f6188913b817a44e63cf9137908a1d2a89ac19d033e06846638c972267013c05551318dee138c26f912f9bda43646fb512d92fa44ae387897ea253448c6b051278dee25fc4b9858f0b1225c42a38974a24b01a4891c21f04e54476032911ca24301a410f8274a23f16142d9511d8df201f488dc0c307f9446638791178e3628da88ac01f222700c412751118df21bdc887c0890335443637c83faa2171be434890ff819e0ff23dad0ff0f694426114822b0d9d441e0a1838c8f5321243d451038daa440a882c6e708be14aa881c32906a944060f983fca1ff212c3d350fd8da60cac0928354a1f713ec28b483390661aba3fbc7710fcf20f43f347358e6a1fdc2ac50f98ffe201c3de50f78fc643d642587f6a1e703ac18d50f18ab61abc3fd883d106543be29590ed8fc61fbe42587eea1d71be41e583cd066e0aca3d5c83d0f5543a627e855aa1cf160c05082110389439611782b2a1c713e428a50e1803600bc22650df8446088486950dda1a6436e04582210565436604684e9084a130286bc31321ab1e0c422879e879f1be41ea83cea1a71be41e750d18fa2433e4148760a19b11dc2fdc5fb0c0a1b3a865c3d306560d4a864c0c9019a00ca863c223044a1b3a862c06b09d211d2861c4eb0981430634d90bf89e6034285ec0fd0a2142ee2bd84d4a17300bc210842302560d2c36750b78af6136285ac0c101960852859ca3707aa2c42858c6f9168142be03280e900f942b603290ab892e01f2121c119048600ca2d1cc630aae31aa2cfc5a3019e167a854c24d048e00ca853c6c50d6e160c852c3dd0e09428e2c187048563089c15850a19076202e424880aa13f15ec382509d89461572282c1070329140e28185050065426e19383e30769) (ReplayFast.packedGroup 6 0xc14004811b050a35d208dc11b1b7d0c1637c830507f90c362d18c3e860b046c8a986f70d761be436280cf039607ac0f781f303ca1a4443b91ad0c2a180c1fd854106ba28b46e389eb060a25fc4b9858f12e10c162718305061a451466f8d010a5203d48f25145853a103c69b4a2d8dee28dc4b58a2f145a163c6e1829d1c0944ce02f8d931b1623dc0ee9176a24f0a4c69e50d781c246fa4dac0f922bd046e17e811b23d2459437e86fb2286033c0f581f30d2226d464ac163038526d60c280cf0186031c4da815f18e6325486b81a11a36310c6998603224e0a7c69b50d799f630fc6888603224e0a7c6894c95990230cc6498603224e0a7c64a4c738186031c89949b58df61bdc43188ff815602c400f805309821342431c86311fe31cc0cf8c7891ff06940d08c9a90c7327c67a81a318f9046e0b5811a830b23fc38788fc8237454c08d801b22be21dc431914522ca1be40c2411ba2a6218c8a291650df2046c8af8877030b0ff48ed8185050e319a0c2c1f322a606148938d92830b0bac030821d2326136c348868d0bd21a4c86b91ae8237218c8b291db228a0bac12d806122a61bdc36386c5005a009c01791430186033c0f781f30d221a3426085e90d26046c0f580ab10ee04248e18c47030a26d28e1c34f049d061637b897312f644ec25291c28237009c01786f7019e130401682eb04b6018436386c5030a21dc084811b049e311c4b9897b227612948e18d8c8f6b0c943da4863a28a218a4bcd1d319960734667486390c60a1c0b58c668cff01843a88787017a19fc1374863a22e380c175825b00c21bdc36186bb12f225ec43186230cda19ec86c913b23de475c06f81650cbe34b23c5c8450f15445e88b8a58a3f3139427091df1be147de37b8d8d21b2362a8fac061228209b42f88d8aa3e720dc3c251f1826233628f7c0dd23ae197c6314c4784fa0a1c62351ed8ef647ae41b873aa30f01841439186a3d300246ba51e7833a07f28f2c05f017a294409c51e38dee149c29485a91aed1ed619f87b5076d478620f84d8a3bf1bdc8eed0d91bc9476e06f80dd188547665cf870f17411e965ca87a50ce22e828ebd15301be037468e91d582ca313a8e9c1cf03aa33d257bcafb15ee19c457851d19ae217c46f051cf908e1d0a89dd13b0625473637b8cfb1a1617c486c8d08a397379489f8dfaa3931c1c60251c780a202aa8b7d16f237d4716423878c9497292c3c2513f89de44fa8e1cd7118c646bc06e90d6a3831d2c4228740a37f021c02380aaa37b1be459d866d166d257637c86f717fa2ce40ba895ca2df1bf437d815122dd46ee37e86fb008e01240e351b989c213946f0472d8e5a28663a780bc8e4b02f43a5874f0e4a1cb439b87cf143201d28dbc0bd08c61d3c41b87cea36b01840318d6ea36713ac2d451b1842e0ae28d7c21d04d146b637c86c70d760e341fd51ab883614a4234513f8dee44fa8d4c02d0571469e37c9190a34b462468f513f8a7e16a2651c6f709c21394526cda321b23682503c65f0836155c2574729811244fa208d0d91bcd0026004918122a6380c37c84111906458c39448f980be1cc247bc0ef01ea457c67e47299afa036403f82ef0df234741fd83fd06fe072c0f981eb19b2364c5268cfc8823380c004841123021bf437d86f901060bd447c916507f60ff41ae837f039607cc0f581c5140e0afc8d284e71946036415f8729199e332c20788f6a34b34cc68889eb11ef068447b472980be0bd404180bd0e9e1cb43af81310e5203d4688472980be1bdc0988137001e03d429487292347342486c8d0a940f31f463a8c9318f2037c02f84e7231926de50382a5136d465e038800102610c5618a80bc91f3380c00486f9190a458c47c518d81ea1cc2886c05f026123e617a80830df2347c1fd83fd01ae0dfc0e581f303d6336c6d48a4d19fd10468c0915300d21bf437d86f90dee0db48b2840104e6031c06781cb03e607ac0188217043e07142608411221a347c67f8c851a8635f46d48da30342155c16088f8a21b017c43b89b5221a1ca415e82bf18fd44361778d2d191a342c6f980df149b06842739160936b1bf437d81c50dee320c69f8cfd1a3a36346c982c30342155c47c441183de031c8a9910d19b100260348009043e26d40048e030df245f48a181cb03e607bc0f581e507f60d742084a4794a202f2398c731017927a641b875e8f4b2e945ce8675172d10463d28087233e21dc10f805100d209d46d382ef149a291c30489e90c9e094c15d918d00be328c2088d331bce13948cb441189ce017c1778877232e310c06e84112279465e06f840f227946366678cdf19de037c20784e7000d27a636286bb0a82348c4f489eb1b8e14a4667840f19bd371e695840f1b7127ae699840f1b8527a64f489ef0cda27aa523c8770dee1b0c35d869d0c3243646518d23081e347469b8d2d0d2a291a691c9cd13a619b44e74a4d80a201a436186bb1a46293430c4d2380a201a48cb4ca385de337c6918d0100be03d406f8131231a29463af8a4b906e1d3a3d2c087233e087c028806904ea369c3d28609232e1b1435d854110ee1be437b8a4b00be29446218c3f18be315c6278c6b081e13942948b0316e605d48b94a5180be0bbc06e829b1a02463407a87318e621d423d2c6c30d76186452687a518ae0a746374a4d891e)) (q (ReplayFast.packedGroup 6 0x46c466c488d8e5207ac0068ce105ee078466780db016e1b1c35d825b072247bc02e8cdb050e10244469206801b0784036800d232a48f606d91db1a3d465600680b70e5207ac36386bb04b60e448f781e103da072c067805d232a0a1c1408d9f1b52347c6a1924510521d843be926324d622528cac0b70396493c17b8d36a2bb031c37c914104ce46c468e4d3780ba465c402878904ce003c001915c801b02dc0f681cb018e017437c8d37249e0bdc8ca800d232e20143c4914104ce46c46c9519780ba1cfc3b19196a32b34dc92782f7016e07840e5805d01b6035463e85a3246a327c68e80f1232a4502006cd37249e0bdc05b81cb019e017492b88290ea21e1c133826d001a48f292cc4e72261495e05b925724c64962525ca4b04d949660f08d30a4af34dc05b872903d61b1c35d825b07221bdc4d2524f816e1ca40f586c70d76096c1c881e103da072c063805d0dee1be44b88d251ba6036c03887370e761cf4422883710521d6c3bd9263026204dc57680ef0b16498269bd1ef03d60a041479257249e030c18f81e105020a3c92d80b70e5207ac36386bb04b60e448f781ed0396033c02e925901060874922882924d634dc32f926924ce482c6ad4d3783c207b469b92631c0e1a647024d379a6e1a6469c526b8dee1be457683e5156949a602e81e10502496c8f780cf039607b405b9259248a20a410e8083018e1bec37b865f24ce47846f9526785ee02dc39481eb0d8e1aec12d839103c2072c02e86f709ce1c3405e8aed0e9e20dc3c2826f0be2498c932cd2d21b234aa931c77d0ec2072c063805d0dee1be4098813701de161c930c199033a07fa92cd2611aad493e061831f03c20a04147925b016e1ca40f586c70d76096c1c881ed15aa493c92c92611ab6357c38686991ac149869138d90a4bf02f41f9875110521f1292ecd1d244e346292dc0db1a61496617b80b723de07840f681cb019e017492288290ec21df43e283f3112a34cc69b870d246634e244ac1cb018e017437b86f91129493e05b91ef03c207b40f581cb019e031c02e86f70df234946a480db244e360c92288290ec21df444ac13103fa03bc92740b7a3de07ac44a8367016e0a1c140828f1b3e495e6a48dd5244e360c06780c3018e1bec37b831f24161a646eb865f1b9a478625e91e1098122568f781e103d61ca402e86f9199e338406d82f724ae491c1438409240e22541f588aea40f1ca40f08ccf03d6338420481ed19de49440e586f9017a44f43a582bb108a25cc3cf8cd9062e0a9434992071621495e39491fb18ea00dc0f68cef24a207ac67082f703c2333c06d81cb00ba494c05e874d108e1c9c3a588450e6e1d048f780c3018e1bdc37c807104ba12840cc819d012a495615d831a89431ca40f08ccf019e031c37b802f01de03e42608015193233a425081a5012d47ee39481ed19de49440f58ce105ee078466780db0396017492980bd0e96211439b85a3193200e4038828119a247ec8e35253810601fc66c923518e9494637b84df09c633a486c8ce6816f07840f580c700ba1bdc37c836712e2349406d80710e6e1ce442288470e961d6c3a1924b016e0bac1788d9f1b0625cc91a82b9057632240168095249f06740cc524b83d6078469280db03da374c0e5805d0dee492c65a80f1026614a46e590d91b9a0214926c4df0179492e0f581e11a4a036c0f68dd3039601742d18c8900fe02f4924c4df09c627aa923cd9f06ce336a8fdc72923f63342922c2f1043a020c3a88787017a09bc2f486770d2244c4703524381ea075404183b106ce49060bd921f247f27a43b55179959e2c2a3c9c8050f25350e37c8d4322f235f291ec0bd0bd2139c3489130a47348e468a52278442489a91dc4c11aa548e61d88d9a8fa713046d147c78f8e1f4a91bc699063d48d604386f9059e0ad2919c6990d1947068e080bca46301441698221049d48be3a680bc89530ec405e84a902f548b66be83b11b3d48ae045919ea453039418d52278df2022c16582b6a44b47b40fe49ff843e27fa4acc3b102f5245637c8959124a0f9448a522380ba035404a8073244347ac3a2521f81ea04c290ec3b1054d48660759218a4371be48cd521983c24444010802d0e52022436386bb22ca0e4413a80d124260c7a90bc083054d47fe8ff80bc832f022437e86fb0dee1be418d80c301ca065c90ad11101f20722909c6890d352a96552871514e51ede42487b6a423017406d81cf03fa04c4907c9e90ef51d263c988050e91483667b920b81ca0b6418d52098e222e828e3c08701ca0b648e347b587ca1ed2903c729019e07b4346920599de1c3467852038d761b140a98540a403006c02381c9033147fe4148750a3fb0a4c67b51fb8dfa1bec06181e123f60c6a8f7d1ef23b147ee16c81c88ff321243fc51ef8e3647a638a8c2ca3af1c8460951d38ea602f28d7cd030e5233823f2c8490fc9464e1928340876f0c941db514589823732858c2b91b052b3e37c8acf228a42c28bbc6f916162b3e56783e307d62e82567cafb07ca2b3a615c71f185545161f38aba9b8f1a4c3454a2d864a0cfa4f5d1df1b9925fe6e684e11bad25ce04486f905691ca60f487288b47022437b86f90b4525c604486f70df200dc01c8c89196a168e07c81b3033106e607181b88237046c896430599fa197c685411b85fa) (ReplayFast.packedGroup 6 0x34dc8cb82f9100a34543c4923c8cef072c6a6889501b60174040921f0eb61d8442288290e6e1d443c38677190a46b401b828100e1353606d828705d634da33bc05d0396487c3b088290f0e1d6c42287370e82225406d80cf1a9a19dc69b807105f2000c01d91c3247b09ac6afc5e90d2119de06d80c300ba0a04147831b063e0aec91e867705f2470c34c8d97244e357a91ec081018e1be410b80030572320c906c1a1012919de3a88081039602f43c380cf0dee1be413785e90d22470c33b867f180a2d040ba8962a387366c9138d609a9b01740e5921f0ec220a43c887870ea2020406d80cf0186087417880bd04de17a418d869105760aa415392450cee0ec40f98dd6912b036c0e580c300ba2254040921f0eb61d8442288290e6e1d443c387911a9a0a1c140828f235a48d418d831f24160aec69f8d5f043a0bc434c82a9017a09bc33b8d60a35b072c0678d43043a0bc405e826f194617a48cac6911b5d04be0fb800d0dfa1bec0e28d75112a020437e86fb03ee00340e2805d0396225490f875b108a1cdc3b088290f0e353414082870ebe20dc3b580f5033a04bc0be817b0aae46546a18da9054607cc9165195a46a482c6ad8d3f03e6490c6a44d4d81b6072c067805d1a6e01c417582f105f2000c01d8d4304d648d42f486911b35225606d800d0396225469b82eb05e233fc91a8cfc912b003414382811a9904be0ce80db001a072c02e86f7025e20a43b0877d243e04dc0ff8d0b0a4e16ac86c859f1a1214a4688412f8dfa1bec0fb800d038a067406d812d0396017439e889500e20a1c1408d4d025e03d49204d4da41a33fa44ac7870dfa1bec0fb800d038a033c06386f7007a225425e84cb1bb5225601d80031aa6353414388949a9b036c0e580cf00ba34dc13582f912e317a43488e02825f1bf437d800d038a070c02e806d00e201cc1438281025e354c44ad20b1b4504be02780cf018e1bdc37c90d9097a13042658d4d015200c490582b5238646b4916400da4c2033c915812f0e86492c006474381063642006c00d08cb48ac6c8400da32a003412d81eb03960174232800112e204c41798a4688cb4654097800d04b607ac0e580cf0196031c02e86f70df211940cc802d005e03bc26081310ec220a43a887d1017a0bcc17a82751b9a375c2f486152356372a232c1e100da1d0c91e81eb0e86327c0ce812f001a096c8f781e10396017405e874b0e9e1d4444a8845106e20a423287770ebe1f1415f82a5026e347c6cf81ff0b160fd264fc2f305d2367a3a1c19d03d6072c02e8743232a225405e82f31ba12256006825b03c2072c02e874b0e9e211441b87770ebe04c40788c9f112a49a639081fe993f31f42d18c9ea32b078492d4743833a078423282bb032d119606a812f001a096c0f581cb019e032c02e809524461d143a1847f106e211c3af874d026e02f4293852905e60bd46e58dd70c2a11ea097c1ed1bf5003612d800d03c207b40f581cb019e032c063805d0dee0d748ca8d771ba634cc91580db1b26020c17991b11ab600ec10d9269234201c439b88450f961c8c9378df321b213046f38031082a107c13d80151bbe17a4097848308c949be06784dd09c2379c703926d8c2a1a42934d19503da0d740068d772362356c9158d9323de033c06580c70dee0a641398e05006202dc2608e0724cf197c6f95195a32a49860068d74a4af00dc01c8c810b46329a8cac0cf232a492e27384e3226247ee34886151bc94656915825b03c207ac02e91950f961f3c3e88845106e20a439b874f0ec2495c01d91fb1a4a360c92580db05ea01c46eb8299016e37528fdd257007646543e788370e9e1f2c4228737245607840e5805d24c2347406d8071053247ec6cb8085016e02f4931c2fb1b3549868ca87cf106e1d3c0f081cb00ba020c179925b0179495e8ca87cf106e1d3c1ae81e103d6072c02e91b1249e352468c808305e6036c05e525388120c5a903cdcd06c236ea8cac35d04b6032c8ca92072246494606780c700ba01b437b8d5321b213046a88415083e14a46a68460a49f48ac8d88d3ea40f46548fd519d819e032c06386f71b9a43642608dcb00621054294919d04f547ee915835d04b607840f681eb0e52072c06780cb018e017437b86bb0df21b141398279005a00c40cc84c1033a34b46e68d8d01b6020c17980bd23421d2c14c88451bea1ddc30481fd1bc215041f383e30a522ca28cad22b06ba096c8f781e103d6072c065805d010a465432f8d831a3a0bec8d88d3f23420a6413c8d970bd218248d58d8aa363032c891519586ba096c065805d232a46c48fd85e9235644a430a91231aa144a61ae80cb225147ee06780cb04f61a4410f8d60a3630214915825b03c207ac0e580cf23f61a44042922b00ba17a48d586151b9634ac8d88d8aa3f7375c69c8d9b23630bcc8d05195819601741398279043e17a48d58deb1bda358430482991c1537ae30a80b71aa20a646f5488d8906118a250c5e904e9096e3948cec816f033c3018690801b47bc0f081ed03d61ca40e580cf018e017437b86c70d761be412d8391016e00346678ce119de036c17b9251111a494c8fd80bd18ea1d2c3a6874f006e211442388370e821c9c3c29195050233449138cd9043a128413781990bd20674348809519e20a943868ac0a32b031c37c914104ce))) (q (q (ReplayFast.packedGroup 6 0x1be410b821921620ae46a1870d1a3a36341f4c40907d11e9627381cb00ba020405e87511052200c3a788370f0a1d2c422879f03de078c8a482670be20d7492e870d24661e946968557229549762f484e70396033c06580c70df237346e58d831b3e155c15c82b500620aec23e83130a4e19c42c952338e1a1e94204923322951e9604084e70dee2e143d292338aae368a8e6c20703de078c273800d0396031c37c8cfb1a0633d467f8cfd0e1a0a1c20482b9115e085c3d24c79840e07bc0f1889509ce00340e58083246633ec6818cf519fe087414384090f492256273915d001a072c06780c700ba1bdc44a91ef19f631e443b8cfd060a02f432f90d909821d3c8e68d09082a107c41b8d070f9e223263cc00d0396033c06580c700ba1be415c9235244e00c410b8c7919ee01fc01b8281017a45243a585e90be2211468488498e6e212244ac4e722ba081c0f181cb00ba020405e874b108a1cdc91988951a361e8c92e489589ce45740e5805d010202f43a788370f9e48cc925874b108a1cdc3a0820703c607bc00680c70df2497c938870d24ca155c6c682b5246a0aec44a8c8ca4e3020406386f91b060ad491a82bb112a3222932d15d040e078c6c8800d0dfa1bec37b9235244e07144a481a10f4631fa92fc6fd0df61bdc6b68d711ac61c342ab9235038a32040d08948a497033c063805d0dee1be424e84c10062105420f82b91b0e358c92f91f6a467139c8ae81cb00ba020405e875110521f1410381e303de1bdc36186bb24664364311924aa4bf17c4446524b840e078c0f784e70396017404080bd0ea220a43e292330df2374438683b11676477c91ec5f11ae948ce0e586f7229a48cc5598dcca4671c341d8840d07e1453637b86f9229a34928e4c65f165d457610381e324b5453669683b10cbe155c5975149a29209a2559c557133b197c8e4467f819e48ca33bc1f1040f33b4097c6c70d7604b40978677040e492c1f083910cfe48f44ce925f01aa45741b382f707c204b400681cb00ba07d45598da9192648d490f914d1b252ace07a836705ee033c063805d0df22acc1d887c304da099c2f482170d220ae46cd870d15a91f0e0e587890f0a201441b87630f8604e41f9858f194d497e1b3867f05ee072c69b4acb8dee13842729264933b04bc33b820724960d9c09686c70d760f841c8867f247a0bdc02e80dd1596497c8ae899d1c0d45768ae923c933b020417b86f924e2364c1d8899ca4e3072c06780c70dee1be415c82b500620aec260913d09c237ca92fc05d05ee0d9c33f80dd159648f404081cb1c061c34273925ea1ab0aec15a4acb819e1a4434685e90d264354136467f801a343c140828706ce0bdc0e580cf00ba1be40408acb1a3e496c92e821d07622b041f787c30f8a20dc41487850cfe09bc6af8d3895970d9c0f38dfb1566329c56a81750b12242c1048aca95671bdc37c8ab315691e9617c805d01ba02f43a5874f108a20dc3cf8785062e09a4349866b0bd21e92935c2eb019e1a4434685e90d2609a486ad0d5062d49860f381f31a49081e103924ba4963742424c47708fe01d2418c84910621aba925c12f248b459469842078cee04bc096800d0d8e1aec1f08391040e2adc8ae8dfaa4831be44d591a787ca26728aec08106ce0bdc0e580c300ba079c90f876110521e1c3c8915d050e0a0468f925d063608741d8919785760a9a55bcd1103ce33d2103c367247a0f84096800d0b0a07d49358ab307ca05d4103890e95671be4560858904162ada33bc12f025a003406780c70dee1b1c35d86f90d8a33ec68d916503ce0e446b68d770cee452c2ab8d7121b213046b78541006214a415c8d6307622acc1f38b28a2971bdc37c926b07c60f9c5994677825e346c0f38d77025a45946b686c70d760e440068cfb019e031c37b86f90cee358c15c8031098235c42ab8ca78dee1be45648b8507d62c1233bc12f1a36079c6bb812d22ca35b40068cfb0dee1aec37c86c507622c4458285570b1e35c48a58b0287d3155c5c2412f825e0fa46ba91a703e6036c00681cb019e01746a68ca723de465c67f8cf7244e33f492288290efa19dc0fe47a380ba0a0401d807087d30fa43d1812f194e48f60068d0e994f03d49088677833a19da3d1c3e903ee04b400681f5025e036c0e5805d19f635b407a921f248248443af8c81033a067c41b8ca70f8631cc3d18d6305e6344e1d883ee87d307dc096800d03ea48f467d8d6d06c235ac68983e88f470aec02e923505a6359c69e82ed052600ec18880710f4347ac3d043e9a48232040068cfb025e036c0e580c700ba1be40fe91ad0efa0fa41d888291ac61e8c15c82b5246a088415d8d671a7a0a4c1885241801a33ec040812f01b6072c063805d0df206840fe91ad0efa0ec44148d630e8e0ad415d8037012946b607a8081241a05ea097c6f9025e0d741fd923d235942c606386f9042e0874858523d86ce3742906c6f70ed61da441b88470ebe1de409991e183fe149c2d5859ea35b1be4097835d07f607dc00686fd0df635b41b083e307ce35ac64a800d19f61be448c8d13833e058c653412f825e19dc6ba4895806e483233bc0db001a072c06780c3018e1bec37b88951a9a19dc67f91ef232e33dc9138cfd05e234dc147831f1a261a6468a91e10609465e06d800d0396033c02e82810432) (ReplayFast.packedGroup 6 0x7cc6e84079890a033c34885e9025e017433b8dd32332370c15080790e6e21143e584630836139a33bc485019e1a442f481cb1ba207bc67680f500ba1f4a003c12f001a072c067805d000e33fc33b8d9f03de07cc0048cdb1b521a4405b926d01ea17a46d68da1090a138c3e9c529026643442334677825e001c06787d3194619dc6d747d3825e48ac0038d7d001a33fc1d880cf0dee1be43e98da121b2368c9368daf111b197c3848b4080270bcc1d880110026060c25382ac8fa70034097922b10ee001c6be82f30396017405e874f106e1f3c06780c70dee22346d68485136e118c20a841b0fa526de06785e90bd64652446c75110521f143a788370ebe00340038cff025e48ac6be83b10396033c06580c700ba1bf405b8daf111a347c4db8da903e2336c07a8131235a0d740ce819f034232b464291b105be31ca4dbd22b1afa0bcc1d886f70df21c3459983f50aae0d746d184c1112b00c4139488d88ae1aec37c86c503c6079c66d85411b521c96294870d1651001e09780cf000e19de44a868c8cdf0a7c242841180ba1c92003c66f001a04bc915887700ba1bdc00483e9000e49846928d031bae360c6e981e319c203d45598672800f19dc097922b00120fa4337800d10ee072c02e86f913d60fbc05e80070e9e33d468e883707622c4458587cf0cbe22321f7c4e10821001e0f3866f025e002491583e90cee27ac00688770396017405e874b0ea22114414879f0f8a001c3868ab71b260ec41f7835d236226dc6ad4007801a04bc915887700120fa40e5805d017a1d4441487c50cee0fcc1ae83f10e96211439b81e30cde27ac003924f159700ec1498070800f0034097922b10ee072c1d891ef054a46c48fe800693d70034097922b10ee072c02e8d391b3648e40f38e07226202f43a58751108a20a43cf87c507de44a44dbc293057a0c4233bc05d001a04bc337800924560fa42058676911b104406780c700ba1bdc386867509ce079c69690d9098234ac20a841f08c6120c69344e7819e031c02e86f71be643642608de7082a107c44644118dee2b2c27384e503ce10424bdd0d91be519de91588770dee49846928d031bae360c6e981e319c203d4339865f0aae1c5460246738396492405e874f106e1f3c37b8dcd233a43641ae8dcb0a524792154c12f2456360c0068877019e031c02e86f70076086c00a82a9082a197c8a2466f825e48ac06780c70dfa1bdc89c868d00120fa44db89eb0cde1024207830f1bae360c6d986951baa19cc018821f09820b7c6e6865f12f519ce097800d1a0648ac43b81cb0196017413a82730c120d741b98dcb19c213948c6466fa27204bc067868d001226dc4f5922b07d219cc701800d025e48ac43b81cb019e032c063805d0dee19bc89e82930cee09cc92791770062087c32f923a8cef0034097922b10ee072c02e866f017a1d4441487c50e9621143bb86f706ba0fcc1f7866d1a1e2dfc0ba81fc8ce70034097922b10ee072c02e8d031bae19bc05e913d0e9e0a4c14d86768cdf19bc3398ba093d7033c346830b061227ac6918dd693d70c2418586f9135a0c2418580cf0d1a0034097922b1a4648e24dbc12f019e44e434680092456003437b86f913d626dc5d28b81161a2e741528d9b19fa360c386817902ea0fac6c981f1242233624dbd22b0df2102418389b71b0527ae097922b019e44e4346800907d200340e5805d13d621dc37c8315174a2c345ce867b2472375a4f5c4091bae46e427084e513d546e62078409001a340c097922b10ee072c02e913b017a0a4c3a786779a9219dc41b91b119c21d7c1ae921ea27344e434f51a3a37237b426e8df6a2bb374c0f88ce0a27322540974d438e9602f2512c4090762289244ac0b70d4119de6a48db306e646c21f4cc9f05da360a103c0bd22761d2c422879f24a6360c15e8d48825f35d433b8dfb112a033c1f486910bd2081c0f1800d0396031c02e86f70df245740978cf501b6350c89c82b90062085c2609149010a342a89cc87719fa08748a44d438dee137c27191a2825f081c0f18d310102457444a80cf07d21a442f481cb018e017437b86c30d761be406d812f0c4a187c22b90d91a86085c001821d057247dc26f91369a87452463cc4df1be104be06d808122ba04bc44a80cf07d21a3434981cb00ba31e49198d43017a102489c8316a467033c34880c70df2137c27191cd081249ac10b821d057247da8e6cdad0c0236828aec287051e350e1f48da718f319fc6ff412f912a033c1f486910bd2081c0f181ef0cee04bc0e5805d235e34948588dd30102036c9249149050e0a3c6cf867f1ba9225610381ef1aea0bdc6e843e9840e07bc1f487a58f4a0be417d8d6c8f4b35ec17b8dd687d3380c8ae820703de19dc00686f707d235dc6e98d110f4a364c1d8889509c21394208c4111be522563d28d93043a003468880810396033c063805d0dee02f43a6874f108e20dc3c687cf055a197c6f990d90982379c20a841f0be222364468dde8f4b003468880810396033c06580c700ba1bdc37c82b90062085c11084c11ab637cc140803b09c2452405e85e90be21d2c6f3884510910fa68ae820703c607bc0e5805d0dee139c44a8c79239a020405e874f106e1f3c92587a51a3635b46b88d670e1a0fa23d2d2330f4a0a1c1408d42a46707bc0f180c70dee)) (q (ReplayFast.packedGroup 6 0xaa65f18171140e06e40e5805d055212840f99261235a3382250ca0708ce01e4006812f245621dc0e5805d1c06128405e82f50fa203d466c44a185522f8c6e480f509410aa65f18a0708ce01e40b982a903e61f4447f4be3940e06e403c8457025e48ac37b86bb0d8a07dc0f281e709ce360c6eb867319c215042948dcd0cbe155c5f1417182e2281c0dc846700f20034097922b10ee072c02e9197237202f48ca8dc388ae1bdc35d86c50a82370c70151b9940e0034097922b10ee072c3a688470ed205f48d8c0f519d9465e0b88a070372119c03c800d025e48ac43b81cb00ba05e46e480bd0fa246560f98d879b060bd46eb47d1825e48ac0e580cf018e017437b8e0305ea33646c985290aae36b46c68761098220a420a841f0fa211842418d869b9306e40e586f70e961d3c42288370eee1d7c6e4858503e649848c8d15d23c236b26e4c74f106e1d7c503800d0396017437c81f5094233968c8921e8943281c233812f019e032c06386f719de155c67484c10942107c6724a078372119c03c800d025e48ac43b81cb00ba04b40f7915d1b06375c17a80bd0e9a211c3ea8673140e3732339c00d025e48ac43b8467039601740dc80791bae360c17a80bd019e032c06386f70982128420f8dc882e306e403c8457001a04bc915887700ba1bdc35d86c502ea05c48a281f703c607940f384e719c215046c18dd70a520bd45f1865f0ce5451615481f300f20aa470181ef08ae04bc91586f70d761b142a088ff1b870bd466c8d930a522f8c33e8be691ff0aa40f78007025e46640ce81b908ce003491588770396017405e874b0e9e211441b87370ebe23fc0d08b7f1b5a14a46e18c93238e356c651c29523412dfe02e8cdf18ea471c668803b052a01c247fc1cb00ba139c66785938a5204ca154c19d0372119c03c8007001a04bc9158877039601746c18dd71a4a0bd40cf81a1017a32d4644874d238e31cc4238d4905761c9c3c682a88373119c03c800d025e48ac43b81cb019601741f089eb017a1d343a8884710521da43c688032272328c0f181e70b2623fc5bf817b232a003c07980f5054e326415d9145037233441608c7496ff04bc91583b11b21164e43b86f70df2164c599818301ea48122c9d239076233646c9870d0a52164a47fc19d001a04bc915887708ce072c02e807913d602f489c8ca303ce078c3a888290f8a1d3c41b87cf0e9a211c3c68769000e032c0ba9195232e46c48dc8b7f11fe0aec153919d0436334247fc0cf0186031c37d86f711fd2dfe36286bb08ae150437c8b7f192e1c9463a51b9a45627ac8e3912316fe325c1ae870d07e946c636286bb08ae150437c808f03462dfc663872519314676006812f245621dc15382ab043635846ad865f24a1465e0978079001a48ac43b8467039601744f580bd2272057465151958d8a1aec22b85410df2366c66c87251b25451636386bb2246056c1c5513988ce01e4097800d019e032c06386f716321304250841f1a0d328e097922b1b22328c006812f245621dc23381cb00ba01e44f580bd0e9a211c3c68769076233d667a817a9a4f34740cf8caa9947328c006812f245621dc23381cb00ba01e44f580bd0e9a211c3c687691a460ec40c18cf5801e0a9c15d8cf49a4711940974ca3994616ac698800d025e48ac43b84670396017403c89eb017a1d2c4228777081a080a651c12f2456003443b807913d6119c0e5805d017a1d34423878d02ea001c3a788371a46349c0b9819d0ebe1bdc65181f10b3e149c89c91450266333a8a2c19f1b5a326289cc00d025e48ac43b81cb1b5a44c666c8c7519a231cc894c21b232d36b602e81329a4f068468e8d1904360b041534ca3801a05d41f081f51946067c0a78cbe994704bc915807913d60f842338007001a21dc0e580cf0186032c06386f71a7234746998ca3229a349c20f84c09a47067409783e108ae003406180cb0d8e1b0c35d821f238e09d413988630c32015418f864f04aa0d3c09f838a99eb459c0034ca380ba02f43a788370f9e1d34423878d0906105c23185e904ea085c92a82a696ff33bc6618c9301ea068c0bd4b19825e48ac0068305a3de0c1468a44af8cbe12ba559c00d025e48ac67e81cb00ba2aca55bc12f245634740068cfd0396017437e86fb190607140d089491b262ace0f88cd9243e46b41f181fc92931bdc3868557129127ae179926289431d3c41b87cf082a00c402e84830942118a3e9c35d04e5119e03c841189ca380a03cc457000e04bc915800d0396033c063805d00da1bec35986f70d861be405b807909c613746fd8d911a1e37fc6f881e703e607c424284bd098234c46e88ced083e0ec424d85df1bb613648d68b19033a17348e38d5680f304bc05b8dff00f2033c34885e9001a04bc91580c700ba1bdc24284110fa627ac23384630a52105420d84c119d2078c69649eb90ee072c3e788370e9e02f41798d908fa71f4c4dbc1e71bf51f4e2088d308f97149c33bc0f50265104633b848500f2001c06786910bd20034097922b10ee072c02e8dfb1b22343c0f883b105e633b42088299235a355c0ce81a1238e324233bc1f7019e072c097922b001a21dc34885e900f212141f080cb0b0a07d46c882f308220a641508d571b7e0dcc8914079801a343c09780b700f237fa273d2611ba60794699407980f2) (q (ReplayFast.packedGroup 6 0x2f43a688470ed21e343ea8467095a43643ad80f5030622561d88dd08eb733846748013095d12b66e583b1156d0fbe15480cf025e01e400281f3055a07c49158acf140d00160bc8079001a04bc91588770396033c02e86f90552001415681ef1c060bd466c88f707de05f43b588370ebe33921f7c12f2456001415480cf00f20ab470182f51a3a07bc66c8007233236040e5805d0df206740d08c83238e34fc01d829500e21cdc422875b19c90016154812f000e01e447f8179001a48ac43b81cb00ba1bdc05e874d108e1da43ea83ef233207bc701800502fa004407a8ce719b2436450b4005801a04bc91588770396017405e874d108e1f540bc80070dee12b444a90d9000a004407a8a17895e33a2002c6f7112a436400384ad001a04bc91588770396017405e874f106e1d7c3a688470faa1d2c422873702f2285c6678d2d095e04cc2938004942f1bdc86c819d001a04bc91588770396017405e874f106e1d7c3a688470faa1d2c422873702f2001c0d08b7f1b5a149c00284af1b7632348e38ca31aa5001606780cb00ba1054002847508fe01ca44ac19d00f2001c006812f245621dc0e58d2b19ce36e40d08c8b238e328c6a844ad833a0034097922b10ee072c68e8cd91b02068464191c7194634fa1f7c7511052200c3a688470faa1e343b4887703961bdc1f7817f02fa00446c883b11b96375c86c84af1b990fbe0e580c3018e1bdc0ce83ef08ce22546e58d2521b2067c0d08dcd196a322432f804f095a130c05648958dee1be41d88ab716662cbc86c888d8e1a499a233cd391bae44d41d882bb0306003c15343ef8dee360c68e8d931b361c342c881fb170905e603c800d025e48ac43b81cb019e032c063805d0dee05e40f281e703720ab40b888ff017a1d443a98829100a1f1441582a907de436423383b10ce637cc38683f107ea0d7438f82790bd21a1a339c3b10df22232250ccef0aae33a2233ce070aae119a1f7d22b02e20ec437b8ded1bce155c3868de107ea13041ae889482f301e409781cb019e1bdc25081f303e219cc1568179142e1cec86c926d12fe0ec46398ab307dd31ce67884e119d12ace02e91ac8e7707c40f98079001a04bc9158877039601746958ce70e7603d49064a17a456362c9368ace855b0ab417982f51b9649b46eb42ada456360c6c5926d13d505e633984a103e207cc03c800d025e48ac43b81cb019e017437b80bd0e9a211c3b4878d0e764364936895902f205ec00780f5055a285c6784179894219cc4ac874f106e1d7c3a588450eee07cc2c281cb0dee05e41d891911a4925663a788370ebe1d2c422877703e604bc9158d831566347239dcce71b16372c07a89588ce712840f8867305521cec1f7c3ef1a711cee097922b00f22b3c05d817302ea0674003800d10ee072c06780cb00ba067c0d08e0309c2477c6748cbb191a37848e38c731aa60aec01d821b054e1e3c41b872b0e761d7c00a80731b5a105423f852708e92b3e8fb84e11b3519ce25081f103e604bc9158673159e2f8e4f58d86959f12840f981f10ce605d40ce8079000e0034097922b10ee072c06180c700ba1bdc05e874b0e9a1d3c4228847106e1ddc3b4878d0faa1d7c5038ab721b22b3c69c92611a5a004c32f84ab0556130c04982bb016231f2567c17302ea06740f881f3000e0034097922b10ee072c02e86f7033e06845f18dad243e149c1ae859f0b56080c6588acf0cbe10346e64acf959e3742658c40d1bad2f8e64c8c75238e44c255bc19d1a56067c0d08cb91916471c63991291aa1281e006812f245621dc0e5805d017a1d3c41b875f0e9621143bb8079000e032c6c18d8b23ee347466c8d9b156e471c90f8d3f06ba468414c82790c12365a339c19d00f2001c006812f245621dc0e580cf0d2249b46958ce71b16372c0d082f31916471c6f591a11aa1128603c800d025e48ac43b81cb00ba1be40b888ff094207d41548e0305ea02f43a788370ebe19cc6728cee8ce719cc097922b00f205c400684a10552380c17a88ff10ee072c37b8557140e4364696916119d1281e03c800d025e48ac43b81cb1a5645846734673801a04bc915887700f223fc0e5805d02e20aa470182f5017a1d34423878d0dee06740ba8a070ce6379a503c175033a0034097922b10ee001c03c88ff039601740b884a10552380c17a80bd0e9e20dc3af87cf0e9a211c3c686f70aae281c86c8d2d19d2067c0d08cbb191a471c63982bb2339281e0b9817503961bec37c8ce71b5a161c2c785b316691286097807911fe48ac0b8800d10ee072c02e81ef03720ec417980bd09421d3442387690f1a33d247fc0cf0dee47ec92c8de724de25ea250c19d025e48ac03c817103de06e417983b1001a21dc0e5805d0dee02f43a68751108e20a43c687c5055212846f38e070ce734cc86c819f034237cc6618c930cbe31cc15d82aa894306e417983b10dee155c233870d07e2128469590d9229912860cf840502b2053c65844678dee44ba154c079025e033c8fd41b98dee372c6e990d90aae37320b8d1f70aae364a03cc00d025e48ac43b81cb00ba01e423381711a2a33f489c82f5017905c60dc8079025e48ac37b86f917c605c41548b2f094207cc6c18dd70ce61f4632f8dcc89432f8c1548a0708ce01e4006812f245621dc0e5805d1b8602f48dc91b12289) (ReplayFast.packedGroup 6 0x1d3442387270e9621143a0808100ba3544645803b02e5026e040805d017a1d3442387270e9621143a08ab300762adc6b88c810836026a55bc05d0be20a048a44ab38e9a211c393874b108a1d04040805d1aa631fc20d80370137026c04a4849801a212470149598e96211439b8d9b0116467c6bd87a323852126232800509e621244ae8959140f257c5034a25850e285e1b38d36940f37944dbc4dd1be1257617682f71acd2566002884909e6075c040805d017a1d3c41b87cf0f0a25644db8d5f12b926de279895f8d1a1a4430086a092bb017437c8d6f1b16368404582b9050e085c13449598dee001427985a90a4e01746f8841b1abe11a2424c6f709e616a436186bb0d1a1a4434c85330c3d1d4e07a836723c900360068dfa893f35dc70386c30d761be46f383f18c46081e2f88b3682e723fc04a849f013705cc00a400d801a026c256820707e20fd2396d21f19d90fd600286f907fa37421f8c1d901020ec437b90d907e20374701870d1b4e0fd403480db1a621be42f482751376087c6ab829502d236fa1fac0d30d861aec37c8b3b0c3226ec0378b1d0ca60c7a1f8c2f30546496402e80bd0ea220a43e283f51c061c341f886f90d3e369c5a1830f13750fd692c805d017a1d4c402882b0ea220a43e280691c061c341fa835d0e5a01a437e86870d260c7c072912305ca0c72396c5e904f1081e103872d01b649146e8472d801a496404081d90136081c70182f500ba02f43a788370f0a1bdc25690d91bca0bd4002805d0df235d46e8821d0be210041ae826e840f003435d86f7095a4364361862301361be41d88e030e1a267459d409b800a1be404d872d2456081a396c72d001a380c25680050df2256442483fd0f49212637b808d0df20ae401884bf09860ad415d86bb21b21b0c311925903b2020402e80bd0e9621143a088ff1922132c91a80a90d3e21244af895d133b35d44bfc5f11bc9257e3368671237a05d44ad472d81361bdc25690d9001a49640ec808100ba366c6b18d8305f2256439687850ebe0be400286f908020d748fa9133051633648a38d8090931bec37c84d90d3e02a4424817516822cec3358b4281372564232809a92b3037406a8d911b4e48d4648409b801a0f843d286bb0dee12b486c86c30c46023492c81d90102017437c80bd0e9621143a08e030e1a364415a82b9057600c425f84c3013605d45a08b3b0cd62d0c34f9235192223fe01b80988137130c15d805d017a1d2c42287410d761b0c311809b192248d4054869f1093259c4b1866b12bd1f4602e86f90116467c15c8d71004600c410b822105f2354c05e828100761d2c8a488450bd221248e8475ba3d61e3a337c0dd09ba19ba006c00d1bf5126e14791488373037406a8c8482f3087405bc2872291003600680b7000a1bec37b81790eb61a34348849b011a436425e84c10062009400f841f01a2136407180a301ca16cc350864f0ca6094c0dc87d111ef120c6ed47d18df22c742c48b168937003424d475b8aae13b46f841798aae001437c8179025e081e1fe8d82801b0f8400286fb0dee003415182f3095a023486c84ed097a130434686910062009400f841f0d26034426c80d3040d1cee64682e30e4b0afc512420781c6028c07286a10c06193c1298de503b2020402e84e31aae35d46988da70502081a256c5571be102de6fd84ad011a1bdc27684bd0df6130420f84d9003e0094018812f016e0014346869101a2028c07286a10c9e094c6c88d571ba21c946d341b9837235446d08725857a046a256c0b70937155c0bc4467800a450a0bcc0050df20ff46e6412f8df2022c15c80310dee13b426040b7876200362ab86f70df237c404684ed098200c4003c2b91b2100160068d0f025e033c37b86f9000e07940f3800523be02dc8fd8d2302f2374c6f98e07076247220bccd23016e00148ef800703ca1bdc37c8179165e2ccc233870d0fa1119e067812f000a0fbe8fd8e028553149c0994179800e079444a8d22816f00148ef8df1000e155c4db40799c0e14a46784005800a1b1400381e70d76078c22b854103ca04bc9158d9119da37441d88e031bf61be439240058d8a001c0f386bb03c6115c2a081e5025e48ac6768d91000a1bdc37c8dd11bf60ec42948b24800b04bc9158d91000e07946e883b1000e078c00280cf19da04bc05b86c503ce1aec22b854101aa031c03686f70df237ec6488dff0aae14a42428df1162612f4265849a800f496c002c12f001a033c37b8079000a342486c926d1631001603c800d025e48ac43b81cb019e01740bc800503c607940f382ad11fe02f43a68751108e20a43b4878d0faa200c154926d0dee0aa486c83ef000e1d6c07a81830762374c4ce8dcc800f33c40038dd687df1bdc6c18d931b361c342c8872117090aa66738d8b1b96001e07a83b1030500160bc8079001a04bc91588770396033c02e86f70df200140f981f1055a0aa4003873b21b20fbc2338769108e1d3405e8c7312fe0ec45998b2f156619ec69c446782fa05fc07a83b119c10fbe067812f00f207cc156800d245621dc0e5805d159e256405e4007855200140f9817900f21bdc37c819d07de001c23390d912fe0ec45998b2f0cf6380a233d1df2345001e0ce83ef0552033c0978079000a07cc15681f102f2001c006922b10ee072c061805d0dee))))) (q (q (q (ReplayFast.packedGroup 6 0xab637b8dfb1be211842d2409b87ea001404d81d7167225e204dc3f524560204002805d0df2105404d840106ba0dfc29f91fb1c060ab46c8453f810201746c88677055b0bd405e874f106e1d7c02e872c813710541fa922b001a020402e809b23f60ab405e874f106e1d7c6e8853f1b2212be37b86f91291026e04d84af1b2219dc6e888c50fab1bdc37c83b10e1a2cca33bce03095f13c46f2441588ce0fd4915800d0102001402e86f7118e10545f180bd0e9a1d3c42388370faa1f3c6e886771bf6169423084651be2106c25788488cef02041fa922b118e105400686f70df219dc4a4c3b116661c34701441580ba1a3434886991b2217a46e884151bfe0bcc24291b6918f0fd4915808100ba231c4648be3017a1d3442387d507ea003404084651bf613ac0b984af1be123262798dfa918f374400686f70df234f433bc46507e914fe915800d000a1bdc37c88c50b52169465d84610a7e0ec4597865f156e378229fc52700ba362c29f867719b1231637b86f91bce364c70390d9076247246f9488da41e080a257c41b095d162e37b86f916662cac2c58b248fa3075c0ec8dd287eb001437c83fd07e9126e52580bc88230bc48a043f59ba2003400286f70d8e1aec1fa84db093625c42088de521b244fc1c88c731c0635d41b38aed0cf62ba224dc4db0dee126c92c8e0709ca13844bd88c68937136c37b83ef21b231e46fd43f583ae0204002805d09361f444b887a5017a1d3c41b87cf0ebe380c1fa8acb09361f440eb808100ba00144b887a5017a1d3c41b87cf1c060fd437b85a90a4e161465147d1801a1bdc36186bb0df213bc2798173013635d431185f1165a30041f28b7c893735d40eb808100ba330c24d87a5017a003437b86f9118a436470187d107622cbc4468b328fa31bdc86c845703ae02046fd88c90fa247da464c06b001a001437b870d119203440b786fd0df6039407583f11a6207140d08948918b003400286f70d861aec37c8623118e25642f888c517f62cb460083b10e1a19b46c98d2317f9126e00283ef0d1a01ac6918d751b220bdc10e849a9987075c006808100ba1bdc37c8cc30f4a02f43a588450e6e37ec6ba8e030e1a2ccc1d88d91244e1e8c6ab4959801a1bdc37c8e0712b234f61d8870b1665330e0eb800d0102001402e84ed09e237c46fd8d751bca106c17b80bd0e9a1d3c42388370ed21f3c69b91ab08d233b42938cc29a6f17a42f7868b0d3237fa695c8470fa9349e04580d0897b023425e4c058762226a463c6f70d861aec37c8de71bda188c3868c0116663014463866b0762301c6c58d238df2022c15a8cfd86320342661c153198533d66b192351901339664492351b05330e06686c70d76330c0a381590711330e0eb80c901021be401680ef01ee0ae40c1817d0762349a658c0bd14a204ca5a0c5a5167b151c2d4497982de1be40e689791a4a0dfc2004b39a2ca37421fac3f5082b105420d8df1159f1bdc4dbc08d09810fd627286f7000a16a4293805d247a11a2006c00d07e923de47b8b410ce22cf247bc6f9237a2ce23e5c36707c3197c55d409b89de3792006c00d0136036c00286f707c216942d78d308f0701a406843e1801a13ac1f0414d9be2380c32f814c87e3324491a8d9087df1b0c35d8ace87c3026c06a80dd001a05cc6f88da7192248d43398d90829b115c36186bb0df20fc46ba409b87c2477c1f786f7001a00141f084eb0b4a026c2728e0300ea11845894075811a1bdc27584c1083e1054002897105e6020402e8d751b4e376c10e8287007a120c03a8737108a1c8c3c18015228203cc07a835f197e33b40a68dbe87df1bdc006800507c213ac2d48527011a130420f841501360bcc0eb808100ba02f43a788370f9e0fbc8ef4461811a1bdc260841f004a12f406880e5216d0fbe02e88f708c10f866f8800d01361f2c4db84db0762138425283ef07c2001436386bb0df2379489f839122f12ace2048b0a92e31b0c35d868d0d222adc55947cb81360bcc0eb800d0102001402e86f7017a1d3c41b875f12e232c43398de1227e13bc3e58ce8996325c404d82f30102075c02e80bd0e9e20dc3af800d16fe32ec8fd8cb099771bdc0028b7f0b52149c02e8677191532c637b800d000a2dfc2d4852701360bcc04081d700ba02f43a788370ebe16145658ca38ea632368e58cec991737b489f8cf08ea7075c04087528937017434686910d3217a424d8dfe98ff14cc6f64b7f89de13cc6f64971813625c458cc6731be12c5e062831a96271a3434886030d4125c64b88df0959f1a343488ab38d32187a4b8c09b05e602040eb805d017a1d3c41b87cf0e9a211c3c68769001a004c424c00500ba1bdc0b985a90a4e25c4234417389e6380a04dc00d01361bdc275808d098200c437c80068137212404d84e11be1026e232884905f6075c6c8809b02e600340eb82fb0102017405e874f106e1d7c5598acb800a017437b8d6f227e13bc66a87cb8f9616a2559c2fb00ba02f404580050dee1be415a82bb15661d2c422879f05f63684143840b062105ce17d81d70102017405e81731ace022c3a588450e6e017437c82b904422b2c69e41738116017437c85f10572369c10b80b68137022c040805d017a003400286f9244e48d415a82b90576085c04d8ab702e6378255bc6f7156713bc29985a882e7) (ReplayFast.packedGroup 6 0x7441fa8ccf12e316bc2d241b9800a036c06e91a50371226620d84dd010a257437b86f9011200140cd80ef0e52017405e874b0e9a1d3c4228847106e1cdc393875f0f0a22644b88ae999aa478c09949718dee1be40448005033603e4077872900ba087400a8039195a326414383672281226637b86f9011200140cd80f91afa32ac8c38d6282f31bdc37c8089000a066c010802d0e521a4406882b90bd2034c5a0895d08ae003435d86c507ea15040bc8da31ae233a46f982870a520d9c4d1417980ba021426e8d911aea05e46d3466f87da0034002805d0dee1be406480cd09b613cc278897107ea2c54394819b005a03bc07c82b907d219bc6d08de119ce32e404280bd0e961d3c42288370e6e1d7c8c381310fa635ba337c3ed0df2032437b8005162a066c01682b907d2003427983f5019a226413a85e90c0619ba1f4cc9f07d235f2337cdff1b2237c46d380830cdd226637c80c90dee00141f68b15033600b415c80f901de1ca400684f307ea25c426d805d12ba226404180bd0e96211439b89711aea32fc8c38da687db0fb46e8497b8dee001463f85a88e5b1bdc37c8089000a066c077872923de017404284e10cbe358c66c836702621d844148751017a036c06a8d1d2312320a33bc00d07ea1bdc37c8089000a066c077872900ba366c7038a51010649643b088290ea21cb405e43ed87da001433b8b1492f31bdc37c8089000a066c0778729001a0fd467880791af60d9c8f2872d81b603544bd46778dfa1bec37b86f912f10c16006830487db0fb400691ef0dee001c1fa8ae9245627ac59286771b22197c3964b25819a48ac58a87290dee1be40648005033600b4077800709b609cc1ae89711bf633b46c885290106479258ac00d1a1d2ba6006800707ea03241f680050dee1be43d28ae91a1e1ca40cd802d01de0ae48ee89711595001e064800d23de001437b86f902e613ac6878df10336197c016800695d31aec1f686c308ae188c00686c51c06343c6ba8dfb0be21ca43868ced0a8214a45f843f18d761b0c22b86231b261f541f84acb89b647bc02e8899010602f43a788370ebe294432f8d71136233a2528c05d19e226c46bd489989b6032402e88991ac633640428367017a29448f84a4d83b633c46748a4b8cbe33624d8c367026125ee69c9189192d1f566cd85f11ac50fc66cd8d6319b21c341b38af487db374400680050dfa1bec37b86f912f60fc44b8800d000a1bdc35d86f90d8a032426d84ed09e613c41fa87d51a1e23246f8872903360214676854101de14a45f38b2507da292a3eac00d09e60fd427884db019a03244b8800500ba1bdc37c87d51a12020c1798729033602f467380ef0e9e20dc3af813113620d9c6b74a4b87d64792503c2f71ac50fc66e88971001a001437e86fb0dee1be41f8897b9a1e25e6044916d0336008407c897901a125c6006800501b603546988c912312343a1f8c00d09e60fd427884db019a03241f882f30106001402e86f70df202f43a788370ebe25c44d88d0f11921ca40cd897b19d926c6006800500ba1bdc37c8d090e52066c673802d01de463a4bdc0ef0b2525c61f8808305e6003427983f509b6017405e874d108e1c9c27884ed019225ec6ba89711be125ee041800d23de001402e86f70df234246b78de10336087425380ef01f2005401c8cb887e311941f8497981ca03ac0e448c78fae1cda1f8c00507e20fbc346806b1a4636421f8c3f1001a032427684f309e2231c3ea889907ea0bdc4b843f181aa0fc24b8c08509b6003402e80bd0e9e20dc3e78d0f119234dc39491ab19d91f5600680050dee1be468487d51b15231e00680050dee1be467d87d51ac5226600680050dee1be46858d8d0fab46a40cd43f583b6077c67787291a2101d66c692271aa50036006807501b64912156cd6d1c061bdc36186bb0c46372c2f88bfa801b0014006807501ba03541fa86f70df2369c6e88e0307e20ec43ea8b2f1bf6197c6f884eb055911868c187cc87eb01d406a80dd01a6003400286f70df2369c6e88c9107e20ec4043889901a213cc27888c9136201d406d8d31001a1bdc37c806f162a480c2a8858a80eb119c03a88c681371024582407588c20fd426d809b001a001437b86c70d761be46e88b13076235d403a8de521b237c426f8c8d23960d9c1c88ab480eb026c1fa84db162613742718df100ea37ea4acd14b194d118623088c787ea1bdc70184e509c21cb66f290d91be111861fa809b1b2204be26d812f140d0fd62338dd107ea1cb404d800d07621be437b8b33165e1a7c2308e0287eb11941fa472d8e5a020402e88c701360fd491583e9017a1d34423878d0ed211946e8809b001a020437b86f90762226c0c1817f001e03cc0ce82a705760afc15e8cbf1922355c5898055018a02aa188c08b017a1d2c422879f0df2126c8a4835d042e452c15b82bb0621252615b82bb22751cb60eb8dd087eb1cb4463800d0dee1be46ba83f51ba11cb646386f91aea36446e882f701160ae415a81d7042e0aec39648c78136369a462c3b106ce2ad21fac28707e9212637b8a4c8e5b020402e80bd0e9e20dc3c2800d050e44f4133835d229514fe38685f1180111863368b30882b36a42948cda880317a46e343f5876226c204dc00507ea026c26d840123f6496470184e10559100626d84dd09c6)) (q (ReplayFast.packedGroup 6 0x129c07a8d7b1c0e2dfc10e85a90a4e1d4c09c87610ebe20a441b872f0f221dac00a82a702f600d404882bb033a02ac64b42a982e206e436386bb02a20e4400286c30c460aa462d8dcd1ada372c7018ce10be2197c578836302d636ca154c6bb03721b0c31181711a1e1b1c0a883910df20ec41548d7119d237dc8e8836715710aa60b881b91a1e1b1c35d815107220aa429d86f7168114ee1d884c10dee1be4337853b156919be35d86c30c461be41038d7b0cbe45e2103c6f906ce339c6788899040d164e3398d7a8a77031406686bb0d86188c37d86f915762ae432f84a31af637b455885ef09aa134470580472155130600286f9189630ec3e58c7085530ec436386bb072225642ab82a91c0d05c60dc8d0f0d8e1aec0a883911b06358c66c8d9b06ce12b422b8ab70dee364c0b8870d15d912b66cd86c30d76362c31187d509371c2457a41b99a1e05440dc849b00d613c455b86c70d760e4437d841501d2034404384d51ba21bdc37c83b11116226c44e88970942128c1b38d7089371b1c35d839100f210546e8807907de0ec40b3849a893f33541af8cde89371b1435d85410df616cc24d84671be1126e37b86f9156a162c6bb836719dd119e2ab88c8882b1b1c35d8391000a1bdc37c8c4b1876316c18688c483731b1c35d8391000a1bec37b8c4f1b0636346b18cd900ca03a41b381b909e20344043889311221354251888e8373336437b86bb0d8a01e46c585411b2614a42ab8ae082a306e40a88dd11a1e2c6470143ed8cbe23da182c6731c0d0aa632f849e82a306e40338005055203ac18283ef01a244fc0a88c3f000a1bdc37c830d180a316a182c2a9000a0c140a88c3e860b13cc154800507da0c140a88c6a87db00140a88c62860b0aa40dc81510aae001437b86f91a7a316a154cd0f03720aa41f7913f1bf612b437d913f0b66225429d858a855306e46e88df11192155c37b86f91a7909660028c66837300140ab8c4e82f305e417982f11ad905e65038d82816f35c41af8dba80f313cc1f7400588ce0012006c4f31625001e26d84dd24da372a002cdd107da003400286f7000e01e491583e9016e1bdc86c8de50dee0234002805d0df205e458a819b037200bc07784c109b613ac12c87430179096602e874f106e1d7c67685931bf505e63948b1480f31bdc003800d000a01e405bc3f509d616a429b8b2480f30fb44ae86f7000e436424e800d00f221246848d6f01ba1ca45124079800e01e437b90d9011a001436386bb0df21b1458a872903360e4401784c109d633b46ba8e031bf615041b3870d0a522b9203cc00d000a13b4567802f2222343a003d1ef02f201e491583050e5229346f8817900f248ac18286f70df20224002819b01f203bc017802d07da06e439491ef07e227ac003805d010a02dc20a80bc816f47bc915889900d201743a788370ebe02dc32f87d323e102de3a788370ebe1d2c422873700d201746638ded007201c40398133053e11fc2938e0b0c1211e203cc00702f20fb400680050dee1e9403c872922da02dc0ed81d107ea339c66784ef04b102de1f68179000e1e9403c81b90e5202dc5968848816f05e43d283ed000e01e4044872903721bdc37c8005033600b4077866f0d8e1aec1c880b7055210562708e02855325cc15d80850dee1be40448005033603bc8b6819d03721ca402e80bd0e961d3c42288370e821cdc3af8a510552105492b8095190201c41699126882b021402e80bd0e9e20dc3c2874b108a1e7c3a082bb23de0a1c189913d0cd6452c8a4826d0946000c10c8367013233441698c748553017466d89b11acd02de396897b0ced01e600680051a2a0c1467f8d0b1a1233ec04284e100f2076c1fa913f199501e614380dd011600348f7805d0df202f43a5874f108a20dc39b878500f2332c1b3849b04ce19ac10b894880f30a1c06e800d00f203dc8c38c9a80f301ac045800d00ba1e8c0388cf7006a00f41108033083a341a003c17907da47bc05b922b060a1ca40dc8a4d060a27ac22b91a300f237c437b86f9011200140cd80ef0e5227ac8f7805d010a226405e874f106e1d7c00382a90b5101e618286f70df20224002819b01de1ca422b91a323de017420a8085017a1d3c41b875f1132230c32f80790265230e02e85931b2522665258cf0882b01746c68ce91be6020c2948cb087e3368c6be865f1b5d02de0068b150e5202dc1fa8007164902de1f681790f4a2c5437b86f9011200140cd80ef005a1ca40dc866f168205e43d283ed162a022439481b90dee1be4002819b005a03bc33784572346017444c80bd0e9e20dc3af8ae902f20fb43d28b150e52226437b86f9011200140cd80ef0d8e1aec1c881b908ae468c05b83f112e60aec20a48998d8a1aec22b85410d86188c0428df719d237cc8e885291185105614384570d761b0c311805d12f244f489d85f1237a0f8c24d43f19b46491c66d8415010a479205bcb1501121ca40dc86f70df200140cd802d01de19bc22b91a300ba22641f886771b46020c10e91d1016d19be37c82b9159505e61f6866f16260fb4337817912be1ca40dc8b2e96630d9c09c4b2f92ba1a4434686a10c4a18048e68d6f164a28965128ce692bf00344af8d0882f319bc1f68b130cde2c5439483ed0d8e1aec1c88178965b35c45128ce8964b003400286f703b6) (ReplayFast.packedGroup 6 0x1a4406180cb1a5a102406f84c124d6162c1448df4812301e4067868d0d22030c06580410d8e1aec04881e303ce0e441f6826d0a7e1052136c1e703c617a406180cb12ba00146278d7d1ac6364c66c858b00c2155c07a83671b2e452c3e1828904d90fb602084af07da1052048c079019e1a3434880c30196010436386bb0b1207c41c880911b220ec429f80050df2312c6298c43187610241b38aac8b17011c15340918d8e1aec03c80cb0186033c348868d0b1207c404845898082026c1f7853f808e14ee35082a78ca601f203cc041000a1b1c35d86f900f2318c6d18d8d07620a9c0b283891b7602dc2018aac854f36341d88da30dee34b420482a709cf1bdc37c8b05162237cc2c785891606151c58344c19b1a368c37e86f90e750c160028c53060a36a2257cd930aae0ab400291d4895b0b7c057420183ae020437b8d7d190634740d080d90812080449489210efa12948ff44a18ea202f2236c6c70d7636a422bc557055a25641fac15507210fbe37e86fb0df20b8c0e283ef07620fd422b85571a661c9464944578dee1be45828a2708120afc63e43f58dee1be468f8c851b5206842ab891287df1bdc6be8c831a3a364c0d084090aae248204dc0050dee1be46278c5318860c341d8809a80f31bdc12c807907de0fd41828d7687df01e46b183b10082359c37b86f91a3610245828557054e35da03cc2590dee01e41f783f589e625c21f7c3051bf50fb637e86f70df20b8c6c883b107da369c6fd82bf0aae289a1f6cc93060b155c0b282ad8d8e1aec1c4895880f3010412c895d0dee01e40dc82a789e62d020dcc0e100c2075c0408d9107620874103874d108e1da43c682a7057646fc0dc819d02fe05ec07a84a0840f369c6988dfb01be49320dcc0e122dd01e637e80410df61bdc36386bb09aa071403c84f302ef16a429b8091872205da03cc6fd05c61bec37b86f90b6636441d88dfb0aae244c58f8b2b160a289c04981fb18f901066878dd1008237c203ac0751be9010637c8079018e06e415c80310d76024402080cf01961b0c12c849b0c36123c23b41b980f21b1c35d81b90722024410380408553018492142078552030c06586c30d761be40bb804708de1a6c30d8d9107620fb436186bb0c361a6c37d86f91af633c47058367157205c455e84d10c62122c55741b980f207c404880410186031c37c825903720ae424d869b063d06e66c883050283155c2574091812237c203ac075050649044cf413986ce03d417b80610dee1be41d8821d156a2b04137858f02721e22048c079000a1bf437d86c70d7605041c88207246a13544ac809103ce07140dc853b19aa312c1b0816b1ad506e64ac817102ea06e2103c6c70d7605041c8804102ee36441d88d75000a081c1b3835f187605ac66f42078df605c4268805304b2122c85741778df613546c883b10a7e05c20a0c0790cfe010406180cb018e1bf437d86b30d8e1b0c35d86f903c607c40a09227246a0ae42f081c5003a09640aa807d0712052c245895910c6155c48a8e051ab617346ef414180f207c437d81e30b6636441d8814103e237ea0a0c5570282162a0b8c6f70df22aec55a84a31561010604080790396033c8da83ef23461e940b88dcd1ada380c6e590b1083617c40bb8ce101ea081c32f8d8319ca489c6a48041002a1c9c423874d0f9a02f48d580d709cd081e0bb8ce10d8e1aec1c88d6d019e0fbc7018dcb0be2001462d86c30c461bf437d86f9055a2cdc578855702ea0d8c6e9895b1b66079c0af81c282ef35b406783ef1c06372c2f886bb0d86188c37e86fb0dee04b40f1915d1a4a155c156865f1b06339491a81a1038a25120b8cdf100f2033c1f786bb0d86188c3638171072205dc04792351c060fd4103867319e9081e1b38207076233621fac6f9095a0f861d883e08553001462783b1098105de35d86c30c46380c6ba86fb09aa14ec4bf83f482e301e406783ef0d8e1aec0f8817702aa0e240b840918aae37ea03ccdd100f21be4048808b0572008c00e92350d8e1aec154825901d2115c068839108da126c6f8869b0df613546768e030b2619be1b38d748b270fd457b86750cd62bf224dc0e900460074237c49100f911b6074846f00f9115e048808b0df20ae401182a9005a007436386bb01d205540688389028e11b403e42a980f2024436386c30d76188c154839108ae35c46748df723a20d9c24d44578df648d426a86bb0d86188c70184570a7f35d429dc36719d9115e4ce83f58dee2b9c57884a315b50aa60ab825883731be4487890907ca242a0bbc6bb0d86188c00286f7189631c462f830d0a7e31aa03ccd0f012205dc27880791ba105de37c808b0572008c691868c80f309640ab8df100f21aec363839102e337ec2ab895882a3470404c40918d861aec37c809102a2343c0eb81d50fa237346b68d831c06338489f865f0c46372c15685f102ee2cda0a8c1711a06076c1fa8151199505c60eb81d50fa233840a8d13f00f1024643b81510372343c0b882a91ba21b1c35d839102f21bdc37c83b1012235c46748df700c2087407a836715822aec38686751be609bc27785a90f12149c09cc8050ec604e2048c6c70d760e440bc84570762130407480910b260d9c3398cf0894f155c25083671aed02461d886f70df222244458ab5157612942ab88990cbe))) (q (q (ReplayFast.packedGroup 6 0xc6c4ac82e5008e01f424a84d119da05cc6f88177894605c20b9c36106ce35aa0b8c1711589050600687290d8e1aec1c8825901d205e46c8808323de1bec097831f0636482c34c82bb09aa004c6b88d2d1b7637d405b8405051a267a009c20112b2010425284a30272076c009800102a2324209cccd5199e337c202835f158904be0b582588083017c0308cd4802702f43a788370ebe19bc098400d9a1e00340b38258801b37440bb8041245601a400286f90026318c6d18d2d1b1a130420483b1008e03845888b0b09ce00346fb866d0cea2c3458482a70d39026e10f8252802701040bb809b2456004c6c883b1025e04e40a086f7018603145a04141a45604e4034807d0dee15442a4859e827336440a083b11b5234cc2048172825f1bec37b86f90092011c8dd804d10c6135c489891709462442009c041012205dc37e809b03ae48ac1f4887700d21bec58980c9018a13cc1f78d91025e011c103874d0e9e211c41b87690f1a1f3c00981390d161a8403e8275092e087c26884ac8273024409780690bd204e423f807c827306e42318de4813748ac0028c530136003409c41779ba237c40bb804108ca19cc70141e381d20c7a0bbcdd11be201040bb84f3012248ac43b825901d20c6c23283b104da0aac69882f3057602440dc80e90d2217a403480d703c647ec13780470836086c03e921d08fe1e543e3846285570ec417982bb0372075c05e874d108e1da43c682ab243a003c001821b0306128c0a8826f9aae0b64648426d812213cc37c805f00c6213c67381f10f05080669881e381ae32420dcc4dd1bc905de6e88df1008248ac12c816b0dee1be46988dfb1b2236fc2ab83b1080a2c12097c0631bc90246278926c8083343c0208dd080f30194025807c808301e402080910d3e1b1c35d8e03025e05dc1c4840b03c606e46ba41e38df22c345d283eb15a106e68bb866d1b7e0d7c56a4177829a0242097c6c70d76359c09783891b3a0d7c20381e282e305c41f28ade829b059412c412f800a0594629409180f201044ae81d701021b1c35d86f90122031c0978d711b4637dc69680610812037c1368df303e20e44674917706ce2ab456a83b10cf619b46c690d5062904be04880c7008201e436386bb0df204bc0f8839102ee0ad40a682d30372346c68f8d39199e34641b3827d2482078a0dcc2bb0d8e1aec1c8895912ba075c04081b90812037c8bb84a5040209bc66a805f0d2e0c52137d17700c20c5489e866d04fa2b541b38cd0840335ec6b0806104fa44f20dcc6c70d760e446b38daf248e10340f141778d8e1aec1c8895d0df205dc0dc8d1b1a3a34e4667836707c106e64ac81d70102102406f9177094a226402f80bd0ea220a43e281b90cbe08046b141b983ae35ec6cd83671a2505de37c83f1245a45e2097c041000a04bc2368c5282e71bdc37c8b051616155c32f8e068123010403c895d03ae020437b80911ae2368c6fb8d2d00c2102406f817304da37cc0a681b90b4a05dc3be88290ea247e405e41b989b606e2136cd2d1bee075c04086f70df2496438680bd170a2c443a58175108a1ddc0fe41739b4634b42048df70df236341d88b0b162219b434f8b0c8123010403c80911b4e04bc0a681731a6108061b381e38e122b520b9c95d1aea037c20481d7010205cc27081b980c2022c37c82b505760b4c89e827d1aad05ce03080df0812075c04086f702e616942d4852702ee1dec3be883710521d7c3a880bd09ba322c07a8b3082ef16ac101412f80f204bc00286f718e2310c1868c6b08121c345c2412f825e37ea0a6c08b0dfa1be48bd82b4825f1b1c35d84568123010403c8091025e04e40328177010e038406884ef1b220ec40a64177808201e437e80910df607140dc812f0dee1b1c35d8177076213bc0a6c14d1bc906e64ae8d631a3a320c0308409034208040aac713125d04e600286f918e2313c621865f07622aca097c04100f236441f7809b12ba06e40a08d76812335f43398dae80f301e40978df080f31bf4020807901161be415a82b904420b9c04880e3042e008c4ae86c70d76033c0f186910d1a0e442f481390a7e079c0f1800518960c346358c47187601848a5826901ea0d9c3e1412f8dfa010403c808b0df20ad415c822105ce0244071802312ba075c040812f01a213cc27891b5060a05540b284670559055637c808b0572088415a82bb000a312c18687b3188e0c44200913a812301e437c808b0572088415a82bb008225740eb8081012235c46d18d531a5a018413e840901be04bc89e4091808201e404586f90572088410b8023003a024406180cf0d221a3409c853b000a312c62191db188e0184204926a8273008c00e80050a76314a048c6fd01161be415a82b904420b9c10b8023057625740eb8081000a04bc09c84f301a203840488c52827325740eb80811b4e024407080d109e246d46ba808103ae2574103874f106e1e1436386bb02720e444ac8557094e356c13e8266827302040eb895d040e1d3c41b87850e9621143cf81390bd21a2c349826d0aae0554156426d9a66356c06f827d24a504e6137826906be09f40aa8d46812300146258c4323b6311c0308409227901e60eb80410d8e1aec03c80cf0d2217a40488d711b1a09b40f181e7072233a409c8df284db363410e80611b46001463180cf0d1a) (ReplayFast.packedGroup 6 0x201c3f544e7900e1f82260c8070ee512fe4168820897720b440b44b9905a1f7a257c82d101d11f6425847c895b212c40d44a7900a20aa252c8291005127e414877c88f7211c23d449b908e1e0224bc8350d5d11f641786ae802b1cac00a447b8e4e005223cc723002905ce06d805d02e51046030841088ef03d402f918a82e307340b8447587a643f2236c08b21c9119e04684b88167021c05940af810e02ba232c6d10bc10d5e36a835686b31b541ac427380d209ca22bc08d0975105604684be84ef01a413b427580d209d213cc06904f10ae604582b88567022c15942b181160ac215bc08b056d0f2e37c83ca881b1bdc2b4440b8dee15aa203c6f70ad9100e37b8566880301ac23b414780ce051a056c087015902ae04380aa8163021c05843f18da2177a1f7c6d10bcd0fb636885e287d31b442f243e18da6149203ec06500f90d5636a835486b71b541ad43538daa0d4a1e8c6f907a10f3637c83cc87931be41e443a9811214120cac0890329064e0448192833302240cc43158dee15ba188c06b08f10c16035847a856b01ac23a4091893a0242156c6d521950aae21290c4854f012c857427b800a31c2137c00518c509b60028c5e84b7001462b4207800a314a100c005189d07060028c4a837f001461d41b9800a30da0d7c0051865066e0028c3e832f001462d4179800a31ba0b9d22500e105c604080f3033e05ea0a6ca2d058e04e63d68131905a1e6a097c0dd230d02f60e08703037d02de035847c8123001c37c83fb0df2001c35d86c7025e0e34020c1ef07f9004e3a0800d908a1d9a003c0050dfa1acc36386bb0df20034394801300820e2c8f7800718c637346d18dbb19d2481c0328403155a02449158d8d054a04c417182df0b46011c070821f06aa09dc03e899f04aa0a743288df481231b1c35d800d0e5201041c58013000e33a46d18dcd1b76100c09c8d70800f00340b786c70d761ca4020838b23de004c04480050dee1be404280b703c246248b6819b033a06bc0168021017a46bc62d8d9f191232d402f80e701b200fc0a6922b1b06197c15f8e03012a0244003874501a209ec6e5883709e617a43e791ab1ba5053605e8d6d008202f46d980131b3e0a14006816f235e0d8c37b80b703c2462436386bb0e520e2c8f78179134a128c4d041318df2288450f83e5144502f60068729008202dc0f086c70d760e2c05e86f70df202240cd8021029902f600686c70d761ca4020838b23de02dc0f091890df605c426a8172816f00340098041016e02f436386bb0e520e2c0b780890dee1be48d78d251b66367c02f81cf081e04e46b6922b032e360c888819903da0674098917282730d8c142899e816f00340098041017a04e40dc80650d8e1aec394838b23de1bf404486fb0dee1be405b922b032e44440cc80c304e6087c16f80af0401065e032814d805a09ca09cc00d0372019437d814d018604e20bcc6fb09a9053600681b900ca022437e86fb0dee1be48b6819b01f20724070813980fa125426840bd8d8e1aec394838b0112001462d8c531876315c176840306c202f44cf919f050a312a020c14d000a04e400281790026010491583e9001a05ac05e413189be49ba05ec0850e52001462991db1876310c02f81db0812065c61b80f1040e07b463584df017a1d2c3a78845106e1ddc3af8203026204cc1ae858712b1081e00287291876017c04286f722da06740fe877b0efa20dc414875f0ea204cc05e852709b6137c2d48c6a832f00146278c530dfa168c07c8c3305c6444415f81ed146e1c2c6354041800a04e4002804102f305ac6314041801a1ca436386bb0722004c0b5895923de1294042895d0e52010404480050dee1be46258c5323b630ec621836703b6102405e874b0e9e211441b87770ebe05dc61b80f923ce06620bbc0f10261004e0098069001a022400286f70df205dc0f080eb033600b400d827304ea486418f82a718cd05de009922b00d20034394816f000a1bf435986c70d7605dc8d78c5b1b9a360c07481b900fa05e46d9838b032e0c7c8f7912304e609e417282a70cbe35241a9802d0b4637547019111196a0a5c04881ed0a920cf46e58dd30a52262a0bbc013245601a4006872901121bf437b86c70d761be4097838b032e448c13982e504b2007401680e500fa44440cc81ed0152123c2a481771a5a36ec67492071be637842028529158d05de8f7817304b60d846df4165805e114a009c00d00261ca436386bb072237440f0918923de1ca40b2817123de1bec26a8df102e705dc4ac417182e6127a0b2c16512b2001437d8c4b18c630ec1b384a309aa05c2009c0131ba108060b081c882f3001409cc16b18b502de09c895880eb03c41d44013801a1ca436386bb072209640dc80750f4a03a48f780890dfa1bec37b86f902f225cc91a82b9057600b40cc81c902be0c7c07480650df61a6c26a849b054e004c05b417980ea05e48f741b9809206e205bcd2d1bee36ec05b91d1080a2b320dcc0890dfa1bec37b86f9240105e66f88d910cbe380a0a0c6550d3501d600687290d8e1aec1c8825923de022437e86fb0dee1be40a082a3246a0ae426a802d2222066433f81c902be256403a8139894604e40b9817080eb35c405b8074802702140094141801a1ca436386bb07220964074806523de1bf437d8141025e)) (q (ReplayFast.packedGroup 6 0x2fc20f805700651f3e2ba84b30f9d1ca60ea80f5033e1ca2625c0e100f922760da889c988f13b421684569887082461947fd897e1ff23d3c4ad0f4d172e3d3856908fa210c2e586f4987f0c9c0ba90f08fef024c3fb44ff89fe30ee37786ce868710d428d87e90fda12bc2b485d30d560d0a61bc43515cb16e42e746a58d4a1a9c5724c338afa16ca485c3ab1215301621986410b9d19462df865089cf139c408489388ca0fc402c8892913319b42dc88990cc13006197811d06b12ff62dc8809095a19825fdc43b088a00ca3fbc1ad0fee14620b2c01b02c92f8e11b830705912ed602980b296ff16e42e888919122204a5bec08701160924172436186c23f3a328c65107e12d0611b85d496733a142628f64966f15ec5814b33886e125e24b8b318a0a1452597c505092d2cb62c184d496573be477681a11cf12c962e88b1f895e1eb258cc32306812c5677a81a11ce92c2e16082bd1d852c1675582bf1fc12c0e046808709a92bf611b8af78b721742578c6cb06b1233e38c870f119d2bb62dc82a50cc52ba6876851695cf128c3334ae58a2e0d04570c5690fd92b7e2fc86ce958322ac38a88e28fab1f5417245b7846e16da55ecac1157a3bec0d18e9e95832b047ba4adb811a0224568c507080d2b3601b80732442162a458c71b0e1e22c2565c1a5033e3a5a560ceef034a3a4a55ec19f034239ea55dc22704e92ae624382990b9a275255bd15b22192ad602980ae956708b411786ce9563018410c8478955f021426f856c955b039416780ae953307ac1e2819294a303ac526c1e501a1292e07581e701a1291e2788304944f0b2c512c221056d288e5118e5b05164022511c29d050a0a6c7274a1f8c8218ec5da4a07934a27ae4f587110e2a2e8a4f5cc2f0e3e2e9a4d8cbe10e2a2dba4d2c7170e1e1c6c5d249a18a0e20ba4cec5b90ba525fe69380d10112434a4bdc7e7103d1d2615f874892f308743a4c0950e92485a4b9c1d501ea05ea4b8c2bf025e488404a495f80be32c23adc75b242d257615f895b843a485a4acc059006525262e289458dda1b3a490c0a305c5245e0628275003a01f248ac1e901fe051a489c533122313bc182489b89d2226a487c1cf148e04da485c32907b60d52484c0e5015d23fe2c180a9039123de47b88ff133218fc54d48ff8c9218ec4c848f7954e265c3218a988b6f16dc2e848c989f2145a463c11f06a923162bc87049187141c206489d81f2064a44dc425080122662e788978b0e207a22ac6f70e09112e225801f08a9225602984cb1127107c22648918ad20cfa447c4b9098d222e19590d2911309241ac48778caa0fc2431c1430dde1502427c6ef0715212e3f3851490931b2423283f100b21084226484786520d5a422c4ad0f2d20f622383e8906f19b433248358fce1ee2419c577105f0634206482d8b8600ca415c5c30b8200ca108c3d50e090826108820901a106ae08781aa90530c941dd482183f606a240dc5b90ccd205e27d855c901f006c127480d8e061342403c575080d201620e84890569200e0fe876101291ffe02980ac8feb12f44db841f216d0d3e1a7805504a91fae17782fb1d851f7e01f805f01ae1f7c0bb87e188d61d023efc1a501291f5636a86d104a91f4e2be81c888c700f42418463118e01ca3e8c04701591f3e2cd850708051f360f480ff032515862b083a88f9702543b081fe820b041419581928f9303a43e2c04d21591f0e20481d102e51efe0ed836722191ece28385710b2a100a3d8c537028d041e0c9916b020e100a3d2c04b093201f2308d09709c6422a305c60b0c221b3a3cec5810e091e6e16d87048f2b10a421386ce8953020c17984a88f2315ec268478f8d2e11323c6c5890ff615623c4c40502e5099e10c87a322b2099a3c3c32906a504e609c82c48f0b03cc3af478188d645d23b9c3fd07fe0f5c3b9477d8762075c0bd477587fe1dce19890d28ed307cc85f476780b211323b1c1ff012e1d868e787788ebf010c19e81108eb31a5c228475387060dec36747518eae044a3a7d1ed03fd1d3619283b48e9700dc03847438eee49a40fe473b8c0202da397c35d07591cb623587548e5715b48ba466f857619ba394c133247e05f2393c41d016d1c962bf87048ce719cc3c7472380a2038c16e870d837602aa384c5dd08a11ace29284968d5f03d40e687450e8227a4006910d02f60d741d783f88cef025433b87448d3b1074228469788461084367467f857602aa33dc07122b611da33bd1eb00e119ce8f984108cdf0674055438f88221e1c8678476870f0e1c360838e82a301fc0a8463180d643322f3c057217117960e791a08487048c12145e3810648722f0c2ed24a5177e26f91aa8b4701fc9114177839e05da237c06b08dd167e0e78dac8b27073c6a6458b80fe23fa186c005061901c602e807080ef017403b407380ba01ca0bdc08102f5099e0308266813301fc04c409d80fe02720bec08102f9060e040818288c7018c231409580fe0252255c085095511a6031846882ff02040bf426b80c209aa134c06104d104ce02f8132826b017c09a413780be04da04bc07f012d060604081808b1320f44194587907a203200ac837002915be41b87588adb21146a14479908a11e22b5c7c90f7d15a63e487b08acf1f243ce453f8f921dd229dc8070ffd149640387f48a0b) (q (ReplayFast.packedGroup 6 0x19c0358f6700d2406406d80cb01821e8c7fd831b05b2289c15d8ed52066025415486af20f100360e780db001a1d0a3c5c86b001600840658193075e01ac03490190eb60bdc1789079153240ca3adc06700d63d9c034901901b600e4060849f0f463fec18d82bb05b20b2c76a89792065127e0e780db0e7a127c66381fe8a5721ac00580db01960304035806900ce008400b819d034a067c80c8f671daa3e440e780ab03260aec1d7852b238e0b3c7fd90330f460864178875a8a5700840658193075e019c0358f6700d24064826852b025e0a1c50b873720f21e2c54c895b206525c6290844c908315d426a452b80d6008417582f705e2411454c902287f3002c29583f9033e21022f2c2f10bc921060358ed519c23e421fcc703114616cc2c285ab10d6002c06d803900d6019c1fc90651ece21040e7815090830f740608c928a571c0c45185b30b0a21ac00581a512e20fe6435854d0a8e216442d885f09f21b7429587f10a4a1f9442086f5090e438a1dec0cb077a0fe265cc00b0216019c032816c92e301a403590190182008c1eb83dd056e40cc4b8831b209925c60d280db007225c2649c31b1972324a670c0cb0182008400b81b719c202aa12ec9e901e205dc12e80148e5f1cbc3ef46b389f21aca673c2f905e240d2665c0c11995324e673806b192633961408fe299970b6c18d4cb9802e008c1a6824e996f030418d476b834a1daa438c0c1002e0b4c055421d8106087423d476b81ae025a2b7c1130ade1daa2bcc025002e15e4672486b80ca01ac73547d7834a1d8a3cdc6c907c11d3e0328e388c4301ac0328e6b198639c2005c00b00ca398400581631995099603380651c5506e61b3859282a31d3c038400b82a2002c0b186208017002c0dac06b19610546241800b00d632dc790400b88fe009400b82650016113429181511972019423f8025002e11342918e2482a311fc012801700161134291844f04ca06d403285dd0a86389403480671dca3c2c783852919dd002e005816304ca06d403381510a523b920a8c065037206d413284e308fe33640348067199612147948ee51e1607740a88e7f099e132c792845d1e2e021402d800088bb03043cd831a82a3130c01b80d508ba3c5c0348f0b0182016c65d831b0d320aec79582f902a1117606a803700d23c2c02d801700460a1c175845d02a23c1c15d85dd04a509960358f2302c6002a07ac0db01e9097e3f68569068d0046438871910d5002e00585231e39002e03281b508fe01a4033805b04be138c78e8e611eb6403c24281dd0a5241c4384815d1fda3ecc01d828101b601c439b87d708d604dc2cf800b00220994234425f80d6419207ac0f504bd33be14088688003037414382eb0ada257c39b800100e12c7e1a38b1f0ba933a6140826699cf0bf41438c9299cb15ec2264ce187aa064a22ec2eb04320b0c0a8809908ba1d148f9826899b7073c1014cd9804a005c36986d108a132ee060831e848303340348065004a2b3c048c09104dd06d612081b500ca32ea0dac241036a10bc0358cb6836b0014451824108fe01ac034806700b6009400b8cd90b5e16b466d80db02c6153482f84510da21c140da90651eb63e248078485010203d483887091fda00ec10c87a30e6e11ac23c84590b3d337e06d806900ce3d9480b8ff7039e334266dc1631f6533660b1906e99a31d3c3d14cb782c632c2466c8cb0e1e2332120c06b1e46332c2428f291996331c120847f090632dc7908065037233447838cd58e12177463985210e0933460348f0b050221aa120c47f1996120c65b80650372331c060806900ce009400b8f271dca3c2c79085af0b5a3bfc06d81cf0a9a1c242288f070e0a172401d821905021e8c39c873d0936127c120823f03fe0cec15d819d01560f7c73f81a105823bcc1e18f0e999f1534226425f8342097a665c0651c49331e2d588a2998712047344cbf8b7e1192642c6d5190932ee0b18e6099731214794462180d63c8a30ec6210d7a187265bc025002e1b4c3688451196d32d601b91369963419444ec48320bd1c2601280170e1106d60658021002e06d444e83d30255097e03f8037012e1d143a091eb13d215b4038825f221932b66568f7703463a82656c1a5033e3a52655c0a909b1329e06583fe994708e45164c9f993e386c70681a11c31327e64f8e11034638b264fc1a5033e383a64dc5bd0d65326627c9104992f073c2b642658f461cdc132856c88c7105c2314c9380d601a40328e4b19233f441499004991b01a40328e4d1fa60a4c80348a39146233439088ac91471c4c38a88a291ff0f7447f4c8b80d601a4242828f203132261e98704990b0f6c8514c8385960c6a640c5770e0931fe570919298fb01a40328c7d18fe3f4c1478e4298ff01a403282830532393263ec06900ca39c480e82811ffd31e614382811fbd31d62df861e98e7005c011825507b2094a359c6e70d6644123eac7010fa931c600e827298df1b24366823098d70cc4633c3d50795318e10c82f904d1317e278840098b7031434847d98996107c233479381d61dbe2d782148e93074420291708d074424139417b89561a0c25387d880070ec415f800302f60004007874880071dbc3b687930e8e178c001809498af0f5c85141838aae060a629c0830102394c1e28e308e930ba43a44c4f8182) (ReplayFast.packedGroup 6 0x1f42204c22104a50fe63678697077b171c019431f8c02317a134c2270565099e06a867684cb32441438ce484c707543c08476837f036c03841b589d6158c2d2415182a206d447a823911f506d611a82371205054647288f10476239a099c57d214904560e8878882271af435a86c30d92003688482748017014c05540059146019c00280651c5611fc0068005022615e466c806700ca06fc0da800b00d2009400b8023007212147b58f4902d23cf406d854d08a2113438485c909863d1c14082190f461ce48e7849b0ed608fc74282bb08ba3d5415e82b31e99044e033826509063d9205dc57f07c1016e35b86b10a81005627d8514802300fc3eb4005801a002c0da8005002202ec00a40458e2e1c4446f401582d203c423f806900ca016c0128017008a01fc01f8e6d1c9a38e426e841b039e069406b801509861134289854d022605443aa846b08f2098c0bb4015807e01fc07881cf01ae00543b54045808a11fc0b480651c72385c08a8e59008a0c7c66c845c822b11fc18f81cf00ca39b426e808500d2393466c80f100b6037c17582690e620d741b38e67114616ac0ff819f0e0a0ef471840bb84ce005c23f8011004a11342a688a2802b1d148e789e9022a04cc05d84590029099e00281b502d2019471c80110996130c00280651c2e073c005803f01ae331c3eb421d80d6019c35b86d30d6207f62a085528197093c1f440458196450c0034011801a001413380650022396417581b502d21d3c06f81cf001603c402d8e69082e01141fc885104d204540fe821d08f606740d28e530432385c4388e4287f3099c17580df019601942048e6707f2314c1fe43f980ca39a40228417039e099c078805b022a473c3ab821d08f6394c10c83f91c86044c088843106761dac9188e16822b1d7408a922e87f30194010819d033e2a64718415181e2257c2b685270eaa0542134c77b0eee27a42b6811588b604ca008c005036a05a4005874f022a004465d425d834a07e606b8802822b01946658cb7022a385a008c065000a39a40068065000a002c0da86210d3239cc27282670be21a4c0b4874f048203c420b8c650e0a0fe4327825d002214a415490d108d1004600280651cde16b40fc801084bb019400b808300fe02147298e171cda133455641f980160114006841709ca0be40e7805b04d2097446888cb143210cc0fc88b70b06217a1fcc00d000a002c0da826702d21d3c032805b0be2214c43788d51cd209a617c85f109ca105c022825d104e1c3c343426780d2019472641518226144c2a9411585760f643974005801600340da88a3090605a423f80cd0196009401080050ae215ec2bc857d0b5a06542338fbf210a3e3c84085290aae1ca2002c5470a9a16ac23f848304ce12140028169022a09a40a88fbf210e1c141fc8ccb18e63b4c0d28cde82a311fc2418267090a00140608069004a005c226845109860fe480e8fc502a206740d28edd112a02ac9059099059e31f47ff808509ba179481b4151839e036c01c815103fe31f43bc920b239e1dac76e43f9818232ec382864f06360f741ec83f9093e043c42d845f10b9127e45c845f11790fe643f845f110509a601c80c100d2009400b8fab20a6412480380db039e114438485c91fca0a043d1821902a21ce40ce81a509363b1c33f823e84cf33646ec41158a9a1214241847f022a0bf40348287203a32343849016822b03742d58485007200140b480f100d201c439b846b022a40747e28dfd0f7e073c2c981510e0a41ec1ae819f077a3e4a08ac0dd007201c439c87570e6e151c2a6848302d203c423f806900b6099c08a884d10d2405c7df845b05d6325a133c0dd007201c439b918508d603c423f806904d2336413342698906405c7df8ff705d609a2133c0f101ba00e4038873708d61ce48e791850b56001423f8069004a005c22684c304ce3e740e781510ed6067c759870519c23e02133c0dd05d61efc1fc8ca706ba164c1338f9687f33ee47f982698b3e086422f8268836b01940da8e60802b00fc03f80f1039e1dac06b87450e8227a400a856d04c644320dac1b501ba40fc0da80db01aa019412d847f018201ac00b8cb11b7a3b347d9831f0e0a0b6c386431f804a005c2678970836b0034242806504b611fc0358069036a32c46de900f20e21e8c66a8fec836b003424290710e6e11ac39c800d0016019c0da8cb91eb603c418f83f90b5e0aa483743f98016019c7ad80f108fe1d5c8e78039004a005c24f844d0a260fe4089449f8986132c766809707f3067485a431f801600340338f5b01e201a480787390eae1cdc01c847f00b6009400b906b010a106c558821d1fda40b438485dd0a2614842278113033a21c426a42a983ba14a4099400d80d600348324115802e008c38485dd04aa144c19d8114801b05a40064095a0fe121c849400d801a01ac7e0400d8a560034435800b00d601a403390191ece413424f812e801b0aa429583f910d6002c03580671ece003403580951f22042c033806b1ece03c406d803908fe0304012801706360c7c47f86af2126121c645907f00e2113439c85130ea11abe034806b2032378c032826d0196008434c8705212a15dc17c910f075e1d6a04ac06700d602547b342a98a5621ac005806b00ce1e2c7b38f91001a02564b983af00ce01ac7b38039093e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c192870b1935199e333874d0e3e2e6c38e90b28e9b2d0c612871d864a438c2de86e7165d199e5bd871f17ed15ae151856b0e3627aa2b5c56b0e222c345bb8b8f064a1b8c2dc85898b12207c333456b974a1c5c4f544438ad61c7c39084428ad715ac3898711171115ae5d2871d17190b561e2810d8aea12cc25a86f70e0a0b3416a810c89831f5c4104459961a1d3441a90e2878f10d48714267802e08742ba840d0aea12cc25a86f70d6e1c1416a82cd021a099c38a8c2a84cf48245ce4135826a1c548eb4135826a2e1a086c1fd09b2043422c8450843b15d40d4c40d0d6e1bdc10841358e262e82053c39916310116224824b07d1005e00b857504ce12cc25a808d026a0114157819107aa15d405341358dee15d41ea8705055e06440b784b3096a0a8c046849d0b6607dc09a821d0aa2336426c808f059e1a7c33483c70cca209429f81a910ae1c5443043c7a3b21c5446c41358182028c09a8032808b011446e870f11b50f161e287110e3e29e21e2caa90e2a29d2133c5b303c2099a1dcc02d0571029e10e8033014616cc26c80eb014d04d618c84d9014f01641734017802e029c0b7857509661bdc046849d026a0f1c22c884d078a15ac3688705059a0ee40fe82a310b6214c41487b90f761ef43d584bf0982217c41b885490bf0c944a68bd1182a2e2408783e50682069c2078f1490a72cd438a8b068773297c5368a910546127454b83e507721eec25f883703fa2a4a2b5c08d09660f1c4268575096a1bdc24e82a302de208422c84d9085e1144429885b0ad630343888c0a8ad716e4333881f104a161c2b5899d047220a44d9485b98261c3c608485389b211641e28489078e1f340868803059a0ae4382822d0d620e441d6885290b31c6c5c348558e3e2e32221cc150e2a2e2209ac0170aea1bdc1ea870510b21b44157819107aa005c0538575096612d4151808d093a136421788cd043a00cc627805908860b9c18c885510b6217c4a588ef047204d242fc10f1979217602f890e90b7304438b8c0e90ab2a3c5488a97152623dc44c41358b72199c40f8587133a04d42e84853892a05b204cc25f0a35005e00b83c708b20262413cb710f031c3c5b745658e1e2e4a244c2270571116600e82b8878f030c133c2b9005a064a04cc57509661bdc04c86d10e0a0b3413343c581f204aa133c82703fb1a7c350864f0d21026625980a70aea136400b84b50dee130c04c82cd096612d42288827021b1a8404ec69f0ca61a4204cc08d0e0a1f5c04c82b9004600b4068812b03c2323c65e8d2f034a24fc387893c8133114423f87cd05760ae4016812b191e32f401f810f021a168c04e874513d2122424a8c5d18d20aa461c4017814e15942ba84b3096a1bdc151808d093a0aec1ea8191078e0f141578705002e087404c8032826b10d447589330c9224d204cc03501a61b4415184c305761364217805700b2013422182e701d60c64346865d1bfa23dc64780990e8a27a465e813503fa23b449e8649127507f60d28d2e826b1b4432e8dfd0d6a1ac4087810d03fa1e042dc84590cce186c30c881f04e60ad42c3835d0a4e050c2e981350472099c61c47818da211744aa44598f0211644b241fd8da2254c498864112c1005e358849d002e019c034806b02560e442a084d9085e336423f81fd191e32f4429810f0e322302429c06900ce01942d1885518b231241b38c3883fb1b4443e8881110a21fc2dc866709f2212c40f40a78aea12cc25a82d5014e028c0fe808d0dee1c14466821d1042214c42ccbd30e1e2f52429c853057200b40958cbc90a7043c4a788518e1e2542410ca950e1e2a5a10ec18f01a107f616a82cf011e159437b821d10421f3438281fd104f1a3441341fd8d621a7c35086910ca618040fe484d953207ac01080d0904305bc37b82a3011a12740c882af006622fc42c8821105e22ea410c5b90cce209429f8821114120be3688704843b0b5416787d7043a00b40c882b8904f1c4c38e87210d3e2e9210ec12b0aca1bdc0468705043a1a3441387210e3224b45d18ba7021e19b466248278e42476210ec6b10d421a7c34886530c0208743e681fc843b0abc10e80329007078410a47d78e421f4653b84e18e1e29e20bdc4e102f5000e17680028f97035c3e544a983ae12a2131c0db04c5004606b80108f7f2c2c582446d8d9611b23c5c28b18f11e262428cc2830707640c144ff8da613fa3c0c629143d178e17985e28bc3037c2f045df80c6177a2d1c0370b451a1e2bb8686836b07b40da477b87b6231a3b5c03f0ed51d6e2c18caa8ea307cc1ff474f8aee26820bbc05f02ed11be074846e8b1703542c547438dee1be40cc802f22d6033c4db81eb000d18f6195863c8e8317f4089473187b22df2397c11f12151ca60238c4a8ac307b42b0470d8c961abc0574709897a115c018842b105e0ada357c01d05651a1e0c6840a8cff063433bc40d0d9a434a325c0c50c8f0acc018845682e71c840b9463d87a60f222dbc62d0b6d1886016801b04a911b61e583d107aa11b22f2c0e30e19167e10f82768b271b341c6405580aa04aa2bcd06d20ea197c817452b886e2672290c6e70dba1b8c613445b8c7a116a267c6ef0dda0c4224fc6ed0b7e186222ec45b176619244ea445b8c96191c4fd44598c4e18f431d8bb684cf00dc13340e181c2) (ReplayFast.packedGroup 6 0x1c3c45380d0906b22b4068481f8e361c5446f80d083fb03ac0fe47ad86620d0e376838c80cf06142ba8067041a0d0c3d5c26712590d0e0c2857500ce083441a41558686055449143438e2a1c844a8420d8df20f5c0c688ba814f028410681c480cf47bc0338185104a15d405381a7021e0d0c3b8ca35047620dc2d981f70de6146c28b843509f22d4c2a28b788de71fa43f684af0a7e22644ce43438e2a296411d8715106e0d0c1d08a0e86870d0c2a88bbe834f2e4438a8c1e814f043c24e871b0e1e2e4c2dc81a7146e08ec05386690cc21bcc40f40a78b72043c05387ad095e21f42e840a7814e0d1c1d289aa834f16e4387871b0aea12cc51b823b034e1bce3d58587068e1bcc2e841a7866216e4046849d0ee2207c40d8661054619a441b88ad0b661a7c0fb8a51034e05bc1e84899835a10bc04784d89123190461b47dd8ca61a6a383c323072a08ec19f415b8b7212bc25f815a8cff19a433046478cd21a7a263c0510165061642b86470cfe131c0c289630e2a24a20c2c0670fb6019c323867f098e1f744488185093a22644b48715124a16e411d84370d5e14ac22b88090062007c20f84ad04ae3fe43838660913324e438a891c912319fc13348718732224429547dd920e1c54480467f8aee0f5c33f44c7a3de019c3ed8067098e21c438a8899093a1f7442f809309ce2e42438c899093a019c26387dd1796024c2738c1e8f5f08e44ba4341868221c43d7489980ce131c24e87dd11321c540338a349133019c52c4883947a1c5451447dd8e361c3c88c8b6101262e4c273c23b086e139a263c067098e1f6e065870d8d5e115a065c031003e032a357c0c51131131e033849d0d5e16e438684371106024c26387dd0fb6161c256815a9107287438a8a108e1b2a0438a8a648d5f29bc38a8a9c845b024c263415b8b9e21fc330414991061abc3868269011a1c241eb818d038a033c25b90c9081a071c875822d0d7e05240ad88b69177103445cc6b70e0922de1c683fe91471c3c5ee48a18ad20d12325c4ed01a1191e033864b0c8e226618d810c910700b415940cb885a107c06547bb87d2119432a844c83530144056406790ae019c8f781a90f75214638c88508f7720dc41287bb0da2220c087888590d2099e38d82669107221442f88990e2a2e4421b88830472274244ccc1f086e220c11c8a0e910b1c6c3878b61172610dc44088838a561ab640888130ad214143568344910308e44e946ad8d5a146243fc66910fb189434d48718a0a146a437c6dd16f5139e29584e7098d21ae1cb89d090b31c6442c486992d2218638a892c90bf2d7c38a8bca8fcf1c3c38d882516c224bc5c98437021e206c40f87e70a35216e1d183a51399205e1d289be900316fc32784648f7b0e9c4c347bb8ae208423bac43721c519de37c83311291133621284e908ad06a62bb818d0351005e00b86d10ced06ae2768690802f005c03387bb07aa06ac26682e50c421dd20d5c01700ce12741088825106e215c1e286b9079e05bc3468817085e20042a884d90a7e023c0d587bd106b1c5438d89688f7b249421a891a8f770f541e486b90cef08442bd883680cf0f5400b808d096615d433b818f00ce20da3bac75b019e07ac4db90df01991d6e0ca87748e3f0cc41fb83c880cf0f542d982110d721ac41e4871f00ce01a41ff816907191c7e67e892101a1084637c82108e3b193431a89f68ad7163c2ac43b98b0e2672110c81f0b0e2b9200bc0170442160c1ee80a90ad61eec1dc910f038a083c41b456b940e215c264c58307ba1be438286d1015212743de88370fea1d6c34d84b1085e124c2288057038e05bc34683c5878a1c543878b82878b2e1438d8c08844308842b58221106a0a8c24e83c50e3a1c7c3888b85125e1324588471d8e3a1c545868b81099224aa38ec967180e13245a14221906a088442b82a3093a1c744124835906a215e42a87818e2a1e0242acb710e362f8241ac3d50df20a8c24e8825106e15ec38286d10e3b47bc41a87150e36302460f871d12d120d642a870f125a2e0c087883490ab24bc5c28b930e3b043c27d871d103520de41b884d8e321c6c3878b8c906f20dc38a8721182d20de5d38713171520d627d85170fd21f8c25f90f50cca1c1c2ac4825904a138638d84e0904b2aac38a8a768f77033c3dd4821897e206a066c01f04a9009601280cc8f7b13b44db841f0eb5033606689b6899305d440b90f910510b36282881084431ef432a86d105720074018822f044226dc1f480c509da132403e869f059a096438247d7885a107c1f847bd857208bc11084648f770ae401889b683d307a407f81948e9b20ec3d487e506821ab428b471d92f6145a12fc25f0a2d1c2e01983390a17142c367468d89f6205c87b851484cf1c3c497421d87420e8c50441898bfe1a42086c4ed0d3d005e00b8a07031215d40864189811a12cc10e80a907ba062413382b88ccf1c5438d8b4484cf008c1108cfd05cd08762ba818d021b429c20640178aea005c20686b7043a099c086856b8ad62dc43888b6c8ad71c5438f8bde88b3116438a872117a911665b3871316e10b5622f85f284cf005c10e84890aea103436486bf0d6e13dc46184b3096a1bdc151849d04ce0b54086868d0ad60ae411083e9085e110415a862305761c1433387150e222d445868b7708b2)) (q (ReplayFast.packedGroup 6 0x2884562823b059908365178ac916b208ec438418794d6296c53284fb0dbe2cca0a4d1ef014e1c6c05381490e1e28da0a4c945014e215c1068149106e15f41eb870f078a2094346823b0ff610bc21a84d116aa236434381872365083638d86d5004a0f5c106868d8e1e0f143468b60841b20dc3a7870f16f62d8427c89eb0ee105261eb818d041a05222e5c5b90b9525164d280a68e0f13ec27c8b72814f1c1c0534833886e285a383c6b9004a0cc419587091362209438383c5127208ec3fd843710bd1c1e52a8bc918062be45cf84370e0d1c2619886cd106e15f41eb818d1066101c2cc808d12891c1e383855b95c20052053d1ef0ab6029c42b88370e9e0f5c38483c50d1a1c545af474f8b2a1d3a053c55b23de029c49cca350e2a2962053c0a710ae1be464283c5104a08ec34387fb086a248e5df88f78e2a2d4a3fdc97b00291a1e2a288368ab7156c343470998121a345e5468787ae215c34383c523de1a3442f468787ae06340a4d0d30d0e25341eb88370afa063446d801d1272434c13480310292165c22b814f02c6101c35f838c8d0f20dc2be80cf0b321c24343418787ae061c47b455ba3de0f5c49188370afa1be44c08a07004a32141068a27011e02841e2897f104a1c544538a3516f208ec2c7897302de061c0d8855b0b661fec8608587136525ce11d892321ba0f2c8698d59054607cc860862512e5083641b83d7031a083401188da8dcb1b8c3728ae293031be452c8bf917c213e46428aab0476287c5df84351301289e85d88d909d61fd250fc551106d08362be83d7031a083486990e70b2e16646934a1d818a16a250cc3d7124620dc0c688db21ce008c06884b30b2e1a1a50bc435175125fe27d84fd17990ef62e283bc8b971b7c2e5459d91ca00ca227c059089e166e0188252814f0f5c0c685070e9e15dc46d84070b3a166c011803108ae029c4bf49f597060e844f849eb8c86274a4d9c62515ed0b3621b852b059a0052110c22112e9172e191839908fa125c2e58839067e173437a49a18fde20e24c3c2cd0a55260628a897b859a267239ac735101125e62518ff48ad7128c2b549758b72198a4b9c23b058e25ac57b41498aee06340a4840a92e30b1c4b5c567102525a627585a08ffb1ff433048b78a320b34572418584760612346c4a3086e005434687e902de12fc45b90d292cf0b342ea4771886e1dc24b2c3f100b2093a4afc4f9092d256e06285a692ab1424854495389d612f24a8c5090d9d056e191823502b5253e134836d079125361ff83ca929705a464a494587fe43aa49fc4eb08ad24ee21890e287db16fc1f644b989721fa249cc1c3038e038c0574933803a00c422649318da216fc4a24907920e0e741cf8982920f26041d38a5a90d7241c1ca886a92570e8c1d28399133d23de06388f692530e8c1d289c0924b0e8c1d089f48c3b0ad430e4923811200a446d49218db21b7c36d8af4923b29e41d3899a921f0cdc19c803292170bdc674490793520e8456949038da21be419b85c30d9d240602f918c91f7187c30d84f1056923de0f990ea91eb1b44012456b89fa15aa478c6f900660cdc1fc47f18f521fc2477c41f082923b602780aa91d7421484884831cdd087610e8b9e8f5f08ec3d748e793a21c844fa48e58dda171c36748dd874e262a38fc3310e3e03e486948db8566434a46cc87d002d23561d183a513a5234685086f4919b16fc32783f091970e9c00248c796c2024c51b48c18dd61b3a43ec54d106d005e00b885690c30cc41e847718ee22b923f3c4f9086a30dc3b8cb3110211bce381857d032a434a29fc43710f9145e27c8be4899308ec11c896a84af10dc3464017802e47ba0adc397067d019e27d84350a29009637c8c56802f019c00b851700ce14fc41b4017802e019c0ad883704ae15ec2d986af0049095e41b84150062007c20f8257104a1bcc3b887150df2218451a885f09922e423b8c6f91796307c52c84c912d11bce38d870f0df2221451b8b61172613261eb857d086e08ec6a5870482b7005c033849d078a13ec44284c90de6217c0ad81a68de71c3c38d8b9302b62d8229fc6d107aa08442be857b097a1054067810d005e10b420f875b05960fa2012c025011a26dc3fa801f01c6310c05541ad80b211420adc43702b61fa428a4017a3de005c03381ad0a2f032c35789b6835b14fc00b81ad104a145c38a88370af6043c3b88b908a2f14fc00b81ad104a019c08783c5106e307c52c84fb0af608ec2d981f70de6145a29fc01700ce139e35784bc802f06b4412819d00ce0f5400b84bd082a033c086802f085a107c3ad82cb07d214fc38a885f13a2139c5c8453f90be283c60f84e7886e08e443e41ad904a019c3f384e7021e0f1441b84fb0af616cc0fb85170fda14fc0d6808f0d5e1fd2273c71b0e1e043c0ce849d097a10540628031005e007c06580b104ae04ac88c8b610126139c73a823513f91f9e0ce8067093a0f5400b84bd082a033c086802f085a107c3ad82a305960fa43f3471f8662434c38f8194917f0e8c4e448bd8d621ad430c48bb89da1a6a3adc1950eb60f3245bc2a310352266133896890fb043c356899c906b1c6c5b0482d89760b562de867505a907f61f78465089220b2033c06710ad0616191833e80cf06142ba80670966023441b85b303fa082c40fc81f106a) (ReplayFast.packedGroup 6 0x20dc2be80c1119a1b44002839311aa21ac05783e90d921b0c36585c3116606dc541870f037a23542c2840d014902be36880c1119a20dc002820f0afa09bc028824f00620a742d985470a2202bc86184d08a23030c50e429d8afa1bdc45987230b6616142ca81bd91aa1c3c4bd821d0e2a2d4c53b8b0f0d662e620ddca0307422a7a002c8370afa09bc06088cd0da20a741f483ef0b6a1b0c2e085c311660adc0db81bd03760014288868d0e1e1c545af8b8316a629dc5878b9916de10c419286e109f6125a346c80d218616ca288c5b3218613442888a59141e2aac5f08bbf1796115411a84311fb514468f783c5104a1c6c51b89d316c2279c11a8978853b09bc028824f006214420a6c5210d1902961e287150b1e2de2002c2b70c4a1b2c364857d0b56021c0ce840d080e161453685970b2a115c052800510ea00cc0848159027a09dc0a68a59141e2aac22a82351fad05361fd8729011e24840a6894d0dea1b5c41d88390f6e1fbc54b829d14f208d44e9429d945e40ac72890290906232a002c6250d961b243948087011e1c3c00280330212056409e83fb04ee1b940a686d7053a29dc4e8823514691b5e7c28e5d20163ec406d81cd19a114be1c481590721144641b857d04de030446687290da20144127802d0b86088c1f88625150a252c37e87230b6614bc02887230b66161437e824f005a08cc28890c70dae2a2c53e86f51812309c5558be1168a2efc3f88bf895171c3c38a8b8316a629dc5878b9916de2de43f8c4fb145a1fc4882494b8afa22cc4a5825a950b0144312824f005a08cc2be8729011e1bdc45981bd0e4616cc2c285990b2a2a2c0b68147150a1bdc10f822300a2431c1c4855f15212a2e2c286f70c4a0144127821f044608cc04783ad02b22a4c8638a858dae053654a894d14fa1bd45558b4508aa053253ec83b10721ea43f78a97145a2a2c5428aa1193229f254bcb3b16462c7464c8b28952b1c543878b5314ee2e7c5878b9916de1ace5bc83250b7a1aca549c6bf0abe0e44548c4d1223602ba541c27513b129b6277840088ab115452c43e3968a0f8c57f4a17865230ea4d5c4b509a1145e1d3839d13550cbe72c904909064132137c0c1119a1b441ee80a904de20dc2be88b30d861bdc1f4841505b20cba13dc97f0a2e2f3a137c0a907ba030446687290da217041f4824905a60b6450b88370afa22cc37b820114da096c46a8a5f148209bc13d865f0e1e0872536c57d005e252e1d686bb129605648af91210721285e1ee86d10d8e285a52fc10d097903060608a5d8da2295637c83d7142d030606088010c9e295416c86a094b71bb41f586ce94530a745144a55a4521a82529ca79145a2c420bdc65f02f527764de89858746261244acbb90c6e2772060c0c1057648a444a4a2f87c60a9457d4895906e28bc2a68894895303cc2544a2f81820aec41b869f0afa014c3688a2e937726ac4dd83e313a5267e00a885687cf0f9c8d3899e916b22d471f878b1f9929165448a3993da0e845bc421d843a2a8a4d0c8dd14d226261d289c2925324a453383a71311249611a8a2c8fb30e3408186ce88ab30b41528b448183115491480c08a5f14bc29a90c68a171bbc28540c181821a8227fc4650d960d4a060c45500a6021c36885d70bba28e444a841f09962ad406080c3018a249456787d9134213fc43549a18a022ad406180e3018a160452983ad04f22914206854d134129162c08a4493430ff439485a70a6e2682529cab5018603140608053010e13fe1f584ff0a9a14042c085a7081a29160db8704865f290434f432d865a0cbc019492587b610fc49243eb86660faa520c0610e0928e651c869e947b316c34f4a3988aa014c3688c5b015e160c41b8a2f80c21c142f285b3135b13cc34849a1837222d489649818e2a28d24a6ca59148228e45228a530dea13e44d09104916b22d44c043eb866a00ca1f3c3e707d626b2030d10b000d0006030800088ab02a41ee86d1129a225420f858108aa105246ec3a311b92496093892494532c3c1f58ad2808301041c4494d87ba1b444a6858102421c1400391652436070a4a6c3dd00a602a439486d1089a00c413a8091142d24966008359065a00ca48ec9251299232e58e909b15b122d6149827d1c9121d646f88b510ea232c45648d5923a235450783a1174d289e7319043050e4042511c4fd0b1e4412510c9d3173618e45aa4a178e0a27ae2be883692f725ec5b749e796aa2d842188b7093b31bbc88349c7964628b454249b381522cb24d8c6cd0711218e43185529303400c3c58e5492f7278c1d08a82853b0f9c1f28abe81fb288c150829d051a391a07dc0fb01fa1b3a4b9c6d90dc90a261449003051e395248ec91d155524964928b8b074a271a4a6ca95131e0e9c53649458a1e1032495ca0d07422e8a14fc6db17e10a26144829f1c9121ae438886a920f07cc3b9486b90d6297453b839b133122ce2be870490e324ac48344b1a1761fd425890c28ff71bac30d474f8b723012384c18d080d1a363708bee8d0f2b4c38a8afe8b9708ec11c897c859b107418841b99c7e3d0c7e68fdf1fd206e47ca420d8c82190c31d89d8830f128c5e1402590fa0092002c0051165052641d86f4814f145427c89e6804b47bc0a4833106561ae419080a70b72215c38d80250e12061c10684fb0b96))) (q (q (ReplayFast.packedGroup 6 0xe561ca8ad693131c3c5bd47a18f4e1e8446eca39074626223d0c6d515122374534431781ba3692097c0dd050e04bc17587a1062d09ae10c828104d527ce38789e4931f263c547823714291ebe3d78a49046a27ca55ac23911e511be380849108de1ca41714aad80b21a72554c4cb08a51a7636886d30d392a8e06790c095432bbc3908ad2953b1c545fc4a4b94961a6a54bc6ff0d6e03243f885a08f3b1b4c1ee879c872f08e41cb832316fd2a56311868306f21b3a2afc42b0abe26da07dc0fb00652a4e02780b28fb71f6c0194a4b89e6292a4aac1ed12a928ce5198b95054a2c22548c05d00be018c7144a8d9ff613948004a8b81b63eaa542c05d01ba0ba4250434f843e0d3a541c5710afa065251dc4c5058228ea39ac0c1083e001a2e7c4fb0b7210dc2e784a30e6929f687184f921dd18be53e862f03463dca2c0c58107c129fe38086ff038529f60d2862e94f306940cf8e8c93631afc4d84a01843e0dfc13949f793ee33cc0d28c7693ef068c0cf8c7a8ec31d8473e46338c6639da3b0cefd03423bc2319ceeb03423bda317ce9d033e3a42313c62f0c6627ec5068627140519264fd8999047625f231dc235046e2a6a317c6490c7627e431789f68c7718a431d8a008c9318dc3218649183118ce3b08c1d0c66306a3b0c62d0c7e308a102c6451839035e06b81a50ed61d841024a538076294a535c03b00e50dd613c827506ea4422532c70f13dd29760e88f3294a70a4c038419b8e86066a520c08301023a3a446c1cf111a44321afcf4306be3d02517c04b07e20952510c22704e528762748425016d1d063a0912107d1285e20f893e940b043c58c49e784e2093a4e2c32d006604641aa49bd87a60d624dac5c508e2187a4b2c6c9081a101c216893e835f1b540d745d18b7212bc25f89650ba11df602c86b28cdf17c42f690668bc71df433785e29337442413b417d81e607340be47e18ed61f840bb49858906421a4c0c32508f925e672485f11cbd25964ba823305460b7a4afc61504e9254612a82530e130f6419483ab06a9137e2c284de8aef15dc38441278ae2049a0c5c57703151b961e986e481eb017c07a479383ca1e4a4a2c0db19a124963f484af168123c61ec87049197015c22648758d221a6a40bc087011a135a3f8c089011a101a3edc3eb0a1510fe09e838c81b3170421f83f08007036400147b387de11942e0844c8ef71b2c35e838a87c7460c39c41b78c261b3a08bd16302d9008e376861e800b00140db80230b02266a011c77b036e160401183dd000a1b4408b8836853f170c1228464838b0f8c5d341b7838a160c00284d9004600140e2829f0f4e160c1ee86d10aa6083c0db88b2853f160c14f41c580460f7400286d113d61dec3d98117841e22cc3e981c511961bdc08b86d7019e12f400347b38aa61e9e2a388368ef727ac14fc0230da208420dec5c30ab505163778950817b148414f402390fa02f41c981bd0ef6200446680590b7e193c1c986d110d621d41208223049e1bb4138843d004600a41c683890c3e23ec0a2853d11e20ff20dec0bd072606f43bdc83707b61b4445986c70ef51b6e36d83a713091b6e53183a5137906f605e89eb0da220dc490820f0b66151c2c281bc8d5f1c3c46a44e794fe0e844ef426f902e2992104c9f51519081e53583a5138906be194894882730a9416241278b2a230a05ec9eb000a20dc09388cd1002193c217823302722cdc22390bb0d421abc65b82090fea25142d98563017a042c412809910ad04e6093864f0da220dc490813907b622cc37b84e7000e05368b486a08273049c40088cd106e15343f841278da220dc4908005024e42dc85d843d0d5e2b3c64281af0271049e368883713d6049c1ed88b30dee139c4bc41278da220dc4908127027305345d38a59141e2aac5a28455060e08d409c8924829b1c6c51086da824f20dc002814d040e0f6c093820f0fa5081e41b86d1124206be387898123de209438a8b99161e27442de8675054a24943d38662829b259413788370da21bdc45983db0fb61ecc490870f029a47bc41288570e2a2e645878b790b7a0c944af411b840e046c0d7426f92ca20dc27386d1124227ac387826f07b625e63688921148225e434f49218df20f5c459484388be2fe236dcb9b12421b6c2b488430de9266e22384d892cb1c3c38a8b6f16a610c45af426f904a1c5451a8b6f161e25941378b8292f345a4003870492cb29dc11a89d08c230fa402b86108f7f1efc8108eb705863f62359c08d0d6506d62d281b512ab07cc1e546118c221eea4a6c6f707d61fea4a5c0bf063525161ed86d10e0a1bdc56784bd087a136231ac64d0c6a2812490ca7913a628dc11a8a528317062c4a247fb8a0e30ea30ec7fb0c39232e382921503890ed615283b490eb23343f88800901f01641f847f180b2444c226420198b60c6a08dd15302360afc10042238d96088c4b246e586560d5236bc1eb221d0906016880e830f2f940c38bf2836f09040e281c9011206dc07c89b500ae001c359c41f00651a3620a85c10c23107c1f4455b803a00c43dd44df89be1842233c99b0e1e266214ec0e5147909be2ad8a2c836f00c401686f7221e457c06780c1959e001a057c42b08cd001641b854d000902963688a170da2142c4aa400594ba1ca43688837000a0f6c12c88b2800b) (ReplayFast.packedGroup 6 0x5dc23b8ca519f206cc20c406d80da34ba00bc06d1a5e003c0ac8ceb001e058c65e81cf01b603bc03886b90d621b5400783ad02b20e441ae803b0da203c40bb90cf0e7a01cc23f82b90cb21a643048dcf1c02378c272801680e3009c1678d8e80db05a4007401781062be2007c021004e003c16783191b7a054c36a886b0da6021c37f86b10d721c0435b838b071a07943c1806d0f2608548b1875b08062b1425b801680db07940d88772801f36f400786ff004e0b3c01086b10d721b4c36a886b0b6601b420c814f0366241c1c5406d997a03bc36a8dbd052a0cf4233400f9b7a009c16780ef0076008436986d505760a540078419151e154c23f80770e72126c038400f8daa21ac48e80ef004e0b3c03682bb033a003c0b681b31a5e0a5401d8115199207340b94115839e05ca007c29500761b4c0a781430aa611fc03b87370e7246143ab849b022a32a411e800f0ebd04561ae82950076086c208823d194a32741bf8115196501c66c7914f1979009e03880210da61b5415d802703c204ac00f8057191e035456684c30dfe1b4c36a86b7002e13320f0c19d0b46323a013ccbd00e203bc18c82bb191e168c0ce81a5034634bc686880302d236f42a8802680e31c04077823305ca00ec01086ff0da21b4c15d847f05721a6432c85e9191e380406a81e11ae601a430482271442378c1ae84831bb2112c26184d50b161acc3a2805723d632f403882951b7a0dcc0b48ceb0fc234ba0f0c0d505021e8c8ac8c6282f7016422940ef83c2355416587d50da21b4c15d80ef165a016423f84530986323c06a8acc81df12046aa82cb03c21bfc368869308fe0ae432c86990bd205ec6478d8f09b2380424182f501de378a240c1e1191e0aec06a8acd03c2323c26181e11aaa0b2c3ea802105761204266cdef098a3762240c6ff0da61b5435b8017033a168a00bc457127e105406780170326103220cc04f025503de02986d10da603da0f0c2d91aa905ee23f8a271bb104ee02b812a81ef107c55440ef899a37bc20c84c502f502d636887010daa0c6467e8d270053021c01482e4804300840b180b5005a1ac435c802101ee1b546de886b071a09d41ae80f9166a1b44310802f00361b4c2318d5500760a54077847f08a21dfc682867b19c503be50f80278daa0a544ee8026816b008459a80db02ba34ba010cb350daa1b4431080b5194200e401040b5966a00ec010c02d00421ae435b813b021207ac35886d5166a01b40f0816d075a0e4413a835d03da072c368862101de1bfc36980b50b66118c431847f00e62adc675446392be0aa6304869a80431b54010813d02b22ca2010c6d50da218840108d54804f1b4436a8bb313b608e453d4021966a00ec07786d50da21884010802719fa02d4017801b005a0c646758b430e6e11ac23184ef1bc60aa46fc848109d6194c6f78275010a106c5588d7289df13c4246869a88c7136c02e86d10da611446ec8ab91bfa1a6432c8e010bd2118c6f184e909de18246f78df91ae6077417c8aae96872cd4017801b0da21b4c53587a308fe0ae46b984510cb2182459dcdd90eff120c6f140b58daa0aec05a80db01aa32f46978c8f02d2054c1678dbd19d6363c435835d221a11ac6aa82950efd2cd600d831918ca01f424c83190036319403e8021004e1ad4358869b166a1a240688b3b091e187a59dc02d04e604ec35886b90d6e05ac0b0838b03d6042259acc65005a1ac435c8275166a2d0c5974b35966a00b413a831918ca1ac435c8b3b16822d0e09e816b07192d0636a83ad10d636dc2f78d6896771a6c00d807d005e13c42a480b6966b0c6400d8c6500fa123c016827518ca1b5436886210d621ae459a816b02ae35141c6886a966b00b413a831918ca006c03e86d10d621ae436a849502d6055c2a48161071a12044358db51b8233746db85cd0a522fa2599c6d5075a21ac62a44818042009c35c86b7218207c40f6810885730c6423f8481057237f46ec8de3090a2c2c6324b2d8da21c0436982e50faa06b250acabb22420b9215ccdfd160e2cb4240847f0dfe1b4438086d306321a6c6328dd9142a112c58e82e505721352240c481090e37f2240c4811bf92cc60ab838c890312046f18b2d18c92cbe36a83ad10d637123eac031003e1f52596c47f063201f400e86b10d721b5434d895f02d6055c1c68b2990d636f258ec0530d390ae635c87010daa01ac278869d01a2007415c895511b1289e37f86d10da6112c02c84d5083e114214cc2991fde40441408e6285330a6414782831c7d0a667e682991c910a865138fd5054238ea513c295052e393a1e7c3cf03d60f22144c0fd0512289a111c22304a12c564c184c913912c360748b0b809a01f2584c89308952c1e4588ac0960b0eac4234afb81921a423fec57f088e205a014c019005209522acc4a30ffa156257cc2f311f10256312848501292bd658a8ee895df3a647b781a31de92b66045808906620f3a445c1a31d351d8665687608f7f021c04587be8bbf15c420345238a461142230c08b01120f4c44541838bbe11840c14ac98e06110432a84d907de471c350479b8afe111c3cd883c958b12cc2cb8402815b03940564aad8e1e2fb2547c3930daa21ac0a185490e5205b2524c6990cb925ae2e6899085930b244b585d2947348842c54a15890e12146ec8aad1bc5)) (q (ReplayFast.packedGroup 6 0x4241de43bb8f6e0eea29cc6cb0a71101619284048f470e8c3de43458a362b841a247a188620bc2080c10103c11e4e0c984068dd325cc3748afe8f0b47a45cf459d8dc216723c1c2eb12b91dce0418a848007075c00142a18d6a0a823afc0e902291d5e025809a81a30234068411ba302046a3aac57115891cf606e8a8a8e731bac4da417d833e05f239bc07f148106d627581b48e5b0cd43ec40f5839e03d2379c5710de51c9e2ba89aa8e3b1bdc3fd40bd8db202f2389c33311c91876320871c8a630aac26a44e989d2226c1558531043618c430e436d8ac60db2359c5632185164e35f859285431af436586c305411a3e13a91210b861192118c271046119ee22f8a7c8ce31b4c462466d8caa1a82335c57b0b65192e087851a8c5f112c22880532175087610e885b132a0e9c539460d8c1a308c33a8c288c1b19b43388c208beb309c617866b1859135e2ba84b5087a135a2e6c07f00ba035465a45a38756271409191028b3b16f433a85f48b172dc4087892e8abf292c350452380ae148a2adc5bf11810d1619283448a7300341c640a586520292285c3271061118e88187870246026a146c28d08c513be7e68fe906ce3d0a271c4950895133601888fa896f180c13c449b88820fba1b9c4eb06e5064e0c9819903da100a24cc795056912460168031126607f4228448f898a413a240c0570eb1038e07180b08133043c04c447f80a61d6223dc65508c911e6271852908d111be14987c288d71894232862688cf10dc45b41af865206bc2ce42a18f2a0c4214cc6d5065a0304367428d85320a34150446385320a84145827f1c8910b6216841488370ca41d5812306ad106619483ab13b110461b5827113fe1cd428581728763416c81783b11f19101611c8b7e879f0ab488d438f87b222221b9c41f136d01a604680690c950a0e1418ec91d5a0af475f436d83da25a2189c6bf0d9a0e2a12ec06904b90bc60878c7f0a350bb637b8575059f1b5447842b982de20a2154c1f30b4d0a5e36586bd07110a0e141902705823f9a141c2c3057e3f72135c32b1379097610f8172847f107415a423d85d20af418940d189da0342115c6032241089e4db84570aea103210dc60f0c2e1b3a10cc5ad0e0906de30681b6842b319c13483d083cb037452941e183de051a0e2c3d9220506ce07387c48363124430489170801034603280e901a106760e882ed0ad905ce34b895882bf03143474137818a01f208acc7100f90446275855e81df17fc56f40e18c5e2caa05bc9e507ca26ba043c539010d02d651481c4810f14c4367407787aa0f3a036cb6f125a043c53b404787d6213a021c4fd0ab1009e79284c51cfd0086018822b0ab6114a007c00f004e008462081690042003c62a802718822ccc36886b10d720c640ae8153071a0e2c61c806903ca02d43d08527008e3174294804318d231142799121043e01b2023c04700e213bc32c869a8087315461a833d0086149c0648c3901e2017c03486d30a5231a42d7879309d62a8c2a9819d18c2194c0888085083609d43aa821708f101b636987a108c61a6c2938c5d0ca614a42a985af18d1008601386d500420eb4435806c804305ac013802100db059c690402180da0d740b08065004e008435886b90632059c0ab8d29199a0e341c580871a2e01dc394849509321e8434d8d350a5203ba03bcd17193a1bfc38082e503922a6467989f708ee1cb43c2406d8d621ae43808319091e1ca403e801d02ae0e344af82a91429009e36a802706ba21ac1d68dbc804f003c0138c64808f09c4231402782c2009c043816b00ee1c0436a804710d628841398cdd1a8a32bc1728d7f042e017c078817700861ca4041875d091e125423d8db7082e36d2023c027010e05ac03b80690d621ae418c82bb071602dc023806c816f05ac03e8551091e125424c85490d36355408a8dfd1b7a038405b41158ed207cc54b40ef960e1da405b40e199d6378c29487a0816f0a5c36886d51982377419e896a810f012c0394077804e003c15d8157166605640a7837f18aa30d462c840503a201dc622920b00e630c401a825c80ef1b5419e86af14ed01c6278807080e71b4436a821f04a901c64af8615006202da013c00f004e312435886b90daa05ac6b48b3110d5009e0078c6502ae009a035c71311a9009e013800f057601ac0388c3918621f7c0b18c3480e3009c0b5806a80db323c65e87df19d501ae00786b10d721b5415d838d10d62ccc6438cdd0fbe0584657402783ee003c35886b9004e01b4035838d00e22cca035c6b90d6a0b6416782310d621b541d683910d36003c16c807300d60b3c01084f1016a07ac03b8c39189a31b461e8283071d01de03580870dfe011c394815f091600cc53f842509a20382039cc4500e3123c394406d804e0b64007806d02d63192036c6b10d6a187c35c86d5071a21ac5978b411a8a0a0c4d34027859e1a640078c65004e011c23740278da21ad435886230cb21264632401781e223e2007c6d501de009c167800f075a0d7400b836d00da036c03886991ae633a417882f91b3101c603680db001e1b541d6801706de0db41ae8027059e03bc01d802105760ae453587370e7211ac8c2849b00e233a413580b905f20a042f48219082208fc66b8d950bde04dc2e68d991b12149c6c284f10e4d01c636986d519a6) (q (ReplayFast.packedGroup 6 0xd5c03d804b0e5205ac02381b1007e0dfc30a800906f20d7430780651ffe01d48218ecf1e3e3d7c7da82c30fbd01d67ff807500fe36ac7d68f191eae412c274848f0fc101fe043807f1ed5021e1488f011f921a5419e899680ff0b0c3ef8f2880eb3b2473f8ea51d5a3a1c20781cf052201d2032c3ed00bd012e01f807b00fe0ad4062807d0836011c39482ab09a606c430a861702d60fb402f804b02ae0e2c7ff833110fa0ac414180fb043a15e43928291204e415c32f905080971ca401f82e100960194173407f8a8e110a03dc273036200fc02383ed00f60ad402f8b2f0c2a1d7c03f860f0452021a03fc009018101ee062811480e7159c09c40658e060844244405f80be083422e8bb10c9a27e202fc05f177a0814506405f88b6117431f89da80971c0401f82e7001e078a023c16b02ae122c026841d036200fc032804700960b3420080c904ee150c248404b891601340d8803f026e107402585430569012e65f8450808f0134245807d083a122c267804d0d3a019405f80c507d6100415a838b04e2183c8be8144807f0194025821f00e601ec03e8273017e031489086ed007e06c4307805f083a0fac01982b5027a10440a2917d008d017e37680bf00960194495805f0652052c1a889690b4645f43ca405f87e2254201fc04b00f601f401f82a7018a2c4a01fc03f015e01ec10f827306ba0a9c0738729209a3b547e081611e461f7c15d82bf04d240ca01fc16b009601ec03e912100ca02fc10f82730b8a1ca407382a701a60d7437685fd007e026c05781610bd2035c02f8d3100fd035e7638ed31d463b7c7668e7f082e073c272840f01e205dc3ed88f9111a1d9474b80850b561f1c76c846908f2149c1b68eda80ff012c03d807d2242019405f821f04e61714039872901ce0a9c069835d0dda17f401f809b015e058403f805f1dfe3f1c07884e511f207740ed8fc306f2143c0a2851080bf01fc03d821f009609cc1ae807d01a60a9c0e7805f20aa3c5c272801680bf01fc03d80e7043e012c139835d00fa034c06280c3017e1ca4032805f09ca07e415d82bf04d240e202fc1cf00be21742b688f90a4e14a43bb80f11e4e3c742078cdb0b56154c2d0857307c1026e039821f0bba026c12a8951069e0f6448c860c815f01ec15381571eaa055c7b68065009601ec03e9121017e087c13985c5007e060c0b089510bba05ac0ab80630bfa1bb406980c501ce1ca403984e519da3cf47428ee51eb601fc0d2840f0e923d8c1bc8a950a1e051428185530b5642dc06b80af11e1060e0ab8f66807f00fc0c182691201060e032804b043e01ec03e9121017e09cc2e2803f0eae177446682a701ce09a40c182f505de40920c1c35d0e520ba482a830105fe0c0c4e7403f80f6087c139835d01ce1ca415d803f030607e67e38edf02c21f7c7954183807e01ec10f827305760d7415380e70e5207e4025807b00fa02fc10f8065224209cc2e2896b245617f43768073152a140c1bc81450a1e27fc177803f025a0b442f480c501860a9c073872902c225441aa85dd0aa61f4c85b83a9015e25641d785a91e2e03c40c188d50cfa08720fcc2ef05f61fac7d387df02c23c5201fc96b24560aec05c81f905f60bbc0ab804b00f601f48908065017e087c13985c50bfa1bb415380e70e5201cc7a98f351d0205841bc8a951dc60514281803f034a154c2d587ca83f301ec15381f902ae3d620fcc07b057602e4073872902ae05840b58f3f1d123b9c7b0803f034a103c0fc496b857601ec10f827306ba0a9c073872905d224060ab890085d30ba417a82ef1f3e3ad43ef81611e190ba64b582e91d823e8c0b087df1e2125ae7658faf02c21f7c78d490180f60a9c4808f4f05d23d62480c07b054e0bec17a82ef1e96280481041db839e076c7dc47db8102240238bc0c708c20ff234ac6951f8912561ea83c884af128c12b430f860e0c3c52b4083810601fc0428ebc87c3140c1f04145828a1f6a1cec495073a2de41cf89c2873b0e741cd89ec8ca31c5c4e7449593462b8c1d38ac680f7448410f849500f624ac025816102d61944194827292d31bb44af407b80f61e924afc32907560e2a4aec4fd16c9256624482e28a1f1bdc367850d8a1e1434019492b809609542df8a2e82131b240844919a4560b8a478cb391ed1194632888f0922f241447983a11259060e7a8903b1f0640f40c19040920f24ac55344e789ce2d7a2e2c6ed043e127c30c809b04aa17141ec85a291e3087c04d825507b20d52472cba30e222e9a185ca0d12fa0c2c4e8451f89e616a21f1c51f217906fe0be83e3037d075e0eb81d5039e076c7ba41d791ca07340eb8f3891cb297479646f38de616ca22bc4ed08ad06c60d88609006209d23acc08b217d1c964bb896f086a25b21b1c6d30e490d861b183608af34224818865f210503ee8368ecf205e418c7f7857914750126032804901f519be83a866f202110e621c8726837f00e40df460d8652440c367851f0eb117d630685f491bf020c03f8eba918b036c06a8ea0918315ec35084d501ca002a45bc1ed09d644440178ace8017135400584d09113200432782d70d41218e1ee886890b70e8465148038a8e2132073c0e700f11fee38a871b11bd1f66017801f02551f565308919021e2c8a3e1cad50e1e2b4a3dec70f14511d2e06a874a8213) (ReplayFast.packedGroup 6 0x47c1ed81c9038624540b685510e510b96438802483fb10f4196418586f60bec0fe4025909a00942a880051349056e3f284f9106216f45a7893b16b90096426857d041e1b7c2b38025030a056c1ed81c3143e1bd441d880b0fca0b941ed86d501ae19ac45983fb116e001a0adc0250ace213410781850aa21b7c37a883b10161f9417288ff0f52056a172c5130c9a30dc17241858dbe159c085811f0aa21bd441d880b0f522c645378c3714c50096426857d041e1b7c2b3865f030a0f6c0e1816f0aa2190c2a68b69004a1bd4580861d10760c9c1dd41858ace213436f865f0aa2190c37a883b0f5215340c24643841e23fc2a688d10c862da232fc121023e2da45338397138119365b48b75169a24ec5ad464396ae1d3c5a4449b8caa126a31fc43d0e4d0cfe19f86a70de918de19683528c6b0734395459d84c21674497463394e218a62de85f784c2117c2fb461f8dee15c4167415b8c3e2724518815b14dd187e57b84c989922c5411b8a108c3b2c041528a2a867b1c3c5b0418596d228ac0c28a6684531b5419e411d907a1ff408e879a842b0fdc10a42058df20812057c229015d127e36e86e88043087c01041fd86f607f21f1c42107c50dee2e0849e82030dec080461980ba44da0d7c6d5035d11be01d846e833b037c0ce4021803a008230bc70f0261114e02b84528c2b25745b142d985b22422203d0fb11922f9a0c7c18f080e102c3668954880f063c20341b187b206c2053c8d90815021e35c8086802b0054053460f8c6629e44458f7086bf0d7c43b4567943e159a28bc51713a60e7c56a460d8e361c3c56a432386460d060878340812b02543c48e6a8b8b398424290648acf13bc32684c48acb15c43c9450987aa1be403b82df05c61ae409981a889db0f74417449f887a0fc2081c103071511ce138838888e316fc63a841d11f5104638d88e886fb05742d940c1818226921bcc58f14f904762e085c302390cf61ed88b282631c6c4638266825304c43f440c1909a1544060411b8ae2046a060c84d0a9a030208dc5990b6503060948005109a189408d80610ace04a43128849119a16fc87085c51126030435041f5841605b2060c1290c4a233420e849f0d1220043768c750da219dc583831905ae0c0c0608379067a0c044a486fb0b6503063768c75000e24c4417837d0ae206642d685b103e90186368869b0d42030403084ed10e9018685d806107c30b6c84f40c18d361b4446688010d12222421e909f0aca030208dc129000a21341f085670da22c1c31286ed119a200402c8411005e10f4210841d083e44545da867718ea06bc01f800722d2046a208c8cd100201642df86ed0da22c1c31288fb0b8a0ecc138869b0d4223042348689238e1fd21f0c1430252001442685670dde1b445838625119a20042df847307c21ce423885090cee445420885410652440442743e19002189435091c7119a016437785bf08e61b4458385c507c21fd446045e9962e21d22f2c719123917161f8876708c9168e126841a8ae71b2c35e85728b430a9c3504579848e116a2b9c68f0719159e38786351129159637c86fb159e0ff435084d505b2459a177c6f905dd157e38d856481af1be406b450f8e1e2e6a0d5c69b03562302286c5710e09095e45f899084a700c400f82528453187412b861d045103e63c980f9080d11ce34484730c31140e061895a87eb0fd41c444ff87ee207a277c70f0e36274a094c70f0e36274c3218b92823b04a408e447f8aea2104201809f08b910fe268847f09a9047608e8032866b0cd421f44e9827a00ca121c3d906521c241d5824306a5139638a8bbe89a7248c262c70f0e362d5224bc57b059d095617190c700a2095210ac33103e207b410a8390845308a45d74491901212b44ba448f824a2c12245c2a510350d261a4817289133b3483584c520bd11e67a88f430526389a1dcc3b90f7109de1ee827681f703ec3ac446981f6143a22ec0fb0a19042607d8108828b03ec0a2407f81f601fa22dc0fb0b45105e07d855e882303ec20843bd81f60ef214cc0fb053106be07d81ae82e703ec0b9440f81f61df21fcc0fb14990fb607d8a5a87d703ec41543e181f62532052c0fb01490cb607d832c876703ec1f5436d81f6243a0fec0fb03f90d8607d83f886bf03ec5fd434f81f6349a19ec0fb14a10c0e07d8cfc860303ec3b442ff81f64302121c0fb04850bee07d90a8806703ec01942f5903a205206bc6d501ad0bbe099802480e701cc29542e98162039434f42e5968e1dd45a542e1820e102a168c11f11fd0afe0398af68507014c2f2427781520b92039c0731025095e321862913ad08a631b89d4841b16e425184fb086e095c3ba84970fd20ecc410420587ae32020fccbab10662eca0f1c6730f05076e2419016839f13bc1b0835f1e8906c612484fe830709f4624417789063f020a5c5710b6503ee3fd80fa822b04547f54137850a38f208ac5f11fe103ee453870f1159035e1e9909e815f02bc06b8c1b0c8a2eda06bc6390c5a2eca057c9db13f618ac501409b9ce2261484940878d961b0436386cd0d06187a03fc6d10df2240c385407b8b86087c2324009801218540d8869a80eb1ebc4c7404b80962bd2032c0650346068477f40659cfe067c751404b95de06940cf8e8a8013078c0b3804b00f60de40b5803f02c2))))) (q (q (q (ReplayFast.packedGroup 6 0xa6e4be83a114690a5608789e28523028c076428b9e060a6c70e427f85220a5470f413784fe0a2c09b8e3a84ff0a4413f82951c8d1e362cb84b305c11da63d683870b261c923aac987093d1b66251878d064a2092315c6a70e721b64315869c8e732a745bc46d9977e2fe4613862b8c5615fa297cbcb086e2f82257c757184d0eee3d384af01821c3c38d883709de2dec51b82370a9a215c2bf83ba89d31f1c1de44c98db221ba1d9c5c9099106be37b81ae87171bb41d9852f071609c427446618e5213622e3c7a307460e9c4c94335866a00ca257c84d0a8e2134357861f07b21f2c1198393038a049408580c1095e1c3c2e344af8fd212bc57b91ee8c2f180c10880408b8f101c5b883a713c916d61d3898c80831bb402083428b1700640158451102d07d60678690827f04fc0fa450b8af61fc43aa881e83ab075479881dd1f1507560ea81d91eb9033601880cc8a1319a43ee44e792961efa23dc18b08f6157a021c58f008511ee23d84e7067a0e9c28544e7909a1c3c23d802509ce123c46a44e78e361c3c23d8393004a030446a87870a8e215c5bd89d307b210dc3ba8925146d127e21b851888f711ec38d833c88ff024c5f1447b88f6009438d870f09de0eac3e5841b07b202cc30b8a37046e3aa223dc87d004a030438784e10e36215c2c5843713a608e458f42318b8e08c2222c527093d10ee0618508817f02fc23f426f84de139a205c37507210cb621b85d481130224046840a83171ebc0c5430f8d7a0cd41f5418b865a1544187818a865b2694002832c8317062c41b40bd817a1bd20c5ca07065a159c002847b0ed2195421d84450b6a170c34d88750cd213cc864818b0a8a02f437a883b0e72207433091ee8f47272c1d28a7084df1e8c13747df8fbe0e9c1d188648fbf21ec1d28866865b0cb43ef82970d5d1fae27e89808fbf0a5c2b38267904a215c25c82668e9b23641ef46518e3629d41d286508bcb024c251888e861f0a5c2f2426584ca0c3c72045398d921b0c29c460f859a23bc27a45df80962af464f890b0c1d0cce2ef8a17081908c619982308d4b169c279869e8ae715cc23244b9821e1a943a686f4845b12e4116474b94721d2a3edc4930aa51f2e1d5878688f711ec00247c784e20d0c4d8813f07f90a5e14b87af9002269214bc0250f5e0a5c23d8a068f5f1c3c3d747b98f9228f458547af804a0eac582829707d21e1c3d787a7106e02f4217870306fa161438d8b7117362d5433d8b7a85d32c5c34f40b18162316c17442978b8617041d58b050ece044c14b40b7816e27023d7c48f00491e6e135816305591e262b8840c8f072f040498a3e8efb1c5450747698caa0fba185c30720410c26184830a835f11740d7430f84ca392c13e8e5686130c3c5d1830f06111d9e08c8123006512462488af688a710c422f8ed086b32d7c5cf84a317050b6602882d882f7114c0bd835886130c2451a453b8a764272084c6cb02111d960128aa086bf091c1f5835e8ebf009447347598d3a1c5422f8b788eaf210c5df4695979a2f6422f8baa83f31a540fc474fa16e1d2614e80aa8e731c3c38d83c523de128c5b042978e2e0a5a393c08d017e002a392d19b220210320bbc1771f7d1ba615986e88e172eec5d484a317591c1e86d83c987920ffc374c3c903d6434a36fc0b5157907f622481fc8d8f2f6c5ec867517c116765ed859d16411a9e5cc8715184d1a7638788f68d2b1a5434e8bd6834f157c0d3469d886210d45e34695886610d45e0454190f20a9444f43158b620b3a113c3151176089a286c6f70a19119e27d8466891b12342a046158df61bdc00387350c2919f62ee86588ce73d6c82c8367201d1996142860c871f0e3c12486cb08c918ce3198c9e8bef17dc504459b80b2166a241d0771cce120c83c465f86021a7a013c0271e41193601784508c8725f43228a4e8c67012c140860e8bdb2f0c5e5858f17890a1630e8285065d17ae2f585ed0bde41a22f5d00d0bd6404a314c05708a118760ed8e4c8b37166c228461589b212f2165c2cb21b512663ca90c909310a2e14d829505163f2a101cbfd15ed0406080816c83b7076c80c4037807200dc73f409b81b6080a04ac095013517162e290708c1b419444e8e608bef277c25189f08b3b0a9451f457f886a259c1e34487a0e23984243905e8a171c3c4f043bd92920ef41f64025804a1832172c57f0da60842012d1ef10060092014c08b00510b462a8800483870c0c34f415b8dee3202012c71b0049052610782d0823f1ca43e482e6804b269438785170e1e0cb44268149023e154401286df0ace1bd40e18b7b107620743f2870f0dbe159c42b84f921c62324217810b119a1314172815b01ae42dc3c891c7093a1a7c33486610cca16f4519415b90761f9449d883f0976056c5ae89bf0d5617da172c3e904d616d42858b10838709244008b7b049220fc25d883b0fca1b7c0e190e3119210bc08582e507d1047e4358149109a009436f85670a9a154437a883b107e1ea43f284bb0b3a047c5b1459d90ae438c21788cd0b3a28144c1863314c51676474859d124d047e08f8a688293052438785168293157c426832d0dbe159c42b8149101622441ddc55109890dee3838614865b153442642e58d960e3a0e1cb4916d618a44e0411f940a247a012c84d041e15f4012839305ca) (ReplayFast.packedGroup 6 0x70c0e288cd0c9e040c37c9213029a1cd2081c0fd0dda070c2df806b06521b545038801119a01641238469072624c40b983e30e5a040c372803f06fd03f6035872f00d6070c0d5811d049a095c07e4123940628242de844e81fb0e4c03581c3038a047409184c7043a03f40608a07025204c6387871b03ee08b2094c4c70bba0b34387871b026103f603583930386048c10e811d01fa281c0e281f7098e081c42b40fd838601ac08e82470bba0e4c0e281ab0246087441b827506a21b54286868b023208cc194839302c2053c0ae80fd070e0bf48b38b1722d216a437982a312721ce442f885712460b14094893a8247070c09181ab00d604741268257823215441af8442843b06ac092806a82470e4c03581c303560474123824d038a04643b38185087a048c32d420981ae20da091c74f106d047641b855103560e4c03581c3038a047454982ad052e1e1c381810b091e048c08c87b307d6196c1f481f7037a18443dd842f08420adc07c827b021a082449c885f074a2212104c93d0d2a16743c18eba821b2d4c5b78b5f125a2de451a83590219047603583930f0e1c0c0e1829703560474091811907d60fa42178441106e0df42c2810b10ae082410e87e30a3508763f7871517f2309c64c8bbe84132d4c5cc842b16f106ae0e1806b06520e4c1ab8247049a20dc0e286e50aa2281c0d584c703ee08240608257043a0e9c387813182622e6a12bc06b06520e4c0e18837140e06ac1ab8247049a15340e286e50aa208240fb84c70bba08741d3870f045b2dc45cd8b7b125e2d54463845316c1087603583290726070c41b8a0703560d5c123824d038a1b942a884ef041307dc2a68857041209d4424830f11260fc449c842f21c2159413d851510be22148f783c50bca1fa2104c4c70bba081e49c8209040e2efa104c69d040f1ce442f88850d4e117c04984311da107de1828a4705d106ae1948357049a07143a785dd035507161ec82490f0d070e02081a681c727f438789fa80d701ac2a880e283771af429c40e380d6038c02081c504ad038e071854700d5038e020806b04ae06ec2df834301c61b4413f822d1002233432788d5049601842a6826f21c211341048b09109224ec33b87e30aca087487a856b03ed06ee035854700d606ec1a180e30082095c368839304fe117c373829b041213e40e18625018218e41038917133210bc087864b0fc61fbc296812d0ae608cc1a289b904220a7c46a41c3845a01ac1a1827f053608240dd86e708be010412b86d101c6235414f821103860a2c1378431223e29f2145c3430dce0824335858519320a2c3f9429f8af615c413781f708620de20e1c8d503761b9c0e1826f12761fa4145c4bb05aa08720e1c06b0416038c1fe821311aa06ec373839302a616bc1c3821d05aa20642928a2303ee0b843c6828b038508b6116871111a90a6e2a6806a84af095c1c5406b80d62472103c29f04ea081a13fc9a114890826494897a83ef07dc104420787e2170410341bb8b8e06ec5cc422d8ca2241a032c0651ef201945658ef2840f0fc41f786bd04960cd2081c1030d9d038e35780e283ef081c1d185b482631c6c262813116f6117c76b40e381c60eec41b81c585a2281a086c93b086208b2071c8370a8e038c41b83bb140e154414d40e3906e151c41b80e30aa20d0c5228917038a1534137810d12f5052e8b38b170b51043646a893b0fc62094353810d0fde288c2c2814b13e9071652289170aa219ac1a1854d0b0a25ec086c4f9104a071435340e3877620dc503821304fe0e4c08680e304de0c6c48b809303ee291446a866d0d3e0d0c523854d12f61eb421883f909f21fda1fcc06d021e0c1c5448a9f08be3b12086c2130636084c2bd800b04161a7c08683f900d2054c1c3444f93da283c4ef89f100862822010c68f0e82008413a442b8a4219ea1ddc04107150e9620987f68743244450e8311084e100a1c5c9fb15360e845c843438db6276c53d83a116a5095e12b83a7074a29ba17ac2f50cc50a6e37688cd0c9e2004238805913cd0a2e0fa806884ff0a6c50d41c5a20a043c57441af84fe0a2a020c04107762b0209fc461113e238c3c388ab0e2e0f641f284e710f1010641b85470afe1cbc41b83290daa0eec1c985f5008207141ec82430216046409181250f0e00c411981af04f6281c09f82b190ae47bc3aa885e827f15ec31391c70d42185c34f40418bea20dc2bf8329077617241c98041027e440c231814f068504fe2e482330e5e0f4c5128551027e131c227854d0b9207e449c88570e7222148f7885f133a024c4088eb90a0a115449d869c827f15441a883d30a9a1c0c12981ad09b21984028813f07fa0e2a020c57f07760e4c2e488370bea0ca436a8787055a211c247841b0dfa046427483bd006606bc210842b00820ac434585510f2207e43158ff51fb60d6438a84548c5708dc49c4627a13e0df437b84b08beb17d441b83bb046615342a8862b10ad17d641b857f077617241c98787108e0f642fa87030c4e1a7c34884f306f9189e58b85510cb221d22fac6270cae0c2418e85f48d171df44e845f58d1617d21bfc37f022d17d62fa90568f4721cc44383a1115515fe41288370aa223541dd87a3106e23541dd854d12f60eec38a869d13a208e42bf854711b91eb638a89d08f471c5434e864513a1)) (q (ReplayFast.packedGroup 6 0x49e2ba804909b2124c2ba86f7039e022c01480a3017e12cc25a88d90d66044404e809f10c2012407d84d909fe034c19887370c62196437680ef152a1a7c3e490f3106e2a34020835d098616ac291804b01e60dbc5488109006a025c7458f6f1dd21f847974097824e025c7578ea71d320be431a41278e8a27a423b8f4681e73e547bd8ea91e0a00460e68010813f01240018575011602fc37b81cf11b212d43598029014603ec1d78555098613643a8828b006a015c026809f082e0bfc02580d300263df478380e581e606043b68747012e3a9c74c8e13051e06fa009cf091f323dfc756817d00261daa04fc0250c4a0b541d6809f1ef63aa40d18f04813f24144b08957121a0e5c479407580960552024c0030aea1bdc04580bf039e236425a86b300ea01243a883d106721ec203ac0bf0aea1bdc04581cf11b212d4359809d096600a405180fb0662218427f829d013e039411886ed08d21a842fc869e809300a404580a321ae02fc00185750dee073c46c84b50d6603ec3a8828b013e013c3b783ad02d9000e2ba808b017e1bdc0e788d9096a1acc04e81110052028c07d83af0b3207cc0f881e722ce21841e880250d821b2c19b868305aa0eb41af800321ae06e2001d00f024e01240a88f7b1fd23f5c7ef80031d5101260708075009206e2093cfb11f2a3e8479b8fa51d3a0d9c13e81e2817f00a404580a3017e03ee2ba872680eb01d40fd821c817f15d426a80290116028c00580e50d3e1a84068860301f6100c63780be81f715d426a84d100a6022c01480a30016039434f86a101a2180c1d281910bfe435c37b81cf0ac203ec3828d5506be36946c78c651ae60af4143912a81f71c041e0836081a3135414e800a8147063452a809d8e021ae4869408b82560efc380818f0aea03ec093811101a200a425986f70116153c04e82b322ce2acc051854d0b4d027637b84b302221a7c0778690811704ac1eb818f0aea03ec0688029096a12cc04580c322ce0acc00e80ab013a00742ba845109b1022e2ba812b0e02063c07d81270222034401484b50966022a051c6eb0cb1022e04586f7056600745598189103e15d434f80e501461362095c6f706c615d40e7818f005203ec38286b9024e255450c84b3069e034413484b50d72236c00e802d02561a4c05184d921ae0394097871b06be3552097c21d025d073e36a8c88824f1bdc102840c81f71bdc1e185630e0a1b5446c40d18052063c159822f005a09a425a84b30aea089c41b80d70d36049c2cc86a10d2203ec06880e509b2201401183ff028e00941d6835f051a073c4d442278dee089c102c8d90d6e32220c7c8410aea00a40c782050016063c2ba86f70e0a0f0c40385010d7e0efc07286a109a2124c21f42d386be0abe38d821c831f210435b8577005215d400584d101ca027c35086d3056600c4051c49308a100a62ba86f707aa0f9c157818f0e0a003c01482e705be028c07d869e80530abc2ba83d50dee1c1441782ed07ce00a416988408053003c35c83d500520b8c24a80a30cbd00361c0800c855f0f9c1ea85750dee158c25983eb0e0a0f5435c800f12aa434c1a780a3055d0fae1f384b30ac602341ea833912aa434c1a7830301460b9c2ba86f7105e0bb431043e787ce15d437b83d51172100a1f3c2ed11b10abe1ea82e305ce1364157840e87cb010434343e39282117c49a4277962e459c1a741038e2e040a0e3c58307ba02a40e3827686ff0f4c641837e87c325e473243c9894642321ddc98b046e284a0d7c1af1e0a3c4c1498e20876712244ef826115b906762f0819d0f3d05c6079819f0ade05c21a5c2fb02550b0e1a5805484e70b0c3a5407b80f609ca15cc6550009071e0e382a305710e9e17d8296874b201c637845c87472f3459382f115110e661ca86d107c242ea1cac6c3072a0fc422083990e5209621ccc6fd04b22c348bf4091800e024489289ff0082096a1cac6fb072a0e642ee82d309b10e6637e86c307d2110408f8258872b1b0c37e839507d20b7c3e48258872b1bec2ee84d901461e9412c438f84921ecc1c7805707dd0e2e06d872a804f2d1c5318b49004e246a1bfc32b0791009e087802686f31474228436d84a235741afc64906be18ec2e58a1a86bf27ec31d8a4e825f35046228d3b025e3c1a1acc04106b20e8c1ca435980822b0c1cc8b528693092414b4345883601f21a1d115010e0f4c38342e185c22efa19ac65512450ade15b830f8caa134a185cb53175a2efc53d8935163605d43da42fd82ae0e1a170c3e516350b56020886a858b1af4365840b0ef50ade3eb84570d350a7e72e900b051e416a14dcfbb1c6a0a3c7cd428b86da0f42137c69b188e15342a8889284af0f7c11183d0848f2edc5df8675177508b613c86070d0508761d98b1514de08d45184137826e22d20e1c51510ad04e61528139108a25d20d5c3d5157e0f641d6886b10c61e9c1ee870303560c141d080cf15d645ac0ba8f8883572b5c3d38ae315e6117c1ec886b075a41920b9c601148d05361f389ba825328841e4411d8036193207ec6e9032a236a035c6d50691018e02e80631cbd010607e806b08c2010438b811d0e6222c4081c94b011621cc45588e3113e21e408183e50615047643688a5074e234a07ec0fd00d5040e2a088d681fb1f7c3d1406b8f4e01ac1c980fd140e) (q (ReplayFast.packedGroup 6 0x2a02024c07f0016195407385dd0c9e08cc36880610d3e012412582490422091416a8a3d15f60ae42a681a90f4e05cc04682b70096117407c8027804e1314272404980c21a7c03f800b0caa039c2ee804905aa445418f830f011b05a43064049801601fc030865501ce0c3c12c807f0c9e1a7c0fa804907fa002c115865501ce1774417834d01161834241828500820532045c54702e5018603f800b0caa039c12c8061105d01fe00586d10b621a8403f90f305ae0844382916304de001a03fc6a10b62002c879806985ae0e54417406185ae43ca005c20f0416002c14b8061072601041f282ad016a0fec2a881670b5e151c2a6815d032e0d5c18a86cd0d960414081868b07d21e240fe839b021901862d880610016082c024816907fa4162030c00b052e16c402480b50756057442340498df2073a022c5bd05ea17ca00ac68d09ea183c15083e88017005416a869f0b5e082c109820f02ce16c40b4854702a615340ae800b21e620040c5825b105e1a6c32a86d104220ff401083870ce606aa005c2d504b620bc34d86250d3e20043688b370016084418182db0f1a13648b5842f008a02f438d883b06f61f940e1404580fe218a005c74d001500562d7820b0426083c2d8837d0aa2059c0b4854702a61534024801500160b5446c825b07be20ba00ac04910021b44108839500c20b541fe882f0c4a48dc0458025017a0d740dd8387062620ec1f4804500d22aec13a850b0fca10bc26a810720b2085c0ea808d002a02da046c479035e03c4886875d238a460c04685e31f110236728901f05263f5a045c2d5148e1a9c431868b026e11e40d78069157609e403680f10f22041c348905906ba10bc0ea84db05c20e8c886845f219e40ec72f87732055012640086d1031606f4353804904220b5413a83fd0d16096c8078387105e09840d54049863606f40c5880104ea0122021c0810b0a1b442d48b1709d608441cc87850b7a1ce40218bcb18122d1427e86d8808716f433a83c50086217a040c6e10dce2fe203fcecd1f12068c78e4075973e2e0c5bc804316bd01467d98ecd03423e22027c00307bd0036319800d0ec1012e262830a809304dc345403b8ae200de2ca85b2806b20d45e54029910a20941a088568027013c028826a802317ac337400d8d4e27b422f89da800700a42ba86f7039e000c008825104821b444178ac9001a022446c80a7080620341e086bf0a0e177412e847101a100362ba86f7000600a40e7801104a220bc006880d0bba1a848e384d4801b004c2ba86f7000600a40e7801104a220bc3689115011a12cc3598111006a1764327803706621c7428190db001900de16a80250b3e1d7c1d686a70eca0984807403584a2088c86d8257055221d4368855a802700a400180110dee15d40e78251222a004c01a86b311b100d6014800300221bdc2ba81cf04a2004c41780a70b2e166408880230446436c43a825712620ffa011c5dd0c9e13640288748802723042ee8790802315d437b818d07ae1c1435c90dc801b13fc43040038aea000c37b88f51002073c014800d0022236406840119002158c009400d8aea000c00688f50dee073c0538011004620042ba8025014e1a9c1d682d50936119441e83e9085e10f45368037006a00ec13c900e80770a0408a4035885e00d201bc4b70d32403c3c58035935223cc4cc832313c500460018801001a15d401286f7039e029c35383ad05aa20bc24d802900222c0c31f841714da09e401183e903660a0c1f0884109661a42008c5750dee073c0538003001a009424d88f510020b541d686a7006a00441d080370006003424d8801004611943dc83e8806f38cc7178e151cbe06841f14035801a15d400186f7039e0b541d6801109ae2b6c46185070f9e200443a84d90bae112429a807e8023000c4008575004a1a9c47a802921ae38bc00888c315a2132c1f480238ea211b2008c029000623d486b8e330aea126c40083a11cbe0f8c0cf8e21053a23b2006c575000623d4400802901a2000c0118449088e18fc2ba8b03001a0cc4020835d0dee1b4424d88f51002073c0148555098612cc46c889b0d66132c08888750bae1ee4367871d002226b41b8838309fe1a7c80780d321e6398401a8a8d1ef63e5475480f51e8500d667482f920e500461ae83af09860a2c348869f056609dc075802d01a6140c09d85ab0bbe00441bb81d7006a07fc3bc918302fe3df4718803b128a1d8c746403595220d742ef8e39006a00dc7b78a8d0102025a01acf9d0502104447940118082403c0798fb300820d7401a8e211c5e004470a403599d202e44a24023800615d458186f7105e20040e7880d07d2136425988d90d7a085414e881e801b15d400186f71002073c014800d000623d44008029002715d4068400d95761b4406588d90d660444006886080071bdc2ba81cf011602fc25a88d90d66044404e800300260cc44308381001a1b3c0db85fd0d35004e04e88d9022208b413c86830c261a6a001c02900061bdc2ba81cf05a5000e00185750dee022c05f81cf11b212d4359809d022212cc01480a301f60ebc2aa84c30092027c020833110c213fc06981270d421a6c20b887501d2182c01180750b56004c3b4814f01e5004e2d5835d06de058c025801302123df401a80e51c3a3bd41318ee080eb169c4ec816300e9) (ReplayFast.packedGroup 6 0x1a7c39e822b005241f482390151f7a021414382eb03a6173489d8ed10576131a014c73d09be00f480c904d21163f0414382eb010a074c30c4027800a008c0c5864f0d320b2c890802719ce4062013c00b1f8200ec84881d300163f04006805d0b560064011818b05b20b2c041803b0036002c462856d0eee1c6c04d401b89be424200cc00d00ba0014011818b0bba153432780430076002c2d58a5f082a12f42d98c3305960b64890802f018a033c26d88df06362a0c12487d911b21d841fe82b7090605dc0ed82f703a20e2a006c0431cd500162a880230016153400686bb0d821af423283f1009a24cc870800502c600641c783ab069a08a401286a101fa02cc8b383fd0332006a00cc551001a1aec2a680230d7a0fc40028393085e1b044248547075a24c400c83c50ace02f441d87e5133d0066368800d0d761af4232854d0aa2008c1f88933009a093c0998005075a1b0442489310726113420e842f0466224c2a386a7104a013c04c8856800b15440068027000a1aec36080230a9a212449880410d7a11941f890e10086002c368869b03ea065400c81b100aa05b43a98c6b00a500662a8800d004e153401186bb0d8221244988018804f153401185470aa2003435e846507e24384026844d004a107449986c10086002c03d8027000a00a41c78343021a1a2c1fd80b50536104c14f4029849e01540b681e9028e078463380c310d202d43ff8abc804f151c378800c80371b7c442400d801a0fc4011854d0aa20134226802b21c224cc232801b004e00a48ab806a8053151c2a8800d07e2119400d802713fe11c4011854d009a113420e88931092010c01d82d1005205e41368743061a07042b385ef17fd00a636886cf06d20eb2013c01b072600341f880230a9a1544026844d00564384499842f1126119442486d1000e1b3c0358005064200a200dc00d07e2008c2a68551009a113420e90e11126119442485470086002c368801b000e1b3c00282c302da009c16a80510662014e2a8800507e2008c2a6804d089a10742328233008617148388567061501460a3808703ea1a6a013c02307e243841c783290d42459c0a3401b801a0fc4011854d0aa20134226889308ca21242a3804300161b4400280910d9e179c080400d8a9a154401186c30b8600343d9801b0afa13b4114824e803715442a680230b7e006c1c78018803716fc2a886c3001a010c00d854d00461b44365878f0a8e0a8421686a1015a0254013401b82c6053c36180230da21b2c2a68551001a1e3c2df85470542006c29c80248037042c2a680230aa21ecc1198547008609ec00d809506b2097c5d5401b8a9a008c2a885470036010c04a401b975629ec1c780b3040d003600683ef049616fc00cc5e90d4100362a880050b7e008c02c818b0d4e014c2e085510a9a232c2a382a1085a170c021800b003205b40f48275001a013a00cc02300b2062c02985c10aa21534465801b0b7e151c42480430076002c36881590b661c0c00c83ad0d860dd435382a1085a0b14027800d03d62a0a027c8f312c2251c49b893507c618e41e4404d901e119200cc01f00320074126876715e21192021c55100461b44021804f08ca0fbc36186cb0d7a01342a6878e809f010c2a885a080871544327804300f20a9c51e40438c9e008c0c586a70aa21ca401d800b0b661534619870302c2151c0b5835b00861f1408f90e1059a030c54182d501c223cc48283e311fa08d47f540438076002c2d9870302c205ac1ad815700461bec327818b0d4e1a342a887290da20fa436486bd0376266c16a83b3201d00ee011895300a2151c03480610caa193c488804303e607d400385ad059e1a7c16a803b0d4e248c39c804f08be41a2021c5ad0a8e147c03480610c9e025c01d86a70046254c368821100860ff400382ce80c3151c030807f00d2008c4a986d1019e07cc003887511120862034c547029602343278068812f147c34f408d8a8e052c350407f8a220bfa034c69f03ea147a030c7a70192031c2d440518a8e19a4323803b0a9a1a6c32786a70282161401182470d8e020439c845f14fa10c442f404f8d4e002c41789130a8e058c021873903da459c22f82db0ec2218a01dc1410046254c0c5803b054e024201dc02303161b4401d82d7043100ee58b91671679008e168800b0cd615ec3688023100200ec28687050d860e541f4837301a100ee011849b001619ac40089130af600ec14e80510156435c068801f089213ac4db811b0006013c14b841b07fa02d42418922809f002c3358023100215ec02880d100760a7427580ab003e013c4db40518046200401d800b0cd60b6c4d6869e80932d145f082f1155500ee0118801001619ac59b857b09aa12c4275811b00760c0c028403b804642dc005866b096200ec400857b09aa13ac43a85d70006046c224841f0d66044459b804880a31a4434f404990020ff41ef829705321bc402083ab00a221a2011c00b0cd62cdc2bd86d100921bf401184d5216e12c420f81110d6613ac2ed85dd00b2046c00186a105fe21d4034911b07da0f7c01280b506a22af44344023809215ec16e80228093002c335857b0da2143438284b1072a008e8e380230d41002e368800b00fe19542ee80490af642dc3918705000a0e5401140498b620122025c70f138e101c49d87d5145a)))) (q (q (ReplayFast.packedGroup 6 0xeac09e83290daa1bb44988697004e0f4c0148b05052e005c09f876680532c1c17d40278f962c1c2bc4021804e00a488d805100820eac01086ed0dde001c01585c48053008437686ef005200ae32c865b0cfa001424787da80530eac1c380210dda1af40208029161a41c401f86a108d5009e01086ed0756009c0158275070d00ae01086ed07560ab433e804d000e01041c080110052014458686a102bd00a61d5800700821712013c031004d00861d583290daa257c1c6871700421be41e982ad0d2e087c22d402192be0eac194838d0e2e1b54020911b22c601440b6825b024a015c24081190d2e11340108033030a1b3c00b806f0cb5001e003841d099e00a4016802b005e0eac4af87170ece045a017c02b000e00b420e84cf06521b5402083ab028604f412d849900b2106a015c007005600a420e84cf06520eac0a1823f059a43fc239402d80521074267832900a2011c88d83f4805710740158029083a133c87f895e8057100415a8271083100a623083d3083a116c20e8027805a007423083d307561cbc23a86e5004e1142003c6d500d210a400f8329005600c42128043000e05140178427077a0c1406280510f2a01041d58028808701a42148427003e00bc015803106521b5402083ab00861e540a283bd060a03140288029890e01ac32c802903ed01a61d5806880eb13bc3454069899e01d43948051018a100415a807900d20f3c01f841880d30ca436a884f00d20e2203cc0c522fa185203ac3290daa010412d848700f201ec2fd86091362164c0f7807507f901ee18f83290cb2100401482e880f30104243825b099e0ca436a865b0cba16fc498860900521cb44d8831d0e2e40fc1d3830880d7181432d401b80d60e6c1cf801b11c901d60a786e48037287c43e806b073e0e6c5a98b6f0f4e006c037806b073e0e6c5c886450fce2e7a037c005106d01ae1f2870f00320f92034c53d0435019614a899880c3042c0e3405592e214aa028c0790689004e00980b2809f013c38d805080a70dac4a74051809e1c3c457404f91521c54470404d8d4e1c6c28786a680970cac09440498182010437a833f0d462c92022c25505bd010e88e825a807b25cc2228bf8807700ec1dd8a86807708e411a8a42806f0a4c139402987b209241a94027869618da011c42106f100862df8112803701041ce40198082145a00bc6cd0f8d005632087e6801b12e422c400b8af60842002c0050ae2002c01b8017001a193c35386550a9a00543ac8756802b005c01182d1001a001431286550c9e1a9c442857107421bdc00c801b0c3e073c058885f004200548f7402194b2115404991511d7500562de80810cea00542f9859d102a1f9449d87388037005c327800d0d4e006401182d1000a1b4431288850ae20b54010821110be020400d885708621ce449d87e9105a0122010c2d50d16217c42b8825086224e411a809880372f6c55287a1167d006600b800d0669005e2a880050046005c00c857105a21b44286801b005e007c06c87930f660f4c1089114803700142b88023002e0064201859710ea20044668059199d00663eb8018802f1404424400d85a2159c2a6800d0692006a006c0230316005c2ec8655001a15342b380050ae2009401080890082062c26388cd0dee099c05281308043008c002818b098e005c32a800d119a15342ca8130803300142b88023001624fc2d94017804600142b8800d07e2259400b85c10d92233438684030b2e21d200bc3f10b861af436586c9119a1b441088275004a1f343928390801b0034011818b0bb601642ee854d0da200142b8855121c224cc42488930666064c108824e801b008c0c585db0bba153400285710dee073c2a890e11092224c2b24005802e0014006854d0c4a006400dc6af04cd00662a38023001a15440c58249000a005c327854d0bba02c4098401785720012006c551000a193c006801700461a9c00c8bbb08be151c5f940198d4e16f433a87150a8e01d200bc005001a193c2a88547095d0056370867500890036002864f0aa20034005803b0032151c188854d1866005c0118305002a031400f831b04921f6416a82cb046602b4067802f0b661c0c31281950eb6006c05e883b0f521f94010804b0989008638780651285006e032886880331a7c00bc55101160012006c03b0046003426d84bd00350036002864f00321a9c2a680430aa200ec011800b001a1a640148021010a1c2c2fb803d065e013447586650c3a009c0ac8163050e0bac1308e29002e388a026c64f045606f413a403d8bba24cc13a82648043001400686990046297c845400d8a9a0014327803b0046002c2d9869f004200f40069019009a009c848404d809e01347e0404f85f2339c84782cb0d19013606d805d0b56422c3468415097a0b2c16c802f019e3b5446f8a830e5606847c8403d808639ac0118005003217dc2a8870b0a9a193c0108043007600f4475901b0bba0a047fe403d800a008c3278551003242542a386a70b56009c2fb870b00de00f433c8681185900f602e8187010a1a4c8e984a1094e129401e858f0d0a128c2f6403d980619d42c84029805238dc06f8e568053037406d8fa8804f002c36881d303b2077c0ee8f771f6e3cec07f86d7124207a200cc019001a017400280230316177401d800b0d2630cc848802709be) (ReplayFast.packedGroup 6 0x5c01489b30015009e02282e5001b1e9c028870f004e011401985750dee0aec38d90b3001900ce012802110761f9450f84d3078e1b7401687a9101620e406083252326042c01985b915ca1c6c23e842f09ee02ec4134033804a008441d8a1f09a61f941e3871b104e153409a4027805a0094010883b0ff21edc3d4883906ba130c02283c5004e00cc027804709fa16e42dd870f0e36258c0ba90e910520edc2ae858d03be0bcc1f984ab1a561f02027c027009e1c3c0168025004220ec3d48543145a08e44f740518e3600c2027c025004220ec3d4802d004e28b411c87e5143e134c1e2806713e5009e01387190a9a214a013c025004220ec3f28a1f09a60f1403380268093019c42b402d89c20114012802d04862cdc467402d804a0304010883b1016011427083d90f9608cc57b80070e12042c016802110761f9421c83c521f6228a023c6dd0fd5011601280211076202c060871b0e1e28dc5d08afd13a5010e55a8904808315f4007403f87720ed201dc003106d00e6830905d0aae3e1a01bc23b068d00ce516919304660182018c98916f1001e003802480030004022402f8002143200fc00102b5007600082ee802f000484f4015800203ba008c0011241003e0008210801b0004382400b898200344284009886a134a001c00b000300040b580331b7900060078a0700121a7c0008015000615440084003802e005450380090006161435886b90daa1a940f882d507220eb401f40178aa20002007c5490001000e0008a0700121c04350869f0ca608ac55d82df001e3552000cc650002005450380090d421a7c29981728003134c000877f0da21b4c2258dd88003134c59d8de30da21b4c37f858b002a281c00480010b5e1a7c001862f1bde00c426e801d002e355200ec6d10daa033200bcd2f0012369418b805d002a281c349829303ca005c39f8dcf0e660c0411e82910566363a001cd2f0012369400a86d10da6107c07b8629035a323c0768cbd1aaa0c040d2846f1b9d000636986d10986005400485530a6e369467580011bde107c07b81ad191e00dc6aa400180123694503869f0d42149c36886d3023a1bfc2c5849d09ba135400e8603000635cc0e58000803b1b4432c4003802a13cc50386ff0d6e169440f800301421e4a00ac01519d61b540ac82d51b7900560968a0700121a7c35086d10d621adc00a848d00b6180432c4015940e002434f86690d42189436886d5002a08cc1288621003a09fc017801f0da22fac36a8a8900121bfc35c87010d6e2fcc202820309222c9c24e82a3013a01dc20182e3032a02a40c3401f8da22ab4334870f004a00840048701107e17445fa401d8012281c350869f0daa1b4400a80cd003a37e42948de2803b13c439d4015940e002434f86a10da21c0436a801f002a00743018abb00e20b7c1698d590a52353a00ac0090d421b4400a8a1f0cb1005600486a10c4a1b4432984d301c61b4c00a89e30fce282200ac6d30e1e279400a8a0a803f281c004869f0d42007c301801d005d007e00f802f94ca27b200fc0090e02007455d82df1aaa1b4436a803a803b007400f8c45050e34ea00fc293030500760048c511a820a046b2400f8da21b541694009801200bc50f84d30da2017c00785670c8500260048a1f0da229246fe40098072287c3d386d10daa002432c80af18da3824074807d003a007c13a83111af237a42f886a70d5e05ac6e24009943e1b440218039143e1b4435a86b10daa186c45e800918da017c2b3800f04a20d7c622400981d201f400f800880731e9c50f804705561bfc01c80410a6100e601c804f143e00bc3688dfd00be003c4414039809e287c3688039001e017c6fe40398da61e9c50f86d10986154c36a82510072023c6aa835f0d5e11ec0248dbc809f287c36880438daa010a024c701041e058c3e940479bc6287c26986d10daa12146fe80438cba003c12882d31aa900be36886d5057609440174041963a1342017c2bb005e00e69148c8e805f00e436882bb0082023c36a8043006600ba021ca1f0da61bfc36887010daa43cc0b181c90086112c23d835f03f2352a021ca1f0da2197434c86590f4e1bfc35a86b10a6209a431140398576010402186d10daa357415780388087287c3d386d10d6a1ac431280af056609a426640419b1e0b046aa40198e1e006201fc6b90e0236c46e08955109a02d201cc6d10daa0db2019c6d505a900be1698d44805b152c41b402b941e08dc60f4029800606d446c40278e1e2c8a011c0051349008606080410dea1c6c3878a07106e00145c984c9004220944408048804315140034017809e0672000c04f0001004627982a8800f001c49184c5000f0eac0208011000e18340288017007e0584372911b05f9005e42381610022001c020860c802300840138021029e01041d580210022055c12d80590e5e1b5438486e512a2166c20487cd044a144c0a980230e261d4c32c80af1cc63c7c7da83b11f1a00e40b840118042055c01083ab065200440a7835480230eac0e285a30e5e00a421e80b300420ca4020825b0daa1a5c1c2842308421d4c20f8017000e018c09e870307a6064c015867d06a2289400880c120da419c7318f8d20b63b3c78f902f09ba03540d184a880231a9c345801104020a22015c027004100a6010813d0052009e0a78b04802f)) (q (ReplayFast.packedGroup 5 0x2154010830700de069c015807323dd000e0378857034e27ac01683db00360d743de80510e2a01140018029086e47bc193803e805b1c5439787c280371be4417801c801f006c03a4001800220dc00b800e800300f40b791ef140e000402581a707aa1be4020863d054600ec02285b915ce20dc3d388230ce200b429d4041807a05bc02581a723de0104029804700761e9c0168857008a127c87b909c80a70f5437c8052808f00cc38a8046807b281c00083d5079a0a8c1e5832118d6012c0d391ef0b721be441b87a7007619c401e802d008a128c2c440538ce220da025c06f140d011e00c885480870f4c029804a807300e441b401d906e00740d34041808220da01cc005034d006600c810f113100be32284d2802f15c41e240158dee0f12008c8970915002e27d85b90b9e21fc2ac40078ba61fb435588a0800708dc03a4001906e1544003800b0d420f5400886f90ce200bc0018005008e005c34f80150d9a1b041958000802b1be486983a9002a196200bc0070d42189400281a7054647bc32382208017001c1ea80050df219c400180cf08760a8c8f781a70d421a7c31286690d2208843298046800f0f5401783c50df219c40088003000a010c00380cf07ee07bc0f581f300160b541d6801700b200e40b2813b09c605b202cc551008d005e1ea802f000612f2005c00707ee0c641bf879a800f0c641ea802f00220ffc56c881f00160f5401783c50022000c00281a70df219c400b80071049005e00281a70c4a1a6c3348689009a02bc2a2862d00b1002e1ea87cb0e120b2c38f4007a3de01740038239002e002c02d846680bb47bc44288570a7e0112021c83722c616c40074007800e010a015c0070055016e0038064807b001c01e4059800e048a02bc0070a5d01460038938809f001c1584049800e1ce2023c00703f10116003885e8067001c036402d800e25fa014c007161d009e0038b5e804b001c51a4023800e2e9a010c0071689007e0038c168033001c5554017800e277a006c00713a1002e4f18007906e008c2af80190016003400b80250182008441d880b000e009c23d4007808a001c362879d0019001e012801f001a001c2a5884c803f0034005802908f6048400f800d001600a423d80211076202c0608581085e2b9455282390e362732014c0211076202c0608017001a009e11985d50866153c269401f802e0304010883b10161754006843309a6152c57b8858801b009442b80c1004220ec405800d04660cb400bc71b00160cf2006c02110761f9450f84d3001a01241e2400d808a002c23d83dd003d002e0228025018200b419d800d0df20f541988027134a) (q (ReplayFast.packedGroup 4 0x1e9c8718048800f209c00087a7006213e401280030fa2002441b8005034e007411d80330d5a001c28c400990ae20dc00281a70aa20022001c0030002003c41b88570016199c8f7800d002a005c167400d906e00140d385b9001a01143d3804909f201d42518775041a1dc43f48521005e12fc33f87dc8017003c0018857001a011441b87a700920004011802923de1b8c00281a700160b3c10680148017005c2c7800a801b20dc00281a70f4e012427c8001092e052400a874323de22142dc800d004600a4371858f02ea30fc68083ab0f8500363a180150cce05d40cd816b1a01000e001800d00a201d438a8837060e001406b81a70056199c8f782bf10fe04e2006c039001a00940018237002600a48f7801b011e20dc85b90bb085e1274008899c803700940068237104e004c01482a5058e1e643cb8587095a16dc4ce8aed009a142400440138412000e03a8003003601bc0d38781003e009c01287ab086e024c11b87a700921b8c27c802100260f4c19591ef009e16e4295810b101209ac372847d04a64374021915502f624543e18eb106ca3a0a010c237012600a48f782a500a9007e38a801b800601d488b8899006a024c42a8023060e1c8400f8005034e00ac02b847f05921e64354884a800701d44f583db0036000c01a8023222e) (ReplayFast.packedGroup 2 0x8370a9a281c00380090006209441b88570e2a002c00288d50fda069c2b4800d0cce000400e8051003200da006c837000a069c42d8074800f0024001882700461f4400380290f4e012441b84f90dc600140d3800b0fc626042dc91ee8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34305 : (runProg 6 (evenMask 217) (s34305,get4 s34305 0) p34305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h40 h64 h76 h84 h87 h96 h104 h108 h117 h118 h124 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s34305 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R (R Z7560 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z782,(R Z5184 u84 84),Z782,Z782⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5831 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2645,(R (R Z6686 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4290,(R (R Z7803 u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z5372 u127 127),Z973,Z973⟩,⟨Z1821,Z6052,Z1821,Z1821⟩,⟨Z2843,Z6906,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z427 65),(R Z4939 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,(R Z5511 u96 96),Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z6256,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z7080,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z624,(R Z5073 u84 84),Z624,Z624⟩,⟨Z1385,(R Z5629 u96 96),Z1385,Z1385⟩,⟨(R u126 Z2393 126),Z6456,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,(R (R Z7327 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7634,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z5209 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5864 u117 117) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2664,Z6738,Z2664,Z2664⟩⟩,⟨⟨Z288,(R Z4430 u96 96),Z288,Z288⟩,⟨Z990,(R Z5411 u127 127),Z990,Z990⟩,⟨Z1877,Z6114,Z1877,Z1877⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6939,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4983 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,(R Z5549 u124 124),Z1235,Z1235⟩,⟨(R u108 Z2173 108),Z6310,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7147 u40 40) u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z654,(R Z5091 u84 84),Z654,Z654⟩,⟨Z1405,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1405,Z1405⟩,⟨Z2449,Z6508,Z2449,Z2449⟩,⟨Z3547,Z7424,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7694,(R u1 Z41 1)⟩,⟨Z888,(R Z5276 u127 127),Z888,Z888⟩,⟨Z1750,Z5970,Z1750,Z1750⟩,⟨Z2680,Z6799,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),(R Z4582 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5430 u127 127),Z1082,Z1082⟩,⟨(R Z1923 u117 117),Z6158,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),Z6981,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z5027 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5583 u117 117) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2241,Z6358,Z2241,Z2241⟩,⟨Z3372,Z7202,Z3372,Z3372⟩⟩,⟨⟨Z700,(R (R Z5117 u84 84) u96 96),Z700,Z700⟩,⟨Z1479,(R Z5715 u124 124),Z1479,Z1479⟩,⟨(R u121 Z2541 121),Z6558,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R (R Z7469 u40 40) u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4118 u127 127),Z7745,(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z5339 u127 127),Z926,Z926⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6843 u40 40) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4731 u124 124) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1125 u118 118),Z5473,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z6200,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7039,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5052 u117 117) u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1347,(R (R Z5607 u96 96) u127 127),Z1347,Z1347⟩,⟨Z2334,Z6400,Z2334,Z2334⟩,⟨Z3427,Z7256,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5147 u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R (R Z5788 u124 124) u127 127),Z1553,Z1553⟩,⟨(R Z2608 u118 118),Z6632,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3677,Z7513,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,Z7586,(R u1 Z11 1)⟩,⟨Z788,(R (R (R Z5188 u84 84) u117 117) u124 124),Z788,Z788⟩,⟨Z1614,(R (R Z5837 u124 124) u127 127),Z1614,Z1614⟩,⟨Z2649,Z6710,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4313,Z7817,(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R Z5388 u124 124),Z977,Z977⟩,⟨(R u108 Z1846 108),Z6068,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2857,Z6916,Z2857,Z2857⟩⟩,⟨⟨Z436,Z4952,Z436,Z436⟩,⟨Z1195,(R Z5516 u96 96),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6268,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3220 64),Z7093,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z629,(R Z5078 u84 84),Z629,Z629⟩,⟨Z1389,(R Z5635 u96 96),Z1389,Z1389⟩,⟨Z2404,Z6466,Z2404,Z2404⟩,⟨Z3505,(R (R Z7357 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7644,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z5236 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R (R Z5869 u117 117) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z6757,Z2668,Z2668⟩⟩,⟨⟨Z293,(R (R Z4463 u96 96) u124 124),Z293,Z293⟩,⟨Z1046,(R Z5416 u127 127),Z1046,Z1046⟩,⟨Z1893,Z6122,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6949,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,(R (R Z4987 u96 96) u117 117),Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5558 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨Z3320,(R (R Z7165 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5100 u84 84) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1415 u12 12),(R Z5661 u124 124),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2453 u127 127),Z6524,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3564,Z7437,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7707 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z908,Z5292,Z908,Z908⟩,⟨Z1757,Z5978,Z1757,Z1757⟩,⟨Z2684,Z6808,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z326 71),(R Z4648 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5435 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1955,Z6170,Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z6990,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5035 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1316,(R Z5588 u96 96),Z1316,Z1316⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6368,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3378,(R (R Z7222 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z704,(R (R Z5121 u84 84) u96 96),Z704,Z704⟩,⟨Z1495,(R (R Z5748 u117 117) u124 124),Z1495,Z1495⟩,⟨Z2560,Z6572,Z2560,Z2560⟩,⟨Z3620,Z7488,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4154 u84 84),Z7753,(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z5343 u96 96),Z940,Z940⟩,⟨Z1791,Z6018,Z1791,Z1791⟩,⟨Z2825,(R (R Z6858 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4908 u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R Z5484 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6212,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7054,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5056 u124 124) u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1368,(R Z5611 u96 96),Z1368,Z1368⟩,⟨Z2344,Z6410,Z2344,Z2344⟩,⟨Z3443,(R (R Z7278 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5161 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,Z5802,Z1564,Z1564⟩,⟨Z2613,Z6646,Z2613,Z2613⟩,⟨Z3712,Z7522,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,Z7595,(R u1 Z16 1)⟩,⟨Z799,(R Z5195 u96 96),Z799,Z799⟩,⟨(R u64 Z1624 64),(R (R Z5848 u117 117) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2656,Z6716,Z2656,Z2656⟩⟩,⟨⟨Z259,Z4340,(R (R Z7824 u40 40) u104 104),Z259⟩,⟨Z981,(R Z5399 u117 117),Z981,Z981⟩,⟨Z1854,(R (R Z6084 u40 40) u104 104),Z1854,Z1854⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6922,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R Z461 u12 12),Z4968,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1203,(R (R Z5520 u96 96) u127 127),Z1203,Z1203⟩,⟨Z2131,Z6284,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7117,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z644,(R Z5082 u84 84),Z644,Z644⟩,⟨Z1393,(R (R Z5641 u96 96) u124 124),Z1393,Z1393⟩,⟨Z2425,(R (R Z6476 u40 40) u104 104),Z2425,Z2425⟩,⟨Z3522,(R (R Z7378 u40 40) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7665,(R u65 Z33 65)⟩,⟨Z859,(R Z5241 u96 96),Z859,Z859⟩,⟨Z1723,Z5954,Z1723,Z1723⟩,⟨Z2672,(R (R Z6774 u40 40) u104 104),Z2672,Z2672⟩⟩,⟨⟨Z297,(R (R Z4468 u96 96) u127 127),Z297,Z297⟩,⟨(R Z1070 u87 87),Z5420,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1898,Z6132,Z1898,Z1898⟩,⟨(R u121 Z2949 121),Z6963,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4998 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),Z5563,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2217 108),(R (R Z6332 u40 40) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3324,Z7178,Z3324,Z3324⟩⟩,⟨⟨Z680,(R Z5107 u84 84),Z680,Z680⟩,⟨Z1461,Z5695,Z1461,Z1461⟩,⟨(R u108 Z2493 108),Z6534,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3570,Z7444,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3923 u96 96),Z7721,(R u65 Z67 65)⟩,⟨(R Z912 u84 84),(R Z5302 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1762,Z5986,Z1762,Z1762⟩,⟨Z2695,Z6819,Z2695,Z2695⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4686 u124 124),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1107,(R Z5440 u96 96),Z1107,Z1107⟩,⟨(R (R Z1971 u104 104) u118 118),Z6180,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7009,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5041 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1331,(R Z5595 u96 96),Z1331,Z1331⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6376,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3386,Z7238,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1499,Z5771,Z1499,Z1499⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6584 u40 40) u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3647,Z7494,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4182 u84 84) u124 124),(R (R Z7761 u40 40) u104 104),(R Z162 u12 12)⟩,⟨Z958,(R Z5347 u96 96),Z958,Z958⟩,⟨Z1805,Z6028,Z1805,Z1805⟩,⟨Z2830,(R (R Z6876 u40 40) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z389 1),(R Z4915 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5499 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6232,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7061,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z605,(R Z5064 u84 84),Z605,Z605⟩,⟨Z1374,(R (R Z5616 u96 96) u127 127),Z1374,Z1374⟩,⟨(R u126 Z2377 126),Z6428,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,Z7294,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5170 u84 84) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1577,(R Z5810 u127 127),Z1577,Z1577⟩,⟨Z2632,(R (R Z6656 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3718,Z7530,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3791,(R (R Z7613 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z5205,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5854,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,Z6732,Z2660,Z2660⟩⟩,⟨⟨Z270,Z4390,(R (R Z7835 u40 40) u104 104),Z270⟩,⟨Z986,Z5405,Z986,Z986⟩,⟨(R u108 Z1864 108),Z6104,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2911,Z6932,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z469 76),(R Z4978 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1224,Z5526,Z1224,Z1224⟩,⟨(R (R Z2161 u46 46) u58 58),Z6296,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7126,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z650,(R (R Z5086 u84 84) u124 124),Z650,Z650⟩,⟨Z1398,(R (R Z5645 u96 96) u124 124),Z1398,Z1398⟩,⟨Z2431,Z6490,Z2431,Z2431⟩,⟨Z3530,Z7409,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7681 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z879,(R Z5257 u127 127),Z879,Z879⟩,⟨Z1739,Z5962,Z1739,Z1739⟩,⟨Z2676,(R (R Z6788 u40 40) u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z314 7),Z4554,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5426,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1919,Z6144,Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z6974,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,(R Z5011 u127 127),Z519,Z519⟩,⟨(R u121 Z1280 121),Z5578,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2223 108),Z6348,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3352,Z7193,Z3352,Z3352⟩⟩,⟨⟨Z689,(R (R Z5113 u84 84) u124 124),Z689,Z689⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5701 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6544,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R (R Z7456 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R (R Z7736 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R Z916 u84 84),(R (R Z5312 u124 124) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1767,Z5994,Z1767,Z1767⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z6834 u40 40) u104 104),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4718 u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5453 u127 127),Z1114,Z1114⟩,⟨(R (R Z1976 u104 104) u118 118),Z6188,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3019 57),(R (R Z7022 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5046 u127 127),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1339,(R Z5600 u96 96),Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u61 61),Z6390,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,Z7247,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R Z5135 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),(R Z5781 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2590,(R (R Z6610 u40 40) u104 104),Z2590,Z2590⟩,⟨Z3668,Z7503,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4248 u124 124),(R (R Z7777 u40 40) u104 104),(R Z166 u12 12)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5351 u96 96) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1815,Z6040,Z1815,Z1815⟩,⟨Z2838,Z6891,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z418 65),Z4929,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R (R Z5504 u117 117) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6242,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7072,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z618,(R Z5068 u84 84),Z618,Z618⟩,⟨Z1378,(R (R Z5623 u96 96) u124 124),Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z6442,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R (R Z7302 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z773,(R Z5180 u84 84),Z773,Z773⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5816 u124 124) u127 127),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2640,(R (R Z6678 u40 40) u104 104),Z2640,Z2640⟩,⟨Z3735,Z7543,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7578,(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R (R Z5185 u84 84) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1611,(R (R Z5833 u117 117) u124 124),Z1611,Z1611⟩,⟨Z2646,(R (R Z6688 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4294,Z7806,(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,(R Z5380 u124 124),Z974,Z974⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,⟨Z2848,Z6909,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R Z5512 u96 96),Z1186,Z1186⟩,⟨(R u121 Z2117 121),Z6260,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),Z7084,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z625,(R (R Z5075 u84 84) u96 96),Z625,Z625⟩,⟨Z1386,(R (R Z5630 u96 96) u124 124),Z1386,Z1386⟩,⟨(R u126 Z2394 126),Z6460,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,Z7343,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,Z7636,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5221 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5866 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6741,Z2665,Z2665⟩⟩,⟨⟨Z289,(R Z4442 u96 96),Z289,Z289⟩,⟨Z1023,(R (R Z5413 u117 117) u124 124),Z1023,Z1023⟩,⟨Z1879,Z6116,Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R (R Z6941 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4984 u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1239 57),(R Z5550 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),Z6312,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,(R (R Z7153 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z657,(R Z5093 u84 84),Z657,Z657⟩,⟨Z1407,(R (R Z5650 u96 96) u124 124),Z1407,Z1407⟩,⟨(R Z2450 u127 127),Z6512,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3548,Z7433,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,Z7695,(R u1 Z43 1)⟩,⟨Z895,Z5279,Z895,Z895⟩,⟨Z1751,Z5972,Z1751,Z1751⟩,⟨Z2681,(R (R Z6801 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),Z4603,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5431 u96 96),Z1088,Z1088⟩,⟨Z1924,Z6160,Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z6983,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5028 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1312 u58 58),(R Z5585 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6360,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3373,Z7205,Z3373,Z3373⟩⟩,⟨⟨Z701,(R (R Z5118 u84 84) u96 96),Z701,Z701⟩,⟨Z1481,(R Z5723 u124 124),Z1481,Z1481⟩,⟨(R u121 Z2542 121),Z6560,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R (R Z7480 u40 40) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4123 u84 84),Z7746,(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5340 u96 96),Z928,Z928⟩,⟨Z1788,Z6008,Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),Z6846,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4732 u124 124) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u118 118),(R Z5479 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z6202,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z7042,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5053 u117 117) u127 127),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1349,(R Z5608 u96 96),Z1349,Z1349⟩,⟨Z2336,Z6404,Z2336,Z2336⟩,⟨Z3428,(R (R Z7260 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5155 u84 84) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1554,(R Z5792 u117 117),Z1554,Z1554⟩,⟨Z2610,(R (R Z6634 u40 40) u104 104),Z2610,Z2610⟩,⟨Z3707,Z7515,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7588,(R u1 Z12 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u64 Z1615 64),Z5840,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2651,Z6712,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4316,(R (R Z7818 u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z978,(R Z5389 u127 127),Z978,Z978⟩,⟨Z1848,Z6076,Z1848,Z1848⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6918,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4953 u96 96),Z440,Z440⟩,⟨Z1197,(R (R Z5517 u96 96) u117 117),Z1197,Z1197⟩,⟨(R u121 Z2125 121),Z6272,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3221 64),(R (R Z7102 u40 40) u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z632,(R Z5079 u84 84),Z632,Z632⟩,⟨Z1390,(R (R Z5636 u96 96) u124 124),Z1390,Z1390⟩,⟨Z2407,Z6468,Z2407,Z2407⟩,⟨Z3517,Z7359,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z7645,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z5237 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5870 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R (R Z6759 u40 40) u104 104),Z2669,Z2669⟩⟩,⟨⟨Z294,(R (R Z4464 u96 96) u124 124),Z294,Z294⟩,⟨Z1047,(R (R Z5417 u124 124) u127 127),Z1047,Z1047⟩,⟨Z1894,Z6124,Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6950,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z491,(R Z4988 u96 96),Z491,Z491⟩,⟨(R u121 Z1268 121),Z5559,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u44 44),Z6324,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,(R (R Z7166 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5101 u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),(R Z5670 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2454,Z6526,Z2454,Z2454⟩,⟨Z3566,(R (R Z7439 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7710,(R u65 Z64 65)⟩,⟨Z909,(R Z5299 u117 117),Z909,Z909⟩,⟨Z1759,Z5980,Z1759,Z1759⟩,⟨Z2685,Z6811,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z327 71),(R Z4666 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5436 u96 96),Z1103,Z1103⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6991,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),Z5036,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1322,(R Z5589 u96 96),Z1322,Z1322⟩,⟨(R u108 Z2279 108),Z6370,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨Z705,(R (R Z5122 u84 84) u96 96),Z705,Z705⟩,⟨Z1496,(R (R Z5752 u124 124) u127 127),Z1496,Z1496⟩,⟨Z2563,Z6576,Z2563,Z2563⟩,⟨Z3642,Z7490,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4162 u84 84),(R (R Z7754 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z941,(R Z5344 u96 96),Z941,Z941⟩,⟨Z1794,Z6020,Z1794,Z1794⟩,⟨Z2826,(R (R Z6864 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),(R Z4909 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5486 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R Z6214 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z7055,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5060 u84 84) u96 96),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1369,(R Z5612 u96 96),Z1369,Z1369⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨Z3445,(R (R Z7285 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R Z5162 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,(R Z5805 u124 124),Z1566,Z1566⟩,⟨Z2619,Z6648,Z2619,Z2619⟩,⟨Z3713,Z7524,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,Z7596,(R u1 Z17 1)⟩,⟨(R u76 Z802 76),Z5199,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u64 Z1625 64),(R (R Z5849 u117 117) u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2657,Z6717,Z2657,Z2657⟩⟩,⟨⟨Z267,(R Z4356 u117 117),(R (R Z7825 u40 40) u104 104),Z267⟩,⟨Z982,Z5400,Z982,Z982⟩,⟨(R u108 Z1858 108),Z6092,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2878,Z6923,Z2878,Z2878⟩⟩,⟨⟨(R Z462 u12 12),Z4971,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1205,Z5523,Z1205,Z1205⟩,⟨Z2136,Z6288,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7118,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z646,(R Z5083 u84 84),Z646,Z646⟩,⟨Z1394,(R (R Z5642 u96 96) u127 127),Z1394,Z1394⟩,⟨Z2427,Z6484,Z2427,Z2427⟩,⟨Z3524,(R (R Z7390 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R (R Z7668 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z864,(R Z5242 u96 96),Z864,Z864⟩,⟨Z1724,Z5956,Z1724,Z1724⟩,⟨Z2673,Z6783,Z2673,Z2673⟩⟩,⟨⟨Z298,(R Z4506 u124 124),Z298,Z298⟩,⟨(R (R Z1072 u87 87) u117 117),Z5422,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1899,Z6134,Z1899,Z1899⟩,⟨(R u121 Z2950 121),(R (R Z6966 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4999,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5565 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2220 108),Z6340,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3326,Z7179,Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z5108 u84 84),Z683,Z683⟩,⟨Z1464,(R Z5696 u124 124),Z1464,Z1464⟩,⟨(R (R Z2504 u104 104) u128 128),Z6536,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3581,(R (R Z7448 u40 40) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R (R Z7725 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z913 u84 84),(R Z5306 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,Z5988,Z1763,Z1763⟩,⟨Z2698,(R (R Z6824 u40 40) u104 104),Z2698,Z2698⟩⟩,⟨⟨Z334,(R Z4688 u124 124),Z334,Z334⟩,⟨Z1108,(R (R Z5441 u96 96) u124 124),Z1108,Z1108⟩,⟨(R (R Z1973 u104 104) u118 118),Z6182,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7011 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5043 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1336,(R (R Z5596 u96 96) u124 124),Z1336,Z1336⟩,⟨(R (R u108 Z2289 108) u124 124),Z6380,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3388,Z7239,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1533 126),(R Z5772 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6592,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,(R (R Z7496 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4184 u84 84) u124 124),(R (R Z7762 u40 40) u104 104),(R Z163 u12 12)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5348 u96 96) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1808,Z6032,Z1808,Z1808⟩,⟨Z2833,(R (R Z6877 u40 40) u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4919 u84 84) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z5501 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6234,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3089 64),(R (R Z7063 u40 40) u104 104),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z606,(R Z5065 u84 84),Z606,Z606⟩,⟨Z1375,(R Z5617 u96 96),Z1375,Z1375⟩,⟨(R u126 Z2380 126),(R (R Z6430 u40 40) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7297,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),(R Z5172 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1578,(R (R Z5812 u117 117) u124 124),Z1578,Z1578⟩,⟨Z2634,Z6664,Z2634,Z2634⟩,⟨Z3721,(R (R Z7534 u40 40) u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,Z7615,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5206 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z5855 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,Z6733,Z2661,Z2661⟩⟩,⟨⟨Z271,Z4392,Z271,Z271⟩,⟨Z987,(R Z5406 u124 124),Z987,Z987⟩,⟨(R Z1867 u104 104),Z6108,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6933,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z472,(R Z4979 u96 96),Z472,Z472⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5530 u124 124),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6300,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7127,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z651,(R (R Z5087 u84 84) u127 127),Z651,Z651⟩,⟨Z1399,(R (R Z5646 u96 96) u127 127),Z1399,Z1399⟩,⟨Z2438,Z6492,Z2438,Z2438⟩,⟨Z3531,Z7414,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7690,(R u1 Z38 1)⟩,⟨Z882,(R Z5264 u117 117),Z882,Z882⟩,⟨Z1741,Z5964,Z1741,Z1741⟩,⟨Z2677,Z6793,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z316 7),Z4566,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5427 u117 117),Z1076,Z1076⟩,⟨(R Z1920 u117 117),Z6148,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),Z6975,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z520 76),Z5018,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1288,(R Z5580 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2224 108),Z6350,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3353,Z7195,Z3353,Z3353⟩⟩,⟨⟨Z692,(R (R Z5114 u84 84) u127 127),Z692,Z692⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5703 u117 117) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z6548,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,Z7459,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z4086,Z7739,Z88⟩,⟨Z917,(R Z5314 u96 96),Z917,Z917⟩,⟨Z1770,Z5996,Z1770,Z1770⟩,⟨(R (R Z2717 u84 84) u124 124),Z6837,(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4722 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1116,Z5459,Z1116,Z1116⟩,⟨Z1977,Z6192,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R (R Z7028 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5047 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1340,(R Z5602 u96 96),Z1340,Z1340⟩,⟨(R (R Z2318 u46 46) u61 61),Z6392,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,(R (R Z7252 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5136 u84 84) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),(R (R Z5784 u117 117) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2596,(R (R Z6612 u40 40) u104 104),Z2596,Z2596⟩,⟨Z3671,Z7504,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4264 u96 96),(R (R Z7789 u40 40) u104 104),(R u76 Z185 76)⟩,⟨(R Z969 u87 87),(R Z5361 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1816,Z6042,Z1816,Z1816⟩,⟨Z2839,Z6892,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z421 65),Z4931,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z7073,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z620,(R (R Z5069 u84 84) u117 117),Z620,Z620⟩,⟨Z1379,(R (R Z5624 u96 96) u127 127),Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6448,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z7310,Z3471,Z3471⟩⟩,⟨⟨Z774,(R (R Z5181 u84 84) u124 124),Z774,Z774⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5828 u117 117),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2642,(R (R Z6680 u40 40) u104 104),Z2642,Z2642⟩,⟨Z3737,(R (R Z7547 u40 40) u104 104),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7581,(R u1 Z7 1)⟩,⟨(R Z784 u12 12),(R (R Z5186 u84 84) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1612,(R (R Z5834 u117 117) u127 127),Z1612,Z1612⟩,⟨Z2647,Z6704,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4298 u117 117),(R (R Z7809 u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z975,(R Z5381 u127 127),Z975,Z975⟩,⟨Z1828,Z6060,Z1828,Z1828⟩,⟨Z2849,(R (R Z6912 u40 40) u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z430 65),(R Z4950 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1187,(R Z5513 u96 96),Z1187,Z1187⟩,⟨(R u121 Z2119 121),Z6262,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7085,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z626,(R Z5076 u84 84),Z626,Z626⟩,⟨Z1387,(R (R Z5631 u96 96) u127 127),Z1387,Z1387⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨Z3501,Z7353,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,(R (R Z7638 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z5222 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z5867 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R (R Z6743 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z291,(R Z4448 u96 96),Z291,Z291⟩,⟨Z1032,(R (R Z5414 u117 117) u127 127),Z1032,Z1032⟩,⟨Z1885,Z6118,Z1885,Z1885⟩,⟨(R u57 Z2940 57),Z6944,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4985 u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1242 57),Z5551,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6316,Z2187,Z2187⟩,⟨Z3318,(R (R Z7158 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z663,(R Z5094 u84 84),Z663,Z663⟩,⟨Z1409,(R (R Z5651 u96 96) u127 127),Z1409,Z1409⟩,⟨(R Z2451 u127 127),(R (R Z6514 u40 40) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3550,Z7434,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7698,(R u1 Z44 1)⟩,⟨Z897,(R Z5284 u127 127),Z897,Z897⟩,⟨Z1754,Z5974,Z1754,Z1754⟩,⟨Z2682,Z6804,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z322 71),Z4630,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5432 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,Z6166,Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6985,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z538,Z5031,Z538,Z538⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5586 u124 124) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2273 108),Z6362,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3375,Z7206,Z3375,Z3375⟩⟩,⟨⟨Z702,(R (R Z5119 u84 84) u96 96),Z702,Z702⟩,⟨Z1487,(R Z5730 u124 124),Z1487,Z1487⟩,⟨(R u121 Z2547 121),Z6562,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R (R Z7481 u40 40) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4128 u84 84),(R (R Z7749 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z5341 u96 96),Z935,Z935⟩,⟨Z1789,(R (R Z6010 u40 40) u104 104),Z1789,Z1789⟩,⟨(R (R Z2743 u54 54) u61 61),Z6847,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4904 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u118 118),(R Z5480 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),Z6204,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R (R Z7048 u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5054 u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1355,(R Z5609 u96 96),Z1355,Z1355⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3430,(R (R Z7267 u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5156 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1557,(R Z5794 u124 124),Z1557,Z1557⟩,⟨(R Z2611 u118 118),(R (R Z6636 u40 40) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3708,(R (R Z7517 u40 40) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z7590,(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R Z5190 u84 84) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u64 Z1616 64),(R Z5842 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2652,Z6713,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4319 u96 96),Z7821,(R u71 (R u65 Z233 65) 71)⟩,⟨Z979,(R Z5395 u124 124),Z979,Z979⟩,⟨(R u108 Z1852 108),Z6080,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6919,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z450,(R Z4964 u124 124),Z450,Z450⟩,⟨Z1199,(R Z5518 u96 96),Z1199,Z1199⟩,⟨(R u121 Z2126 121),(R (R Z6274 u40 40) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7107,Z3231,Z3231⟩⟩,⟨⟨Z635,(R Z5080 u84 84),Z635,Z635⟩,⟨Z1391,(R (R Z5637 u96 96) u127 127),Z1391,Z1391⟩,⟨Z2412,Z6472,Z2412,Z2412⟩,⟨Z3519,Z7360,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7647 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z5238 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2670,Z6764,Z2670,Z2670⟩⟩,⟨⟨Z295,(R (R Z4466 u96 96) u127 127),Z295,Z295⟩,⟨Z1049,(R Z5418 u96 96),Z1049,Z1049⟩,⟨Z1895,Z6128,Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R (R Z4989 u96 96) u124 124),Z493,Z493⟩,⟨(R u121 Z1270 121),Z5561,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),Z6328,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3322,Z7173,Z3322,Z3322⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5102 u84 84) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5685 u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u108 Z2481 108),Z6528,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3568,Z7442,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3903 u84 84),(R (R Z7713 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z910,Z5300,Z910,Z910⟩,⟨Z1760,Z5982,Z1760,Z1760⟩,⟨Z2686,(R (R Z6813 u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z329 71),(R Z4670 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1104,(R Z5438 u96 96),Z1104,Z1104⟩,⟨Z1959,Z6174,Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R (R Z6996 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),Z5039,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1325,(R Z5592 u96 96),Z1325,Z1325⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6372,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3384,(R (R Z7233 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1497,(R Z5759 u124 124),Z1497,Z1497⟩,⟨Z2576,Z6580,Z2576,Z2576⟩,⟨Z3644,Z7491,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,(R Z4168 u84 84),Z7757,Z141⟩,⟨Z942,(R Z5345 u96 96),Z942,Z942⟩,⟨Z1796,Z6022,Z1796,Z1796⟩,⟨Z2827,(R (R Z6869 u40 40) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R Z386 u104 104),(R Z4911 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1137 7),(R Z5487 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R (R Z6216 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7058,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5061 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1372,(R Z5614 u96 96),Z1372,Z1372⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,⟨Z3446,(R (R Z7286 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5163 u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1568,(R Z5806 u127 127),Z1568,Z1568⟩,⟨Z2620,Z6652,Z2620,Z2620⟩,⟨Z3715,(R (R Z7526 u40 40) u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,Z7605,(R u1 Z18 1)⟩,⟨(R Z808 u96 96),Z5201,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1659,(R Z5851 u127 127),Z1659,Z1659⟩,⟨Z2658,Z6721,Z2658,Z2658⟩⟩,⟨⟨Z268,(R Z4371 u96 96),(R (R Z7826 u40 40) u104 104),Z268⟩,⟨Z984,(R Z5401 u124 124),Z984,Z984⟩,⟨(R u108 Z1859 108),Z6096,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2885,Z6925,Z2885,Z2885⟩⟩,⟨⟨(R Z464 u12 12),Z4973,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1206,Z5524,Z1206,Z1206⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6292,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7119,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z647,(R (R Z5084 u84 84) u117 117),Z647,Z647⟩,⟨Z1395,(R (R Z5643 u96 96) u117 117),Z1395,Z1395⟩,⟨Z2428,Z6486,Z2428,Z2428⟩,⟨Z3525,Z7401,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3840,Z7672,Z35⟩,⟨Z875,(R (R Z5245 u96 96) u124 124),Z875,Z875⟩,⟨Z1726,Z5958,Z1726,Z1726⟩,⟨Z2674,Z6784,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),(R Z4510 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5423,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1902,Z6136,Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z6971,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5000 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5571 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),Z6342,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3341,Z7191,Z3341,Z3341⟩⟩,⟨⟨Z684,(R Z5110 u84 84),Z684,Z684⟩,⟨(R (R Z1469 u30 30) u61 61),Z5699,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z6538,Z2507,Z2507⟩,⟨Z3589,Z7451,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R (R Z7726 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z914 u84 84),(R (R Z5308 u117 117) u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1764,Z5990,Z1764,Z1764⟩,⟨Z2704,Z6829,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z335 7),(R Z4702 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1110,(R (R Z5442 u96 96) u127 127),Z1110,Z1110⟩,⟨(R (R Z1974 u104 104) u118 118),Z6184,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7017 u40 40) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z5044,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1337,(R (R Z5597 u96 96) u127 127),Z1337,Z1337⟩,⟨Z2295,(R (R Z6382 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3412,(R (R Z7243 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R Z5132 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),(R Z5773 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6596,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3663,Z7499,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4186 u84 84) u127 127),Z7768,Z164⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5349 u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1813,Z6036,Z1813,Z1813⟩,⟨Z2836,Z6887,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4921,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R Z5502 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u104 104),Z6236,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7068,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z609,(R Z5066 u84 84),Z609,Z609⟩,⟨Z1376,(R Z5619 u96 96),Z1376,Z1376⟩,⟨(R u126 Z2382 126),(R (R Z6432 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z7298,Z3458,Z3458⟩⟩,⟨⟨Z754,(R (R Z5176 u84 84) u124 124),Z754,Z754⟩,⟨Z1579,(R (R Z5813 u117 117) u127 127),Z1579,Z1579⟩,⟨Z2635,Z6668,Z2635,Z2635⟩,⟨Z3722,Z7540,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R (R Z7625 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5207 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5860 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z6734,Z2662,Z2662⟩⟩,⟨⟨Z272,(R Z4408 u117 117),Z272,Z272⟩,⟨Z988,(R Z5407 u127 127),Z988,Z988⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R (R Z2926 u118 118) u128 128),Z6936,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z476,(R Z4980 u96 96),Z476,Z476⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5531 u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2164 108),Z6304,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7132 u40 40) u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z652,(R Z5088 u84 84),Z652,Z652⟩,⟨Z1401,(R (R Z5647 u96 96) u117 117),Z1401,Z1401⟩,⟨Z2440,Z6496,Z2440,Z2440⟩,⟨Z3534,(R (R Z7418 u40 40) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7691,(R u1 Z39 1)⟩,⟨Z885,(R Z5267 u127 127),Z885,Z885⟩,⟨Z1744,Z5966,Z1744,Z1744⟩,⟨Z2678,Z6795,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z317 7),Z4570,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5428,Z1077,Z1077⟩,⟨(R Z1921 u117 117),(R (R Z6150 u40 40) u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5019 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1302,(R Z5581 u117 117),Z1302,Z1302⟩,⟨Z2230,Z6352,Z2230,Z2230⟩,⟨Z3355,(R (R Z7197 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z695,(R (R Z5115 u84 84) u96 96),Z695,Z695⟩,⟨Z1476,(R Z5705 u124 124),Z1476,Z1476⟩,⟨(R u57 Z2518 57),(R (R Z6550 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z7461,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,Z7742,(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,(R Z5325 u124 124),Z919,Z919⟩,⟨Z1771,Z6002,Z1771,Z1771⟩,⟨(R (R Z2718 u84 84) u124 124),Z6839,(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4726 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1119,(R Z5462 u124 124),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6194,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z7029 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5048,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1341,(R Z5603 u96 96),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6394,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7254,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5137 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),(R (R Z5785 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2602,Z6618,Z2602,Z2602⟩,⟨Z3674,Z7510,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4274,Z7797,(R Z190 u84 84)⟩,⟨Z971,(R Z5362 u127 127),Z971,Z971⟩,⟨Z1817,Z6044,Z1817,Z1817⟩,⟨Z2840,Z6894,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z422 65),(R Z4935 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z5507 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z7075,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z621,(R (R Z5071 u84 84) u124 124),Z621,Z621⟩,⟨Z1381,(R Z5627 u96 96),Z1381,Z1381⟩,⟨(R u126 Z2390 126),Z6452,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R (R Z7315 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5182 u84 84) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5829,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2643,(R (R Z6682 u40 40) u104 104),Z2643,Z2643⟩,⟨Z3738,Z7549,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R (R Z7583 u40 40) u104 104),(R u1 Z10 1)⟩,⟨(R u76 Z785 76),(R (R Z5187 u84 84) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u64 Z1613 64),(R Z5836 u127 127),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2648,Z6708,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4308 u124 124),(R (R Z7810 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,Z5384,Z976,Z976⟩,⟨Z1834,Z6062,Z1834,Z1834⟩,⟨Z2850,Z6915,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z431 65),(R Z4951 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1193,(R Z5514 u96 96),Z1193,Z1193⟩,⟨(R u121 Z2121 121),Z6264,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3219 64),(R (R Z7090 u40 40) u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z628,(R Z5077 u84 84),Z628,Z628⟩,⟨Z1388,(R (R Z5634 u96 96) u117 117),Z1388,Z1388⟩,⟨Z2402,Z6464,Z2402,Z2402⟩,⟨Z3503,Z7354,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,Z7641,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5227,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R Z5868 u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6754,Z2667,Z2667⟩⟩,⟨⟨Z292,(R (R Z4462 u96 96) u124 124),Z292,Z292⟩,⟨Z1044,(R Z5415 u124 124),Z1044,Z1044⟩,⟨Z1888,Z6120,Z1888,Z1888⟩,⟨(R u57 Z2941 57),Z6946,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z485,(R Z4986 u96 96),Z485,Z485⟩,⟨(R u57 Z1248 57),(R Z5557 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6320,Z2189,Z2189⟩,⟨Z3319,(R (R Z7164 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5097 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1412,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1412,Z1412⟩,⟨(R Z2452 u127 127),(R (R Z6516 u40 40) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3563,Z7435,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7705,(R u65 Z62 65)⟩,⟨Z899,(R Z5288 u117 117),Z899,Z899⟩,⟨Z1755,Z5976,Z1755,Z1755⟩,⟨Z2683,Z6807,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z324 71),(R Z4646 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5434 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6168,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R (R Z6987 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z545,(R Z5034 u124 124),Z545,Z545⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5587 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6364,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3376,(R (R Z7210 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z703,(R (R Z5120 u84 84) u96 96),Z703,Z703⟩,⟨Z1490,(R Z5741 u124 124),Z1490,Z1490⟩,⟨(R u121 Z2548 121),Z6564,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R (R Z7482 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4140 u84 84) u96 96),Z7752,(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,(R Z5342 u96 96),Z938,Z938⟩,⟨Z1790,(R (R Z6012 u40 40) u104 104),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6851 u40 40) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4905 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1128 u118 118),Z5483,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z6208,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z7052,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5055 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1358,(R Z5610 u96 96),Z1358,Z1358⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨Z3441,(R (R Z7273 u40 40) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R Z5157 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1560,(R Z5795 u127 127),Z1560,Z1560⟩,⟨(R Z2612 u118 118),Z6644,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3710,Z7520,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R (R Z7592 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1623,(R Z5847 u117 117),Z1623,Z1623⟩,⟨Z2655,Z6715,Z2655,Z2655⟩⟩,⟨⟨Z247,Z4328,Z7822,Z247⟩,⟨Z980,Z5397,Z980,Z980⟩,⟨(R u108 Z1853 108),(R (R Z6082 u40 40) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6920,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z459,(R Z4965 u127 127),Z459,Z459⟩,⟨Z1200,(R (R Z5519 u96 96) u124 124),Z1200,Z1200⟩,⟨(R u121 Z2128 121),(R (R Z6276 u40 40) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7113 u40 40) u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z641,(R Z5081 u84 84),Z641,Z641⟩,⟨Z1392,(R Z5640 u96 96),Z1392,Z1392⟩,⟨Z2413,(R (R Z6474 u40 40) u104 104),Z2413,Z2413⟩,⟨Z3521,(R (R Z7372 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7650,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5239 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R (R Z5872 u124 124) u127 127),Z1712,Z1712⟩,⟨Z2671,Z6769,Z2671,Z2671⟩⟩,⟨⟨Z296,(R (R Z4467 u96 96) u127 127),Z296,Z296⟩,⟨Z1054,Z5419,Z1054,Z1054⟩,⟨Z1897,Z6130,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6958,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z509,(R (R Z4990 u96 96) u127 127),Z509,Z509⟩,⟨(R u121 Z1271 121),(R Z5562 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),(R (R Z6330 u40 40) u104 104),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3323,Z7174,Z3323,Z3323⟩⟩,⟨⟨Z679,(R Z5105 u84 84),Z679,Z679⟩,⟨Z1447,Z5693,Z1447,Z1447⟩,⟨(R u108 Z2487 108),Z6532,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3569,Z7443,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R (R Z7718 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R Z911 u84 84),(R Z5301 u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1761,Z5984,Z1761,Z1761⟩,⟨Z2693,Z6816,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z331 71),(R Z4672 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R (R Z5439 u96 96) u117 117),Z1105,Z1105⟩,⟨Z1968,Z6176,Z1968,Z1968⟩,⟨(R u121 Z2964 121),Z6999,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5040 u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1328,(R Z5593 u96 96),Z1328,Z1328⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6374,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3385,Z7237,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5124 u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1498,(R Z5766 u124 124),Z1498,Z1498⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6582 u40 40) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3645,Z7492,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,(R Z4170 u84 84),(R (R Z7760 u40 40) u104 104),Z160⟩,⟨Z943,(R Z5346 u96 96),Z943,Z943⟩,⟨Z1797,Z6024,Z1797,Z1797⟩,⟨Z2828,(R (R Z6875 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z387,(R Z4914 u84 84),Z387,Z387⟩,⟨(R u7 Z1139 7),(R Z5492 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z6224,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),Z7059,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R Z5063 u84 84),Z599,Z599⟩,⟨Z1373,(R (R Z5615 u96 96) u124 124),Z1373,Z1373⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,⟨Z3447,Z7293,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5164 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5809 u124 124),Z1574,Z1574⟩,⟨Z2623,(R (R Z6654 u40 40) u104 104),Z2623,Z2623⟩,⟨Z3716,Z7529,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R (R Z7607 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z811,(R Z5204 u117 117),Z811,Z811⟩,⟨(R u1 Z1663 1),(R (R Z5852 u124 124) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R (R Z6726 u40 40) u104 104),Z2659,Z2659⟩⟩,⟨⟨Z269,Z4380,(R (R Z7834 u40 40) u104 104),Z269⟩,⟨Z985,(R Z5402 u127 127),Z985,Z985⟩,⟨Z1860,Z6100,Z1860,Z1860⟩,⟨(R u64 Z2887 64),(R (R Z6927 u40 40) u104 104),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4975 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1207,Z5525,Z1207,Z1207⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6294,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7123 u40 40) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z649,(R Z5085 u84 84),Z649,Z649⟩,⟨Z1396,(R Z5644 u96 96),Z1396,Z1396⟩,⟨Z2429,Z6488,Z2429,Z2429⟩,⟨Z3527,(R (R Z7406 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7680 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z877,(R (R Z5246 u96 96) u127 127),Z877,Z877⟩,⟨Z1729,Z5960,Z1729,Z1729⟩,⟨Z2675,Z6786,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z309 7),(R Z4546 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1074 u117 117),Z5424,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1908,Z6138,Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z6973,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5010 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5577 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2222 108),Z6344,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,Z7192,Z3351,Z3351⟩⟩,⟨⟨Z686,(R Z5112 u84 84),Z686,Z686⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5700 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6542,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7454,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4070 u96 96),Z7732,(R u65 Z70 65)⟩,⟨Z915,(R Z5310 u124 124),Z915,Z915⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u124 124),Z6832,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4716 u117 117) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1113,(R Z5452 u124 124),Z1113,Z1113⟩,⟨(R Z1975 u118 118),Z6186,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,Z7020,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5045 u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1338,(R Z5598 u96 96),Z1338,Z1338⟩,⟨Z2310,(R (R Z6384 u40 40) u104 104),Z2310,Z2310⟩,⟨Z3413,Z7246,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),(R Z5133 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1536 126),(R Z5777 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2589,Z6600,Z2589,Z2589⟩,⟨Z3666,Z7502,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4201 u96 96),(R (R Z7771 u40 40) u104 104),(R Z165 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5350 u96 96) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1814,Z6038,Z1814,Z1814⟩,⟨Z2837,Z6888,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z415 65),(R Z4924 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5503 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6240,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7069,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z615,(R Z5067 u84 84),Z615,Z615⟩,⟨Z1377,(R Z5622 u96 96),Z1377,Z1377⟩,⟨(R u126 Z2384 126),Z6440,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z7300,Z3469,Z3469⟩⟩,⟨⟨Z758,(R Z5178 u84 84),Z758,Z758⟩,⟨Z1591,(R Z5815 u127 127),Z1591,Z1591⟩,⟨Z2637,Z6672,Z2637,Z2637⟩,⟨Z3733,(R (R Z7541 u40 40) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,Z7633,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z5208,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5862 u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6737,Z2663,Z2663⟩⟩,⟨⟨Z286,(R Z4416 u124 124),Z286,Z286⟩,⟨Z989,(R Z5410 u124 124),Z989,Z989⟩,⟨Z1876,Z6112,Z1876,Z1876⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6937,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4982 u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5534,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2171,Z6308,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7135,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z653,(R (R Z5089 u84 84) u96 96),Z653,Z653⟩,⟨Z1403,(R (R (R Z5648 u96 96) u117 117) u124 124),Z1403,Z1403⟩,⟨(R Z2448 u127 127),Z6500,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3545,Z7423,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R (R Z7692 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z887,(R Z5275 u124 124),Z887,Z887⟩,⟨Z1746,Z5968,Z1746,Z1746⟩,⟨Z2679,Z6796,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z318 71),(R Z4574 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5429 u124 124),Z1079,Z1079⟩,⟨(R Z1922 u117 117),(R (R Z6152 u40 40) u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),Z6980,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5020 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5582 u117 117) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2233,Z6356,Z2233,Z2233⟩,⟨Z3357,Z7201,Z3357,Z3357⟩⟩,⟨⟨Z699,(R (R Z5116 u84 84) u96 96),Z699,Z699⟩,⟨Z1478,(R (R Z5707 u124 124) u127 127),Z1478,Z1478⟩,⟨(R u121 Z2535 121),(R (R Z6552 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R (R Z7463 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4114 u124 124),(R (R Z7743 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,Z5333,Z922,Z922⟩,⟨Z1773,Z6004,Z1773,Z1773⟩,⟨Z2735,Z6841,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4730 u124 124) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),(R Z5463 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z6196,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R (R Z7030 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5050 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1346,(R (R Z5606 u96 96) u124 124),Z1346,Z1346⟩,⟨Z2332,Z6396,Z2332,Z2332⟩,⟨Z3425,Z7255,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5146 u84 84) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1547 u96 96),(R Z5787 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2607 u118 118),Z6620,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3675,Z7512,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4278,(R (R Z7798 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z972,(R Z5371 u124 124),Z972,Z972⟩,⟨Z1818,Z6048,Z1818,Z1818⟩,⟨Z2842,(R (R Z6896 u40 40) u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),(R Z4936 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1183,(R (R Z5508 u124 124) u127 127),Z1183,Z1183⟩,⟨(R u121 Z2112 121),Z6252,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),(R (R Z7077 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z623,(R (R Z5072 u84 84) u127 127),Z623,Z623⟩,⟨Z1384,(R (R Z5628 u96 96) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6454,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,Z7318,Z3488,Z3488⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5183 u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5830 u124 124),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2644,(R (R Z6684 u40 40) u104 104),Z2644,Z2644⟩,⟨Z3739,(R (R Z7559 u40 40) u104 104),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34305 ok34305)
