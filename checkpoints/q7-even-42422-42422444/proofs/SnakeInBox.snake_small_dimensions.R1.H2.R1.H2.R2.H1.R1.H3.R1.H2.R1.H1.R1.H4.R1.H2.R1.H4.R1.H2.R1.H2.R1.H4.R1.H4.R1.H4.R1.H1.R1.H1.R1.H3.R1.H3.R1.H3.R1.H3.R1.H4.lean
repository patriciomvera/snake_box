import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s38185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 891813892027105312) (lf 90117)) (node (lf 11879637157) (lf 136354072854648) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575462789314) (lf 136354072559674) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175194289) (lf 1103503964563554326) (lf 16175194289) (lf 16175194289))) (node (node (lf 95118293049477) (lf 1053952271081603079) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 9371846803936382615596) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 117661166649416) (lf 14698602707) (lf 14698602707)) (node (lf 2056411) (lf 1130496976098770982) (lf 2056411) (lf 2056411))) (node (node (lf 100615582834835) (lf 1026904284635545624) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 9371810779537410097204) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321377) (lf 8855464093750886432854) (lf 15101321377) (lf 15101321377)) (node (lf 3162383) (lf 1103496271069052996) (lf 3162383) (lf 3162383))) (node (node (lf 158331889188880) (lf 119858848301108) (lf 158331889188880) (lf 158331889188880)) (node (lf 175926223028256) (lf 139650191573046) (lf 175926223028256) (lf 175926223028256)) (node (lf 2040049) (lf 1130500272620437512) (lf 2040049) (lf 2040049)) (node (lf 3277119) (lf 7674512144379207122956) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8781505953182282924068) (lf 1597587)) (node (lf 12416589961) (lf 1144046257217454192) (lf 12416589961) (lf 12416589961)) (node (lf 1646791) (lf 1080992560946430010) (lf 1646791) (lf 1646791)) (node (lf 2007267) (lf 1130514567479771162) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 1080992560946429963) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 1080983768879988780) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 9150611991234194735176) (lf 14430134423) (lf 14430134423)) (node (lf 1720444884026638398) (lf 1130500274902138922) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84122774184073) (lf 14630977560) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 1026940573888315444) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 1144040763820064870) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 1130534361910591562) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 1053942378832674870) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 8486529194683838267446) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234301610) (lf 1103464381473275916) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457353) (lf 7231979437793722482700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 819749693805658119) (lf 828759099868315690) (lf 11074084997)) (node (lf 128654404575394) (lf 8486322023603420708908) (lf 128654404575394) (lf 128654404575394)) (node (lf 15705137346) (lf 136352327729216) (lf 15705137346) (lf 15705137346)) (node (lf 2007221) (lf 1130511269347491872) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 1116978479696379928) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 9150638997438796218412) (lf 12148170915) (lf 12148170915)) (node (lf 16711950489) (lf 15436824678) (lf 16711950489) (lf 16711950489)) (node (lf 17248952513) (lf 1103492971191943216) (lf 17248952513) (lf 17248952513))) (node (node (lf 155032951603210) (lf 1053962169773539352) (lf 155032951603210) (lf 155032951603210)) (node (lf 1414162721943142426) (lf 963870381587251254) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906676901) (lf 9371981942711529554020) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 828750301493461000) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 963875883843240000) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 963875879145439290) (lf 1613893) (lf 1613893)) (node (lf 62129856897103) (lf 1103469879568367636) (lf 62129856897103) (lf 62129856897103)) (node (lf 3539285) (lf 828759098391920660) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 1026920777309929483) (lf 891820490707484740) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 1144008871808286764) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843385361) (lf 1144037463540351040) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114783959) (lf 1130500274499485732) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339626117) (lf 8855247886883911794712) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 900818886352912436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 192422991355982) (lf 128658296356966) (lf 192422991355982) (lf 192422991355982)) (node (lf 3482023) (lf 138002669437008) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 900814493943660588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 34638576148527) (lf 8633941017687197483062) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577781959) (lf 1103458883646619656) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 1071957875511640072) (lf 3375413) (lf 3375413))) (node (node (lf 15369281669) (lf 1835164) (lf 15369281669) (lf 15369281669)) (node (lf 56629748359235) (lf 1835066) (lf 56629748359235) (lf 56629748359235)) (node (lf 140203773485287) (lf 1130493676490096662) (lf 140203773485287) (lf 140203773485287)) (node (lf 3408231) (lf 882806692101259286) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 7231979448788838760480) (lf 286727)) (node (lf 12416589991) (lf 131956428996720) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 131956428636218) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248952529) (lf 1130491477735243802) (lf 17248952529) (lf 17248952529))) (node (node (lf 11544002701) (lf 1835015) (lf 11544002701) (lf 11544002701)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 126457259802696) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 138001058676774) (lf 2105589) (lf 2105589))) (node (node (lf 118209782145171) (lf 1143997876692008984) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8486403092794760036404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101206689) (lf 9150666042126304673878) (lf 15101206689) (lf 15101206689)) (node (lf 3293455) (lf 1130534361507938372) (lf 3293455) (lf 3293455))) (node (node (lf 12953329821) (lf 1080962877085319220) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389089) (lf 8855401025763917086774) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925227) (lf 1130507969201946632) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 6272568601973985820684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3506559) (lf 855785095410728998) (lf 872488965)) (node (lf 828759099600830600) (lf 7379508371979579588652) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455598217) (lf 1144050653250650170) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 1103472079396962336) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 810733705034629144) (lf 5436219409) (lf 5436219409)) (node (lf 131954281685164) (lf 1080987067414872108) (lf 131954281685164) (lf 131954281685164)) (node (lf 16577650887) (lf 8855491107652069310536) (lf 16577650887) (lf 16577650887)) (node (lf 9445881521099734106302) (lf 1130512369530224682) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893321) (lf 128653061865496) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 1117012566435889204) (lf 12416622745) (lf 12416622745)) (node (lf 15772442819) (lf 1117024663613931632) (lf 15772442819) (lf 15772442819)) (node (lf 3178785) (lf 1103512765488545886) (lf 3178785) (lf 3178785))) (node (node (lf 3422904355) (lf 109961632350266) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 9371972910223507357750) (lf 5033746499) (lf 5033746499)) (node (lf 15906726117) (lf 1103472078054785036) (lf 15906726117) (lf 15906726117)) (node (lf 3244363) (lf 828747003763834900) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 123156845395975) (lf 8781505956480817807402) (lf 13221601413)) (node (lf 26941055131661) (lf 9371765739143089799212) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8634040102376557953088) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 1130514567882424352) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 7379472332187444281368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 9372062976718496792620) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136354475983000) (lf 17047437438) (lf 136354475983000) (lf 136354475983000)) (node (lf 3187075) (lf 1103503966308384816) (lf 3187075) (lf 3187075))) (node (node (lf 119857237680274) (lf 8634103130781108699160) (lf 119857237680274) (lf 119857237680274)) (node (lf 12953559197) (lf 1035927976698921014) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365607) (lf 9150666049822886068324) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195179) (lf 828752500516749320) (lf 3195179) (lf 3195179))) (node (node (lf 10773348923200854310916) (lf 1080969474155085888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6778593349) (lf 1035933474257109050) (lf 6778593349) (lf 6778593349)) (node (lf 69826438324327) (lf 1130494775867523092) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244383) (lf 936849887495585812) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10268778629) (lf 105557411708935) (lf 936857586492899398) (lf 10268778629)) (node (lf 6936768500368374268044) (lf 1008911881190506540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 9150611986836148224064) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577650871) (lf 1130507971080994852) (lf 16577650871) (lf 16577650871))) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 1026919677798334516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202833862875) (lf 131957099724906) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178761) (lf 138004682702958) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 1026915283510263852) (lf 1564833) (lf 1564833)) (node (lf 11732417495893935570990) (lf 109963377180726) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9076870067985174806694) (lf 1103464381204840456) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 8781505937789120135176) (lf 3522869) (lf 3522869))) (node (node (lf 8412526040113556504708) (lf 16107405424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 16107044922) (lf 56630687883331) (lf 56630687883331)) (node (lf 139654084813034) (lf 1103478675795738646) (lf 139654084813034) (lf 139654084813034)) (node (lf 3391851) (lf 1071957876451164182) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 828755800930730020) (lf 286739)) (node (lf 1515687) (lf 1080989265364385892) (lf 1515687) (lf 1515687)) (node (lf 1477224663142154308) (lf 1053967664244621370) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 15435874315) (lf 385031) (lf 385031)) (node (lf 35737416605713) (lf 139649520484396) (lf 35737416605713) (lf 35737416605713)) (node (lf 565269) (lf 139651399532616) (lf 565269) (lf 565269)) (node (lf 2007229) (lf 1130512369261789222) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 8412580072309605793816) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 15033860148) (lf 106115288719541) (lf 106115288719541)) (node (lf 6913040483) (lf 131956429504624) (lf 6913040483) (lf 6913040483)) (node (lf 3162391) (lf 1103503967784779846) (lf 3162391) (lf 3162391))) (node (node (lf 15101075617) (lf 864791194482769974) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 1035947773277290550) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545428901930) (lf 1103492968507588616) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3547567) (lf 7010501415318493364236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 10200743947) (lf 936849888703545382) (lf 1409392645)) (node (lf 58827831877675) (lf 8633886968994110799916) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 9371846814931498893376) (lf 14027399305) (lf 14027399305)) (node (lf 2056403) (lf 1103475377931894816) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 900805697582202904) (lf 5570207763) (lf 5570207763)) (node (lf 3557187619) (lf 8855464070661142249516) (lf 3557187619) (lf 3557187619)) (node (lf 15101255881) (lf 15034138710) (lf 15101255881) (lf 15101255881)) (node (lf 17249067257) (lf 1130534359763107882) (lf 17249067257) (lf 17249067257))) (node (node (lf 10268876937) (lf 981902376712192024) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 8855473082258443518004) (lf 16711688377) (lf 16711688377)) (node (lf 195719848542276) (lf 1144040764222718054) (lf 195719848542276) (lf 195719848542276)) (node (lf 3326241) (lf 7010429355525432049672) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 15033663546) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 8855491097756464660534) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 1130500272888872972) (lf 15906676909) (lf 15906676909)) (node (lf 3211601) (lf 6272631656766815633428) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7231862348606289805445) (lf 12080021515) (lf 7231979457584931782704) (lf 7231862348606289805445)) (node (lf 1351106279510458380) (lf 963864884029112364) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1035947773948379200) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 1130525562998865952) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556974613) (lf 8412490000317058220056) (lf 3556974613) (lf 3556974613)) (node (lf 169328347856916) (lf 100067638165556) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 16107962480) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 134702926594110) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 8855473066865280729112) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044384964764) (lf 1144014369366425654) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 13208400242012121219110) (lf 9150639029324633423974) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391789) (lf 7305658325498614562824) (lf 3391789) (lf 3391789))) (node (node (lf 15369281699) (lf 963880281889751112) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 1144019866924613690) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324271) (lf 1103486372243030036) (lf 69826438324271) (lf 69826438324271)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 15032860679) (lf 7453367415764194721854) (lf 106507)) (node (lf 8707709974640019669132) (lf 8855301941074556616748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034097864) (lf 9150620994035402981440) (lf 15034097864) (lf 15034097864)) (node (lf 25233924214) (lf 1130512369127571492) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238247673875) (lf 8412535036313332006936) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 7379562419573154644020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603743) (lf 139654083887216) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 1130512370872401982) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 1116987276057837612) (lf 1826971) (lf 1826971)) (node (lf 12953575607) (lf 117659958689846) (lf 12953575607) (lf 12953575607)) (node (lf 16712081639) (lf 1130491476527284232) (lf 16712081639) (lf 16712081639)) (node (lf 3522871) (lf 6051198665889813790732) (lf 3522871) (lf 3522871))) (node (node (lf 10846928735012479320070) (lf 123159664885846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 123159664312378) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856716849) (lf 1130507970141470742) (lf 62129856716849) (lf 62129856716849)) (node (lf 3285391) (lf 7674737329858134196246) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 882806693040783396) (lf 1204357)) (node (lf 1450149) (lf 1080992563899269226) (lf 1450149) (lf 1450149)) (node (lf 13490512069) (lf 1053968763756265530) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 138001058578458) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 136354475212807) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 123159933452332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 1053962172994764872) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826438225983) (lf 1103503965637296166) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527685140) (lf 981894680130682904) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526455) (lf 131953475846196) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 1080989269525135460) (lf 7181492323) (lf 7181492323)) (node (lf 3293463) (lf 1103496271471706186) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454617) (lf 119858982518838) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545760) (lf 1144034164334379062) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411962059) (lf 1103503963624030216) (lf 131407411962059) (lf 131407411962059)) (node (lf 3227975) (lf 7010555458514021908492) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 98966515908615) (lf 8781505954281794551846) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 7084369473998944649260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1486230763019452426) (lf 125357211287616) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1728691) (lf 134702523744288) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 1026906487148806168) (lf 3422773267) (lf 3422773267)) (node (lf 3691405331) (lf 8855473077860397006892) (lf 3691405331) (lf 3691405331)) (node (lf 14430052505) (lf 131955757547606) (lf 14430052505) (lf 14430052505)) (node (lf 17249018097) (lf 1130507971886301232) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416393353) (lf 9371909843336049639448) (lf 12416393353) (lf 12416393353)) (node (lf 32439015923739) (lf 9372026952319524274228) (lf 32439015923739) (lf 32439015923739)) (node (lf 195719848296484) (lf 1144046261780856944) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309861) (lf 828744803935240200) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 136349911810106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 9372026953419035902006) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574827) (lf 1103496267310956556) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342673) (lf 6494019607249497178132) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 12214255623) (lf 891817192172601406) (lf 581639)) (node (lf 97318390292621) (lf 1035922479140782124) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1144034165005467712) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 1130494776941264932) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626131) (lf 9371720692151699734552) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996995733) (lf 8633895980591412068404) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126020317460381850) (lf 128658162139236) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3318163) (lf 138001998348358) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 9372026936926361485336) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956091) (lf 981890284097372214) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007335) (lf 9372063008604333998182) (lf 15504007335) (lf 15504007335)) (node (lf 3244337) (lf 882806691161735176) (lf 3244337) (lf 3244337))) (node (node (lf 11611185285) (lf 1117002669220626504) (lf 11611185285) (lf 11611185285)) (node (lf 1026930679425286276) (lf 1035937872303685690) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110621361578709332299202606) (lf 1130488178931875862) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3457381) (lf 828753600967917590) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155085) (lf 131948912001031) (lf 7674737351848366751806) (lf 1155085)) (node (lf 4228259887) (lf 981894681472860204) (lf 4228259887) (lf 4228259887)) (node (lf 712787) (lf 9371999937318829768768) (lf 712787) (lf 712787)) (node (lf 2105593) (lf 1103503965503078436) (lf 2105593) (lf 2105593))) (node (node (lf 10256632912558071889926) (lf 864774695634288664) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 8412580087702768582708) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587351) (lf 1117012568717590614) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 1103512763341062206) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619568790) (lf 864790094971142196) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 139650863194294) (lf 126456051843126) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892553) (lf 1130494775062216712) (lf 1892553) (lf 1892553)) (node (lf 3473723) (lf 7010429357724455305228) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 1117010365802020950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 15034171450) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194349) (lf 1130512368188047382) (lf 16175194349) (lf 16175194349)) (node (lf 3408241) (lf 7010555469509138186272) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 936849888300892192) (lf 155653)) (node (lf 12416508069) (lf 139652607737982) (lf 12416508069) (lf 12416508069)) (node (lf 126458200129735) (lf 139652607492154) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507191877809) (lf 1130525562327777302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94568470126724) (lf 1144024264971190279) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228243495) (lf 117659287601196) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 14631370824) (lf 14430134467) (lf 14430134467)) (node (lf 2105595) (lf 1103478676869480486) (lf 2105595) (lf 2105595))) (node (node (lf 12282175639) (lf 1053925882802421784) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322647) (lf 109963242962996) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490641) (lf 9371972927815693402198) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211535) (lf 1103503967650562116) (lf 3211535) (lf 3211535))) (node (node (lf 158333969637392) (lf 1026919681556774964) (lf 158333969637392) (lf 158333969637392)) (node (lf 175926222913568) (lf 981902378725457974) (lf 175926222913568) (lf 175926222913568)) (node (lf 1974473) (lf 134702523547656) (lf 1974473) (lf 1974473)) (node (lf 3309887) (lf 8191020978444014092300) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3408255) (lf 828755801064947750) (lf 1597603)) (node (lf 1515697) (lf 1144050655263965304) (lf 1515697) (lf 1515697)) (node (lf 13490512009) (lf 1144042956669141050) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 1130517866014703642) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 1117024657037197319) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 1117012565899018284) (lf 16174686381) (lf 16174686381)) (node (lf 14967038151) (lf 8634112164368642523208) (lf 14967038151) (lf 14967038151)) (node (lf 141304358953199) (lf 134702523826218) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10268893333) (lf 15033630744) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 1035947773143072820) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 1080992568060018794) (lf 15772475619) (lf 15772475619)) (node (lf 3244315) (lf 1103503968455868496) (lf 3244315) (lf 3244315))) (node (node (lf 3422855203) (lf 1080963976596946998) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 8634103147273783115830) (lf 4765294659) (lf 4765294659)) (node (lf 9224435015574619766954) (lf 1130485979237498892) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3490121) (lf 828744804740546580) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 94561892663303) (lf 855785095679164458) (lf 13221568645)) (node (lf 15704875170) (lf 8633895976193365557292) (lf 15704875170) (lf 15704875170)) (node (lf 15705260235) (lf 139650862661696) (lf 15705260235) (lf 15705260235)) (node (lf 2023543) (lf 1103490771094913056) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1144000077460652056) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 9371999926323713490988) (lf 12148170899) (lf 12148170899)) (node (lf 16711753881) (lf 15705260138) (lf 16711753881) (lf 16711753881)) (node (lf 17248821441) (lf 1130514568956166192) (lf 17248821441) (lf 17248821441))) (node (node (lf 155035032051722) (lf 1144034162321113112) (lf 155035032051722) (lf 155035032051722)) (node (lf 11584834533905444192282) (lf 119858981716022) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369543845) (lf 8855491123045232099428) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 7231844327605877866504) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275589) (lf 119859653607488) (lf 55528894275589) (lf 55528894275589)) (node (lf 4899512387) (lf 119859652853818) (lf 4899512387) (lf 4899512387)) (node (lf 62129856897071) (lf 1130491477332590612) (lf 62129856897071) (lf 62129856897071)) (node (lf 3359063) (lf 855785094202769428) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 1035927976698888199) (lf 936856486981271620) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 7379562415175108132908) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513254010252492816) (lf 8486529200181396406336) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114783927) (lf 134702523777060) (lf 17114783927) (lf 17114783927))) (node (node (lf 6641530511650192507012) (lf 819738698957897752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 12080070708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1576329145188270158) (lf 131956831289446) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3514795) (lf 134705074077790) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413179532) (lf 11544002604) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823216705591) (lf 8855301946572114755638) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577781927) (lf 1130480481410842632) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 7231979435594699227144) (lf 3391797) (lf 3391797))) (node (node (lf 99517413499013) (lf 15302099044) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 15301640250) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144046262788374758) (lf 1103473178237517846) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3424615) (lf 891813891356016662) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 7674701306558673305632) (lf 548871)) (node (lf 11879637129) (lf 139653010391166) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 136354475212858) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174948529) (lf 1103472078994309146) (lf 16174948529) (lf 16174948529))) (node (node (lf 385041) (lf 1835019) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 126455380754476) (lf 35737416622125) (lf 35737416622125)) (node (lf 981902380672499858) (lf 128656283091016) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105581) (lf 1103486373450989606) (lf 2105581) (lf 2105581))) (node (node (lf 14429905047) (lf 105563317338136) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 9371846808334429126708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821409) (lf 9372026971011221946454) (lf 17248821409) (lf 17248821409)) (node (lf 3326223) (lf 1130514570432561222) (lf 3326223) (lf 3326223))) (node (node (lf 15100813469) (lf 1116991674104348724) (lf 15100813469) (lf 15100813469)) (node (lf 106115691323553) (lf 9371909859828724056118) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076604459) (lf 1103489669972656136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440961) (lf 6493929530858903093260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 882806693175001126) (lf 1409359877)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 109964048269376) (lf 1646789) (lf 1646789)) (node (lf 2023635) (lf 1130493677161185312) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 819740904289386520) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1144037462198173740) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 9371999941716876279880) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099733975230) (lf 1130514568553513002) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416393367) (lf 131951596797976) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 1026943872423198772) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 1144039664711090276) (lf 15772442787) (lf 15772442787)) (node (lf 3211553) (lf 1130534363252768862) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1278010) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 8855473083357955145782) (lf 5570650179) (lf 5570650179)) (node (lf 15906726061) (lf 1103473177566429196) (lf 15906726061) (lf 15906726061)) (node (lf 3260747) (lf 828750302298767380) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074183301) (lf 123156845395979) (lf 855785096081817648) (lf 11074183301)) (node (lf 24741897609229) (lf 864785690750566444) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8855401031261475225664) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 1103496268653133856) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 819754092120686644) (lf 1482805) (lf 1482805)) (node (lf 136353804779672) (lf 15302656100) (lf 136353804779672) (lf 136353804779672)) (node (lf 3195139) (lf 1130525564072607792) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 8855464059666025971736) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058221) (lf 1053942375476838454) (lf 12685058221) (lf 12685058221)) (node (lf 65428391780391) (lf 9372026978707803340900) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244331) (lf 7010501413119470108680) (lf 3244331) (lf 3244331))) (node (node (lf 10773348927599370608644) (lf 1116998271174115392) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 6778560517) (lf 1053947873035026490) (lf 6778560517) (lf 6778560517)) (node (lf 61030076833871) (lf 1103478675661520916) (lf 61030076833871) (lf 61030076833871)) (node (lf 3277151) (lf 999900282278887444) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 105557411708939) (lf 1071965575314260038) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 8412580083304722071596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513271052884049936) (lf 9371972915721065496640) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 9372063017957162926262) (lf 1103489671851704356) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 810733704834072708) (lf 7896026202248525037592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 1035926877187293236) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 136355146301546) (lf 15101321435) (lf 15101321435)) (node (lf 3211529) (lf 1103489673596534846) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 1035922482765021228) (lf 1826977) (lf 1826977)) (node (lf 11732696719620923932718) (lf 8486403093894271664182) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 16175128805) (lf 1130485978969063432) (lf 16175128805) (lf 16175128805)) (node (lf 3359031) (lf 5534689831825006821388) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 16644276344) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 16643981370) (lf 56630687948871) (lf 56630687948871)) (node (lf 139654084813030) (lf 1130500273559961622) (lf 139654084813030) (lf 139654084813030)) (node (lf 3441003) (lf 7231979443291280621590) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 828759099465662500) (lf 548883)) (node (lf 1368201) (lf 1144039660147687524) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154248) (lf 1080989262411497530) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 974899) (lf 1130496975293464602) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 16107044871) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 981902378054369324) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922480205844) (lf 1008923977697640520) (lf 186922480205844) (lf 186922480205844)) (node (lf 1941693) (lf 1130514568285077542) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 8855301930079440338968) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 125356405981236) (lf 12416639157) (lf 12416639157)) (node (lf 7181475939) (lf 136354476015736) (lf 7181475939) (lf 7181475939)) (node (lf 3211543) (lf 1130525565549002822) (lf 3211543) (lf 3211543))) (node (node (lf 106113677893785) (lf 900819991501799478) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197630113) (lf 1053962171786805302) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630361895557480490) (lf 1130514566271811592) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3227973) (lf 828753600296828940) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 1026904284635267079) (lf 999900283486847014) (lf 2483134469)) (node (lf 58827831894059) (lf 8855247897879028072492) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399305) (lf 117660629778496) (lf 14027399305) (lf 14027399305)) (node (lf 2056371) (lf 1130496975696117792) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 10470227992) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 9150611975841031946284) (lf 3557187603) (lf 3557187603)) (node (lf 16711950551) (lf 125358687682646) (lf 16711950551) (lf 16711950551)) (node (lf 17249067249) (lf 134702523875376) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416393365) (lf 8412679151501408124952) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405433594008) (lf 9371981916323250487348) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 195719848542244) (lf 1080992568462671978) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178789) (lf 7231790284410349322248) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 125354795368506) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 9150639002936354357302) (lf 15235326147) (lf 15235326147)) (node (lf 1080994218402152620) (lf 134702523580428) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3244369) (lf 6493992585651732906004) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 1026919677798285319) (lf 7305766433879904206896) (lf 73735)) (node (lf 1351104630041640972) (lf 119858310627372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 1053962172457893952) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 1103512761327796256) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836929063844724740) (lf 8633850929201975492632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1387137825643986964) (lf 981884786404933684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868874) (lf 16644833400) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260675) (lf 138001461477438) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 9371981900930087698456) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 9371999958209550696550) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440941) (lf 7674593206973476683784) (lf 3440941) (lf 3440941))) (node (node (lf 99517413499043) (lf 119860190478408) (lf 99517413499043) (lf 99517413499043)) (node (lf 125357748953282) (lf 13422362682) (lf 125357748953282) (lf 125357748953282)) (node (lf 69826438291535) (lf 1130507970007253012) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375461) (lf 828750302432985110) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 15032860683) (lf 7674728344649111994430) (lf 221195)) (node (lf 8707709976289488437388) (lf 9150449846254446313516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107839688) (lf 9371981922920320254016) (lf 16107839688) (lf 16107839688)) (node (lf 25233924214) (lf 1103492970386636836) (lf 25233924214) (lf 25233924214))) (node (node (lf 47830433718291) (lf 8855256894083166552088) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 105565196386356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612375) (lf 139654620758136) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 1130514569895690302) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 1144008873822109740) (lf 1564823) (lf 1564823)) (node (lf 140200686117047) (lf 14631223350) (lf 140200686117047) (lf 140200686117047)) (node (lf 16175128777) (lf 1103472077786349576) (lf 16175128777) (lf 16175128777)) (node (lf 3359035) (lf 6124985642184786214924) (lf 3359035) (lf 3359035))) (node (node (lf 10847144907794593103878) (lf 1026938373254447190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 1026938369496236090) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713616) (lf 1103489670912180246) (lf 202317723713616) (lf 202317723713616)) (node (lf 3309935) (lf 828753601236353050) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 891813892295540772) (lf 1335429)) (node (lf 12416491657) (lf 1117021360918298730) (lf 12416491657) (lf 12416491657)) (node (lf 14027399367) (lf 1080990361923141690) (lf 14027399367) (lf 14027399367)) (node (lf 1666396739890462770) (lf 1130507970409906202) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 136354475212811) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 1026940573351444524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248672278) (lf 1117012567778066504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640414) (lf 1130525563401519142) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261021641035644936) (lf 8412616101106624823320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719513) (lf 136351522422836) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504023779) (lf 1117018066544164964) (lf 15504023779) (lf 15504023779)) (node (lf 3326231) (lf 1103503968053215306) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453062808) (lf 123157517402166) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595480224) (lf 1080987068085960758) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411765419) (lf 1130525561388253192) (lf 131407411765419) (lf 131407411765419)) (node (lf 3260743) (lf 855785093665898508) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 98966515908619) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 129204227498147) (lf 7379517379178834346028) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328513094792527882) (lf 126456722931776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056518695862450) (lf 138001058627616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570256915) (lf 1035913686403563544) (lf 5570256915) (lf 5570256915)) (node (lf 3959840803) (lf 9150620983040286703660) (lf 3959840803) (lf 3959840803)) (node (lf 16711868569) (lf 136353804124246) (lf 16711868569) (lf 16711868569)) (node (lf 17249018081) (lf 1103489672657010736) (lf 17249018081) (lf 17249018081))) (node (node (lf 6789122479188201341064) (lf 123159933288472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414164371814629418) (lf 864791188308705334) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15906676963) (lf 1144050659827368056) (lf 15906676963) (lf 15906676963)) (node (lf 3162407) (lf 7231799291609604079624) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 139648446742586) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 9372062982216054931510) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929871) (lf 1130534357749841932) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391829) (lf 828755799856988180) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 12214255627) (lf 936853188446388286) (lf 1122313)) (node (lf 103915460059301) (lf 1053936877918699564) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1035951072483262528) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 1103475378200330276) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657349) (lf 98966247473176) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 8855256909476329340980) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 131956697071716) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 134703731900490) (lf 3326211) (lf 3326211))) (node (node (lf 720662262378037388) (lf 9372062965723380514840) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 1008911881861595190) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577847527) (lf 9150666053121420951658) (lf 16577847527) (lf 16577847527)) (node (lf 3260721) (lf 891813890416492552) (lf 3260721) (lf 3260721))) (node (node (lf 15369347237) (lf 1144024266984898632) (lf 15369347237) (lf 15369347237)) (node (lf 125357547602052) (lf 1117002666804314170) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192090855) (lf 1103469879702585366) (lf 132507192090855) (lf 132507192090855)) (node (lf 3506533) (lf 6494019608349008805910) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9887652990688889487364) (lf 131948912001035) (lf 8781541996272953114686) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 1008916279237083180) (lf 7449485359) (lf 7449485359)) (node (lf 679955) (lf 9150666030031676768320) (lf 679955) (lf 679955)) (node (lf 2039993) (lf 1130525563267301412) (lf 2039993) (lf 2039993))) (node (node (lf 10256777027746147745798) (lf 10201022488) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107859607) (lf 8486367063997741006900) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621479638) (lf 1144034166481862742) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260685) (lf 1130534361105285182) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 900818891990171700) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 128655075131446) (lf 1581121) (lf 1581121)) (node (lf 1974501) (lf 1103475376321282056) (lf 1974501) (lf 1974501)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))) (node (node (lf 12282290339) (lf 15034171548) (lf 12282290339) (lf 12282290339)) (node (lf 127008023044291) (lf 125358956118074) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192107217) (lf 1130514567211335702) (lf 132507192107217) (lf 132507192107217)) (node (lf 3441009) (lf 7231916398394055458848) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 999900283084193824) (lf 286725)) (node (lf 11208532105) (lf 125359359230052) (lf 11208532105) (lf 11208532105)) (node (lf 126458200121538) (lf 125359358771258) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177937) (lf 1103512760656707606) (lf 16175177937) (lf 16175177937))) (node (node (lf 10470137988) (lf 1144024264971190283) (lf 10470137988) (lf 10470137988)) (node (lf 7449468967) (lf 14631141420) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 15034024008) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 1130500274633703462) (lf 2056429) (lf 2056429))) (node (node (lf 14429659287) (lf 1080947480969297944) (lf 14429659287) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 981894682009731124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 8634112172065223917654) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 1130525565414785092) (lf 3244303) (lf 3244303))) (node (node (lf 1297071879269580816) (lf 1035926880811532340) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691421873) (lf 8412679167994082541622) (lf 106115691421873) (lf 106115691421873)) (node (lf 2040009) (lf 138001058430984) (lf 2040009) (lf 2040009)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106663500726404) (lf 3441023) (lf 828759099599880230) (lf 106663500726404)) (node (lf 1450121) (lf 810742494819418156) (lf 1450121) (lf 1450121)) (node (lf 14027399365) (lf 1117024657037197370) (lf 14027399365) (lf 14027399365)) (node (lf 2007219) (lf 1130525562596212762) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 1117024657037197323) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 1144034163663290412) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577716439) (lf 8855473093253559795784) (lf 16577716439) (lf 16577716439)) (node (lf 140203773386943) (lf 138001058709546) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805780631) (lf 125354526933016) (lf 10805780631) (lf 10805780631)) (node (lf 106115288703129) (lf 1053962171652587572) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 1117021365079048298) (lf 15504007363) (lf 15504007363)) (node (lf 3277083) (lf 1130525566220091472) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 1144014371380248630) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8855464076158700388406) (lf 5033730115) (lf 5033730115)) (node (lf 9224444022773874507946) (lf 1130488178260787212) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3162443) (lf 7231799298206673846292) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 900814488306286599) (lf 1071957877793341482) (lf 10000375941)) (node (lf 1417261) (lf 8855256905078282829868) (lf 1417261) (lf 1417261)) (node (lf 128657491845314) (lf 981902379396546624) (lf 128657491845314) (lf 128657491845314)) (node (lf 8523817079) (lf 1130512368859136032) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 6715389545532692463640) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 136354475983048) (lf 16107913328) (lf 136354475983048) (lf 136354475983048)) (node (lf 9482770504547611443392) (lf 1103496269726875696) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 14698127515) (lf 1026943870544150552) (lf 14698127515) (lf 14698127515)) (node (lf 12953559221) (lf 123157516599350) (lf 12953559221) (lf 12953559221)) (node (lf 9003074083391570215076) (lf 9150639028225121796196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 7305631303900850290696) (lf 3326247) (lf 3326247))) (node (node (lf 10773132750418740527108) (lf 1026926278626541632) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530236715075) (lf 123158187737146) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574799) (lf 1103472078591655956) (lf 69826572574799) (lf 69826572574799)) (node (lf 3490135) (lf 882806691967041556) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143286557491204) (lf 1080963973643681799) (lf 999906881764573252) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 8634103152771341254720) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 138001058660388) (lf 16577781975) (lf 16577781975))) (node (node (lf 702645114753925252) (lf 7084369463003828371480) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002839869819446395028) (lf 119858847498292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576329145188270158) (lf 136354877866086) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3547567) (lf 138003608961118) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 963864888726962220) (lf 1319067) (lf 1319067)) (node (lf 69823216705583) (lf 9150449851752004452406) (lf 69823216705583) (lf 69823216705583)) (node (lf 15503777959) (lf 1103463281693196296) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 7305766411889671651336) (lf 3424565) (lf 3424565))) (node (node (lf 125906229502117) (lf 15436316774) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 15435874362) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144046262788374758) (lf 1130494776001740822) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3457383) (lf 936849887629803542) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 8781505950983259668512) (lf 155659)) (node (lf 1450151) (lf 1035953269090599012) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 139653010145338) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419117745) (lf 1130493676758532122) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 647185) (lf 15301640199) (lf 647185) (lf 647185)) (node (lf 62125695688749) (lf 131952938975276) (lf 62125695688749) (lf 62125695688749)) (node (lf 680005) (lf 131954818023496) (lf 680005) (lf 680005)) (node (lf 2105533) (lf 1130507971215212582) (lf 2105533) (lf 2105533))) (node (node (lf 963870386017198226) (lf 981890282084106264) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 117659824472116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564843680) (lf 125359359737956) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178773) (lf 1103496271203270726) (lf 3178773) (lf 3178773))) (node (node (lf 12953329817) (lf 1144013271868620852) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744817) (lf 123159933534262) (lf 141300197744817) (lf 141300197744817)) (node (lf 1630363545429098570) (lf 1130511267736879112) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473729) (lf 828750301761896460) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 900803493189845003) (lf 891813892429758502) (lf 2483101701)) (node (lf 32438747504683) (lf 981883686356418604) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490495625) (lf 981894682815037504) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 1103473178908606496) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 85772107989016) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8486529189186280128556) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 9372026963314640552008) (lf 16577650839) (lf 16577650839)) (node (lf 9445881521099197104318) (lf 1130517867088445482) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614280857) (lf 8855464075059188760628) (lf 136901614280857) (lf 136901614280857)) (node (lf 8634112179769926238370) (lf 1053968771675144294) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244321) (lf 5460866824533992112136) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 117658213859386) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 9150620988537844842550) (lf 13356277955) (lf 13356277955)) (node (lf 16175177957) (lf 1130494775330652172) (lf 16175177957) (lf 16175177957)) (node (lf 3342667) (lf 7231844334202947633172) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 1053936877918584843) (lf 891813893100847152) (lf 13221666949)) (node (lf 26941055082509) (lf 900814488306401324) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 9371909865326282195008) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 1130517866417356832) (lf 8523800679) (lf 8523800679))) (node (node (lf 3556941843) (lf 7895981166252251250712) (lf 3556941843) (lf 3556941843)) (node (lf 29140480991253) (lf 7084369478396991160372) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354475868312) (lf 15436873830) (lf 136354475868312) (lf 136354475868312)) (node (lf 3219847) (lf 1103512762401538096) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397517) (lf 9150611964845915668504) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058205) (lf 1080963973643714614) (lf 12685058205) (lf 12685058205)) (node (lf 61029808136231) (lf 9372063007504822370404) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260715) (lf 828753600028393480) (lf 3260715) (lf 3260715))) (node (node (lf 11611185315) (lf 1144019868938387520) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 1080969471201902650) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076833839) (lf 134702523645972) (lf 61030076833839) (lf 61030076833839)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135177) (lf 475143) (lf 999913478834339920) (lf 13490135177)) (node (lf 8707655931444491223180) (lf 8486367059599694495788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 8634112159970596012096) (lf 132506252353737) (lf 132506252353737)) (node (lf 2039929) (lf 1130511269615927332) (lf 2039929) (lf 2039929))) (node (node (lf 810733705035423876) (lf 981884784525885464) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 30239992635415) (lf 1080962874132086836) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862871) (lf 139653681234026) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 1130511271360757822) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 1053936881274535980) (lf 1269911) (lf 1269911)) (node (lf 11732696719620923899950) (lf 8633977046484216512566) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 16711999717) (lf 1130488177992351752) (lf 16711999717) (lf 16711999717)) (node (lf 3408183) (lf 5682263784414951669772) (lf 3408183) (lf 3408183))) (node (node (lf 56628540137507) (lf 17046929534) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 17046683706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139654017663206) (lf 134702523662358) (lf 139654017663206) (lf 139654017663206)) (node (lf 3457387) (lf 7305793441184017317910) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 7010555471708161441828) (lf 548899)) (node (lf 12416589989) (lf 1080990364876013670) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 1117018059967332410) (lf 114912455614661) (lf 114912455614661)) (node (lf 811091) (lf 1103478676064174106) (lf 811091) (lf 811091))) (node (node (lf 9961593105863934033926) (lf 16643981319) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 62125695672337) (lf 8412679162496524402732) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 9371909869724328706120) (lf 1761367) (lf 1761367)) (node (lf 1153058959936815292) (lf 1103496269055787046) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143619768329) (lf 9371810764144247308312) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 126455917625396) (lf 101717107974297) (lf 101717107974297)) (node (lf 6778806339) (lf 1035953273251348580) (lf 6778806339) (lf 6778806339)) (node (lf 3227927) (lf 1103512763877933126) (lf 3227927) (lf 3227927))) (node (node (lf 123705863938201) (lf 12215091254) (lf 123705863938201) (lf 123705863938201)) (node (lf 7121298999747529801888) (lf 1080983769551077430) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407546245323) (lf 1103496267042521096) (lf 131407546245323) (lf 131407546245323)) (node (lf 3162439) (lf 828755799320117260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 1116976278524854279) (lf 1071957877524906022) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 9371756731943835041836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646729) (lf 14631305280) (lf 1646729) (lf 1646729)) (node (lf 1859795) (lf 1103478676466827296) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 963856092365504536) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 9371972904725949218860) (lf 3959873587) (lf 3959873587)) (node (lf 15101255833) (lf 126458199326806) (lf 15101255833) (lf 15101255833)) (node (lf 17249067233) (lf 138001058758704) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805780617) (lf 8486466127796380549144) (lf 10805780617) (lf 10805780617)) (node (lf 34638576115755) (lf 9371999930721760002100) (lf 34638576115755) (lf 34638576115755)) (node (lf 1603336999258325028) (lf 1144042963245973610) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195173) (lf 7305577260705321746440) (lf 3195173) (lf 3195173))) (node (node (lf 12013887651) (lf 128653330300986) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 9371999931821271629878) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 1103486371706159116) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 828752501322055700) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 864791188308672519) (lf 8781505959779352690736) (lf 188423)) (node (lf 97318390292645) (lf 123156845510700) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1080983770222166080) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 1130534359092019232) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657363) (lf 8855211858086892765208) (lf 86321931657363) (lf 86321931657363)) (node (lf 169328347742228) (lf 1008906384169156660) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868826) (lf 17047486590) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3285391) (lf 134703329247300) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 9150638986443679940632) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 105565330604086) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911075) (lf 9150666050922397696102) (lf 16040911075) (lf 16040911075)) (node (lf 3178801) (lf 7010555456314998652936) (lf 3178801) (lf 3178801))) (node (node (lf 125906229436579) (lf 123158725361736) (lf 125906229436579) (lf 125906229436579)) (node (lf 109964384813188) (lf 119860189790266) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826438291503) (lf 1103489670777962516) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391845) (lf 6272631657866327261206) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 128649974464519) (lf 8191237178713918963774) (lf 352267)) (node (lf 3288719403) (lf 9371810775139363586092) (lf 3288719403) (lf 3288719403)) (node (lf 131956429430984) (lf 8855491103254022799424) (lf 131956429430984) (lf 131956429430984)) (node (lf 3080313) (lf 1130514568150859812) (lf 3080313) (lf 3080313))) (node (node (lf 47832447000599) (lf 9150404799263056248856) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 981890283963154484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070935) (lf 1035947775424774230) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 1130517868430622782) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 819754098697355316) (lf 1826967) (lf 1826967)) (node (lf 17114341567) (lf 15033876534) (lf 17114341567) (lf 17114341567)) (node (lf 1974503) (lf 1130493675550572552) (lf 1974503) (lf 1974503)) (node (lf 3391803) (lf 6493920523659648335884) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912192639614982) (lf 1035945572509204566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497987) (lf 1035945568885194810) (lf 118210990497987) (lf 118210990497987)) (node (lf 202317723713584) (lf 1130511268676403222) (lf 202317723713584) (lf 202317723713584)) (node (lf 3342703) (lf 936849887898239002) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 936849888569327652) (lf 1597573)) (node (lf 1515685) (lf 1144042958682570858) (lf 1515685) (lf 1515685)) (node (lf 14027399367) (lf 1117019159478976570) (lf 14027399367) (lf 14027399367)) (node (lf 2023669) (lf 1130511268944838682) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 1035947772606201900) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104419007622332438) (lf 1144034165542338632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884563640382) (lf 1103512761730449446) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261025489527685128) (lf 9371846792941266337816) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136902151184567) (lf 139650057355316) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772459235) (lf 1144039664308437092) (lf 15772459235) (lf 15772459235)) (node (lf 3490073) (lf 1130525565817438282) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 1026920781068402742) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 1117015865104990262) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9224444023324234498250) (lf 1103512759717183496) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3293511) (lf 891813890684928012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 10469457927) (lf 7674728331454972461094) (lf 9463472261)) (node (lf 11544125602) (lf 100067101294636) (lf 11544125602) (lf 11544125602)) (node (lf 129207314768067) (lf 128655746220096) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040053) (lf 1130507970812559392) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 1053928084913078296) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 9371981911925203976236) (lf 3959840787) (lf 3959840787)) (node (lf 16711950537) (lf 1835226) (lf 16711950537) (lf 16711950537)) (node (lf 17249018049) (lf 1103490772168654896) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 1026940572009267224) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 900819985864540214) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789637) (lf 8634112179761805312100) (lf 15369789637) (lf 15369789637)) (node (lf 3211559) (lf 7305586267904576503816) (lf 3211559) (lf 3211559))) (node (node (lf 55528357404707) (lf 900825489059938368) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235375299) (lf 900825483422728250) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929839) (lf 1103464382010146836) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473749) (lf 7674611227969055965204) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 123157516566535) (lf 999903583229689918) (lf 40133852274697)) (node (lf 95119232770189) (lf 1080958476085575724) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1080987068757049408) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 1130496975964553252) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339658901) (lf 8486313005409049673752) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 9371765743541136310324) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418639) (lf 136354743648356) (lf 69825364418639) (lf 69825364418639)) (node (lf 3350935) (lf 138002266783818) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228692) (lf 810742501396086828) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823350956087) (lf 8412580088802280210486) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911047) (lf 9372063010803357253738) (lf 16040911047) (lf 16040911047)) (node (lf 3309873) (lf 936849886690279432) (lf 3309873) (lf 3309873))) (node (node (lf 12148056197) (lf 14362574934) (lf 12148056197) (lf 12148056197)) (node (lf 125357748953220) (lf 1144024264971190330) (lf 125357748953220) (lf 125357748953220)) (node (lf 140203907735787) (lf 1130491477466808342) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539301) (lf 828755799991205910) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1206973497100812292) (lf 1035933474257108999) (lf 8781587032269226901566) (lf 1206973497100812292)) (node (lf 3154468903) (lf 8486403088396713525292) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 9372026958916594040896) (lf 5839151171) (lf 5839151171)) (node (lf 2089211) (lf 1103512761596231716) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238889312262) (lf 963853888912834584) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642841255) (lf 8633941016587685855284) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321425) (lf 1144037465016746070) (lf 15101321425) (lf 15101321425)) (node (lf 3293453) (lf 1103490773510832196) (lf 3293453) (lf 3293453))) (node (node (lf 35736342700049) (lf 12080873524) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 131953610063926) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040037) (lf 1130496974085505032) (lf 2040037) (lf 2040037)) (node (lf 3211583) (lf 7305577262904345001996) (lf 3211583) (lf 3211583))) (node (node (lf 15503646887) (lf 125358956576868) (lf 15503646887) (lf 15503646887)) (node (lf 117661167575234) (lf 128657491050554) (lf 117661167575234) (lf 117661167575234)) (node (lf 17248952559) (lf 1103496267982045206) (lf 17248952559) (lf 17248952559)) (node (lf 3457393) (lf 855785095008075808) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 1071957877122252832) (lf 548869)) (node (lf 1368229) (lf 126458870857830) (lf 1368229) (lf 1368229)) (node (lf 1646665) (lf 126458870415418) (lf 1646665) (lf 1646665)) (node (lf 132507057660081) (lf 1130534358420930582) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11543879812) (lf 1785863) (lf 11543879812) (lf 11543879812)) (node (lf 7449600047) (lf 15033794604) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 125357748158536) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 134702523793446) (lf 2056381) (lf 2056381))) (node (node (lf 118209782161559) (lf 1116976278525132824) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 8412616116499787612212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821457) (lf 9371981935014948159574) (lf 17248821457) (lf 17248821457)) (node (lf 3260687) (lf 1103512763743715396) (lf 3260687) (lf 3260687))) (node (node (lf 10805813401) (lf 1053941279321047092) (lf 10805813401) (lf 10805813401)) (node (lf 106115691389105) (lf 8486466144289054965814) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117024664420122824) (lf 1103486371437723656) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3375425) (lf 6051207673089068548108) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3473791) (lf 7010555472807673069606) (lf 1089541)) (node (lf 1515657) (lf 7084360466799689891884) (lf 1515657) (lf 1515657)) (node (lf 14027399365) (lf 1144046255204073530) (lf 14027399365) (lf 14027399365)) (node (lf 2056439) (lf 1130534358689366042) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 774704908015599640) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 1026943871886327852) (lf 16174817457) (lf 16174817457)) (node (lf 14967038103) (lf 9371981927318366765128) (lf 14967038103) (lf 14967038103)) (node (lf 9445881521099734106334) (lf 1130507971483648042) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094462601) (lf 126454038577176) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184565) (lf 1080983769416859700) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 1144042962843320426) (lf 15504007331) (lf 15504007331)) (node (lf 3293467) (lf 1130534362313244752) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 105563585773626) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 9150611981338590085174) (lf 5570601027) (lf 5570601027)) (node (lf 16175177963) (lf 1130491476795719692) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 7305586274501646270484) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 119858310512647) (lf 7231979454286396899370) (lf 11074117765)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 128657491845314) (lf 8486466149786613104704) (lf 128657491845314) (lf 128657491845314)) (node (lf 8121147495) (lf 1103492970118201376) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 774702702684110872) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 9372026947921477763116) (lf 12282388627) (lf 12282388627)) (node (lf 123159665246360) (lf 16644784248) (lf 123159665246360) (lf 123159665246360)) (node (lf 3162371) (lf 1130517867491098672) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 8486529178191163850776) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 1026920777309962294) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 9371999957110039068772) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 7674566185375712411656) (lf 3162411) (lf 3162411))) (node (node (lf 10773348927599370608674) (lf 1053947876390813760) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6778560579) (lf 1026926274868150330) (lf 6778560579) (lf 6778560579)) (node (lf 69826572574767) (lf 1103473178103300116) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211615) (lf 891813891221798932) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740205143287027277830) (lf 1080963973643681803) (lf 1071964475802632260) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 981890283426283564) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271052884099088) (lf 8855464081656258527296) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577781943) (lf 1103486373316771876) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733705035423890) (lf 7379517368183718068248) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857884217955877012) (lf 123157382381620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 139653412798566) (lf 123710025195735) (lf 123710025195735)) (node (lf 3383707) (lf 134706147819630) (lf 3383707) (lf 3383707))) (node (node (lf 1319063) (lf 119858311430188) (lf 1319063) (lf 1319063)) (node (lf 69823216672815) (lf 9371810780636921724982) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 1130484879457419272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 7674701293364533772296) (lf 3473717) (lf 3473717))) (node (node (lf 125906229436549) (lf 15704752234) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 15704342586) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436268774) (lf 1130496975025029142) (lf 131957436268774) (lf 131957436268774)) (node (lf 3359083) (lf 999900282413105174) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 828753601907441700) (lf 286731)) (node (lf 12416508041) (lf 1053967667600113764) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 1035953265466703930) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 1103473178505953306) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 385035) (lf 15301640203) (lf 385035) (lf 385035)) (node (lf 62126769446959) (lf 136350985551916) (lf 62126769446959) (lf 62126769446959)) (node (lf 679957) (lf 136352864600136) (lf 679957) (lf 679957)) (node (lf 2007277) (lf 1103489671985922086) (lf 2007277) (lf 2007277))) (node (node (lf 1253401) (lf 1008911879848329240) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 14631206964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 126458871365734) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 1130517868967493702) (lf 3195157) (lf 3195157))) (node (node (lf 15100813465) (lf 100066027585590) (lf 15100813465) (lf 15100813465)) (node (lf 106115557105825) (lf 1026940574022533174) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098538) (lf 1103490769484300296) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3522881) (lf 828752500785184780) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 10200743943) (lf 909828290939273254) (lf 4630585349)) (node (lf 58827026571307) (lf 8486313016404165951532) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712329) (lf 1008916280579260480) (lf 1712329) (lf 1712329)) (node (lf 2056419) (lf 1130494776672829472) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 864776900563173400) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 8634103141776224976940) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 14631485526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 1130525563669954602) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805780629) (lf 139648178307096) (lf 10805780629) (lf 10805780629)) (node (lf 12953526425) (lf 9371972909123995729972) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 1080990369439416422) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 828743704423596040) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 14631010362) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 16175177901) (lf 1103478675124649996) (lf 16175177901) (lf 16175177901)) (node (lf 3178833) (lf 7305631310497920057364) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 12080021511) (lf 936849889374634032) (lf 13221798021)) (node (lf 1351106279510458404) (lf 11543199788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 1026940574693621824) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 1103503965234642976) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677893637) (lf 981879286967664664) (lf 1677893637) (lf 1677893637)) (node (lf 169328347856932) (lf 7379517383576880857140) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 15705309290) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1130534360165761072) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 9371972893730832941080) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 1116992771199549494) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012121219142) (lf 8855491124144743727206) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309867) (lf 7231871349203642138632) (lf 3309867) (lf 3309867))) (node (node (lf 12148056227) (lf 13423050824) (lf 12148056227) (lf 12148056227)) (node (lf 125907571876035) (lf 1116998268757737530) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324303) (lf 138001058529300) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342687) (lf 7231979442191768993812) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109961364447364) (lf 475147) (lf 7305793463174249873470) (lf 109961364447364)) (node (lf 8707709976289488486540) (lf 8633941012189639344172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131956429430984) (lf 8855473088855513284672) (lf 131956429430984) (lf 131956429430984)) (node (lf 25233924214) (lf 1103490771363348516) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 1008906382290108440) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1144013269854797876) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321431) (lf 136355548954736) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 1103490773108179006) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 1080958479038808108) (lf 1564827) (lf 1564827)) (node (lf 11732696719070832541742) (lf 9371846809433940754486) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1892581) (lf 1103469878763061256) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 5903624713299868942348) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 119861130002518) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 119861129429050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 138001058545686) (lf 1974385) (lf 1974385)) (node (lf 3244399) (lf 7674728322658879438870) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 855785095276511268) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 1144040759659315302) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 1144039658134208570) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 1130500273828397082) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 16643981323) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 9371909854331165917228) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 123159933681736) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 1130517866820010022) (lf 2089087) (lf 2089087))) (node (node (lf 18143619751945) (lf 109961363914776) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 128654940913716) (lf 136901614297269) (lf 136901614297269)) (node (lf 6778806307) (lf 1053967671760863332) (lf 6778806307) (lf 6778806307)) (node (lf 3277079) (lf 1130534361642156102) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454621) (lf 963870386285101110) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545776) (lf 1117012566570106934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307900137643) (lf 1130517864806744072) (lf 130307900137643) (lf 130307900137643)) (node (lf 3211591) (lf 828759097855049740) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 1116976278524854283) (lf 7231979452087373643814) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 819749694074175532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 15033958464) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1130500274231050272) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 119857237655576) (lf 5570224147) (lf 5570224147)) (node (lf 3691405347) (lf 8634112148975479734316) (lf 3691405347) (lf 3691405347)) (node (lf 16711868617) (lf 128657222615126) (lf 16711868617) (lf 16711868617)) (node (lf 17249067201) (lf 1103486374122078256) (lf 17249067201) (lf 17249067201))) (node (node (lf 12416458905) (lf 8855401009271242670104) (lf 12416458905) (lf 12416458905)) (node (lf 34638576050203) (lf 9150666023434607001652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 1117024664016584816) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227941) (lf 7674512142180183867400) (lf 3227941) (lf 3227941))) (node (node (lf 15235113123) (lf 131951865233466) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 1130507969470382092) (lf 62129856929895) (lf 62129856929895)) (node (lf 3293521) (lf 828753600833699860) (lf 3293521) (lf 3293521)))) (node (node (node (lf 319495) (lf 864791188308672523) (lf 882809992917844030) (lf 319495)) (node (lf 103915728511147) (lf 1026915279751823404) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1117012567241195584) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 1103473179177041956) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 9150359763266782461976) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 8412535051706494795828) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331803290) (lf 126459138850916) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293443) (lf 134703463465030) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 9150666008041444212760) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356244527) (lf 7896071254737473241142) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007367) (lf 9372026979807314968678) (lf 15504007367) (lf 15504007367)) (node (lf 3211569) (lf 855785093397463048) (lf 3211569) (lf 3211569))) (node (node (lf 12148121765) (lf 1035937875927810120) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 123158724673594) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110620845065368920025317422) (lf 1103496267847827476) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424613) (lf 6493992586751244533782) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 128649974464523) (lf 8781532989073698357310) (lf 614411)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 9150639008433912496192) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 1103496268921569316) (lf 2040055) (lf 2040055))) (node (node (lf 47832446984211) (lf 9371765728147973521432) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 1008911881727377460) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587355) (lf 1053962173934288982) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 1827007) (lf 98966515957812) (lf 1827007) (lf 1827007)) (node (lf 17114325175) (lf 125356540198966) (lf 17114325175) (lf 17114325175)) (node (lf 2040039) (lf 1103473177297993736) (lf 2040039) (lf 2040039)) (node (lf 3440955) (lf 828743704692031500) (lf 3440955) (lf 3440955))) (node (node (lf 10847144912193109417990) (lf 1080981568782991446) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 1144031961552699450) (lf 127007083520195) (lf 127007083520195)) (node (lf 202317723467824) (lf 1103490770423824406) (lf 202317723467824) (lf 202317723467824)) (node (lf 3375473) (lf 828753601639006240) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 7231979450987862016036) (lf 1335443)) (node (lf 1351817) (lf 1117024659453182064) (lf 1351817) (lf 1351817)) (node (lf 114912455614601) (lf 1144040757645852730) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056437) (lf 1130512368456482842) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 1080990361923141639) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 1053962171115716652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134471) (lf 1144037464077221960) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884563509310) (lf 1130534359494672422) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527668744) (lf 117657945423896) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12416639129) (lf 981902378591240244) (lf 12416639129) (lf 12416639129)) (node (lf 15369789635) (lf 1053968771272491110) (lf 15369789635) (lf 15369789635)) (node (lf 3162395) (lf 1103512764146368586) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 1035927980323160118) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 1144037462869262390) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9224444023324234498218) (lf 1130534357481406472) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342663) (lf 936849886958714892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 1277963) (lf 7674737338654227218470) (lf 10000343173)) (node (lf 15704883371) (lf 8412535047308448284716) (lf 15704883371) (lf 15704883371)) (node (lf 14631395522) (lf 131954281152576) (lf 14631395522) (lf 14631395522)) (node (lf 2007269) (lf 1103489671583268896) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 1080949682677350424) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8855491092258906521644) (lf 12282405043) (lf 12282405043)) (node (lf 15101141145) (lf 15302606948) (lf 15101141145) (lf 15101141145)) (node (lf 17248952545) (lf 1130512369932877872) (lf 17248952545) (lf 17248952545))) (node (node (lf 1270046982567772170) (lf 1035947771264024600) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1414164371814563866) (lf 12214288438) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15906676933) (lf 8855473108646722584676) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 7674521149379438624776) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275619) (lf 12886179904) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 12885426234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574823) (lf 1130485979774369812) (lf 69826572574823) (lf 69826572574823)) (node (lf 3490133) (lf 8781415872393642328084) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 1026920777309929479) (lf 1071961177267748926) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 1116987273641410604) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 1117015865776078912) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783975) (lf 1103478676735262756) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516071190661) (lf 8633886957998994522136) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 864790088797077556) (lf 103915996881045) (lf 103915996881045)) (node (lf 192420910907470) (lf 139653278580836) (lf 192420910907470) (lf 192420910907470)) (node (lf 3449251) (lf 134704134553680) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228684) (lf 819749700650844204) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823350956079) (lf 8486367065097252634678) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040911015) (lf 9372063014101892137072) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 999900281473581064) (lf 3326257) (lf 3326257))) (node (node (lf 15369412773) (lf 1786012) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1785914) (lf 1630279) (lf 1630279)) (node (lf 140203907735783) (lf 1103472078725873686) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359079) (lf 855785094336987158) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9887652990688889487364) (lf 1144019866924613643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 9372062987713613070400) (lf 5839151123) (lf 5839151123)) (node (lf 2056427) (lf 1130534359360454692) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044238822162438) (lf 119856968450072) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841239) (lf 8855301945472603127860) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821471) (lf 8486529212276024311894) (lf 17248821471) (lf 17248821471)) (node (lf 3326221) (lf 1103492972534120516) (lf 3326221) (lf 3326221))) (node (node (lf 1297071879269580816) (lf 963869286773473332) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 175926223028272) (lf 136351656640566) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876169) (lf 1103478674856214536) (lf 1876169) (lf 1876169)) (node (lf 3244351) (lf 7453151215494289850380) (lf 3244351) (lf 3244351))) (node (node (lf 126456052375714) (lf 128657491460202) (lf 126456052375714) (lf 126456052375714)) (node (lf 126457260597442) (lf 131956025983034) (lf 126457260597442) (lf 126457260597442)) (node (lf 16175194321) (lf 1130517865746268182) (lf 16175194321) (lf 16175194321)) (node (lf 3482023) (lf 882806692772347936) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ac3e95193808e020a8c8c07500ae06948bd8237231f1cf440d8748a2b7456c39f518d832e0e7a8c5c047010d462604a807d230f1c0440c86f4a30b026c126829aa2af00f40414ab9957a16e455c46dd812a1b7438546d98e761d0c36486d90dd21e748ab51838e0a02528abd15700c546064048798a2ff1d0c3e6879ca2fb0674121517b834a07ca8bcc6810cfe110a8bbc6870d0619f4319862706160e7c1bc51758752125c1f95171a20a45cc8a48e85050a05cc0b781691c2e01cc75a821d044e45c28b9c6810cfe115422c8ec321923afa8b8ce371cc236048a78dea801301d4124809b001145be8648f12a2db1c5407c516b88b605ac757516980be000c07c429d853a02528b3c07b05321bdc8b2c81b0ead458e8ae8094a2b3456404a516190121c528afc67f0cfa31f463a85c918dd457638a915b90121c128acc707217603e28a4c20722910a76384829d0ebb1b643ae5157800e0fba004c27b0d0219fc14c91170eaa002402a80590d92379c6fc8747219208dc2c58dfaa2ab01cc03a8e12a2a320643885149a21a44140bb817302d2453403a8281229239846f08e2b1cf6029422d9153022a39941078d74a2934414886914d050201d40b4817302ee452471b8deb1d96116c8a791511b01454e02a90a4a2a3083c75a514f80aa00b404f81152223017c04a91110dd14526882910d229a1a1c342826b048e0844340867f2292110c76e514d84223a928a5c7f10e494526340867f0b162a7a736ce6d1aea102c738510d8cfe06ca882c6870d0a19fc88691051b76452413581b38366090a8a4cdbb05ee3ba28a3c41507ad45162a383f285ef19f41c382f706f144a686282989b773a7c8a28ecf228e44346dd82591d6209f403a80570cfa05dc79587fd012a1c14368873f22320bac8945147a28a3b3c0b48e550cfa027c6cf8173228e44a68948378a28f18cc3138221061545168828e7f1d3e067c886824502de389c0399145228602940b48e54a28b1ff40bb8f2aa28709dc02b867d012a445c382837b0da20de439f82eb03e144166dd910d048a19f412e825f1d623b3c03a827502ee05cc0b48f2b1c0e39543fe8055014a025438286d10e7e441474f9117227f44641bd82eb06f144166dd910d04ba3ac403a825f1d9e09d40bb8f2b0ffa05cc703805502d2395405280950e021b243aa8245053219f41bd910506f144b6896873aa237445c3fe911aa27b206439d4dbb9b76443489e81691caa026403886870d0a44fc758827102ee05cc7958e07228a04548a1514580aa1ff478b809504fa080474f5143842e367a8a0c81b0e4144fe6dd910d227a05a472a809900e2091412a8e7f006605bc713807b0dea1b2438f81731c0e02cc0a0513d8d0e1a1433f826f04e644ee0d68242a27320643ca5137828202543d5c7210dab206c381400b82821c8439286cd0daa1c0c3d58095001610e2886cee9224e3ac433e81691caa4434767838706f20bac17c82f71c0e3a7c02a81a504fa085411081f11cfe367c39d802d013e045489ac6c90dd2017a886d1271d6244341238e7f1caa086c6cf8053014a09d403a817702e63cac70387fd022a429604a8f178e023c26364872903010f96052805702fe1ca4396872f0d921b4436a87010e761bb43ad809503e6019c02f829f0a8e0f9422f802f1e2e3c9c8528f08a2671c5c3f88740a26303e402f912f8e2244b640c86e8a21b05bc0b4910ca25720844005129870e3ba2893c67f047d449601e8086a2471b643a15121832e143288fc8230fd320743f4511d8e86025436c8708a23705ac7955119834a07c288bc299222b0254889c75522232064380510f84320e7a886c6870d02259c885c15f2213057402280868ffb1a0433f845708a63c5c8648f208dc31b843fe510789b61432849c6452125441617b8ee88ee319fc33e85ec8dcb1b943b850e7a1ce1dca371c6e31029440e87686e78dce207a880c107061543fe323866ea1fb191434f50dfa1be1dca87dc2af21f319cc16890f7901a43d640e8762a1e3190487846df901e1b7c3c5837e8f871f0c373c6e7101619ca879c65307ce1262878c2bf05c543be3228672835f06bc01247878dce1e1a876c6510d3d43ae3738787070143a63c3876b90421daa873c8210ec1439615682d0a1c703d417950e18cfa1964354471d8dc61c7286fc8211015437636f876f05e5436e41087c28ecb20443b250d98bf21a5286bc01f004214b286ac29702fa0e0a869c81f10421fda868c65106ba0bc2867c01900420f52866c1ad04b608f2865c3b5087d43261da8446a18f1904191834505c1431639d90c390321d52860c67d0d6e42fe1a38694a17b0ffc33283fc825b04b403750bb8fe21c5a0d8c3ff0aae158431d41af835e06c431d50b98cf642de09b84cca16b04d4218806e8917030c24550b38892119a858c135215f10b403750ad817a0392855c67d0cfe308a854c8190f5d140e2818694a14f0ebc21f50a5882a428e1d683fe885310a403750a1883e11d284fc483090a18e431182e103ab079c0ea8024a13b0d2434a509b836608f284cc6710a66425e40687d5903a1f5284ac6450ad216d4849c6710d3a4246405908f9042207a846c6490ce5422e3258672a11319cc30982cea10f16ec2de8094a10b0a4c2fb5083856a0d5419d5081836607fa83fc293049d) (ReplayFast.packedGroup 6 0x237e15a82eb15b2187c3b988210ec2091433e867f1c36449c1bc8e1302e605a46ec8e091c322cd41918387237e385c6b68247022a0b3c46f4ad9848a19fc8e58ad923ae19fc122816d047e379c177914d1d012b668e5861f0ee6208440582450cfe2ecc1ac8ad9047e3a925d9d1cb06a647240b691da95b319f433f8ad906320c8463c90ef18ed2b6633e867f176a2d8419890ef1765187e31986270cfe47141a991cb06820ad415791db02da47241ac861f23a6080c8dd830f16c1187e31986270cfe187c8dd90c706122b6230fc6870c3e18cc33f8afd16c20c4c17051db848a19fc8ebc23f1c25472e8e591d7043a38628ecc20d060d475e70682471c2e473e1118e18a3970d4c343867d0d0619fc8e5836306aa31e48e791d18d0e1a0c8e851cb82da0d4c8e483592395475632291aaa3a705b434386330c4e1a0c33f91d2a39705b434386330c4e1a0c33f91cb23a70c245b091d182ca0e628e5c16d0d0e1a0c33f91cb16c2473e11191cd82ca0e6a8e5c6330c4e471a8e4c6330c4e19f433f8bb50612471e108830ea38b0cf419f82bd056a0abc116870c8e1f05b4184470d8e1e1c340b78d6d1c3246fe110821b1c2e091c706470d848a386c6c4816d1be246fc6db9157238205346e98e3d022205b46f891c11ba6015407c87110e2e20643f8870d0e82034c88c80371d1a081473451bf8496092473482171d711c3e8df8e1b0e1e059471e470f82da37c404f81152386014c02f86e90dd6206440d873b0e1e446474680d31b6e092c1248e6904023ae2069d1c101a6374a8e0c6812381470e3408029005636dc6e991c1817e053c0a451bf80a601d40b7817302ee05a46ec8e251c12027c08a80f90e2e1fc43838095237b114c8bc8e20a3770c641918ad8a3730ad41b1833ca36f19f433f85ff0bd1207e410881f21f946d6387881b0dd546ce709858b1c4146c613a82771d011dc633e837903fa1dc2469c45708a6234a8d7d1a9235b19f433f85ed0aea17a28d4c2890a95469e02b87070e8202542e981f8a34b08dc8d0c0950daa1d228cfc11500bd4676340867f1d564324754519b90121cfa8bbc72d22e320243764a3180ae28c289fc11502fd3416340867f08aa1164469ce9321923a42366c055012a457407f46c98166234a2a5d149220a1a0433f917102e61b342a58e931bca432474891770d923a0468281691c5d341603a84592341152e0b9914922ee08742a546d190421dca364c6810cfe46722a5c0570a961b340b9910522e209ec340867f044e34148648dfb1cea364c0cf80a1005a466c364829b0b6e44fa364c0570cfa1d543ac86c90da21cec37681f100be0bac08a8379071239228cdc245048e450e8938eaa9a0b089c3668d0522f239d2682d10522e205cc3668d0500ae09ec8a4819f22f2364c8cd80a1005a44fe0f9873b0d921ba402f811502d23922682c05704f61a046fd8de11ad637e40cf80a108b215340f986d90816429c6fa48d382de38422a5d1490c4e45c4366867d11a60de43198173061634140b4854a9a0b441433f9143227e4414340867f0c5e189c68251438d0219fc8cf48d38d9a05cc340867f11a6450c8cfcdfb233a379a8a1c8d30d9a05cc8b89149220a1a0433f862f0c4e450c682d0c90ad23414740919d8486008c2234d058cfe1a0486486310c4e05dc22384af0046090c7548eaf0a9a125c68251438cfe44fe7558e93047e090c0b48245033a39240b780a51c4201cc0bb914308b63c72469d14902e645dc1c4854b80ea1b340b9910522e209ec8a486810cfe152c7498de51c5e43248cf84591d21152e8b882270fde087403a86cd02e6441413d86810cfe44fc1238de11cea432473884590a951fbe05280a11ae11b368b8919d234a029405086cd0712469a366d1a511a646a40d291050b16467402b845500ee45c413d867f0cfa0de4175832122321cf439f86cd0da21d243f78237048e0a4414a8c7718f231d42eb86450af6152484c8c64a34b44148d4858b234a4674469845500ee152c8b8515f8cfe19f4636915f0b7e31e289fc1a500ae19f411b87470e921b2436687550e7a44fc14c4b358cfa0cbc18f83788a97069402b827b0cfe19f48a18095048e1c0438286c90da21d5439f917b2232152c17582ed06f20dec1988323053e16fc59a8d5d059e46ae87b8670a35346948ce910508aa01dc8b8827b2352449c0b48e332356089c6be51aba29e087472e51a9a33a1a1c34291a9043a09aa8d4c245233a234c882845500ee45c433f824302d206748a180a50142469e1138d70a34b4674469910508aa01dc0b991710cfe46946f3823f048605a4122819d1bba02948a151a580ee09ec34386850cfe19f4115858b034a089c10e8d6b1bc209ac0508247232208dc56185bf23471d248b2829aa33b45240b9917782d245da096c03f0259234e8a488d31d1128c6015805e91a744148a4917102e64674740858b1bca1a1c342867f0cfa468c717838906f20c7c1908313044e08746bc826b1cb2091c5618ac114b6234c5188645022643ea8d1d105229245c40b98de508aa01dc8d0c27b233f089c10e8d79229e39628cecde508aa01dc13d867f047e090c0e68e5902d245dc717914f044e35e28cdce930a9a3c2a8ccc81b0ded445688a829aa32f1a0433f8e111c4215348648e1ea32b423c3e9512b8c36)) (q (ReplayFast.packedGroup 6 0x377404f8053241e025438088190dea36fc6d1802900f948466ff91cb1c0d44d689a87009b7f05b40b88e03241605bc6f8828302ca377404f8053241e025438088190dd247046df802b022e017a907c07500e2379c906d2011b45482e340867f08a6115c6fd90c91bf1374e0b2816f00a60bbc8e18e3d013e045402f86e90dd6206440d87010e221bdc6e9808f04ee09f475c8ea7224e4804122807b1b6d374e0b781651c7a045404f81711dee014c340867f2416374c05680fb092e3bc48648ef300ee114c04a520b82de059471e809f02e23bdc02991c11b6e01c48da8094a4133ae41778dea8dab005c04a86d50d951d3e3e6874ea27705cc1834e618cfe398489d8ea0a40f0be48e3520582ea3aba901d2031c4d09560d68254a4070cdc758479390121e4a3cfc7850f3d480633f8259047d341633e867f1a0a3a7c8ffc6010bd1461e8c38094a3fb1c0c04a51fb866e1eae04a87ab027d42a604a846921521c028fcc09f02ca38ba8fbc0af015a38440b68de4a3eb3a8419b8eb8a3e7261c1c142558cfe095412051df8226477a8f8d17702fd47be8b886f8a3db02cc07c4235866e08d28f5c07504692bf633f8bcb11be2bf28f4c35906fd479e384809508a645e472451e590461dd640e8774a3c7014c04f817f01f2458439651e18fe21d328efc1171bb947763dc87850dfd476e3a787cd0df9476612f9192930f203c3c546dd8dba1ee245ec98701a222f28ebc40b1c39474e3a7801723a31f3436b51cf82da19f433f81710bd2380c34c8e06a39b1fc438351cb8c0617a2371c6e30f7d471e33e838706f143ae20e84728ee743ac3b9480f9022203a481c709012920a670d816d1be11eee3e287d110511dc640e87ba8c3f0444168422d855e0b42069c6810cfe034c1168771120605b430f8eb91be201540b28e3d02e23bdc8e58ea70486443401181ad1d1a111c73482771de601dc22991c6a397029433e867f00ea09d48e58efb0bd217b42f78547222a464422b8e8d0ace3bc28e5c45b04ea01d405280950e063b4c40d8749042208dc0d28e8ca393084476951c7a29e3b4c861c2271b1142ae734887784063b4a43ac2431d4d187e0b686870d06187c43a91cd237d21d634386330c4e1a141878309221a080c18c826b15b1187e34386330c4e1a141bd8ad910ea0c3c184910d0c3d21d61bd867f10ee21d485547478e8e430c14c51bf8cfe471a56cc67d0cfe296c561835914dd240e3b88e1b045a034c34386831206384456c839707360c648df49039c361a1c33e86830cfe443448191c914b62b0c1ac8a6f06320e5a8e4c6870d0a4722481ce1b0d0e1a1448191c984d6080c70c51c790ee2f2a481c67d0cfe240c52d51bf8d0219fc0b38dd905de2e4a6ddc0570cfe44640f8917d1c252b663b88dbb15b2059c7044dbb9c22386c31986270cfe376418782ef10ee2d2a56cc22d1c2e1dc470d86810cfe0df46294771845a05bc8d78e168c3f080c135422d81a608b40b780d3045a19f430f8379070e386230fc0d30c3e08b433f877105420a9c8938abf1c26083433e867f1c2209f48c885470b7e17946dd477181a608b4319862702e61dc4111830a8ee305dc71281731bb205a4704820104161dc48868e0d1ada4414709915508b60a048a7461f845a18cc313867d0cfe2b0c150837902e6088c106830a845b08b431986270c3e386c56c82a110ee088c8ec4ad98c3e386c11686330c4e19f433f8ac306b20d8c5378a4306324762481cac306c6290a43bc67d0cfe21dc1aa836318f121de33e867f176a0d645b0461f8446187a3c3c37f0e1b1e1c3b9461f82da08b431986270cfa19fc184861f05422b0c3868a428c3f18cc3138309045a19f433f861f16c231e4386c3631da5187e3198627061208b433e867f1da60d641aa8bb4845b18cc313867f2156296c1508bcb045a473c0b68223061246fa116c16f0459034e386816f0e1a187c069822d9c3205a4704867f166a08840b9822d12051c3630f80d30e1a473a43ac35d16951c3685586330c4e19fc0b6822306122d2c8e88ad91795187e06990ab0c66189c33f861f0e1a05b48e488751d72471c43b8bcaa38f1a1c34191cc90eb19fc343868310ea47345e551bba1ee0b3a43ad1c902da42ac31986270cfe21d443bc35d238e2d2a43ac29105160914893816d0cfe21dc43a8df11d4e46ec12382491d1a39a46db81a50436470411c8d891ba61d2c8e1811310121bb402f51c982da42ac34386330c4e1a0c33f839706122f2c8dfcb4b15b30d74769470d9c32385c33f8245047e384c123821d1c19187e122867f224e05bc7098e19166a05a40b991bf12063824116cdd9022a35b2069c0d302de38640698245224e1a0433f8b3502d205cc0b78e091bb2384c8df8d6d022a2502069cad901a63ae41118ad91da5034e0698ad91c3605b46f88245224e3a9c116861f0ee620843b08247049236dc8e08dd3015a1c3446fc2af059d034e56c861f0ee620843b08245056a237c0b791271d4e08b40698e8d238b3b4c8ddc203041239a41238eb881a705bc12291271d4e01d40b68df11da6034c1238eb9044236240b881651dee38f48a791b588a62ece8bc8ef281a73b4c122867f1cd20b3c10d82151b123ae40698db704923a9c518c1ad0481034e05091c302da37c48e08dd3015a044c51891b501a5) (q (ReplayFast.packedGroup 6 0x1c5c3f887410e222064374809f0cfa19fc3c0913100be0a14002802d0f2a07d60fa85470bd91e5675882551cfd1e0608a809f0def09f489843f183561a1c0bd80f702be0d96029811506ca47b438888190dd21c5c3f88741022a027c029867d0cfe44c402f827704fa0a14002802d1cc207d490085470bda3ac21b2c115013e03dc898827704fa385c9008e12835703dc08a80531c2201cc05991ed0e2a2024391814081ef1a0431986270cfe05b40b7817102ca21ac3c080f703560c3c7468e9b1c5e3c2c74091270486091401184471d2601dc90a81151ce247e40bf91e30e5e47dc3f88dc90df6470403d8dac83571a0433e867f221a06ac1f88e2b06c90fc603a807722f23aaa1b2c1ab221a03dc3c0816502e205bc0b6805307e23a9c719809f022a0d9404a87050dee2024001916c86cb4434313867d0d0619fc318828704f23ac475085ed0bd2180c2b3850d095e3aa424b8cfd06ca2fc237bc78102ca44347198115013e1e521f8c78102ca05bc0b6805307e2370c8ef81151c7638f437b827f0052025438088190dea01ec1248ed89b870fc407b878102de014c6e18003238603e413f916287e3059402d809f0fde0fc471b4dc382ca016c6e1921b02de370c736913580a64442736c27f04ea3ae26e1c1ab0f0204f4069816502e205bc0b680530c4e19f4341867f0c620fc43ca809504fe0a041198efb0bda17a430185670a1a12bc778849717e11e5602991348def369c8e08dc287e304f406981650cfa19fc04f80a31c9a45e47368e48835744343c0816502e205bc0298ef71ca23abc04f807504fe06ac04a870110321ca489f837d1dca082476541ab82e21bdc8bc8f1c81ef1e04435816502e205bc02986810cfe0bac0d58e9b1dee3944886809f022a3abc772807504fe080c73d802d0342453c02f86e910321e5436386f71e3a43242238f1300460e841d781ff002e3c142a380f708160fc237bc67d0cfe114422a8f131e560d6e2b385ec83571e04435816502de014c340867f035647e47468e2f022a234c7388f0b1d02449c12182450046111c749807706b6206c37b807b1b5a4804742837d04f2445a1adc7030e5602541ad817e9e1721ac73888d30f020594717811502de3a348fc805300ea09fc8884e71805200ac6d691c11b91234e340867f11a506ae340867d0cfe06ac715c45308b6115c3fe85ed0ace110c78541ab8f0205940b7805303561e5440c86e91c5600b473891451c7939c6715802d03561e5440c86e9221a1e040b280531ce238cc8a2c09f233d39c60d5879910121c140b2805300b601d413f8e71012a027c3f78ed9841238da736c58b23963952715c1ab0f322024382816502de014c8a282031db239a4715807504fe39b28a2c1ab0f322024382910d02ca05bc752820700ea39a4738c05304fe38ec736c09f012937d61be829e83571e040d58df5040e014c02d86810cfe39d486484471ce20e841d784971cda0fb276cd10d1d4a080c72e4df58f02014c0b782eb03563b648868df522993b66340867f1de643242238ef100460e8424b914503fd37d603a878102ca09fc8a782111c7506ae8868781027a034c0b2816f00ee06ac2c58ea71c660a1c7528203229e39720d5c2eb0f02014c6fa81ab0a8e45d490785671ce2080c76c520f9cfe080c77441ab8cfa19fc0ff85ed035639fa6fac077221a1e040b2816f0cfa19fc90785ed00ee4434029854722ea159c7788e451bea3aa2907cefb1caa3ac46fac27f229d1e06435813d01a605940b8816f02da014c6f28ddd1be2380c886809f2416379c03a827f012a1c1440487990f020bac6fa8dfb0b16473c7034df580a61a0433f90c9088e37e401183a1075e07fc6fa854723cf102c1f7478182da05c4701920b02de37c44358de5221a379c13f81651bba027c0298075012a1c1c3f88781239e381c34c836d06fa37bc1048deaa39f19f433f855f0bd921ae0b2817102de05b4029886b23ce37746f88e03013e0a0c90591cf241e025438288090e7e45f633f911903e245f46f351cf82da05bc8f38df1050605946ee809f10d618cc31381eb061e04f406980530d0e1a0c1cd8deb06fa215c8e751e782ca016c90e91e72437027c3f78e36a3cf21ac0b2817102da014c90d82832262477c08a8dc31ca247046d3807124461d0c3e691e6a44719fc88c81f1244345f4719513180a645a43e6874303e200440029130a43b21ac0b2817100a619fc90d828324424874728811522d21f343a1911903e245f4757516980a61bc438c9168a443486c141886b02ca014c04f80971b4e47049008dc31c66044c0569119226603e290ed21b050621ac029867d0cfe48743f887070e8207c40fb800f0a8e02542f6845b0ff9456e8ad81f6a43f47fc72a521d8e5e486c435816d02de18cc31381eb061e0594340867d0cfe2e6490a869916b244fc15385e91ca9486e0b7816500a6470c71e809f022a017c90cc6ed1012485e3968180a42b1a0433e8b9906b22d0a909ce49219239126e9c09506da1c1c6dfc7f10f0121ae6e9813d01a605940b7816d00a61a1c33e86831bba37c404f82831b7e0e6c904837d239e21ac1b1887ea39f05b40b28ddd02de37c41be81711c06482c33e8095222e1c041228819224e1d546f3829f046217bc8e78bd09b7f05b40b88e03241605bc6f8828302ca) (ReplayFast.packedGroup 6 0x8fc0118245088e445c22a8f1c9927014c14182ef014239c46dd807301ee37246498e910d32116c6e94e918cfe446c9018245047d39c633e867f0bda17a42a385ef1ce207da6ddc28301ee19f433f86c91b761cec39f881910121d543bf836d0d32389c2f485ef1e2e385c050829e9b5b324c19b8e611b5a39961c885c09b5b3a9412a8e6499271a045a1400981ee36b470d80671c7a020c43a80ef0c66189c1878e5919262d640298e911da600247858efb1e2e48240508eec9e2f19fc33e91fe9e173b4c07b8e1b00e621d4077845b1e12088c9044f09850a014c05080950e021c1440c88090eaa1cfc14f81f30bde16dc2a3915e801303dc70d807310ea014c33f81890722482405082771dda3bec22d9117048a08fc7538009048e36dc8c98e689ddb09dc33e867f0bda17a42a385ef03e639c6862829e9b5b019c5ac808301ee19f433f81691c1239c46d6827704fa0a1471b8e331caa449c15285e89b5b014c33e867f1c760e1c71b80a11b5a39542f685e90a8e17bc14f875910121cfc0f9917b24413b661218e329b5b16d42a54b5980ce03dc5ac8e591b5a386c0b48e089cb305ac0bb8e3c9b5b03bc0338b5919260dec04186330c4e19f433f8e71061e38f47488dad04ee09f41428e59241136b6059807300a636b477a80a3089a44da755c70310361c840a04e9787fe101c0314dad9c7a3b4c43a80b300a63a5c0f987430f9a36b274bc67d0cfe151c2f68efb0a9a3bc420e8509217136b60398dac90072074401861a9d2321d4059807300a61a0433f8e9103e21d0c3e687090e3203fc24b8ef121923bcc229809501463bd42848b8c9d2319f433f827704fa0a1475c8e599d4e3bec72c823e9ce3020c033867d0cfe05a41bc82eb1b9209dc13e82851c6e38cc72a91271cb30a8c2f44dc980a602cc03992230e861f346d6c7270281324e77b81691ca12d6604180ef0c66189c1a982ef061e485237dc6fb03ee1d0c3e68709012a173c8d68f2a8df719f433f85470b9217b479546c99c4a05ac704408380ce03bc31986271c5e05a41878e8d010607d6340867d242a0d541ae8c028107019c717816b1d36234c07781691d1a18cc313830f01ee384403980530cfa19fc0418e9f0bd217bc0fa8e81047e09142e082a51d0a028413c829c8b831a0433e8b5918b20d8c5e141f580ce38bc0b48e8d01ee384434083371786019c71781691d1a09fc33f867d01063a7c2f485ef02d63a6c469818903ea3a141c88e8883eb03dc708807300a6028414e82450492091c6d691931cb1020e0338e2f02d63a6c0b48e8d01ee3844340867d0d32020c74081ab866e300a041c0671c5e05ac74d81691d1a1a6414388d301ee384403980530d0219f433f823f048a316474483911d0a028488b4067810606ac03381f50b820bac8e38e888b83020c0d580670d9204548f141f5835605dc04180670cfa19fc2a585ed03ea17a21f2c3ad07a907d674d817b01de189c3418631236e15742b98e970a1a3a442578497081a324a033c177022a027c02981f50df621ac396872f10121fc437687150e7e1c1c3ad805f022a014c00180fb092a045404f805300ce101c1f28e611d9609f48bd84970a8e100c75f43e5800a000404f80530cfa19fc13b829f012a07cc2f785c10bd20f92435c1150f03027c0bf46fb822a027c3c041f583ea0bac0bb8115013e471c77286fb1cca1e068f882148df703dc70c8073022a027c02982551d4a3c5c13e809508a645e476e421580a61e020d5c083022a03dc10a81ab0df6386a0d5c2150356045404f8283226106ae10a81aa8df702cc8f143f1866e0da210ac083042a0fc474644fba2e21d621f8c3f11b5a03dc7088083022a027c33f817f07c61cbc1b083370fe23a043ad823f2402091414c8e8487e303dc70880730106045404f867f02fe0f8c39783370fe23a0437d823f048a1bda1f1c0b300e621ac09f421582f603dc08a809f00a61a1c34182ef1c363b4c43a807301660fc40af8e7102fe0e6c396872f240220243f88ea70d9e1bb438a870704fa03ec04a8495042a018400b840707c60e841fe8ef0842b00b410a8e6887e30bbc27d408386f6020c73883f089f713ec08a8dc9004e00a40428db69b93027c029921900c121d633f819d034a21d227dc17b01de03dc0bc8dc909f63bd26e4c40d1b92128c77844fb81ee386c059817b01de05e408a809f00a613ec07d87119e121c4227dc6810cfa125427e84fa9ce303dc33e82eb06f20bbc70d80b302f603bc0bc8115013e014c34081810e5a202437687151b6203ec24a84fb1b9213f477a4dc9880e10342078ef11dda370e1d683fc9b630454682c09f17e3014c033486b8e42206c395818087e30dec33e808305d60de408a817b01ee1a1c746835506ba3a2448483f10e2f04cc0ae43f18cfa26ea1b2c0450109020e08a809f01ee014c1f881f51c2201cc8f687110e2e20643f886e90e0e0d9404a80831cb21e06016805e8107027c029805f004e00a46d691d901063a1412e91b08def00a403d436591a63a6c0bb8e8d06fa341474241f5822a027c07b879506ca385c0fa8e0d04aa1bdc70941f5822a027c07b80530cfa19fc0cf913122d20a143e68e270e8607d21b2c79506ca045404f805323da1c4440c86e90f0236c4014805e8f2b045404f827722611e06029811523da)))) (q (q (ReplayFast.packedGroup 6 0x17b42a3836b02ce03dc02986810e42382404f91bd1052090c011819d088e1bec03b8e209053455470981a50df51c86381867d0cfe020c2f685470bd20dac0b380530d0201cc390882910ea1bec2298457242521d605080a31c6e180c72648298cfe06740d28ed88e43027c03980090e0619fc33e80830bd217bc0298f1710521c8404a837d22260a7a414c67d0cfe17b4229845710520df4776819d034a090c8ce48298aba3afa390c0f7010620a4039870300a61b7439048299e2e385a390c67f0cfa020c2f485ef0bda3c5c2ae85ff1d7e3b1c206846880131c0c33e867f010617b42a3836b02ce05cc033800900a620a471e88751dee01cc04f91b50df51c0e33f867d010617a41b581730e420a0c13b827d1d4e1c0c75c47218cfe19f404185e906d605cc746827f04f23a047428703854608fa041c36b02e6020c37bc6f7050a0a1c74646f79d3e0a0c77d408396b20dac0b3817300ce03dc02986870d0619fc0418e9f1c4e3bec79587fd00e6025438087051032202437487330e7e1bdc7588243047e06740d682451cfe00b437d81f100c607242a382eb080e14bc77481f50cf617042c382a707351bde07b8e2700e6014c3fe80950e06206c39083370285020e5ac836b02e6019c07b86810cfe020c74d8ef71c4a1bdc75783371926115422c8da3a2de3c72649c6f71d5e069407b8e2500e6014c340867f012a1c0c382881b10121d243cc82390b163c7486484471e260e841d7854d10ff479c78246f781ee389403980530d0219fc1218023033a06b42238e7b1e3a00b422a86fb012a151c2a687011e262064649408396b20dac0b381730d0e1a0433e86830dee0e6c041887f1b4638bc7468e851b4f1a646d34da39b461a0c343817302ce0e6c340867d0cfe06740cf88750486398434c8e331b4f0df462c4da388b6014c03980950e0e1fc43e5870510121cfc38088190eaa1a0c343817302ce0e6c37d81f10a9a0bac6d1854708b619fc7788ea71d72090c11f8023048a101414d84950b7e13926d1c69903ea1a0433e8c5890ff1a0c343836b02e6059c1cd845b01ee19f433f8e111c36382470b8e130d320df4121887f033a3c22041c6830d0e0dac0b981670dee0e6c22d80f700ea020c7088e1b1c12385c0d2837d1e111bde22d8b5901ee014c340867f0dee034c7088da322aa384c8d980950b1643242238705232e387c1d083af101238743cc91e69b4703dc029867f04864804011819d1b4a01c401480950df61c042a3854d1032387c649c6e91d2d1bde22d8b5900a601cc04a80830e0e1fc43e5870110321bd41b58173192601cc33f8ea7047e480412286f71b6d324e34c84e08107116c5ac805300e60254381881b0f4e1c841b581730d0219fc221807308b606ac779858b010506ae340867d0d3206aa384c6810cfe1c2471e4b5986d6059c0b980f70d0219fc04f80a1012e382471e8e551c6e369c90091791c661c26724836d866e162c5fe436b80ce002407b80530cfe37646f28e0300e60dac905836d1bce090c01187091c0e0a145ac86fb0142025c9068dea96b3151c2a68df908420ffa384c00901ee37640338e030cfe0db46f38de5047e482c1b5807300a619f42f685e90a8e0fc437d8277054637aa37dd11d03e50db600480671c06482c6f2836b01ee376403980530cfa19fc13e836d1c0e17b42f4854703e61d0c3e68709012a0fc605080a31bd6180c6ff436d8012379413e80671c06482c07b8dd900e6014c340867d0cfe45e46fd858b1a4e1a646f881691bba027c04a870310361c843d380838876004c0a04067801205d40bb8df102d637740338def06fa088c6f54067801205d46f2836b01ee376403981771be20a0c0b58ddd013e18cc313830f00a61a0433e867f00ce07cc2a3836d0bda37ac703854d1bf243246fd8455012a1c04381881910361bd43a480831bce0cdc2c5823886db0dac07b8dd900e6377404f8df100a61a1c3418289073646fc7768e070b963c221b5c67f033a06941218de680cf014c004817502ee37c407b8dd91bca05ac6ee809f00ce01cc14186330c4e0c3c343867d0d0619fc3a1873b0f9a2064384875506d648241cd829f237e17bc84385e91c0d0dae0ba800902d6377404f80f71bb201cc6f281771be20a0c02987430f9a1c2404a873f10121dfc3a586fd0cfa19fc0418de7034a0cdc1b582390b9e47fc703408381ee05d46ec807302d6377404f867f047e480412286f71b45019e03982830d0219f433f917d0e861cec39f87cd1032202438487550efe02541b483371bce090c11f8023048a111c14c8dfb1bd6115422492108013014c319862701de019c0418b5900120d4c14182ef061e36ec37d836d012e324c0b58dc92446369c39f9201101238cc3bf83f099270d4c07780f702f20bbc34085c103222e321b6c2ef1b7602cc039828306a603bc07b80531cca05e46498dad033e07c43a1873f0f9a202438487190efe025407f84dd06d9399617782831b7601cc029867d0cfe05ac6e492230e861f343848095243e374e340867f08aa11649094c9386a603dc0bc8ee51cca3b2a37dc06701062d6400482ef01de18cc3138353061e36ec1418053051202847388c931b921bec7954dc986a61a1c341816b0736170237dc073050619f433f8dc91d5e0cdc5a886fb16953726340867f0486) (q (ReplayFast.packedGroup 6 0x1c1c04a4c93844e1bde34386330c4e1a0c18383f1872e07d21b5c4b5096201ba1adc0090cfe0d6c70d8e211ada384403b805705063c5c1b58e2704aa480411f824308aa38346d28245003600cc03f809d0132388c85a8e0886b7324c1ad80091b26088476e435b9e2e1bdc67b816b06b60954900822500e600246bc8d9f1ae235d46b1805708aa00cc04c918886b718cc313835b061e3c5c1f84cf78c66189c1ad830f1e2e08945f7c0090d0219f46bc8d6b1b3e366c1778bee86b73c5c0b38175044a00243438d9f1b3606ac6be920102be0d6a649c00916b10fc611280091afa0cdc1f8407fa30e01fa601c98f06ba269a1f8c0090cfe35e46b583f11b3d2fbe34c8b98976700246b880a71b2d2d661128d8895b317c423248d3a2721ba22e0c57508e507d60fa85c090ff0df42e04877a2e63b3a43ac54f10061f823fed15b01291f2613e91188f5719f433f91ca8e2b19f433f87148f4f1e5c3ccc81b0f4d1c8602980950e0220643748063000a1bea38ac5470c021792384c09522ba03ea364c6810cfe111a272cbe717da17245f243f185de162c5a543e3881e118a041c07301050bde177913081ef09e41418e84810702cc17786cc80cf441477d405da2e21d2a004c67d0cfe03dc03380a10146002470b8e2322f2472c1f1400980ce028c05080090d0219fc17b816902d60fc48bc808300ba139477b8f1d06da3caa272c05d22f20bdc0b486810cfa19fc2728bfd18061b2434c87208d931a04272800900ce028405183f101060bdc793850917f1139617b816900ce028c1f8805d066e3bd43648ef080bb002403380a307e244347548ead00ba023620d85650805017600480670142028c1f88083221a3ac417b81691d4e05ac757869902ce379c0598ead1d52023402986810cfa1254272841b0f923274404805d0e2a03ea041c67d0cfe17a40418ebf0c063c3a364c41b0c63142423843f185ee05ac0b481670012443434086270cfe18c41ef84af07e21c243cc833717fa2fbc3d5858b22f21b223d5cf2b092e381a3ccc6310c4e0f7c25786810cfe3bdc6f88efb092e45e43908cf68e1318c431383df095e1a0433e8ea71bce3abc75884970d3233ea364cf211e3a1a6436443f18c620bdc0b5862702ce0f7c257816900ce028c0508009221a1a0433e867f0bd20fc438487ab0c0647d43cc8eca8f571a0477a8f25066e1e6624b8bee8e133a843018eac85ef019c050809f001238dc38482f71c751c26033809f22f200248868e330f321c2472a479980ce027c33e867f10ea17a2385c70b01291c862c58ef28e07025438088190dd2018a376c053022a03ea033c009041a019a364c6810cfa300a1f1c009221a03dc1b5c0d32366389a1adc6810cfa1a645014203a2e21eca041c67d0cfe0d6a033c0670012084475a40678012473c004910d22920dac03380f722aa014c10180831c4e3954901816702d6381c79580b30ffa1eaa041c05301ee00240339149221a0dac10191550d0219fc37680830b160f8c04a870510121e6439087031c121b2471081672192111c6ec8e1f07420ebc24b91d707d91c861f180530d0219fc34c85c90e4205ac72490c9088e39141d083af07de102c720472180a61a0433f8f1d2192111c78983a1075e21fa1f1c6810cfe374c22d83e28e0719f419b86811805020e8aa8e331c2645ac0b380950106379a376c6810cfa19fc06986ed1c6605ac75786991a4d1bb619b829c87c711640b58da2853b1a0433f8bfc840744348aa8e591c7a386c77b8167236a37c404a808381663aaa033c0090cfa19fc03385e92292020c1be91c88107019c004867f0cfa17a48a486830d0e05ec1cd8083040644341b580f70d020f8c14e920317850a7607b8009221a4554029829c87c703dc004910d22aa014c77d829da22e19f433f85bb0b8a31e2101c009221a080c75382472155080e149867f0cfa17a4004910d01ee080c5e591bf240607f48af4203852619fc33e85e9001244341018bd10b723ac4123920e8407002488682312299020e341868702f6002433f867d00ce17a48a4839b0d02020c62a910d06fa471475340838012443433f867d00ce17a48a4836b0d061a1c0bd839b01ee014c04191550cfa19fc14e8c7d179a31d42e792031df5020e1be8efb010611545d9408381ee0024886915500a64452033c17b0012443434386830d0a020c033914907360dac101820704d5080e2f780f7001244348aa8053040604541f187030dda091c3904703a40a379a1f1cef702ea37c2101c5ef001244341f182028ddb19f41be870315b20a7453a85cf1c4d0f8e029802d00be1bb44048759053637d41238ea68407002488680f7040605d443b8de11cd2383472e833707c521de103800890531c0404a472180121c840ba82039cf6080c7724721822a37841018dee8e070df419b8a4a81070024340867d0cfe38ac2f780f7001244348aa805300ce45241b5809501061c0440c87551bea21da1b5ce6d04f23a9a041c095222a1c0440c87551bea3a9c1238e6880cf473c004c0f700a619f433f806706d605cc0b380830bd217bc38180091c2238bc7468e9b11a601cc04f80950e0220643aa87211bea3a12390cf170105002633f808306d6059c033805300121c84728809f1e2e3b2c1be8eed033a06941218eae8e431c0c33e867f0106) (ReplayFast.packedGroup 6 0xc0e18182ff0c7535ae28e85a29acf169c2d148298a8620a26b1c6a50bd533de157833a87cb01341f24c93859e43d43c4837e8da703ec85d86d28c131824302869484cb099c132869498b3007c0f44bef8d4a0de25d9c3ad08092d668b88062966b190431e8332964b0e9c29849418cc21a9a136c5ab04d509a6136869304d121fe13a91a3046d20a61d6841907b11f163d784628c371f1430d4821a2e22fc240ed17100bd206e1d683d8903301ec8ed82368e3f01d412381a10e3d2046897805e80bb017403148098f1e0e021d9c3b3076218ea403c6b50cc213b435348058e6e1d2a186c04b06191fce04d8033049a1fca400c4ab0fff108420147fd822a1dfa39dc0450e750c3616e80e8860b0c14316830c8feb45fc1f7409580ae0252005c07700151c7e13a871e8fe701c48b346f780e21bda37dc0570df51fc602b87fc8fdf0a148d346d980b21b6211ac07504690f8e05183e28fdb113423447e784f237d2041c28301051f8e13e919080c7014c031405f80a6017a032c05300c901860298060827f01cc09f41f180ae07c211bc075046d0506039814087df01641f7407b80e201ea1f6c05907d90fce02c83f2828701cc0a141f980ae07e20fbc05703ed03fe02a80fe81f7015407d40fd80aa03f221cc077087101f6038807c847301d411c443b80ee10ea19cc67d06711f5e40887e28edf20443b747d190221f5a3a8c81d0ea11b3e40486ce8e6f202439b47a5903220a2363c8190d8d1e4640c87a48f1f1e443c7477b8f221dea3b4c7910ed11f163e887c48f7f1f443df47a38fa21e8a3f2c7ff0fd91f7e3ff87e48f431ffc3d047d98ffe1f6236dc8210db51f3e41087e68f9b20843ef47858f0a1fd23e5c7850f9d1ee63c287b88f931f343f947398f9a1ce23d6c7f10f951cbe3f8872e8d97206c365473590361cd230dc8070c351eae402861a8db7200430d40178db6005a36bc6d7002d1b4e36980168d9f1b3c00b46cb8d96005a363c6c7002d1c5604f80530e291e0e02b87c88eff02cc07cc05501f10b9632082e485cf1904173459f8cfe167a357c67d0d5d1ab633e86ac8d5319f435446a78cfa1a9a355c67d0d55135634084d48b4719fc2d144d78d02135a26cc68109b1134e34084d28a8b18fc2a245a18cfe16822d2c67f0b49167633f859c85c7190417142e98c820ba2170c64105c1034e21b80d28ec70ed41fe4749808642c2004c0091b251d1e0048d8c8e8700246c0473f8012362239dc15501091c9635a86948e3f1d1c11b4715a3e2017a382c073015e04fa380c52900491a0e1a3826a8c3f09e4052837d05310fc68b28748873b00f404243958bfe0db628484748673177435986ac861f478439242558f9a1e0a10dc73f10121dfa0cec39d0d1a0e52069c07f02de01fc06991c706d9049e3c287ac81a708940d5807f02d201dc093821b04420bac0ce80d3024e01fc1c3816905120d4c00486810cfe35c46be8c5317fa0ce41bf8789103a1d8c59a83131282187c592419d824e01fc0b48077033a086e12a9201224e091411080091ada35c46ba8d63016600cc04c807b02821bd4107c8190e3d067603f8169044200246bc8d7d04fa162c0ce8d9e824f01fc9038009044235aa04ad119046244a203fc0951da6049c03f80950c66189c0b683090d061a1c1f84095824e059404a40f780e2026c126803300f50256093807f012a00246c9820f1d26086c73a819f1de603dc0b68dfb00aa0bbc0f8873b10321d543198627061e3b0c09e80d30d0e1a0c1cd8e49014a0df459d8299046209148a14095844e0252137c01723a21d0a04ac16d00121a1c31986270d0636246c0816504f20e6c6b88095221a0c3c43f409580ee05b40048d810fde35ac6b8805506fa09bc6b3811102e2366c22980950e022064394818484df00246be8d810d0e1a0434291c11ac609bc1248a66872302b408880f880ff002403f8209041636120fac02107b501fe093816d001218cc313830f00fe2d640fa836d844a06aa0fac39103e906ae0048d8480ff00245ac812700fe088434386830732049c0b686330c4e0c3c0fa407f827a034c0b680091af2364c6b88d6b00ae0a0c03b82ef033a367c22a858b1afa449c12a9201048a35d46b18099006601fa0cec07700ae002433f87ab1b2e2ecc22480950e0a202439f871503f206740d282431af9049e0048127035635b41078e188357049c0048bef024e084c1b68127221a473c0048d9f02d606aa1b6c36d2392049a5f7cd89041e3b4a4a1c10101910db6093836d0d061a1c1cd8213221a00243408d7d1b0233dc6b8436d824e00245f781270012250c78b81270416443400486810cfe367c1b68d7c97df082c6c449438416364a43bd1a10471049e0938e190012089c6b64429808610a2093c1271da60d6e00490c2824f049c0b5835b024e18cc3138876835700246be81ab1b3521de0fa8167061d0d6e341835b0d0e0e5c09391ad044e0c640b38bee8def093404d9116824f0d6c09381750c66189c18786830d0e0e6c0fa41278d061a1c1ad839b235a002437b8d811d0a38dc43b8ecf1d96015c09346f78d061a1c1ad839b235a324c00486810cfa367c6b88da71b3507ce02b81f2824f03dc03986810c66189c33e86990dee07d462c830f024e250c67dc17d09c202548e687ca99ef0cdc1be8bc28e0f))) (q (ReplayFast.packedGroup 6 0x1f2c38d46dd8dba119a91bc19f03e148d61189082a46716fc2a746e38dc619d2918c5bf06ba42aa917cf2f1f8e10347e4522d814209dc3d287090dd2000c02f522b9e1a103c77e5229834a1bea3dec1c10f79489e1159082903f207c87747578e6a1d5a912c5af0d29488e32580d3a3564392004c0d30011488624a84caa43f166c121521d8cde1b6c405521b8f46205217bc28305ed485687a82d4a42700a48884fff9fc204547ff52118816418a907c513236219d2906c6450d353b6617782831db1482e0cf91dea4130d6487e5207875210e2902d0f5059d480e2888530a2b7456c33a5201838214e28ffc5a7088147ee8fb8f5a9c2300540028e10a3f30d1c152839e9e6b3cd42048f32a3ef10342079060a3eb16c486051f18b621a52649c2ad192538261d18e08a3df3a1475c44fb89f60a6a8f6c1111e713f4e7e98115022e3e8a7e9cfab02263f4a899c1f9226603fa802c1152009479e1bf91e38f1e20aa8f0d0f505a143ce2d881e51d033a04170461b8ca6186c87940078dde1e6c20683ed000e01828efc2770df51b6636c81f2a3b318d431c81b8a3af067c8e8c28503e5473e2318b5996b21eca8e6c03d00dd1e4e3c987a8a39702bc0a051c98cc61aa28e3c6cf0e9608da8e2c0b301fd470e02a8902a383120c8dfc3bd0c7546f602683da9c4f389c33a51b5998a46d4321848109da03b44038df9096205b42579105076a178422045998b3246de1de8440a36b192465c51b3827a0cf245cc98301a222e28d8c80d0faa14c28d6c5130a32335a8d3c5df2347197c35350bf8cd218ea749c6c3217d1f061e487bd8f7a124c30a86190a6e453416847bd8f7a1f043ec87691d2546861e4919f8a2614c28cec1070cd212e48825197862a3b3a8a1c66306e6450a882c48109a63a8425745e58cfa19fc2f29104a2171a4c8854e9f8a263a7c2c651938a261f4c3e7858c87a316dc28c858c879f0f3c1e8802483eb00640fa519186ba0e028c4c39722ff0a242fa517da0ce3d84205906aa2f73d34815840b20591f463e887faa2eb144c8b9c5331d0b3a143ee516f83ae0ba28b6c5c91fd145ae1a986a8a2d30d141704f95849a3e528b3c585098d45960cc839ea2c7423c34e515f8382237a8aec5b50d39456e40690f50459455606890f8a29f14cc8a6c7d90ecd45263b288dea28b0d8c8494f998496091c7cc5015901a43d446f4f919f22092480a50e38cae438a8a1c6b70d5515562aa863a8ef31f943bc513f8a2614ca898c64b2251437686e8824a23b4474179512985e619cc88ec6e5102d39763208e5c9d5f0d1c757511b836a06dc31d511980ea09d44815113810e0d3c04246c780ae067c3634da3875a368a886c0b30e11440e0768446a1d301dc22987a4a1930a0c8c150c5833e0712861c0df05d142e602290b184b2021a855c64d0d39425e7e4840f1f8942263058472835b06b411e5087901e4222824c04100dd207e40f880a9e57144c84c4f278a723c9684b86709e43144c29b4f1d8bea3c5e37088129e27389c8454e079c0e0fb2787c43f0b493c2e2bb83fe9e1300a403e4f05809603a240ec81d0df13bee8f7807a9def02b40598f6c9deb1b2c375470980aa1c22779c6b50d4d3bc609a806e87e309d414c83f123d53bb613a81a1048e08da772c5f1053d3b7625184029db3458c07e4ecf857e0d341714ecb8eca1e2a763c2310b724122761c36322053afe28684bf08e53ae628885329d6b1544758c7cd0fa51eae3d585f49d5f0a841cf432d865a3ab606e82e29d57075c1704ea98d7a1a52076c48109a9039e076801901cd3a9e2dc869c9d4b169c34a4ea1876a0ffa74fc5311d371f443f54e978d721a52749c2d307bb185c29b43d387a600741ee4e9180923a361d783d49d0b1da41674e818c6e151273fc359067d0946038807504a139ee0f282e69ceb0c941744e718cd212ba736c669061139a61a281df05d1399635f86949cc30ab41ae82f29cbb0d1434a4e59857e0b9272ac34505c539463bb87650459393633481070611392626d84d49c8b14742ce4e41832e0e6271ec6c1054e0e7a71dc80d0ce538de36086949c67148428f80248b2301dc03a85909c5f062c2864e2b8ce6389e4c383809c4b05ec286425185260942711c2af0681388603b80751c35387e40787ea9c3b0a841cb4e1b8a26164a70cc6610d5d385e1d6841707f9384e024808486df0cdc1b74e1187de234c0314e0d8a461672704c02f08160fbc703c8d300c1380e24084d29ae301ec6b881809bff0df438a4dfb85de03e26fcc48109ce134a40cc27d034a20626b5c5a91ad537d612381a110fd37c602480869bd700b40314de7885e11d2380c52b0e01379621a806e9bc30ee41db863a90ef01d413f88770e1600543cf83ec9bbb01d413f91fa9bb30d34170487780ea09fc19b88768daf1ce436b4dd387660f526e4c41b080536ee13180869b6f12ac0864dad833e085489681f09b4f0afc1704da5884601ba6d1c41907fd367e22687a49b3712ac1fe4d978cc21ad427686aa9b2700a4207806123de01f26c6d0e906fd18362d385dd0b41181e30686070d29362628885369b0b025c014805e9b03011c402c25f010d04fe19b813e8393068411b8805039135f607280ed01820b826bcc3a307d91eae37087aa9aeb060403e8d71a3321caa6b6c3b307b1) (q (ReplayFast.packedGroup 6 0x47041df52998b6e4a629d3cac503822cda9d2c20706154e8e149932ea7430c9c1cc539fa3c61a729cec80925914e6e3cc87b0a5e3136c97853998792323a9cbc67b1fc14e56332863b0a4f149429347bb8f76126a91ed23d0a654c0e13c80a9222d3c8636093029d0b3a147905393839e07740125091a12249ea9c8c32f1c794e3e8ee8462a71b1e4437a523d8fb248f29c5c1dd05cd446613a9118a623192c9884cfd8ca2195c67e5163a2c61fda9acc7070f5a137a3e0c0d10f8143863ee87d50f1e1fe41bf90e10be9479e14991e69a5f34bc9ac8d38a6ef1ac49bb5389855a0344168537583824dd29c3c13d02b91e8e3d187da98b3012c62c5385a32a44fa9c1c01f26e14e060dd82e0a5274a4c9bfc5130b1d45d60e09174a6fb0a4c842936da6da0dfa9bdcecb05a14de600d801f01d145ce15681c122e54dde2c09372a6eb0ab48f753738b661a529b8c15d02be4dbe02280e8a6db1b843c6536b818e04329b4c65f0d5143862da835321c14d9e24192e2a6cb0ca47565363864a3ab29b0c4830c754d7e2dc932ca6bb16e4964535b852617d238bc1370e2d4d662db8d30a6af034416a492381a2248a9aac8130fbe15429a9c5b509b648329a8c08702c14d3e2dc85f2a69b006c01183d4a6970a4c36f52518ca24942371c6e309254d26156864b05e14d1e322864b0c8e2eba9a2c52103a215129a1c5190b6e163a9a0c16902b94cfe29081b8a67b19cc99dc64b0c922d5a99cc29306fd4cde1d78440a66b191487c53338b724832998c2190a894cbe8f3869ca65b3c74877532b8b7e17ca994c2470be942660e0864521314be635892f8a5bb4b7416a5099a1de4264406861724094c9e02683d6a64b032c87253238c8a191c673532185660b42986c51926194c7e332863aa29f453c16a531d814a482a88fc5c925e6447c85546df8dbe19c298dc5b50512183a649c35d19254c66792919ea5134a24979531788f233e298ac3c919154c4e2e4864d0d354c46156921ca61b0f9c9868672a61f1f34405530d90261f7c2a7530b83824c26288864721314c1e15686550db54c1628c85c925314c0e1538396a603199c18552ff8a36441297ec0d111614bee0e091bba376422a97cc6590d4d4bde0e092f5855a0b3a8dfc3bb237d4bce28c85c90b194bc60bd929ca5df116c88a52ed851209aa975c64918990ef61de852ca5d30ed422052e78b9242aa404c80910554b960ed826aa3770ab48dd52e38cfa198431d52e1845a0b441568b46a5bf19942b45259868e4962954d2a90ce54b7687b8674a5b74a3c3bb52d986320c1296bc3471d354b561aa8f12a5071ac494152d386ba3c4a968c13d1c454b3e010801d01d10b4e15682d2a59b18f435d8694a597120c01251f3a3e619ca964c65106ba1a72963c6b523454b1622e85f2a5871464323921ca583117428650e7a1ce33da95fc35921de437c67b52bd8f7e1f6a8ead1d504594aee32f8568a4df191c93783d0a5734ab495bd28f10494ad62df9092a56746ec33a52b1901a19d2957c7e90ff217ca942c2a125094ab632685bf0d35425e84b8f2e994b16e42e48ca49a5f16e42e48d2ea55703444614b318b72172459852a9a42a2032953c48b0c754a96242863a8b27144c2c991a0a54712140848e70a5431724849529f81a222ba74bc63d1d2d4a7635f850c9d53187434a4e9b8c7a3aa22c9ce9b0b254a6e35986aca5330f9c2a752978b721b9a92cc2a104e532a692c8ca8a52b16e484952938fca209c34e5091a122422a948cfc31f9a1a647e5528f901e43ba946c19909954a2e2df90aaa513387c87f528787923c9a942c1db04e54a0e32c86aaa5030d8c8dc91e5a3ca1a7293fcb310b922ce2924c61905a1473e05191ce9d8719447614d71813235c2919c09924913e663269232800f028c0034f919f323e42772c0a91dc9432602b90c886df09fc1b7525f8c92497a862c02d218949f604e807c9b2702746c9423584fe08d23f6c0a70fd91f9e05287e6a4ab112492a4ead869a3ab27a2c0311e8947e636091f8865b0d34196527b86ba43b2734c3231cd10e4602a8390a3931adc8e44e458b5239128cbc0dd232d469e35991a6a1c31ac487052798aea160c1ff52778a9a1b6293ac07300ea388a939c4a31c2d49c6144839aa3930dcc8e4526f9c3e19ca936c11505ed49ae2fb92699e2e19d2933c6390615499689780609bff045c0158dfe9c23166c2f346d99c221b62931c4f301d9498635a86aaa4bf11e424e525d8ca619243278d58a4b7496465385b7195549662df85b91945495e0cf828303e1048601f80bd02420392293c52700491b9e32286e6a4ab0e9421c52538aba0ffa879c34b21e548961a786bf244949462df869d104a1dbc3eb82f10c2e154275ac5111d7216fc75a524f83260d2435b8398a49b1cd439e50af808642ba8d8c6470a2246c433851d18a9a4742925c6230c3a12ba223c4d5088d1b9e373869aa49300c46ba51eb814a1c2288cd1eb0e9e446291fc49701f51cde126819f04ee1fcc91f837b0df21cdc8cd90c503e20b2c1758332a48f0a4c1c152458d621a523e1c6490f861262920c09f2481186e23c861a9e8f141c34a4f45813201f27a1cf431e8e10247a24f3f88123cfa921c2ef0f29490608a921900bd48fe126807aa47b204c33a523b9f4a04547d6523989be) (ReplayFast.packedGroup 6 0xd029c2d3851d4d53b62d594eb8a46167aa74c3311c39539e1aa908306fe4bb611592eca9cb108c1fe54e389461d8aa70c6b7068e0dcc70e54df82e2134a8b5c37f0b6a45aaa6ec0a10429536e2f091c8a9b319b426653eba7d60092a6bc66109f21aaaa6ac48127fd1d5e0508275034200b412382990eae0712a69c053014209d438347f386fa09e43f954d18d26057a3ddc6810d291e4e32787bb0d3d0f361d2843b0f260f32a67cf25234153361b182b50675532e2dc858ea99352649bf54c7817e030c26a54c58626369aa61c5db1c195306889815ca97f1a440ae54bd8c820b8c343863aa7b718ac9ed54bb98e62f241b18b5ea4ef116493b54b9812e018aa5bc0a70e151e1e84183550f0d52d635b83750d55478e8f19190a9673c5c2fb54b183061d6e397875aa95f45040a054ad805201ea07dc0b301f552ae0598140a9530d240af417f822a05faa53c0292481529688d823ca94710546e154a1875211441f7549f80520182a4ec43709a5525e00c949694670ad419e4301946608b452e42fb86020bec0ce549ba2821caaa4cc1a1048e0fc2a4bc02107ad5256011802105920ecaa49c07504ea091c88b54918a8e067c0f9548f869e16ac966548d8b0a4732a45c16702b9522601f80e8a90f043400c806ea90b0ed4202544f8b52513a17ac05500ae0bd2a41c5f324aa4ed2a40d1cd04511a0e2d7868288fb4584367847d280951fe27484d4a8fb02f4086547b81a2478227dc0a109f6018aa3cc19306924e42a3bc44908c951d69f2802501ae0b8aa39c16d095d46de31a91b709b11f1e26f814122821f1aa38c5bf228946262df8eb9232a1f541a987f923111f462f987d10a6150ee849943b265951be753943b86a650eaa36c4dd0e0d4c0e2269302831b0634a35c371033951a61a981eb060d519e3ef8826a8c30d14a305465887a134aa1ec3672879465694591951d71518e18d819303390c4618890f0a8c30c446d3543d8152113488b52af8a261f643f2943d0a651636957858ca8bf013ca03545d89e6380a86ec65121ba43b256cc0a915b11c0e02987028ebf02a414d84650f721d7aa2dc02b015e027c0a0941d00c1516622883a907d906de11f823d036e1672a2bc43128ab13f423854538b3617a2a28c085003a10faa27c51d0b3d5126a248788a89b17742cf544b8142018a1abc35706fd401609e94469fcf07bc2a84f5f9fce40147af47f588b2067c3fa54498eea511e157833ca2ef1534373417f813e05fc8bb8060a88b120427984ae9e2f3c5c3385443892e40caa20c2af0db53bd677a8062a87f0ad41aa82f0a87b4dfc0dd822b04d550ee144839684df067c1379256a50b0d1c9424eb58c9a3ad2003c44b000d3b9613d8ee4a8730444a0253dd869a4f72890c6c32241474620e90888e6f025c39b4ed980ae3b628acc05522b102561198094a2a701cc8a947f58a9a1fd48e85437881e00bc0304e078e821bbc02f800503e5000e08a8007081a42ec37680130006381a886c07322190cb69f2832ca8531ad4a145435809a433c0725433807e01ba755c34b1d5550c62da85f2a85f0d2c34a542d809a0f52a15c4f10a19438614990e1240150a6274850ca6f74dec9fd5427848609c2997c359265d4fae9f193ea8203040418554258692065c71e542386b22b82a10c6370c520c22a0fc1fb037150768a086eaa8370d240cb816291c70d64471541989a605c426c5417a1ea4d5aa0ac16302be02fc78253fd809a03a29e2d3fd18fd4d8624183bea4bb19a49b0494381aa250a0f3d25d278907560f381d4a3db08c41274fd389ce03b27a0cfd31e8247b479751afa35e1d0aa09c44300fd4a96123837ea083091c67b50118cca4a927cad0411f2a4042a06c681281950461ae8359146d503e1ac833ca81b4f8c85f53c9828e4f2285fc481217d502e8258f9b049a405a93ec03524f950260b78398a80f0ebc0124445888a147c1d78544a80b02b407d5403854a09caa00c2a5048609aa364c6c900fd4ffe1dd843e8c03147430041d5869a07529f6d3ed159139863288e60a7fb30a41aa8bbaa7f70d641c053f9857e42fa9fbc43d1c894fd62448147088213629f0c14509a94476322911d21dd439e11890e683ab07549f293f4a7ab4f549f053f581b20b8a9f9c3591679308e1aa8c22a7e300ac03053ef97a208c463c40c78616031c31d53ed9aba08c461453eb8cd24a929f4c23d0b454f9e06c8024a7cb0b041618024a7c70b149f146018c02167a9f1c2c7004948b602b922ca7c32f3c1b18b64a27744ec1854187828a061c0ae53df8cd21214163863aa20319a488053dd81ba0ba29edc639060d2d061ac835d16814f4e96493d30d394f661ac833a92130d5448453d79eae3f0c08b8ffca7ab0d749e9c359169d4f460bb93cf82ea0c129e6c14509b139c60858e7081830304061863aa1cf237c1ac90e6a787405487746018b560d3c0ed826b0c024f0a9e5c35925154f2624484d4a78f13bc08584aea78b191c68353c38ade17aa9e0c4870881453e0e0914e9fdf16e47f6c35d21253cee7f78f3b081a3fb29dfc6450c962ee29dec16d02b94eee2f886dca77316cc96653b7875a10029dac5130b194ece9a3866ea76316cc72e5271a52a4d7c1a99270a75f070454253ad83824ace959861724794eae9c982e0a7530d741bf51c18906))))) (q (q (q (ReplayFast.packedGroup 6 0x5a47968f6d1ef201cc141872086db028c3bf41f98efe151c0018f7d06da10741ff8ea1075a3dfc7bd807703f10db6a588f73050607bc7bc9553225e0db220ec00308423df20fcc02f0e05000ea588f7300063dac0b98f790506060c7c081671ede029c0fc8f2d081a112c36c854d1f0a060c7c080031ed6059c7b780a7089605b47b6807329623dcc02b81731ef20a0c0ba8f8303f23cb4206954f0bde1c1c3d685470bd61a5c27041f9a9623dcc02b81831f02000c7b581671ede029c225816d1eda01cc0b98f790506460c8cd9181086a04a40fc806f05d6010ca438f7b092a020e2048d788007060c7c0844b29623dcc02b80831ede029c00184971f0605dc0b88f791eda3bdc14182ef00e6460c8ac919b021e0454796843503f352c47b9904903f1000e0c18f8101063dbc22580a700061dfa041c1831f02112ca588f731ace05940b581691e5a3db47c18f790146125c041439585de495a17bc45705ee3df20fcd2571ee1060e3bf94b11ee6015c0c18f7902d205cc0b781772aa63dbc7b58f6d1dee3e0c04f807303f20e547be82f7083a42ec3768f77092a088c6e18f751ef609dc0179110883b060c7bc81771f06554c0b98f6b02de3bdc0b48f6f013e07e41ca8f7d05ee3db403994b11ee6015c37782151ee2107438342f788b6114c7c282f71efd1076a588f7304ee55521cac1831ef205bc7b6807302d23dbc04f81771f0605cc7b58ef72aa652c47b98457092e48fc91690bb1eea1bbc10a871883f3101c213841d1ef63df40179265247d060e0c181f885ef0ed4929418383060bdc7b581671ede027c1be818503060bdc7b581671ede027c0b68f6d00e605d47c194b11ee60a0c02b87290e5e1e9470384570a8e1e147be418385ee3dac0b38f6f013e05b47b6807302ea3e0ca588f730506015c0878f770cf620047be84570e0e1cbc1118f7506fa060a17bc2f7002a04547c2842f072a3dba17bd4b11ee60bbc14182f70bb23dbc04f92431b5a555a38cc2191ee10bde38c912329623dcc17782f724ae0284aabcf712aab08647ba46038c0611d2897d12f17e1554e0b481731ede04547b55547a236090a3fed4b11ee605d40bb816b1ed61ff47bc526d88361d8a3fed26d1edd1e162298f7f08363a823bfcd671e5917660b381651ed61dfc7b6436d82d205cc0b78f6f0ffa3daa00ad55500a600547b7816702ca05ac0b48f6b1eda3e0c7bc94b11eee3dcc1b682232aa6176200acf77002a08447b94015821e555408a8f6b1eee19ec4008f7d013e014c0b98f79050e05b47b680732306466c8c08785002a125426584070856551c1f74015802a0fca400c4210fff12ac26547858a8e15344008f7c8bb30a1c34c80730e16020c3c28495092e17647be85470ffd555622c845b089e11547be8f831f023dfc20d94e286db17bc1118f750be23e04217836caaa702847ba47fd8ffa3db2aa8c449074a10ea899c20b033907e67ba82231eed003e02a82ef001e460c366919b002207e2007c00d001e44caaa7c44d215155362f8829aaa9709e43d2512d80ea09fc8c141f7a25a07daaa4c1f1225a2fc2aa3c3a31ef55516051806284433dd41108f76aa87091c14d5541825210a2914c075245154ce09c8f76a96308447bb4d67844e3dda2f6c37d2961097e12f8df08ab7140425745558ab615522b3c41924a510162b395331ace1014a4285ec9acf359c25895409acf54cc2b38ea107fe17b601183b903fe359c1bb85eca1e30b84878804b01c95506a99817702de03b465e553f8b5e0a8ca87553d9e8222daa5dd4bb183e0d545d7553b975231ac1aa8c16aa7354e45ae8363178d54e61ae8359168d54dea5d835d06b22d22a08c4a9093e18ea48ac9151472292c1b18a74922b5044524835514c1242647189091229238e47188f6a78b4f549e24fd7a1162ea27c5c36317893e1e7c3824b048e3e2a7c3cf8704923f5aa9acd7f06fa361aa99d533076a49e2453c8a701a22572a99c5672a6610141dc8d670bda1acca998567080a008c0ff85ed0cc61aac27b84f119793ffe7ff8f58aa67159ca99868b0b4e535c2f655338bfa54ca5acc0a316b251daa99c56729ae17b42d183b924f103f608a80fcaa6302946fa552f924a54b60688b1287b7013c1ed552b809a03aaa94d14b0281549e0998d82a3bb477423253f38a12133240dc0491035261600983ec917722ec068898491c7238c47252aba5562632626c35d27e52fde5fb8b8b06aa313272ece5d0692039aa92c2930f0d548e84590df21054a162d89284aa433f247da8fc11f76547e0549498a3c7478c93d4fb3849609247d948d38052234ca5c551d9ffa04547ef551b82263f0a9bdc2af26f554661188f949c3b0d1c70e55178da2511aa8ac02300420b22a89c1d727b93a5e2d78e968e4b19f43925511810a09c2a87c34b03ae09aa4a0c4f312814e7e1ac939f27f553c612c9156966f18f432094f1166d39be2068e6ea40b15a42c343dd8faa0f74902550d8146028476241a7833e069c167550b8c2e0b3aa84c8d328b144ae8958530aa0f0a1413b8eccaa0b067ca81c27703e5005600a81f2aa03112c23154ff8c7e53f61e98ed4a9f708746c154f991a60192a7bc1ff045150de0519436a72306649c854f58c7e0f4a40dc63f103553ce1e98d8a931703444c554f181a2255aa77c2af0462) (ReplayFast.packedGroup 6 0x57267e18ffd02223f7a0d9c20d036609a213fc28304fe408aae3c19f2af60032ae2c39d0451570e13a81c8ab83166426955bf86b2207aadec4f324c619840b786aaab7754ec88255b99fa6139c0b2850caa77129c0b680ecaa7354e4a9d49418bba2502adbc359288d56d631686250c6618e4aa34b8b8c9619145c555798c9a55e2006c283001953a61a394e8a9a701d4a694ad9889e2b62903c451240d52c633f94b08107112c041517f8d6645fa3fec1310ff9544e1949512ab671a942f455b186325382a47c67f291d527e04b949e8d070a9434154b9805252e2a26c5a72899063618d818c83cf19b40f354038b5e500aad7c43124ad530e2d394c2a80316bca00487780b221daad6c4812831031e16380c6aaab0d1ca1353e98b4e4fa29fcc64127f142fe34090be83cf19140f35403868e500a9e3c669278d48e691c9404835f012c0d75111813206023cfc0570f3e55540f791108f3f1e7c379805ea737114c92a939b07c556ae1a7823c87af01241d783d6871b0e141c68694ab53106c86583b507fa3f4c23852678c56499a8fdd1fb20d1451e1d69146ab4f4fec4c3c98721dd569614785c30be9568e22e85f6ab430d54ac9559f8632537aacec0f50231537e35b94deab373e2419d55998842494aacbc34f1d2d565618e8e40ab270ad4871559183fa179a78ecf1d0ce14e1e0659386ab1f07f496c5415a82a09caac6c5bf0c9a3f52ac5c1950a1903ce07986d4a3e318fc8f855898b5e3a4aac3c13d1fa55616a1f87e3210517b605285ec9eff0d1c3608f7eab0712448d85581838247baabfd57f1aaa17246ad557f8b7216fc6a8557d9ab2357c2db8d5caa3b54747ab4f61a00e3fa408a8f60a42701c40298097242555ee39e919901ed55e628c85c90aa155de27a93e0aaeb198c183c377060d4696264846d0995458e2f5859c9fab458c2f947d18b7e1f427c4c07523493e1e7ea8f871f1155ce2df928b28ce1542ab8c04d219e03a2ab7cff71fb204547a64317862e369aa6fd4df0d5555b62df932c844316a4110556b856a200a8cec4f3233955a62258464aa1707043ea90f52a1614caab3c50f0c2245742cf45ed8bda1f9aab2c42d07a5558e08a8714a8b7045ca2d53a18d7a0d149d054df8d6e05ac1cc4149a9be05227edc34d25990f6602692cf07b13f5603c8f871faa09347ed556180f209247ca555f9bc20ff2aaec01b003e0392293c0e101b2149aaadc04d1ad955662dc937eaaaf0c948b4555588ae125c1f955538cbe1aaaaa2c35506c630c2aa1c453087154ce0af804502b954a60298277222153961189342a597030c9655133a2664b623bcc58f0ef20ceaa58c5ab25ad50be71981e51edd4ef66f08400a6db1afc75252698c824f94364863a96af2d045ab52658b4e16ac15444eb89d64f8292bc131286548a619493dca2ff17743544ea58cfe3a928acc34b27ca0b9a73ac3451ce90c461a2946100960c4218ac2bf062a037c1724e4d857e0c547264d11997a177e68885df0c861ad4897c4f10d4d44061a7815c823319d408c871d102939ee15f83152201177e2ef8d118c8a332267ac34b1cf52e469b685f497070d2c0eb94c48bbf2e442ef8d11170632f2622c3731b2d2e0e3258cf517062dcc276914318692e0e67a86490c962e0c6228373225e39044f7512f8c92192c18c8b8299eb16d467a8d0f88ba49a42f94cf599ea13b43248cae99eb1ad432192610a1a0d4c67a4b918c8e2e446874cf582f6389a5c8c6470c962e443248cf506ee365a688d1b51a2126260688988a21b03444c0508d8d161a4c1cb4f859fca3f240898f5c9f0718ac31c83089f0308340ce4e418d860d247204f7f854a0e5a7bec6850a893dee2d784728fa314443e84f7984fa48a27bbc13d066e136421b911e9eeb0d2c16180d91cf53dce320942e9ee316dc2f94f6f8b6215127b6c5b5289d3dae05291149e5b53348dc8237061e050277bc363056a03d488e4e49a3720d8c09e8e49103d38de11894cc9c0f16aca76826b0b6a45fa6d6d3bd0275369628993109acf0ab4a3d880d21192d6631b8629060d242608780e71e8123e61a48e3686db02941b648e391c624241ae836311f120061a4839a8ffb00fc6d24785814e367a3bfc34506211c8602494068e3300bc20795448ddb157420146d984ea550a2ecc02f081e2d622b3c40d2a89107639c86f086db09ec8c142f7863e0672110c51d0a8907e62ae8da324a6179c2c383b90b5215120c1c42f08e501961d68566802b134421f400fa1761bbc032400d85de07c2001c55d1db900063bf8001080e060c7c0836d00063df4a588f73081e3dec6d18e1724e6151c2ae849509563e0c7c28f6b05ee0054142800f221a3de40b78f6c8003060c7c0836d000211347c1800d0ffa3cb2006c1831f0200042248f7f089a3e0c0018f7d0846538a000c0011e5a54cc0008f2d00063df421181831f020db40fc800d29623dcc8248f7124160882047c01d00dd00360c18f8106da000c7be94b11ee601dc039808f1efe3db41da816d02de3dac7bc800f092a5392000c41d1ede060c7c0836d29623dcc2ec8073000200347b6816d02de3dac7bc811524ca37ea2ecc1831f020db40fc94b11ee61c841418f7902e605bcaa98f6b1eda3bdc5f895290ddd13863dc8462883b060c7c0836d03f252c47b98d6702ca)) (q (ReplayFast.packedGroup 6 0x3244877880b211e20343ba8b6906c646e4876813d09b603b426a863926c6132a626cbd30b3226046468c9121de4a5495a880d1016205c3ba876b0f1e19146158b69299a4ea4a1f82930fc52d4e4118ea6930326046268b52a43b00b49204c4d930255145de498193020d546268b6ea23748747064de1a23609020d8cde103614ffe2ee85a727fd587e118937ea7ff4ffcb0f56578bce1aa26c6cd8d2b41595628795d6aca71174a1856518462386ab27c6b52c9b11cc28646af8cbe1784357564b855e45d2b24c4f10bce1ab2b23c16f09e249828edd1db02c1567e1a4959ea9af05bca6b564582e612bab21c21f1b59522e0b6948aac834c24584534182de4d02b1fd55d05cd58ee3598ea4ac5f06ec75c47e18fd21f829b3c52926cd4f06274947f2782135a802c4f32c5d166680285810b3148763b185688b3316644e743398bba1acc19c86a70c56469e0b784d48b333214b1d8bd31906321c2cc963d191e32045818c8b0c9258822cccc87200a320c27491a717a61664b1e8c8f190232245b48479243958f624084eaac77320c8029637190958e6320834d1d4958de2ee84e91de60ce4315963582de51fa931c13d24c558ce0dd913eac6308c43bc562f86ea4a0a802d0051906321435884e92c5a273a6d3c2bf2c46369ab16c4731c5d46ce23b8619236651faacfc6632b3d5846246956aa00b32146468c83200a13a48a18c8717a6323c5b49611139d16663208663057e465c77984cb1bf2166485f5005990a323464184e9190e2f4c647962d139e30ac581961116d24eb43318a7724c20d3c1a9867522b6389c40680cb02f61dd4802815cac5b13a433e89cf2c222da433191971de6132c2408df90b324fe2b08c64b0ce2204c37092c52c223222a5ac65f29693896842924708ba3892b15c637058258a611e944cac4f1acc33e95e6ac4b08ac2cf5623840e55d2acfc3732b3d58861579319092243e29ffc67d036e4ffca52561f8c1a585ca26521d8c8e144415a921ca58b1ad496385b5258a38ba9ccc7f926b532869cc8ca0ac3b037c2665465aba25194012561b8e0218ea779c4e91de558660e793930a52575ab0bc529087d3db61158f6cab77132c33095ba9cbb1a4c72e51a38bc2468ab0ac32f0339493e1b9924eac2716ac34a51db82ca058a019c0330496068403d91db04694f9e07093e6a07b102c81e52998a324a62b08c51121fe20343ea960faad6583624692028feb0e8c3fa560b864a0d14b04c6c303320e62b03c4e7199158163618509073d580e0f28272a31b1b0c1a4918cac03034487d55ff8b56167aafec13d2ba957ee2db935aabf344f4374944aabef112c1f655f5851e57c2882c4e722094a961aa92a5210557ce1a7826aabe3191c2db8f1cabdf16c4a7353698d6a4da28f9c09f014247caaf6c42f0a1957ae35f95e6abd3144423c8653079244aaaf3c5af1ee54d562889354abcb0dd4a6f55e3840e4812af0d4a50b45047e0be91f30142047aaefc17502e64a0a22fc5bb08be17caaeed1012249413e8278f9f01523e5a827c09b013a413aaedc6890d220e7aaecd4d50ec54fae09494869f1f091c7c744cf899e4ffa92ec5b919e52e2e3248b8a8efb49749f5436f86de0cdc3be91410285575e340863b2ba31224ae855d3832a4402ae8c4870049443628e910cab97069413e8236a83b472ca0e805eab7b16ac295823b0b3d546ea8d8f56a2df0d2c8b7557f9a5e34ca909c113242555f624480c8aa5701cc3d247c58892029c87487c4915332241e48cd6907322a441c89baa02b40543374e1fa1fe387c9a14fbd9f663ef2a7cc529087a16927dfc989117d3ef67dc8fbf0be23ef27d9cfb3000151262c284c880bf00ac04f811700bd4bfe22b840b25fd507e0b39002a7ab01d413a9182a66b55fcabe52ff9af200bca7c47a7a40e1e9ca2c4ecf86263b3a8f0c32328492026404928aa21b076c7b74c038376237a4d8c23b0a56507a4c6c66309d249823b9c3550ee657524c3c61323c126066268bdc91871784706477182d2535a2e0c7710b820d3c4fd48b7a8920e02414c987070103ae010801d01d51dc625a8770809f013c41448a99072300a3adc1cd03b200920c2c0a505321d6c0c24839aba620e44e6483ba19e54aa41cc36313211dc62e0834f069626041a584b3069e170450088b7135e344488690fa8b830d3c1a583472ba256f42e08771139a272c4d38979115e0abc06893348ee312d44d845c1936212d47e9813d069e56f424a834b0b821dc445480d110711dc62e089b1096a0d2c1a78fd3027a56f424a88a90ee220e64c68977107620e487783592b7e569c40b909308b605f43c7935904f647a23b8c34f2b7a26c47e9813d0b8205b425884e70d2227b487793352b96203430c82ab055a26a43b88493131e0f2433490bf25fe26ca454c8c31152572c45645c1869e57444d884b506963f4c1a395bd144617049ea498b931623022e0c9b11fa605b427384b10cd2441434685c12b714f56073837906664f54460816d02ca57224d8d5d72bb226c41a38c36936312044d884d509b656fc5f049b1869e57444f5834f06960d1c09e95bd19aa26c461b95cb16215766ae8834f13d5575eade8cd4abab0d5451955d386b20d544d255d189660d3c4f055cfa11e42aaae6d05b209617c482f55cba5b656daadec68d2b79) (q (ReplayFast.packedGroup 6 0x343e33a880d0faa343c7e9813d25aa4ec44d091a113394ec63ba91b92d2226d49b2c7d523414b563ea965f23422872687c675101a1dd44cc89af1a1e3de4b4d8c9518a5343e325965f299e28724b6c3070c82343c4f0834d26ca0374914863303ba25b40c9808702c525b633696e6860f197c4b682bf03fa0c4c1834d0f8af253624b6c96d138f1adc33e93b092db197c2bc85992db2343c4b68b7b138e13a477996dd24c216d422e816f0be651fc26b87f90c7210dc3f49365276a5b324e3c9c7133125b6325866f10261b844b68ef32ca65b724b6c6b5021e25b44e3c34d01ba0654b23815c92db192cb6689af056a25b44e3866f101a144c98c848d100525b615a864b0cde205c3c7880b0ed6204c370952325aa0d548b582f5287e01d41bf896d04fa0a5c22f90a49a1f343c2bc95a2adb3343cb0ac5792c2945ae40b878f10261b84149916b26b5343e68783292dd20d14b6c56e99a1e12d45ba8c3717c2333c8aa8a869a1f15e4a6c86b50ee2201c2da84ed0d6a343c28656e78d8a4dca5b0cb612dcb0a4c8f44c2385260dfc9d48c22a9970d6494a4c958c9619bc40986e1101a1fa47958513252a16e49af94cb06c63252a37c5b90ff2208ca3785f4a8e719042d9872487f3197c1fc848128e55b8e2dc935aadc34c644e356df932a279c4df8fef13d95b762749429275705a493052cbaa724b2a6d6c32927ca4eaa595c349065e064c6d64945965621844a256db828a4f029aecb1715f64d74599547590c2249a9d5d475003e4eaab6cc6612bc95b5e6a18d3f2d52352a450c45b26b122764508e2111395b561a68323032e4634720884b05420074043816f02bd5b4e0a38fd2a4ff49fc58b4805ad062012b67c3232d9d5b4677b8cb8ad9f197caf256cd933a283c4b489c522aa26ca4e4c9a3143225bc4e49235136d5b2e0ee80df1ce951ce279947301d95b261a382a118995b1e2f38806ad8b19243258b88ad8716e46a056c1855a2d32b5fc94f11e20d7448856bd84ee13eab5dc17502e61aaab5cc64b0c8e2e82a9bc8df25ea2d1aa5dd53729755adeabb8cbc970f191c5c356b5a46a3032b2fd65f175123e62d6863f11f15ace5c096b198860d545f653efa7de29d2425d6af03ba073c42556af869a376417480e127c95ab69f382e690970d349f393e505c52126425884922295aae5df8e37187958fe160963ead5317247f65631856a58c25c3c6490c962e1ab53cce116f25a965458c3b22aa2f92ae0c6292b815a8e3ba878f25495a7e274969e9563350c5d28ab11826455463356a1a36a4efab3fd0fb0ce6032c406815d0eea59fab4fc16f24c15a760ef9228a1bf19cc86f94ccad3729ac6328e37178d5a66322869cad2f4f742664c5d9a6631745cd8aa922aa3022b4ac7610ed64342b49c35d25255a464e28f7913653b0e3209365069a037491486331d85597e6358d47156a305c8aac2312a452d7684588170f1e3fb422d92d31ed64ea2430c64b22a9217e5ae88f110c2217c5d18b472b7e569cb2f9092ad1f3de46085155855a4552b46c5e71de5570631a84e92b823bcab45c34f23e15a268928162ad0f021ca68568581820392b41c0470096058ab40c4ed0a1944ce899813aacff04f4a77567da126332284ec6c3213959ee0ef94c4acf30a848c656778b623a4ab3ac1e103a20092a4ec4db2939580e2d89602ace705dc2864e65869a3992b38d3e71d9d4f7e31f867f0a3a4f7ab37c103060959b686b80c0acd7198c1bb84f10d55410687788170f1e20343ba8359278641048f44cd999ae2a2466c85c90a32163c1188be2a57b4af429b5517aa2e2caab34c18906920514b33d533010e52a2abbc4812aed59960c48398809301240b15663890e11040b284d6acc33f9408a8f5cac2b19b426555a38cda1312927c31b249d040616381009d97237c76591e8aa2f3014b008944a63f0d6484952cb98ca3a9c63551e183ba0c528a9d2cb263d3926322918d1c820a241a9866f103e204c26d86e12b4644826b3c48327293256a8f85f2989b0cbc8b24c2fa1ca2c5a48dc683191d239e0cc96148d07273c3418c84919312047244683985e31344738c9517a651e448d91e121de20343ba83630c962c0cb0093c325f633dc0dd88c904561a0a583c4371bf1246ea3c864b123658048f08b06992b16645ee9479123a454c15a91e11616359c0688c95193a0b447e98761027a545a473cc2f189a16644738b3ca2a70d4c153880091cf2dbca3c864511ce47845674ec3832a058c912918a985f2da42cc898126c62f4cb308c2f056a422c7618fed2262454c406845b1dee03c43ba87c7281d59865e98c4d0b3226045b49363185659840879153856a422c7618fed2b4e44c4406881708b61dd43c794cd281e47a413a9152acc30ad48458ec32b4e203426d817b0eea4a74a0791a5027a3f4c641565f88b617440be935891cf5804473565d84624a4a8a9c0a522a5596e9af82472ab12006361819710015966191916e989b313464755458456559a8b2c6c322c931365e98c4d190e2da4641936306c61914877881f101a202c26d87750ed646e4a66813d09aa11dcab585110a262c0c97d87e326914d8e2cc8c90989b323c62689ce9ef30d8c15a86451fda422c96a880d1016205c76187750ed61e3c22d94cd05e247a40528f78989b2f4c6418599189a) (ReplayFast.packedGroup 6 0xae415b89012116204c370880d0fd2192c79593191c420f1c1e5811d120a57ec463411d848a071441786d6819f160c46e84070afe311c845880b0ed606f406788911a1611e4845880d0c96144c98c83cb1006124415c82b70939033e32580f5188e422c40590db08f2126c92f845700b206f440987df101a1fa42e68c4b25860fa444e82b9056e172cb6b869719f603d484588150e3a192cace811d019e25422e5c64b01ea422c40590db08f2126c92f8457102a1c7498c83cb0922172a4a8d1f31811237623c8d272c2a15fc4a888dd1b4a251a4a8c5191a3923864a888e1055a4b0a693c583188e5854845880d21ea4e2458c8c4b1629347698888da9897422c405876b2b42204c37087df0c9614641f595fb1c3e16dcaf88551052e015c0f69118988f19b462384ca85db146496183e70aa60bb492f4c4796aa5854203933b0cde204c37087df101a1fa42c18d1d188e312c28c85b707a257c47b8854f0892516405491810f66118a68ec583267615fc61d866f101a146461f8d1d08f255ac5e34d1d8cde204c3ef85190b6e154402b86e11ee257c40548e1f07d6524c7954d0f8c823992596cb2d155d172e07a959d023605f438143eb8a32172c1f5854e8b9b14642e68fe6893b19bc40a871d1016436c07a959d093a046c0be83a31811342e4a38cff2b42303a4cfc26b04e64204a4049979346265c5a5899e992b1b843ef85b716964d6c4b24c799a9e0a4c55b4c758a32387c2db95f104561544144826903d652025d1cba517422e8c5a58b84989b1ad4b4046838cda1a0a5c9c6871725272631689c892831acc4a04c238d7a53a2610c02127e91e7e35a966a88fb115c3cf40f380aa03ca05bc0b708f909be02b826e9813014c77a473780521cda5dac0a12a512ec615f90f097370d1ca004b99851255825cac0a52a952e4e3468e5c9713449ca524b61850a49da300c5ab0c012d2e329929883ab0754b574b2da54a3042558d23515c50f161e285150a6129165978ad7165a3fbc57c4a4396322bcc5688fef1639287610c918c934301346be4527a8fa04341618e54837b06f4293857513420ca475595130c5a27844e489de934306f4293951313425b244f049a1837a2e0c293951312dd149e0de866d0a4e075c1919659054206cc2bc834b1afa463426641b3808a00fc0d982288bef199431b85f727c9149e2bc85752c2a2684b0a81bd0ade15e41e985271d562e0c31b86390aea25bc42583fb077e164eabb84428a4f06f42b78575170615e40eb82112c2a26844b783790696190433a880d0fd2287417380e101b2164c6648c35198a149ca09866522a650440dc9095045654e41ae9559172528764b783d30c6e0b5cabb834b0886476c040915907f64d821fcc3f91979272631c969f28fd0ece1d991bc936b062c0ae41f3a49a07ca4d0c66d099a1ad43b884732d0106f62b781bc92df5b7c4f4496d876650b20dec575037923265bb8cb301ea2492241d6ab14c90c1e320955b271635b20dec483037a465c18389e8890706f41838483068a2324b6783452c165a84337880d0eea25bc06e934091930c1c6684483837a0c1c24196c518ba19bc40687d50eea2ac44e4834d01ba48a40ca81bb02ba44fc09e8bb11842575463a4483837a0c1c25a8c5c837b2324183854712da4efc241866f101a1dd40de89b52daa25ba0ded3bf0cde20343f4889d102e1e3c405908f156226845d8886516c629145c48b4d1772483c7958a19241206f48f483cb078e0af426e829105161b524d0c66f10161dac4d08a1d18423de463a4a1d8cde205c3c7880b263228641e583c7056a0adc15c8bcd10f21b3c7f692d32752173c1b64a198a264c64507c48d0db526864ac8c7d1a1656846134483860e25b49df866d0cca268419189c70cde20343ba896f1c82212c1fd848309de59124e3c579099926864b68307277e19c44068775139255dc4d0496f936e28644d1896f1c6e28824dacaa91a662e6c69c8e37181125b64e3830712da3174b62866f101a1dd44e496db1343348c62a8b9517fe4554550496d92da536418396a10cde2034a398775069a27224b6c30709623172183c30711930afc333831310bf07f489d45f787f615a22c9c68109024e52183c3070af2151c336891b0b2625b442f8345171619bc40986e10bee568a42fc9a11716217c4648b8b25960f2494381bb245226d47bc96e093432e2c4d083450cde203440987d50dc2283c2fbc6c3189a0664b0582890bee05dc9604a0f9a56278469a89ffac6648a24d0cb8b2cbe308ca678bb492db58542c9c96d096a164a464c9a1174648a40dd928690bf43bc40687e90c8a4a542dc935f2a7224549bf82951e560a4c11894988b2725b42bc866d12360c1c2a3885f068a0c8c2c990ef1c9220343ea87e9119226844af899d2cb644fa464d0ef101a1dd472486c306f6283c64a89b5119227fa507d43b0b72283a2c9ca1d176a2ea45a88a4904622e645838592943b192c337880d0faa1dd452191a1143a55dc6934a43956a305c6a38231056a3474ac3834090bf12546878c7921de203440b87d50f1e4b5442f91a116962d84521485faa72217a96acc7921de203496593652aee314c7bc8bfca59743bc405908f0c8a54e496592952d1d31e6b2f8c23176a0f249074c238c9619bc406881726ca1e3c5618c2318f1)))) (q (q (ReplayFast.packedGroup 6 0x223c6fc8fd3086e04f41e895d5183d223e55295fb1a412236b5a8aaa905f071426f82b701e606f439c8815105e5aa47bc8c1a905f309c8aa8ac6902b005c0e284df056e03cc0de87390c9619bc40986e1101a1dd44548c5d102a4554aea92631531205644696a48e73077c1a6864b0cde205c3c7880d0eea19b42d894e7102a1ce47f78bec8e7309146138fed2d524b4c9d485cf0ba2224444f8f6a81e70adc26f81c50e7203cc2b7864b0cde202c84788130dc2203487a83f91fde1eb49ae95fb14691eb615690e52712123c961895287f320bc8729389091e2382079c2b70c96137c33788130dc2005c07983f91b2e201c1a985b52c7a389c0bd8c4d08ba17cc66243f98cda0fe426640f38c96137c337880d21ea005cb6380f316211ce63368333056e192c26f866f1016423c40987df101a43d40e2801703b615bc2bf873901e6192c3d6882fa4fe4b2459c47ad98ea4d7239cc66d0b8216c42bf87ac856f192c26f866f101a1dd40e28017092a0adc0de882f111e231c39c88130dc21f7c40687e90c9614642db926f1c3e17347b8854f0aa217d42c893ef0152112402c935922ed231e5388c7d1c6e2f32447c88f11531ad427684b12c59223e3f48c5d14d2316ca728bc4905f077c1a6864b0cde20343f4866d0b6220bc44782231d0207541d78df91869223e7ba857f0b620d34b01950f010208aca178e911bf231549a18c50905f15fc26648158b6215fc1a687ad8c7e1c94266473998e652ec94a42b78c9619bc40690f5002e0adcb1e8af52712243215bc2b715ed137e2bd81c4856f4e2448741c58c96071415b87390cde204c370881509be06f44e28a1112d257ec5064739838a0adc3258017102a19bc40687750e72223c0de882f0f5a5b5c91a8fef182d20be325866f102e1e3c417871d8e3a3012447c64b0cde205c3c7880d21ea545c4178a4511d24e247f7894a905f365c1a9963d06fe34641498a9a8e73192c337880d0eea319c46e81bd18c649bc21b873928ba313a40ac1c5056e192c00b882f299e1a0c84588130dc2203432593190a2620540de84b118ba1234ab58c07111b57ec52a4815a1162034325931910b2144c24684b12ad62b9a24dc2311c3d0ade15b849b13c5137e325866f101a43d4454449b856e192c00b84df037a26fca67849b102a12c44e7481594165aa450344df8c9619bc40687d5234221642c1897a89371e742cc42b7838a192c00b82b7037a126c26f866f101a1dd448f87388f5b2ab4b548ab48e735a6c63544df802e071415b849b037a192c337880d0faa468434184b10c9619bc406877509065a9cb548cd48907120c621449b89361ce4b5b449b8c9619bc40687d5234220542cc42b78c96005c24a866f101a202c40b90f5211e1e3c15b849b118e23a493d8fed0b9e174496993a9014a137c3d6888d111e1c1a474cb2f2712253a24dc64b0cde20343ea91a10b061a0a15bc64b002e0adc39c9516856f192c337880d0faa202c8d085990962216415b8ae6838b23a424d81bd0cda161c00b84b1038a332a474c49b037a0714474890b123f337cb548cd69217589c24dc1c52116203487a849b115322e487289828937071400b849b0cda1ce4266449b838a005c2588944838b23a400b849b037a216432593191e56533c289908b1026170412284951216071415185af0b064abc64885c9115107160e28ce71fde338a0e2d08b10261b843ef864b2d520714678490b8c96216498c8f2b299e144c12285990b06242c2588ccc9217166484588130dc21f7c3258495038a12c466841c5807616dc70f8f710a9e06840e280828937216432594cf09362c0c2c18a4290b3422c405864b10b1126e845880d0c96533c87a8599093612c41fc449b81e6126a474c82f18712376325866f101a43d4463c91127122be2417c82f037a005c3258495118e533c61548c7880e160c289864b0cde204c3ef8c3f187616dc93787a70a9d2276199885b8b060fa242cc2ad143120be3258af31216034487d8bbe902b12c4b5b479d8962278239cd63d197d1c768aa8aa68daf2884b548a148b972ac4515449d886e517224dc4b116210fa615185af133d005e1f4801716f50fa61f4866d07d715fc26543e9802e32dc00b8929002e0fa40de8b870cde0fac405876b2b422f9a1f5c80d170e31b46248c650a2211e4ab58bca87d3005c5bd80170cea203458b90f5271224a2176c66d0573160c265411f85120476115950e823711e432582ec81e70ab48729475091e4b0a067d2fd12f5005e33684cb002e160c62381bd019e101c2bf8b870cde204c37087df101a0b2c08e847910b62df48d68b7716f257d470f8f7110064c641e383cb07d606a48e7849111d2205c3c788150e3a4354079811a823b2e1c33788130dc21f7c40682b91709005e0678b71019e23a42bf8583188e033c203857908f2192433a88150e3a204c37087df101a1fa45bb8f2b0a264c6471083c70796200c5688b7d10b22de416681a305660fac7b8811f09c2005a067c0cf123e311c067811d037a160c203857f0596422c40986e10fbe20343258cb305731fa4795851326320f2c65c8cb52bf6387c2db83d10342153ca2c81c5838a1ce43ce42b7856a286208ec0cf2116203487a93891619033e62388dd037a033c2c184790afe249c165908b101a192c28c92c32ad6) (q (ReplayFast.packedGroup 6 0x2d545b984830af62df451e829326be5b6c5c0448396e61a0431f85b1069e48943928b8b0ce2204c3ef8b7116fa15fc2b78b6916962de2128c25102362dda128c017037a12d40de811b002e2dc432494cf097e2da211bc1bb256506f65ba811b837a120c08d864b002e30f4338880d0eea279c0ca80dd069a2f9cafe815c837b046c58b81bd0a5e30f45f3864b0ce2203487a92f5102e1e3c3ba92a50dad06f608d89e7090608dc32582510ce220343ba811b002e065406e834d02ba04f4aea8c1104a2192c338880d0eea08dc00b80dd090606541a6815d027a57543ea811b037a48a4b178c18846f005c087811b0b96094458b91bb0c9619c440b878f101a1dd4596864b0ce220343ba880b0ed60ab487c91bb006e0bd49d681bf109a296c1aa9083287e1b7c1798275046e1f8c3a58511016e51023f5c36325151b5e3258671102e1e3c406877523760ab487c803706aa420cae1837e8b97172c08d89e68b97046c00b848304a2192c338880d21ea172cae98775027a57545f345cb8196037461744838236333a128cc3d02370944241811a893b0a249724483896a005a128c9e104a230dc00b84832d3a1272241c11b04a230dc845880d0eea20bc31f85cb197a12042bd8cd11fde223c66a8ccd28ba146c220951525c509464f080172a262c4408d85c1105e15ec8dd81bb0b62220a08dc11b0fd6094436b864b090619c4409801712de27a435a84bf139e32544f2885512c5046e2bd811a90ab197c8b5411b84a21b5c08d864b0906005c4f181bd13ca5aa44f684bf299e16623f5c2510dae046c320864b090619c440b878f101a1dd41a587eb03ca16c4a7388550e4a26ec7f789b690ab15ec3f5c11b0696094436b8483002e1fac12886d70236192c00b89e313be25bc79589c903760b9c09982e08fd71afc24d96272bce26bc1bc83551da604e439f425182360d3436b8017032a03740ae816d02c60944892832902751c761a689e08daf278438e86d702351c7608d8483002e1fac4f0849d893a1c723f5c25113c11ab60b786ac84a3005ca89811b84a2223442a885712de277c27495c10c7e005c25f811b0fd6598cb27411b8c9619c440590db10261f7c4e789e502362772128c88d10aa192c241867110261b8400b82510af62c647f784bf161e2c7408f885884a3223400b88550906043c2bd889d113e3fbc1288a912db62a12128c64b0ce2202c3b582ad05ea205c3c788130dc220343a88251248e4d6c84280a70b7a16ec852489f951a45545f4489d8c9619c440690f521ca46ec0dd82ad102e1e3c3ba85b1069e539c2b7848f25862f92446c66d111a1312441c56f19a2333444192ed1c3d223e3258671101a43d4872880b0a32123c983488d8afe2152441cccd2be2334242cc64b0ce2202c86d88130fbe2c34581811b1629215e2bd885590aa25f442c89e290ab21545898855105e005c25f864b299e2c0a42ac82f0c9619c440690f521ca032c42c80170c96120c338880d0eea2154ae995fd17c521562418be322aa2a22417cccb10b22c4240ac2b515c5203e05b836c8fd71a0432f89c90c751ce628987d5100644fc1559380890726fc00b87eb2d3a30dc00b87eb0c9619bc4068739101e30d43ba96db0905203e3ba863f2ba60d3c2d8813d0e4a310c8dc8bbe8e73192c33880cb0e711fae00b8c37097e192c337880d0faa30e48d08c2a8e73203487a90e515e51b5eb4e8016893b192c337880d0faa27fa24dc6812bd50fe644184e1296d047e27492c481e718ac930401781e62dec079899501e6005c08f81bd07f2127439c88a927662034409880b0fd21b84847849b0fd6227440794e505261b5a407ca49122a4a523f5c7eb1699126e51c8b6316be126c59d4739893a005c08f83f9037a03cc39c47eb97562ee41ac92e68e73091445493b310261b84405908f0e722df459f8b7927962e0239cc85510ae2d8c15b8b66893b15ec0798017023e0fe424e81bd0e721fac40790ff16f11ce651e8b77167e2dcc1188b071c35127632092252c4e1a041bc9412823f03cc00b811f0e722054417849d111a223c56e8adb29962b2a447c67510261b84447889d0f5a231482088f6913b28dcb718b50911f23cc3d68b4c911b15bcb63482f959a2394068915b1675205607988ef168a2b543d6c0d122b51ce62bd849c823f19b419980f3002e170433a88130fbe047c1fc849d0c7e076c2d8856f0afe1c944cf828916fa4d1c63a86d7a6be2eba24ec3f9002e03cc33a880d21ea127456b88f109bf0344970449d8cea20343ea84b123421a0a1fcc0f316e9047e33a880d0faa1704336857b023e06ec89f8b76856f16e49af929526664c0c2f940f3856e03cc4f342b781e6005cabb8cc2838b59b4072411f8aea2272079c64b002e03cc15b81bd09be19bc40986e1023e0fe424e86d71fde285cafd8972823f137c15b81bd01e6071400b85b107f21ce436b8fef142e387c08f95f087f303cc4df42b781e6071400b82b7102a137c2b7864b0cde202c84788130dc2203487a849d07f23fbc50b87ad2bf6257224ec9e92d8e281c4fd849d24dd205633680f3038a005c0ed856f0b8222744b787398b8216c431f872513c10ade325866f101a43d40798979253e4392079c1c50c96005c26f866f101a204c3ba87e90dc20adc07981bd0e7220544178fef111a) (ReplayFast.packedGroup 6 0x9a413985ab2a8d0e5e4f08009068a0e5c0c980dd2a265a221cbc84b003a01bc004420186e23902082c581099900261cb8323068a04148c686070c660b8410091790011181e1cb81b3020a0c8c720918d0d860d143208607064d155e32085871ace212a082c397064606cc2ab819301ba041409d45578aae0e5c266818911dd155e10c85568ab7546c7ef455786460e5c0d996af0aae0ed4ad68cbc8aaf0c8c1cb8dd90c5a06cc9ee84cd0c7206249d0817302ee12ba277c1670ab50e5e1a2832313c21b0c277839709de0d14191863304320b82277c4ef28c206cc3348323057e27842ab93a5068a4594472455789de278419181b3096a19a415f9461068a223c100830a89df0d1419189e109de1b0c2ab44ef854e27843618323068a13bc2abc191073d13be10c89e1064606cc27791690c5a18e41a282e90d860e7c48581670aae156a277c9e1132e06cc1c586c308e613bc286499786460d144f089938d8606441cc49838d0219fca0948c78792415a2abc6411306012c16d81cf0aae231a4c1c565045125e609184ae92df58742fb47438cfa19fc40087430bd246a2303c60709de44824b4c3c91295251e7a3846e9163155ca08485790ae22c4205840f20f1215e8398f63081a41ba302c60510ad227633f8523118d18163028f4302222272463d0111ace0092402d0a722c5181608986051009227679a8f36900b3eb42058fae8c0b045c08a8fa508163e9a192c6051e8d06ce1a28325064606cc44e8805044a23ba402d049118d06ce1918325036613148c6821727ba132a193c1772c590c960d98947064e0c944b4918d032e0d141748805283525a60d980e1128e0c941938a1d064e39048c681971bb218cc7ed8dbb12bb05bca6843258366251c35e8325098d251e0d984c50d860c94265491f8c820b5caaf43258326037419248f781ea3e1a458cf6508123d9a2cac3bf0b2a15a236bc6d70cdd22a648f8f4c90af3cec4548f3f1e791dfe3bf885683670d1432081b30cfe0c8c45888f722d20ba43168637007e04c4b4248f7843e22c60d983450c8224d44ae88b1064606cc1a288f712d25184b1f8859128e08842c3496983be0f4c4e788f712d2100c191865692d325a41a2895d064658124b4c8b1098d23de45888f692cb16ac92c495d864622c41a282a7043221641748d7d003a0ff4494c4730cae273a47bc577099522c6191892928c2555c16088b1054e15d4a7b48b192525184aab82c1064622c447b89478aee53da458c929116239d409784c5128e582a4a8c221280e35aa4a3c6c3128b11ccb3948b192520a84b6583232aae0b0411e93e5036622c42bb857d0982100c4a283d30cae16642f54945a9f20f4c32b8c96926b1b04752492986460d1410c916513c1107620e90c4923f40b42069030921f17ac2cf490d8e02167a477c345064e1af41cf48c7825a0ba20d9c8ef036616042654325864a0d144638398921745a416094f691df06cc1a285812722131246ec097013e3e3244ec3251139231646288dc8367279c0d9866d11de132a480c021003a039247ecd7d05d11b5e40987df0dad23de192834522ca1312477c8ef03322782477c1b32b46582c36181771d7d23a62d98f4691cb0afc44748dd91ba3d4a470d193227d23767a784091ea1231e0b9813a918b2314207840d2075231681e903e917f00ac01480008eff496c3bf48b1898211ba454c40f08163fc21cbd1af072d22761a2821f02620ba242ac5b91fa91f8622183be8caf47ec45492111eb915b60cf957b2a05149e31b83be836715b40d9430782e605d493041b3899615dc0d987e1113a0c9c42a85270bc6496c7f488b1132603d44e841b38fc222742bb85e30afa0c9c42a8527068a06cc128830711ba27ca183c57d060e231c4ce430788f215f407a86571bde3fa433b85b70b720c1c6a0425184a224e446288eb06c623f2128c47904a2231c32b88be8fc3227c1938659113a21541a285770afa06cca6f83530fc2237467f8a9517e614642db82310ef20ad45c248dda3421f4c3e789f512ca53944d648c5926a233447588fd0a3216dcb1847e1868a19641938855036608fc2be85770cfa227429388b3118a231c5d18b4717421f8451f48c7a3421f4c3e68996918b11e407a86571fba0c1c4d9823112d10c1e28983c91fc244ac155830684a3094446889470fc2240245fc513079244ac15a88ac8fc31f84a72489d913a27dc42a83270a4e22fc4d180f50aee28842f1916d1429227e2be8598913b0c9c44e477f994a32b22b6c56d0e7313044f5456d93d61af419283450ada5184462877e8adb1af41928345113e231c2b689e9133627c45058a0519fa11e439c946e918f227c35e8325068a19042f189d5140e27c45048d2f14161464329847907ce3ba4a37880320d619dc15593bc918b04bc88748a9a3ee10247ac489f864a227632c83452bc9223e17082e3009642b2446c3c908f244aa441c04d264e008407241e5a1e6079442cc9a105d106ce1a282a12cb2075c0d98d7c90af32a46554855864e0d14a30877f057e19745d880bd2749213634091f0905f4c3c33846d78bbe1b5c657474b969632c236bccc919064c1466045cb831654ca241c6631de509464a58b4b128d06f6979949d2625046e324930c802f005c08d8b7a802f06f400b84b50236265412881bd0236))) (q (ReplayFast.packedGroup 6 0x277452195130b26131a521c9ff0afa27742d986410cf228363dd8cbc93ff27fc4eec023065a14a44ee85a58b3a16942d5823c938f30d45ef8359199117f62b785fd2bc65a5a2fec66509890cb6035884b00d60cb42618023077217f44e3858113ff01b450e49c7a9864fa442dc1d72a26216a32dc1df044117f6196855d0bd5130e1da884a865b17f42c0832c877754e4a5d899908f2144495e8492865b17f42be83bb00d6196c42c8ead0c7218dc26183d3077e0cb232dc5fd0b0a17f42be83d30bfa15dc0368379077601fc0358641098e271c6ec82e303ba03644ff865b109527fe38085e2938f18e431b8a0c8bfb01b403585fd1d5a18dca8983bb058227fc4e34a3fa24a04d40b149c780d617f475686370c720eec4e3842b141b0efc42549c780d617f49ee969d07a628fa2fec06b109619040368379077601fc2fe89c693ff4fa450e45fd8bfa43624e3c3bb138e178c29484cd099210ac9b043bb877601ac2c0884b0aee28321ddc06b10960eec26285790b0628321ddc06d00d627fc9ee81bb1d5a18b406e95132d3a212c1d783bb06f212e448d8a430aea291452a847110ad295689281350252056c0b884ae948b54e49e283c9268e3c9a521c4b9147f11bc48d821f0cad28e666a8b7514430d747c5499993322fda50ec01719a528364ee85e293ff27fc2c185790bd527fe26681050aee17aa4f8d449098d277621e8cbc93332d5c1b18b411781196e32d91c0925310f41df406b80d621644cc8eab0c6e24a42bd856f0b6243cc6d683af22c621640eb85b12a223aac1608242938b13044f0499b9ed241dc207907c933301ac03688590c8224a42be81df05d20b8406b86390c6618b431b82c1036227d2494c92913c5260e4f4883913da4ad44f2492993c201b41bc806b097e130448d83d31072231a42cc1dd2185141e21e8487077d0fa600b93351ab231c49648bac83cb0f2466e41b1844216a4a0395e080d722cc0d889e1097a27ac0d889e1097a07948b78eab03ae23f4035806d002e16ac258947d0c660de41f484ef8a163dca0f2c06d13ea27840f2864126d9079603681b109de077c0f288e3037615e44d041e589de01b41bc8507107227ac0368b8b0ce6205c3c7821f03ca05ec1c089be8f3b178c4ff460792aa241c4ab88d71d8e256a283c79d036113be03681b12c7e23f4035839687d320e4a8e439785520e5a0f2d51d111e0b6c9eb41b191ca01b44f0864103623aac0eb916f0c7218cc3168d7d10b2007402281e50a12140428581650c0e1a5426a9265002e27ac25985770802320c1bc899910ad07968b781d71afa007442c83e913c207942598577080224a2254c4730cad07960eb88591d5618cc0f2806d13c2190425486950b5627d2254c3790a0e12a441c951d116512a648d84cb0956195a0d8c06d13c2266c28081b105c618e40b284d502ce0de44cc855b124106c64cd81b10afa220c4f0857709661424280858100da100c32b955d03fe0aa411481dd01ca531c64141b19336278426581b103be427c1708d7d0c5a00742b783ff09dd06c64f0899b02ca132c7e986410a16142403681b11d4a27d20d8c3d300da246c265837913061904154899913e2215c16d849f095206c24cdc06d13c2266c17482e303be0b0c4e284b30b0204342bb8f4111c626ca4e2c99b05c60b0c17481cf03ba009431b863903be278403686410996246c4ee83d313892776171862d0c723d0449084e71bf20ed425749c582da12ac7e983bf138a141c2398ea50885266e4cd857d1106266c2c089cf1336278435d857713c211cc4ee4a0b8a220f24298499b80da0de44cd81df10b215ec2b782211413178c00b8a07a78a27fe99a905e9337220c03689f51236266c26589e10c824db4036955d13fe3f4c27380bf28ca0aa423981dd13e127fe1bc89992a3a24824ccc9992d660d8c4d7499b89965574036837913c219040b6888f095602f47e986330c6e0b6c072801d087e266c00b93c510ae1826304847293374fa44cd49f5802e27aa4f8c91b0452161c2b286568fc3100c3f049dd8cae3b7428649d1842617da1f4c1d70aea0fa2252c4a50cd527161bc883910ad26b615494f6933708f41548f0f0452157c2f540c39ff240342f8900a80db030c03684bf00110d166a685b91a890c8e2df8d2c80db030c004806d13c203745954189847a243a061c0090b060d1419181890c82030c734916f05c618cc4cd86c326e5266e19180c3068a062417481dd0c820b8c319899b27ca18e44ef88ef887a5062061c9ad03ae0c8c0c486410186463410b81ab11dd26ce0dd89a193c627a44f2919513d9030e4d681dd0312039406180bf068a0c8c4d086c30a0205dc1cc49ad935a05bc0bb83230c8206248638633133618e44d049ad86460d140c48641218e18e4319899b0d860e640b28501134313544ef499ba31a0a84477ce41032e23bc84e41898312075c4f096691979169629485a4932f16dcb61490b9aae3ae46a548ef82de442a1c9c3932951062600484350012160c004832322d251841608189072f08a42bc81fe831300242c284c906460d1400482e922d20b04150823d13c25abc07085790c5a18dc31c83f5085657941df8593121e1a2c0438189281252a20d9c421095d00261cb800903660d1419184b511cb4124037803f05d10e5e19183968c0f) (q (ReplayFast.packedGroup 6 0x15741fd82c12aee08f4787434588e601ac16b80cb00da0cac19486411236132c1bc85230cfe199431d8477068a215c9e2953907921b8a1a2c67f11610cb66348ba706ba3532061c473018505e67e78f63022e4022061c06d00d60cac48d883906f2030c1e98856818701ac036832b0652094410e82110772088c06181790aba0cb41e9891b10720de44cd8a1f144616e450d4343868a3522196c4cb07f60b0c160891b004a0f4c25584a306f220e439f84951336169402880890b5613bc0f290751ec640247f5845b022a48e20bcc37910721cfc265864105ce22c4346817909fa0d0c19685548687199496f86350fc105e6adc8a008187246c41c837901860f4c42d40c39236132c41c84470cea204c3d083df0aba128c25583fb27ca030c22e871d0821030e00b82ab0cea20343ba8379123620e439f83d300a2169404485ab29da13bc1158179027a0d0c4db80c310720de438e8f63022e22b2223c0170a460de439f86650c8222c484a89ec877301ac036832b06520b5c320888309960de448d88390e7e22c442d432d89022802128c06b06560ca4266406b84a2160c03582510af60f4a035c2510b0609442bd858100da01ac196834d12360ee41bc879d20ad0ee6a9c83c929764f14a9c9203268e3c921cbc04300dd0cb62ba825180d60944196834d097a2782196c4470a0e01b4035834d04a215fc223832d037620e44d0432d888e0ee4128843500d60cb4128834b069a01b425f955d072d111e2bc8250877301ac1a5869312990946128806b069a273a128c06d00d609443e7834d1072077c4d942519232094412cc57d07a509461968919096615f43e7806d00d60de41a5834d0d0e190412c85e311aa0b9431c862d10723784260895b042608941288ef102d6059400e8403088e1c741dc4251a2ae0b94161810d10720de446385fd2b9209444a445fdab9217f2463c83906f2231a4adc8d505ca01ac036834b0f9e0b044d648d5865a246446a806d00d60d2c3e7832d12320d34260955d135909663e7806b06961a4c12c894d85ca18dc16081888c37285450889f70a22186a12cc32d12321f3c036806b069a096446ac03f098201ba12cc379096620e423982588bfb23544b485fc92331f3c036837912322824035834b0d260f4c28e894d05ca0b040e5494d87a614743e7806b0d26458c0268e8c923301b4035834d13ea1f3c32d85868fc312bca9d8a008f9f01b4035834d0ade20e41bc83d320ae0d342bb856f0f3b246c38ec3c913c5155e2ab836306ba2efa2abcb3f06b22d521ddcc1504622aca196c71d00d50ae621b8e9e84b3100c42b41cb8ade0622035c06b039609647618581057201ac0e582590b0201b4320936d002e55dc663425980d6212c0368259002e072c1dd84bd278a0de4196879c8777072c1dd806b090e13aa1ddc557039613040e585570afa09641dd916f05c618cc9dc43bb8396155c259857d04b201b41bc832d00d6032c47287cf1d5637640dd83bb0e7e4ee23e7c1cb0aae18dc31c84b30afa096419683d30fc1155e19682590a0f178c036801706f2281a12cc06b109601ac12c81cb0aae12f46ec81df07a612cc19685290806141c036837900d6096417181cb0aae12f46ec81df09660cb42018ead0376032c1dd80d9021a12f41e9821f0f9e246442dc47310ad1f3ea8e850910ae320a1ddd53913020f241dd455780d60964171832d0aae0364756866b1bb201b40ee86412c32132c10c842f138e1f3c2da83792b9a33123e7c85b198d155e0e584b100d609646ec81dd05c6036433f81df0aad1656273946484b3072c03584a900d6212c00e859500d60cb416081cb00da096425e88e5291e26b22fed047203e092c7d0455f8a125a1a12cc5fd07d601ac196863710961f3c2d58259087a458a12cc32d0b0e10d4035832d10961f3c0e582c30bfa01b466385ab021a00741bc89c710b616d448690810452062c12c855e90b7271cb3e47cf865a161c160806d086a26b22fec06b109600742ca806b039655dc259832d0c6e12c42c382210b5220122cac2db03ae164e04391da8b172554483894d12b6597446b455f9eae3ff47ef94a71f350cb6196806b039615dc2bc84cb095303749ee81952c850cb6035832d05c603646ec81dd039e15bc0e584b300da15e410f83790c8222742ab8017278a1cfa196c06b10960cb40e5856f0af200741fd89d10966246c1e984a8865b15e42b781cb00d615742af884b2aee12d432083d30966246c31b86330c72199429384430b2a062c7a3869509fe12bc0b6815f239a195a0e5c06b109601ac0e583f700da0cb42c585811439162e00e80210046169c261c23d12190fde2ba885a864755fc69783231a690ee683b906f208e41c482890370b16153463c8c6c8397072c210806b065a072c26183f700da0ee42c9857d076e0f7c2fe8cd519a2333466785191f32519c94545fdaa722604a5d8a0b0fa6423c3e785fd19a916967e88f31081e3f3a1dcc3b9004616921fbc3f707f627762bb84c48bfb333c0de8cbc8a4b18ac31483be839701b44ee8017065a0de40e585850af2281a0e5c32d00d614942c9857d07a6072c2938eab0bf9149e31c85268bfb01ac19689dd0a4a164c33c857d0c8216cc50645938b0e5a7426645258aee14942fe41cb93fe16142c941c7838e00140e5459380d6) (ReplayFast.packedGroup 6 0x117c23d800a87f705f4035832b00da27d21f4c01718ee2d941fd85b90ca2479219ec017175a0fa455d835d23cd0cb62b780b882fb02e40ef806d00d60cac194856f0cb615fc1118379067a0cb46aa8957114a31ec5db8d5f278a228c612864d056a287c1a6817d158a580c0f98e91045639149ec85b50ef620ac855417d89de05f42b0822b1f223a446b54561856a4f643c387770ef60a2c3b7882b2b424f4c45090ec8aab14740dc895089df4fec9cf87890b6a1dd4913944e865b0cf4036837900d602e40ef82270ade162419493470ce2203440b87750f1e0cb44ac8c2718fa2ee41aa8f1321060ad41bf817d226237d408a8f4a867b01ac195833d19e601b4035832b067a02e42bf856f0cb6089c1088223065231049e283790a3a16a4851858909de0d342b0855514be2aec46b8a47056a1934945925103de208c41281ed0eea1dbc17980f11e591556149937d06fe409c7aa90530f1a028c20686e116c24d6a277cc41278a0de428e85a9214617544b8829326fa3d54829840d13b10cf603680b90afe15bc32d851d0b5201ac111832909de16542aa834d0ac24d1c33888170f1e0cf414996b306fd0cf6338880b0ed620343ba8a6111b2292448a95a1056a0cf454b813d15563f4c55245558b2a13bc036806b017215bc9a38671102e1e3c111851d0b5215fc32d85550bab0d2c2b04555907215522cac4ef00da01ac05c856f268e19c440b878f1016423c40986e1101a1dd4111857f0cb616541a685f70bfa580c7488e450b6a17522fec9150bfa3db484945fd922a4a2c52c9083148117de149935b23d24ea42df8b488b2b16542d2c34b1c26580a2cad3470ce2205c3c7880b211e1654149883906fd165648a928b12d513be196806d18850cb6036806b017215bc0ef857f0cb614742d48223065a13bc1a682e705820d142b0d603083b3a448b143458a3a16a40c4432d80d602e42b7865b0afe0ca4026943501b24d3428e85a90187501c8b140b980da01ac19583450172005c99a93c50186356c6aa8d4918f62edc6af8c250a321934855929310461dd4ab595d508ee3ddc69440c380da01ac19580b9002e4f141bc8345266a178c061840705960cb412281d72042158420e8c7e8ac30d1403680b9002e01ac195933506f24f142f180c3065a075c8108245080e0b2c2b0841d84460844113905520723da414b802d083a018a2b0c32b00da0b2c63b8c7118d219349498223044e41543ab8f68865b005c9e29335065a0d0c2ca85610b4a2aec6a88231175a354432896928ba7547c2fa45a5983a297c2df928b21a64d6a2cacc7118d22d945398bcf0b7e4a2c8ca82b51046209c3ba86e126520cea2aac37f052625ca05cc34500da01ac195855503ae02e46728cf3278a16ac1a58cef0c9a4a2c411882b0eea1e3c2ca8beb29ce2dfa2cac7d518d214442ca9202817315542d5834b03ae0d140369347017219c4406880b102e1f543ba878f0ba616945f694e71701169663585a50a22283c90145d398e6307ca738bae81730d149a3855500da01ac2e980b90b7e17562ab9092817301b403583450aaa075c1a585ab268e174c44894bb0ce2424c40688170b8a171c3ba878f187620a41bf80a5051207cc1158be529ce39fc9ec8863017244da2e9c06d0bee30fc2ea8671101a205c3ba878f0ba517561ac835d1699174e2d5834b03ae091419490930ba617542fe94e723d24fec432886711e605f488a45fda126175440f8245169a21ec43c8b5c8bef306c5d58f7918dd1556035832b068a01b42aa8cf3278a339467785618c9a4a2c2df8823104e1b843ea85f50ac2144490185950526297cb088a468b2b2d94b088bce8ac32acc9ad8c688aab0d1403693470aaa19c4406880b102e1f543ba878f0ac217dcb5985948bef242c5638c2718fa4a945dc45958b2a14448d8848d0db616941bf8293149255ac53045a597a20ad45b3459598d64ce455a456198e62af46ab94bb267115562ab93470ce2202c847880d0aaa4a2c66d8511236212345f4956b16f915566718671102e1e3c61d837f052629047bc8a588a4f01ac1958cc68a0f165433544efa68e19c4405908f13ca27a44df92311329111e2698cc687f7005c63b8b6514e638dc5e74343802e2b246148d5f18fe2eec9f69524865b005c1a1832d1a922acc5d38d4d18d2479c96443b9a832277a1a2c579018701ac19580c30b0d094648083fe83e716aca8740c380d6089c0614179a4ba33aa061c3d300da01ac195817903ae094448d837901860d3417382450a8e0b2c1118211068a005c0f9434583ae01ac1118211069a0ca419585ab04e6543c04084cb27ca17dc1fd94530a4d0946061806d00d605e4128801703ae09142a3832b0596088c1088379123607ce9e281e51ec6407c81b9051218a067c13b81f284a316ac07082d706520cac32082232a1e08ec44e84ca82f3030c1a68251077201b41a2806b06520cac320821d05ce18cc4748641069a0b9c31c86330c5a378400b93c512360de442b855d0c0e4f1448d83790b66079434a850b02f10ee6061806b00da0d1400b832b04a20d3432083b906f24f1439f88e887730b5c00b864106f2246c9e2873f10ae1584458891e868b0d14061825100d60ca4195806d043a11cc2658379069a246c1dc885711c6062c4da816d0c090ee61a682e70a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13be0e795d111de4e4a1dfd5d703f644ea187c3bd283102ee05d82bf017212a405d82bf01720c3c6ec81bb0ace01b405d830f1d9e0afc05c8dd90a4e073c07083bf09de174487790ff1a811746406881310161fa4370908f0ba217546338bc714d6318ca728c648bab175469e8c0f299634fa2eac5d51a8657440de45d5a79616fc9ad8a568ba335046a58c17156a53946a3459599b2337a277c30f0a4e02ec15f80b91bb2073c76780e101b201b4a3284db19be4adc66f8be3241230e224cc2bf09dd0efe03681bb077e16543378f2b101a205c3ea878f1d72354c6a78c19156e5b9463643bf839e06ec76780e101b20afc32083bf0c8658621dfcecf01c2036415f806d0c8219bc406880b0faa436c29985391d72143c30a83c1217e59c4a3295d1087a136c1df83df0932341c61995bf17e9149e29380bb057e02e41878dd90376159a2c5c58b0b2b184491e458b8cde3cac40687d51d72347a2b3ccc1261232fa293c0bb0cc60afc05c830f1bb2073c76780e101b2465c33686410a4e159c85f83bd28b9159e331968d09911586337880d0faa595429945279bb213be3209618861f02ec15f80b9061e12a6333885e893714442a8447b9d7227921fdc5bf26b50c3e036830f0cea0fa6405908f13da26fc4f489e5279626aa187c0bb01e31e7c4f040bb80160c3c03680b901e20cb405d435b89d24f244258023003a5192196c34d09510c962f084f1258d03c603680f0861f01b400b858919a22dd433a880d101630dc3ba876b061e2f8205cc06d0626002c05c832506590d0e330894127fd0cb600b86b32c722782192c06d0626005c00580b90b4e19f4b1b8d0f13bd02e6189806d00160ca405c80bb81762f8c4f18cbf2c7a23245bb8c39056a0d5489840bb81e202ec59f864b17d219cc40988170dc21e3c5df86b5149e0c945ef40bb8d6a005c1968c3516aa13a4b1e91a3267a20343258c3308f202ec61d432d802e162419691b5198a19ccb1e880b0ed62df449595a119710cb633a880d1026202c40b86e10ed61e3c3ba86b5061e2dcc51e832589d23892187c64b056a548c1aa95d5287e44c49a5811d8166050418795ca81e326fc4f489951356192c1aa934b12c502ee288956a81733344665831316ea192c339880b0ed601b400b8589186e02e45f0952306aa50fc9a587e28173192c33988170f1e202c3b5880d0eea01b418980170b1214448d8930900762f8495295232baa0ad4ab5943f2b9601d40d080bb05ea0e9c8e9400b801615ec03680f1001602e4035832b278a005c2d3867f1a1e20e2078c0b900da0de4005806b06560d0c07885af09360d6c50040f1868601ac1958cf300d60cac1a18b7f001601ac0368379017204741ad868506560d0c320834d07d20cb41fd82b501e205ec293832509b6139c86e80f519750c96192929c81e30ad432883810ee6478c9cf878b08b61dbcac982f301e21f1a1fdc06b06860cac5f5435b86b6343a08ec06b068604721f4c32d068602e4005806b06520cac320890711ae20dc47a88350ca20fa41a6936d12aa162c71b82310ba2173c3ba87870f120a44852838087d301ac194832b11820d0e00580b90d7e01b400b867f2bce002c05c806d002e169c33f8d0f065a15d41a189a51376284c4b98a1721fe4c2440696a3102d0d0e00580b900da005c2d3867f1a1e2654036806b0652002c05c832d002e169c33f8d0f0aea26ac9a388b325b63bdc51983431ef243fc288880d228a207cab5845b01761f1a1a1c13d13e63f4c4fe432d8172002c035832b00da0cb41a1849b18ad0d0e05c800b07d219fc2d38d0f06850fa6036806b06560cb46348a7316ca2f3c15a8c7f001631dc28982310ef217242ba8c7086870cb4036806b0656272a196c0b9001601b400b867f0b4e343c4e6800b017201b400b867f0b4e343c4c8806d00d6002c05c8329002e19fc2d38d0f065a22bc96d8ef7146604f44e08fd313850cf60448000865b343c4d340b980da28e400580b92a7e08ac122806b065601b42f7832d1a76302c5ce889918be226c32890830f0e1ddc3bd87750ede20ac3c4943f21da4b241c0828508b63daa196c00b017254fc115806d065a0cf46069523173d0cf6036800b017254fc115832d048a17bc40f909321de116c40688170eea1e3c1c0837f014a09ec14d8755067a548c19f885d2a550cf65a2887110e62d72196cc61178a2d6c32290de838f4f24a3240b980da28e4035832b19a601b405c93470ce6203440b87750f1e332c61b832d1a62303455581c7173d0cb603693470ce6203461b88170f1e0e041bf80a500161dd42f7881f2126116c13d884917c22dd466681c7a54a4c220bec54d2639047619589ea817315d4005c06b065601b405c81df02fa005c0058d5b18f62edc6af8c250ade4cd4964882310561dd43c78a1f1c6e0d34af78ac4801702e42bf806d00d60cac0be8017278a02e41969335001630a46ae83431776356415a85190b621de4111811c801701b41bc80b903be01ac195817d002e4f1419693350bc640841fd834d0a5e0b2c00582451eea071c1118211044e1ccc39a960320aa40e47b4913d0dd6020413b9237005a50bc32883d51faa0eb42b3907a8017005c9e283e9067a19349458823104e20ac3ba86e10f1e0dfc1478297052629fc5608a5f148e146488f956b1466) (ReplayFast.packedGroup 6 0x158600e801b047a10fc2d14529885e5b72279c59f2c2e1682277c1750d5512161a683f586560f5e05c89ea86731a3435684d481770cac09040b981720ce48b7834b03ae0b840368b83002e16ac00580bb0a46197c2f0866d0af20f5c106911b100e25ba1ebc0b903ae01b45c180170b5602ec2b7800b0aea19b42bc891b06960ce4170916f0bc2230c291865f04e611cc1eb804527ca0ed42b482130cad0ce605c806d1706005c2d5800b0176082646185230cbe17842bc821122364aec86595d909e6469c35740bb81722e0c1a58209090a0fdc27780b91706002c320806d002e16ac1a584850e4a19b40eb820905c218dcb57916f01c20b0405d858707ea10ac19c44ef81722e0c005864100da005c2d5834b090a1c9433681d704124f74264420981722e0c0059627090a02e40368b83002e002c0eb864109de14a416b80e101b24d9c38093e725c608ec8ec820903e514a627784850172075c1a582e71706002c05d866d09f218e43308587291606ca277c0b91706002c320806d002e16ac1a587250cda0ca426444d189ee4f82242c9e1017201b45c180170b56002c1a583b98c821c921d9c4f303ab54ec0d940bb8172075c0368b83002e15fc32d90a30af6002c1a581d5009a0ecc17086390c5a0b0416181ff280e39142da80bb2d3a0ee41449419090a13e44bc4485970e19bc40986e10bea33121dcc34b03ae5714b0140bb80da02e45c180170016196c1a581d703aa0ecc17082c1009a0b0ca0386390b56190405d88fc876701b405c8b83002e196c2bf800b0cfa0d2c320822305ae580c4b68e911c8a1a8c8f841d5817201b45c180170afe16ac32d800b069619048b78cf504464d3486786392c061c842d280bb8e4a4f3465e40b9817215bc05c81df01760c4c1d9967b0d2607542a286290c6a0afc6ec89df236e0ddc38741d58172077c05d83131cb259ec34382bf1bb219040ea80d70afe01346e9934d0c56501c1dc41d58172077c05d83131cb20afc0ea43b3817202ec0ef83131cb2196c026857f0766035c9a680c887670afc0ef83131cb2196c0eac57f1bb250d205dc0b900da005c2bf865b001619b432080bb06520754128d34d0a3a08f46b594d5214e4b8c4e484cc83ab02e405d857f0cda04820d8cfb31f61048619484ca81bf14742d4864103aa37641d783b10c5a578205dc0b903be01b400b857f0cb64d3486780bb05ca0134064c23d12a102ee03680170172077c2bf865b269a433c2bd851d001619f432086390c5a06c402189ac817302ec2ba864101be0afc06481210376073c0ee80b904a219a41d983bd0b1632fa1ded0bf077a37e21d9ccbd19963354322856084a302e409081bb0192079c337880d0fd21654337880d0faa3cac75c8ce0825f19f468785f9100d02e609080df057e02e4b1141218242037c05c82bf1bb203240368641025e19a430681fb04a226bc4e18a0306b2280c4f392a11981094685f83bd2b5904be05d85830192048406f80b9057e376433689e104a204bc265425183ce1b5c4f3412f81be02e472c91e102420afc6ec80c9024604bc21b941924ce3e0c0fd812c825f279c4f2928913d904b6ae883768243037ca6286870172396415f8dd90176190433183b30242160c2cc89e1100e13b42ff8c4d025e09440968656824302e405d80df057e3964a62866d0b06132c3318121080b048c18541218b06048426242ed8a5a4a9a090c6630d1a048c18481210bfe13f435341218d2604bc35284ee819302e406f8121080a03240ee81cf0cfe0afc32086690efa0c2c29481092725032605d80c905d90ce61df8cbc8193037c19c82bf1c9a041c26880d7090a05bc06443bfaba224a219cc33901be465c05d80b9077e10142c185b50bfe19b426289ed0dce424c26d8353253a04941824405840e04821dfc0df017204840ee80bb0b4e081c1df890d0b3e18a408043bf8242073c11e412181be175433483bf057e02e46ec8e5901765574480823d0c1a181c30a86650bfe18d4480955d047a101473681210b0649e448091bd0c0910160bb84051ce119962d38633887e168230ac67f27f253549f4460d857e44ea303c48106ee54ec73646058cae274a2fec63506ee50842fbc16d02ea13522eac3bf05da02ea277c68d041a183a268d1e10cfe0afc3208e7b03f6130e380877c877f02e432080bb01be0afc72c8dd923c2035c1df85a70986008c0fd852b09a210fc2ff859c89a3134427744c3867202e405d80df057e39646ec91e101ae169c11e84c3121913be09789e089a305dcb3744c38b6a17fc4f0812f09b6130a097c12f2539130e37389ec877f1c041df862b283210f401281fb2cde0dde0b7817709a90ce605d80df0cc60ddc8bf41b78b06041206fc06d002e02ec00580df039e19042e8800b0d6619040db82df1d4906de005962b0bba169c0ee833909de05d4abe84d1036e183206fc0df0176002c036801701721904b1582e51bb2005c1a1955d002e19b426185d1a7fe18a4b1444c3ac6e132206fc0df0176002c03680170c820d0a06fc0df017601b400b866d0016190426193ff0c5206b4a2644c3ac6e160c26240df8176002c0368017017219b42d385dd01be008c295859d0b061314b1b843e81bf169c2ee85d105ca037c06b84c28ba318dcb144567a32a51a475a4527935e270c50183591341)) (q (ReplayFast.packedGroup 6 0xc4c0058575069a190439283250ade16ca05dc06b0626002c2d5820880db1204971406b8176037403582bf00da0d34a6282d70172334c03686410172036406e80bb00d60afc1a6967b232e53140e780df0b06037403680bb00d63b3c05c834d298a06ec06c967b0c822e0c0e78a3101c2178c99a8cc70b661eec27f95d109a610dc82281f311c233aa06fc4cb198e0ef466940dd81b201b41a680bb0cfa03745c181d71d56544c072862d0582037c2c286b111ca07fc1148f7304c6595c0b4895c81bf02ec06e8eab0172048466940dd8cfa0364036834d0c8203742be937681bb052c320806d069a1c9435a80d9017602e419680dd03be07742d980df025a201c27685fb1c5d04b6265846d198e04bca1440df869a0b8c9a8862d2c8d037605c80bb00da0d3409082e081b301b41a680bb0c8219fc06e80df00d60afc76794c501c203640e784c281bf037403680bb0c82037c072834281bf19fc06f85ab05860b9206fc0dd037201b41a680bb0c82037c17285851bce0f4c2cc812d057e0ba4a62412d817601b406f82e50b0a16641e981b91bce04b406e864105be0b6c174c21f26ce0ffc32b42df81ba0b94358806d025a535c05d80e10cfe0d3432082e1058207fc3b8869505be057a172c0b90372334a096c0bb025a01b206fc67f03be037c32d41b981ba01b41a680bb017212cc0dc806b1d9e531433480e101b2126466341b980da02ec06e84b301720d6c66340e5869a2e0c1fb40dd81ca01b405c80dd2a26131c2c28cd281bb01b405d81b9069a216406e834d0b2506e64f880e580da0d3405d80b90c8206e403582bf2cf63b3ca6280e101b2073c425870105ae331cb0c843d01ca10ac21083be837301b41a680bb1b4e01b405d835b0c820d3439285ab025a03842d486b503720b8431682c12c8e07fc16f834b02bd0b7e8928dbb045106e605d806d065a19041a68725017206e42c28cc683730f4c2cc84cb0cb2100c10f96470abe195a096c34d05d207742c940e587a6100c292406d865601b206bc441283101b603680bb01ca01ac15f86070176039403583d70cba15f403682bf0c82035c09681cf03ba574418795d6825b190403686810176039403583d70cba0afc06b82df0b0215f4a62860d0d1a07ec0dc91e1024604b418441b99202131c296863b05da06e47c142df80d6197415f8e59039e077410395d1061652f40b691b681af02ec072806b07ae197403682bf0c820b9418a81dd05be0ca406b9618862b01ac32e85811706531430686930bfa0b62036c06d07ae12cc4f0406d862a02ec072806b07ae01b44e2865d0afa0afc320955d1202122c296863b0d0e0ca418b406d81760394035806d1cb206ec0ef83d70b02149a1d9c1e519410c5618a832b8b0a0f5a18ac2e501760394035831505be0f5c19482070cba0afc20243298cba0afc44793a4862b02ec072806b1706531434983290036007418a823d099616042f58632865302ec072806b298a1a3434982e5057e2e0c1eb85810cba183416c870101ae02f4263830905db05a44a242e5817603940358e5901720afc4f582d78cba0b5a16cc1fb03110b0e3588f7281cb278407280b9096627aa0f9c3bb1a8907161df802481cb278407280b90e71039629489fb01ca19f405d864103e6162c32c81c5057e55d40fd820705860b920e2c6b50b16196405d81f30b0a16641e980e50b02100c33e864106960ecc16c81c5007e195a16cc8b30d6a03942c58659017645bc11f806d0b0216141a583b32bbe07cc2cc83d30806195ca46821f044a0b9415583f509b6186c2aa95b305da0b6419442ed9f7a258a16cc9e312c63e1c149811107923fea161c90105d907ce05c857d198d03960f9832b05b203942d5867d0c820b0c92284c8858707cc19580e505b216ac1dc40e583e60cac05d806d057e0b6c16082c301ca00fcb1589ac865707cc19589c913e10cae19591670b150cae0f9862d0d6a02ec8b7962b0172331c2c2832a8aab0ca4ae4899506aa26aa0f9c1f30a530f5c2c085850d621964263848589d20fd61a5964e876713f4b2741f38c8207cc05c80bb1d5655742e88cc70cb21ac42c284c706570d2c278964e8653299461988f716a90b5e103913a83e702ec17282e3043e162c2c085850cb2131c34681f3069654f20a5c0b919a504be27486b502960b5c17341219392331a05dc313001602ec1959627025e02e409083b2825f02e41958cd301720cac189812f0b0e002c2178cc72852059429482d78c5651fa097c32b06520faa05dc31300160cac05c82d701760fd40978cd2817702ec16b43b3ad8e334a1a5c50105cd0b5e090831300160ca419580b90c820fd41a682d719a50b9e0b486aa85af1c94b6383eb0b65094634695ec83e71a340dcc17502ce5932090c2230626002c194832b0c8204841a585ab03e608ec1fa872503720b5c9f39367099106e6195821d024202e4189800b06960b9c31c83f50b56134432087251a25048609082d70b2a1214108821d0626002c19580b90c820fd407080d90aaa58ec2c381b90a52334a0dcccd30c5618a439284e909a651942cb81b882430874189800b090a0b9cb15862d0c721654194832b139204842c383b3099104862bf865b0626002c194832b0c82094409045958656162e05c8cc68aab196c2bf8555269a08f205dc5830175) (q (ReplayFast.packedGroup 6 0xc0a06bc9e101aa083405c800b13be035417b806b044a04ec075812324ce035a09dc0b901aa04bc17b806b0d8606641618385047e022431f813b00a20bfc99f82630d0a14ec18195d113bd098e31f826285870e643498545041a2d62097c12f13c109ae0b38304825f09ac06a838f025d09ae361866d020e0b7c06a82f7001620ec035812f070a44cc0b680d5025e0e1403582f70172277c135820d27b509ae99b84d8825f18fc29f8262820f0a9c06ac56f01a901fe222807e81ab02e4172834901aa16c4097826a81ab0b0c05c857b01aa19d440987df19a2333c642874b1999035633682c300d602e417282f70af6133433483490c7e493ca318193020e178c2a5839f0d160bec09d822901b6035417e8dd31c66151217dc131147d0bde18c806a85cb2784161c06b05860c648c642c38d8601ac33682c30d2616b416482df93be0b8426542c393be0b0c05c85450a3e18d406b42c380d6002c86782c30692065c40082c902de4dc2164c31b22c90b0e4ef82c3001620ec035866d05be010c265819905910b7e867934d07aa501c1d8941885930c6411482fb02750b0e2bd86c305c2277a0e5c19905ed02e603580b92b3e08842bf85a90ade15ec28e81cb083a25920e5d59f062902e64f085a90cfe18fc84e822101720a841a38e1304e502e62d4851d044201ac2bd857f0ade0b8c1b9898d019101b651f8b2a80d701b45ba806d16e602e40358017032e15ec03681cb16f613a4a14845d0cea204c3708b7d258a3dc45bc41cb80da02e4035801706921b0c0cb857b16fa2e049388b7a80d701b45ba806d16e616a433f80b90c7e0884005866d00d60d3cb45872503be15fc2b790cf06264ff419c406b817201b42bd8b7d0cda15fc2b781cb00d60c3c5c38f16825f090c2bf8121a69a4d12036c12f197a15fc17280b900da308400b82df1ede18fc2d890c100164d34aaa87210592020409095d109a619b42b784a480db0ca4172812f062e19b405c834f0af6213428e8221001618fc362857f269a433c164806d05850c5e33680b905ca088433f85b1001618fc86095770afe25942b7934d219e0caa172c329001604bc18b80b90ade005c34088f90c9619c440690f516224bd46688ccf199a57c41728e1e862f192c196812f0af619c440b878f10261b84406877521ea1624005852f0ade2c4406992f5006e33445f08c37199a0c5c841432d8b5219fc05c863f06920c5435b8694865304bc65e4313859219fc0ca832d01b6141c4b6412f8af602e431f8329069e16c4392812f0626005c2228e9300fe17a41a5c2a10a950c4e09783290b6218fc05c834f0e4a15ec110851d0ade2012097c329017215ec1a785b10c7e1c9409780170c0208ac1898221109a077c325866f101a43d4005866d21ca032c2b783398a160cb6340834f2202058cabb814706570204335949500490c4e2d8864b0cde205c3c7880b211e20343ba800b065615bc18994e7160251c457d432b95fe548c57643298172192c337880d21ea0ca400b832b065a0ce499281970692192ca0d912516562a14872967f0687034447f433986520cac661432d80162c3c195c329017259a400b432984420ca421580c8865302e411083150856192c33788130dc215ec336830f0b5202e431f867f213a0c5427486b50c9619bc40687750af62fa42bf83f50c5651fc09e95d5187d0c5e95295a503910c562bd81cb8b52088428e857f03950c4e5778aeb24622b7a187c5a90c7e01ac27487250d6a132c242958b0c561174a18833885bf16c42908e33010255520c7d271161502e64f080b9031e16c431f834704c704bc4ef40b98af627844f480b905da0b7c203826313da26544f3864521de4d7c94b92950b720ab4406881310160d9c3f486e10ed616442f982f501521134270870a8173098c0c789df017602e2176c00b12f90b7e4f089e9031e098c005866d05be25f44f6899513ce273c32290ef26be4a5c94a85b9055a2034409880b05120d4c1b387e90dc21dac473859108be17cc17a846124424d6216fc18f0c7e19b44ef89c92b8201b416f42e988e650a2172c247150d0b8623995b884c716a42bd851d001615fc13182210ade0b84171d34d03110b8611090cf269a147431f80c9059201b2131c57b0b521474131857f0442072e9a681ca84c715ec2bf866d031e098c4f082df8d6e132c27481991d7d0b5e1ba819c84c715fc064418584f20df40c2418f831e15ec2b78982831f15fc31f80170a3a277c110934d0016433c164806d0cda0b5ca2682631ad63a442d482710d1a278427b84cb031e3afa16bc57b002e08849a689df13c216a431f87250d6a13a4242862b2832487c19c42638ade15ec4c1826313c10b0e21584c48583117488342638016005c2d4863f06a21c92064c5a9044214749a690cf0ac20322104d35b150d07ce54183e714ed077e11d860083bb15748658e4483af10bc89041cf9522310c67395fb19d906e65df8a4f09ca4d6a0a5c6bf0f7504be36187ba825b19fcb0d41219c66575a072c5e1289d03863c1918f2b95037e291911a81bb192c15a912881b30c9400b40bb89d252d205cc6b706ea5922035cd9702de3f4a005c06b0aee052c05d806b00160afc254400b80d6002c05c832501b902ee0a580b900d60c4c00580d90176037632f96472782331a06cc3d700d6) (ReplayFast.packedGroup 6 0xb8c09d81970d8603c417e430382761b0c17182fb01d5041e7208223100103c614480eb02e2448475f845d24d612c40788b7d020e24aa17ec13b10020d4c078881f09b6075a17dc1712c590bde361962c85cb0dd440042e38b060b9417182e102765094a3c821d054a20040cb8349173605bc9c142e382760b8433682e30b060b9609d947929b10b8e2ba94790cfe0a941a4858310024894311861d02e64d040bb92cf07fe12bc26542e18b060b82078c0f116390b8609d94790cda0a9c266880105bf05bc07542c3855e2862131c88b11121c2a09dc00b0275088675c95cf0fa508267bf816923f106e615796c082fb08dc03a413b80ea06ec959897c821308ac09d407580ea042206cc599186102c62bc80de80eb002c4f0807501621e7c4f640b1816225f44f386452c4226aa058c075016225f44df93ad12c616ac06c89ed1356277c24185e113ca560c8ad40d9a1de202c847864513560abc8ea80d9091e1b6a09dc5b529d9036695f83592a89034e11593d880eb278403a80b105da034c2a389e9132a26fc32586711016205c3b5878f107e04ec06c89ec827746ec1568fed27520d7486885c5263a3c4a069c00b132a25f44f2864b2b06034a097d16b145901d603a80b1002e27b4b1b89de80eb02c400b85a70bde002c877880d0eea01d40878557103e424c26d85b5025e09141518575027605f467b9447045604f413485a10b3e514431a84d482fb155c849881f08b643bc40b878f10161dac40690f50c8a2cfc5f28bbf10de21b415692f505e6034c2889307275220a40e181bf101d04ee2ab90ef102e1e3c405876b101a1dd432280170b122bcc5688ae3162a4ea4414943f210602940f6887e825f002c4be909912c501d6877880b0ed620343ba80b10d2e0de432280170b4e1afc005866d0666155c80b881f2126160c2ba845b0b6a04bc151899f2096183c2e084031356265482c8509056a53341788ffd00ea05f2097d0ef101a19140dc40b18162278208dc3c9122d042602489e2817705d4ac740b18092278c058811b0176042208dc3190d860dc470e4109816251844be40b1809202c4b6482ed13c602ee9d689628163046c024812f0212278c005897d256606fc0e1899513ce192c15685130ce2034c4ef9319101a204c40587e910061b843b58e2101620e9c17a86cf0f52520c2dc80bb13d9042602489e3025e0bb49d6800b02362654325867101a6203440988a70eea1b841a38e07045626ac67b94cd06a604244f6412f825e27a208dc04913c604bc005811b027619d4406880b0ed61fa43ba824513d225f44f28995256606fc0e186470a2246c491182ad05ea4c4423b83a70162277c274947f09a626ac09e843723660d8493a834107a2471a09dc11b2d9222cc00593470cde203487a897d2712265208dc13b023610bc0c8942913bd04ee09d812f097e0124336858683731f5423d81b9038225f2097c575025d04ee005804913da278c322813b0371077e35a942a83ab19542e640b780aa02da0e7c0a72a9d06f634583268373229c4af80d312f904ee84c897c825f160c08dc0490d06278c4f283c9236104262f09368820f5b445f440f1a75a2a4206dd14d2401032613d93ba81870f2466540b986921eea035c34f109901262b7804880a316e467040498afe0124028806b0cda32f4266866d233a1312028c66d00920144078857b01721b14061834f109a32f2061c6751026334419186e1041230da05cc66d01e215ec33f805100921b14b45857b044214742d482e2809303c4024867d0d6a5a2c03580c30af6032433a880d0fd202e2064c5e7090502e65428cc51982330ca728bde809315fc33680b9099603c40ca810f0cda01ac061857b0172036c02482450bc6331418f8cc1199216fc0839006809330840648049099503261a785b1019101260ca834f109a30849a68049280e574427f84d2820f424c0c2932c81b701442bd80b903ce19c4405908f10261b843ef80c30016036c0e781b9020e4f2c2df8c33187a046c61540db997233c46748c8d260a338a024c0db009102e6035857b018603c4028800b017216c41a781091ede18bc290851f284e5a2c040802509fe0ffc9514109869e433c25a93fd23b602041ea83b1075a4f1a064cf6f0a4238cc0409426817302e46628c351992330ca658bde81734c8c33a880b211e204c370880d0fd2120425a80c917d202e458c40c9839e06e408381bd279630f2061c0f100d618fc33685a901860424392834f0afe198c28e867f0c7e03244c684cb09020c0c882410981e2062c005806b01e20884061866d0af60fac28e85a927be4ff408484b105c504260ef83cf025d030e035879f01e208842bd8109085616a428e819503be433c09780db018504be1a7851d0b5210740b141098a3a08842d4857f05c5041e5458be5162a410461d40f180d603c408380510af6079c1f48670820f278403589df0cd2139c6fc848103aa3a849e340d7824a143206ac193073d02e6b00892a80a315fc05c806b01aa01448e482a70ade179a028c0510af602e406a828900d6035c18c820081d7065c1a4966681af3344667935f19a9014606a82a113c201ac06a82f700a20e2c0b3820d0609014608386c3001601ac06a812f05ee035c07380890cda0b0c26582e11242089431f80511e8212840848e331efa)))) (q (q (ReplayFast.packedGroup 6 0x237c11681bb01960ce40ea827102c208ac96841d58102574426841cda1ea32f44f0834f00162c4408ec22d019605140ae40dd986e030c669801716ea16243258671101a202c3ba876b17c20d5406e90832baa0474a1f412789fe332a061c0c3150d0406411817b061d030e65e852719a207346678577199a14640618b75062e33541918101190a15fc66581d90fb21f7c3f286e124063e640ea94831ee217d422581270152098a0ecc651104e288475341018aee073418b83230186002c6678b75162233546668651055a14640ec857d1996040426d8e0307920ae20ecc57d03b2332a18bc577039a030c00589e1069e1a043589577199e2dd45888ccd23e20ab432a8519199616142cc81d9911a32c20e6c0c313c20d3c31e857d062a1ac42bb800b13c20ddc1dd826d03b207340e3426d8b560d3c139826d01020c5a1ddc00b13c20a249f08477199633445ba8b1119aa333432882ad0b7e14443d5437789b604066658cd116ea2c4466a8ccd0ca20ab428892ad10461f54b0688028187002c4f0834f0c7a197419080c30afa0c543588101037615dc6658cd1162233546668567055647ba080c5770c7a27841a780c3062a1ac466a8cd10afa332c19c8321199a16fc288864d065a0ddc7cc849b07be07ac08082890bea1fdc847928b255a0d4c26d93db27c1040619c85ab064219741a7827304520204a4681010e0207121bbc5bf0b560d3c3ef87d7104e1fec95685f509b60a249e49465010209ca196c42b07a5030e66880c30afa332a061cccf13c23084196837719aa16e42bb852f0642178c2c283d3190a030c83343778642197435886a92b220eea196c321001627841a7814502d20ddca999371065a5742294c5132526184c3bc4527950e2784acb8681197914961498c928a433a9c41386e125264e142e98854877b18fc1de450b86323aba1d3c09f21490e7e2a183d287270e94aa1938d00f90e2e238922508e50dc62d795f2868b002c58141cb8c8e4d5487f41b1874e06c20c9c193065e0d24150817702e20e64884839280db2edc0368ba482430484886851d0b5215bc942857b067256c40e5872122c5072e090910d0afe433a090c57f068a072c2d48120868b0c641c541cb8af615bc1a2410386e21b0c18c8e1d073e147cb0481cb0d260a9c3cf81030a15147e0058250873f064418c86c31c3a0e7c62283990d26042c285c31925b25084ac782d88a0f0d4c61142218b920882281c4e5237513fe0ed804889ef0d64ad392bf275a424c40f86df014a0a042df92ee89db542c9cc44e58376012226ccacf038228ea261c67121de191c65344afa8462bc2254c54d08b2477a252c05900ee11448c1449984ee48da0b1c16302be02fca44448f85fa005a245c00b1621034e30b80d32acd12160d68d6a890707046c4426783820abc7424047808e444c8c582670a0511eeaeb90a688c311241f1445f881255a2222d1512272125c22b8985247d11060b4816b250510168df844084d709dc13543f5923a254c1f3893887774f3c941438f80622062189c5a907750946128857f04a215f4265426baaf648da128c40507ea09ac1b8831306320c144c98175071e0942202c40507e9107690e8dec86270c6418943f5a89209ae18c826b06e6450c9e7820d063209ac1b9914302d606720f4c01f003207a21add02d08ae40ca135c26b099509f613b86f684d70dc4263831904d60894189426b863209f426385810aee178c100840506b609ac9e7840307ea0c6407385810aee10741fb917d13a50fd635e850d08ba0c6407383c107ea22e49488a1287eb039c2c08577083a3efc1fa92aa883b0c649488a02880b0c64106831284fb131c1b8827c87ef3efc95585bf11750fd63e888ba84fb0c642c0820107a60fd4109827c87eb1af413593cf2c9909f6611831901ce16042bb837b040e083484d819d211a100c284890f0cae50840b680cf1f863eec7d483372a4106960d2827d1f110fae1a7941487d31d6c13443d78c9a55ca1e7c6bd05c90efe10f8544877b19fc2d4909c845f146443a421baaf24d0c117821b0f0508bea729343045e0da21ddc51d121d0ee62df8d468763199c89d43a780023ecc1268fb8873f0a9c189438ba2860dcc0b5838a86730b1419c438b9f024f421c2c34906e259921a8c47906a10d9e32991a11d624c121add3db0bee0c121a8c7db0f7e124a1a0c6930b3d0ce60e689b0865b07ec0819266865707f49804329809607a2193c64525d50c6e5988b16862f08ec0e343158cfe584a189c19128d5061e1a78186861f43d43ba811e860702646ba42fd801601b217bc4210ad10b9615080d485c7189c75440f1817a4dc2036c13b01e21adc03682a101aa0b8c09d866d197a55dc26440d586920cbc06a411f845a4e1ca23406d8cea203408f950b027619d440690f5149e28f43258349045a5804065806d11950b8e15082e4823f2c4417180f10cea04ec58c8ad10c962b8c40986e1101a1f54587811f162a1444b0740f181e2335417e82f7054203c409d8303065e064c0ce813b0606064c1a490ef101a43d409d8b7521ca032c0b7815c860743bc40690f516ea248c87242fd81e22c4217bc0f116224eb454340f181e204ec150880102ee0bdc0eb813a85ef04ec07882a110025b241718353027619b417b84db103e581c26540f18606) (q (ReplayFast.packedGroup 6 0x14247fb84fd206601040238f4d013e0d6c03c902d00b20094205802f00c21ba43779171227211143978d791fb21e0424a812328fa05cc416879f2052460c1af891c80f3030c02084bf00e50136012943704060f8a023c13100e5010601280411f2605547fb80472056013481880a703021cb48b894371e9a10d492b404d808e40ac0208f9302aa3fdc0ac80251d0e3a24ad78f4d005e027c0c0872d22e201842038608808f01047c981551fee056402280c3009a0bfc03c80251d0e3a2404f81810e5a1cbc8b88047201e537481280979b763d1a023cdf11d0e3a2412f825d008e4094811835b29a501360208f9302aa3fdc0129031014e06043969171009a050c7a688a91a090136026807982863d32026c0411f2605547fb80252062029c0c0872f009e0132020c04120560b147a682f71fee01e404b840707ca22a204bc097004a4864a4f407980f23fcc0a880412056030c7438e89084a3d1c29f83d285ff10548a3857b08e501e617b8ff7058a3d34020902b00f2030c012813d2222057c396868d069a45c48b0949f080e0bfc061802509fa55c4a16903302460eb47ec902d016648fa17fc50d24e622a217bc18b01850b6e20c8762858b01040a1902a849b40d413d90248083010404e8097206256bc7a6404181860104ad787fd24ae40c4816840708960ae2020c035078200947a68d93206214247fb81811ae21cb48b8949f22f64744020902484933d340128820846b0ab4b4a90e4839b0ea425294a10876170c2c485e72069050e09890ae809b1bbc04f8025042a403a020c2450492093481181ad201d00960128ff7008240c4087842f009904b6218804d8a12041423a4041825a01041ce804c825b01040128ff702aa3edc09681431e9904b6020810f01db10d48e6404d808200947fb804d0e763eda026cf4d004a050c7fb4041804a3fdc0878e871d12010481581cd1fb205a411a8f4d02263edc02680ed075a105c70b9327217a0ffc24f851b24d203049fe40ed808240ac0e682351fb200947fb81651fe605a4814816b206604b47c9809d08ba40b445484970f4e40bc1d7842b190203b4881858910ee408c2cd90351c321a6464e4235804a3fdc02087492055073601281671fed06d605e93fc82c302748ee807c8287044c0d740419f2602740878041080e1024207902d1e9a087c0378225201e0074812824d01ee494c37e90350eba09ecaa640419f2601047a68035004a3fdc09691ce80833e4c0a1801d0082058480741af82ce3f620b0c09d086a089481280f70dfe1ee456c903524a654048164143821e3792096c44d007f05ac8194025825a3f6408781111f6e00947a6803f1bc904b60128f4d021e01c2042cf932bba0e72038c435209247348078f93044a40943f9803382e640a2012c17b021e016c08b956f1f6e02f40b09033004a00cc2558db707622ecca428403205640bc20d939b206100ce012805b02f6058408b8fb72ade043c019807100e7002c0734071801605cc81980bd013e4ff4815802f00e204349ed93e1259e4dbc7c98393087e40ba038c05b22f640ac8148ff306b640b405e80531d0e3a2424a84a1095a01cc7c98045046a04b4aa3403380b605ec0b6956e804b016c0bd81612066045c7db956f017a027c08786390c5a18dc0128f93005206d417582ff058a0afc81493fd20560734019902d06b601c403dc16d1fe501c60149033013e0e4c817813d205200a48198053010a01c4811827f028501c6038823d243e091481a807b050e461a019c0bd1d0e3a24255816d1fe60e4c81783b5290a1d8c0d782f7201e487c0199022839b02f49fe902b0052016c203917b09561d8c1c9902e836b00947c9805b02f6058408b8fb72ade02f404f810f02e605b4a3e8db7092a40b41ad81cd010b3fcc81480732056013407482db27ca403c1d083af00660fb481790230f2e56d43cc8589087501ce1d188d307d9009602d817b02c2045c7db956f017a027c029810f008a05cc0b68ff3062e51f46db808506b640b424a80732052011411a81b5004a0e8419183ed2302460c13c90b920490c8e7438e89080e22a48bd838b1be108d68168073204609fc6ee912d1206004c00891810e9e08d41f682451be245ea18bc045017a0c5a0a1c33700e6050c1b7914b28d90c5e15f80e885734e3c93e42718e2250e2131c5ef216508860948fd8839b45ec00593fc82c305d4ab740c381860584336800b162207345f093ad101a332c87a81eb980601220ecc23103b1058624581610afa334a0b0c161199507662dc833b0ef21dec308882b1d4d061e8f691490ea5058666980c3038205843b387d91d7215dc666416197c2457c06141278caa144ca3787d51006123429840dd8aee160461185e30695030e06189e1197a2a1c06e8127200a0f3c8b3412799aa278465e868101ba565c66894b1199e16e40938b750ca20d2435e91f11996144c1bd857718460cc415083cf199a0d4c11083d70a4214a40dd81eb045608a4a468268824f278406e86bd063a0e1206ec00b19a603740e6880d21ea2f84588822d019632f44f09577030e094206ec2fd024d030e5f080dd0186334c0058a87039a203487a8b1111be06ec0248161199e08b466587d503ab12448cf41cd8cea334a0b0c5ab186e32f466989e1069e43d43ba81cd02f6569c66a800b1622) (ReplayFast.packedGroup 6 0xa6a02fc4ab080605cc814855d050e40d2019c0411f6e010c8158039000e40bc0268453004a101c03086e9227235e420d902c802700f47ec801304f200ca01ec091000e40bc021902b074a01047db803900ee009405694390da6017c7a6825f1f2600f403d9024807b00f410b900f034203b203dc279044240a202fd0bb0dde017a039c60b0bfe0932021c07b1fb201047db804d00e650e48b0872d004a010c04581808087013403d8fd900e601047db80ad0086101c003902f08a601dc0128e871d121c248f58099013e40947c98f4d007a37c48898dbb0546251a039c495092e01ca03dd54100f63d34020941d1f6d01cea51902c8087020c7f9816d009a01047db80251fb2010c7a6802b013e01843749151088a01ca021c42500860bfc640836b2aca15ec2374083809a01047db8025015e516c8e58f4d0e4610a48b081291fb248fc039d439205a1254a51404da0660134816808300e640c445484092056089410f9025201e06140bb9028835f1f9c5ca875480e701cc8194083804a01047db903301063d34015809f00c21ba41079151000e40bc026902d08a2016403b81af1fb202b407c87a502e205dc7f9902906c21c120d7c175206503b68589022810701cc19d8f93010605ec07681711fe503b60218041027a5304709407380e65152041c08300e606bc2384083800e40bc026902d08a20ea4039902b035e020c3d880ed07de016403b9031014e51dc8fe85ef0a8e01047db8039000e40bc2e190350bce17ac2c485990a5e0f320d7c007205e01348168451004a13f4818812d814e118c3da872f030103b60398007205e013481684510f2e46043d9808309fa40c405384628107001c817808308e240c2041c79924a901ce215842f2056101c003902f009a40b422880252062029c21a8f4d286e382437486f322e2151c89c87910f72117c2f781cc809b108402684a300e63b742bb807989461312026c4fd083611d42ba8edc800f01e40038f93009a3fdc101833a80f301347fb80071f2601047db833b013200949368495095609c47ec4007800e3d34892839d0106013402081712201001e01280ed2062001c81594370dde1cbc041804d1fee029c03c4083809a3fdc0769031014e00940c0800720560094396872922e204b4a1b8f4d010640b4211876281071ca409681af004a001c815872d22e250dc7a69181206601347fb808302a21114038c0711fb106be003902b080e10243b1902c81db01347fb8007205601047db80251d0e080c1da841b2b52432c3b18ea108e611c42b591ff096a052c08d800b02a622e2026c32320620cdc076804d205903b60d7834b004a001c81580ed1e9a50dc3749151247e00fa1a5c0411f6e02b40d74337800e40ac012812d0dd250dc7a680ed826a03b2096c495000e40ac89c9151010603ec81640ed825a03b47c9412d800e0cec19b813502590b6e7a68013844a4092003c34b1f260cec1a58f93000e0b6c2128012869710ac748429baa1201820accf4d0696403c01285ef0c1617fc8129035014209eca6e86f10eba46140ac829a8697150c21383d2867740c404e80411f6e00c4012833b1e9a2074784433b867601047db80250e9248cc7fb433b80823edc248902a84bb112c2048160828715c426240fb80823edc0128495095650147ec40158a120b147fb400788560ebc24a80411f6e0094003833b09563f64a0290bb0dde527c0a18f4c800f001c8188013840618c47fb4007800e0d347a64007a05a01047db8495004a001c8a5801323963fca009c495075e40b41a5809d004a01047db803100c2112c374913907da004c12e8025000e42ec07d923f1fe60054819434d875e050a1a5c3af08ba101c0a188a88677101ca719033080e3a843b1833b206211cc2b583d2867712540208fb7004a113419cc4ab24723f6219bcf4d004a40ac6c99031064710bc318431780823edc012923285ff12547ec94a3205a515ca21425f80823edca1c871323323d12101d02d1d0e3a24042825f1e9a10c4a2b847308e240cc1018f93007a021c912839c84bf027c02f86ef0e5e0b1202fc04100be3eda042c0411f6e3fcc057825f02f602147a6809f058b00940c040859fe601042188471058a0212101c2030a123fda101c0411f6e009404c81810e5a45840b68202858b01047db8025015e14247fb911104bf52bc395425d82da3f62110c0411f6e00940b48ff702de02947f981812936472a101cfd9015a48fa0c2c0250fe606140accf93048a37c20a8c4970441050e02183d480e7385c0394079804a05ac0c08ff680e740c4012902b00f201cc7a64079a05640c401284230ec60ff4817801d00ee1124778806f1fee04a40538fd900aa060485281df0e561cc43cc87b92aa2119c2c485bd0bde17a481a4073808e40bc026c4210ec5011ea1b820308c101060a1807900820f948154041818601040238f4d02a23e4c012804d206213f48198073205e114c1d2825d02b21ea212ec439205d05668b88d8480e7030c0a1807900821d8c25a8072809b01e40a18041008e3d34026844d089240cca71902e82a301041b241438082011c7a6902d028640c4454844b009a40ac0518041004a384c7c9949f09c21bca0a1c079205a030c02084fd2066050c8158151024612d42608fd9092e0e7c03a89f882a30104a1a41438186))) (q (ReplayFast.packedGroup 6 0x184061419d912e030c0058851098220c4068886f1ca249d20a9c34f04da5a0c0e3411981ce02140ef4089854e030c08c85810412022208cc6c1032259cc0ce40898b0615ec087825f054e046410f806f003601d4a198089047a02140d88a8e82330a9c08c85a70aea030c2c185ff02a6097c114863109fa38f4866859f09e618d426a816d1211054e08190810b3e14ac0ff4119821e16042c18231021e16042c185750492093412e81b704c60a9c0a98fc102323cbc0508053021e133417581ab0a12140426595891f923f2c24a81651f5208fc7d184ab245e276208ccf2f0142014c08784cd05d605ec0d585090a02132cac48fc91f9612540b28fa9023208fe22691c522c24f5411f8fba82a715d42c1857b0b02043c4c588bb019e22f445c86470cde20343ea8153233d098e3488dcd099a3c84a12835306e6262c45d88bd25424aaa0dbc25f0b0215ec2c1891b021e0924126825d036e142404283d3212d06de08781b684bf043c2c08583046109762c1823101cd093612482a7021e38f40ce8b9302e63d02124c21f0b06043c8e6940300de006c1208581054e08c403a8a1b12e254644dc4231a84a1332110c8152bd1080e1678b1883f312c406141df9b9a373c34a40db81b64bda0eec22d21ca28da0edc8ab01a225d20ecc5230aba432c2ce40df8cce037a0e6c00b163106d635a84f105ce077a0d2c02f2d79061689f8b1682f30d3c18a415f80160cca0acc0dd25ad054e1e488b881bb19fc06e409d813a3c220a8c2c71285050e4428142829f00b489a4149806a0972096c35901a503ee64380fb16d1048e01695f9093103ee2be80c3191e04b407d81210092076c09140fb8af613fc07d412d991e04b402481bb278626a2096c57b09fe04b4091c56f0af6323409184c28287029c1fc412d89fe32341a486c3077a0c6407d856f0efe50ea091c80d21ea07ac5ee8bbd149a0a4cab6856f17b1041627293c281f732345ee8a81195615bc1188e1f194d03ce1a48e9a81db0c74a7040e3814a0692064c6550b7e0d749d140bf8ce2203440987510dc2025e83f8f6d26b502461b181d8811718fc8fa40878cf63f22041d2030faa1fe43e9908f0b7e4a2c3e892ad246250f42fa406189d2018435a9553010605bc26b408380c213a435a91a30cbe1a0404186230c721012041c06109d21ad4b1a955280c313a40309283010605bc043408380c2020c25e82e880c3020ca14808b097e11cc04194292c6e0182045c083285213a421795ba810f58dc9e04085931604ec45c408389d205940b480f328fd01deb0f8d2480e706ec03a40718966030a030c4e9278205bc2ff929a80bf033c45d83e7116901760248cc6809b048c0da40478a465892022c5b90a41010e24b88cc8083057ca99805e807f47340b1403d8c7e59da01cc045017e053c0714033897a030a012c30f1019004e323882f0aa1003e0508eed005a0172003c007084200ca003c0391e9a00cc0098ff7000e40bc03b80411f6e009401e902b007e1254021903308a6003c2079031095614247ec8475015a01cc305870901424092007c03f00823edc01c8f4d005600cc012800f01f5010e01f84a3006500fe01f90310066100c0098ff70a12050c23a403f800e40bc01e902b00723d340128046807b01047db80391e9a00ac0198025007a40c4051803f102203ea01fc03f006627749db403f8066019481a83ad000e0ff46d18df90966201c02783d3009207742b5817919dd00f601c815908e500e601c803300263fdc2118135239a0cec7c940398066004c7fb841f0a1204d408290a08067004c7fb8167205a004c7fb8fd90066001c817902d00721c4c3cc920680733f640208fb7004a5012019c497007d00562828470802700e48158015007a3f64021804d002a004c19d8f93205a00cc4548129239900ce003902f075245c48c080132062029c0208fb7004a57dc01993f11e9901361d68d9a8087004c81880a7004a485a01ec0132062029c012871100823edc0568039205600540268025287248fc24a8dc3205900e600a801306763e4c0269031014e001c817845300ee00940238f4d239a04b4204902d0252089410f8fd9204a015406490350dda03ec25d871b0f72098c0fc4015802640c4003902f004a00e481680152056011c2118f4c8073101c01c8015205500e6003902f075201340099031014e114c012804708c63d343d98033230257da00ac407002640c40538025085a092490b4013800e40bc0208fb7004a010c815803900260054203843108363d34816809f00c245c42524015810a001c817804320560e940208fb7009a114c0388f93007a40b400a807b8f3210e201ec007205e114c0208fb7004a3a1c744803d092a0ce2038c3a51e8a4e3421c403d87fa0edc00e802100be00f40a9814880bf3dec043403d9e8e1a5423a86b9098900560098007205e0134229807700b247f404f80a505b5004e00a8f4d002610c424a8033205a0ff400e80231d0e3a2401e8ff3062e05bc7c9902904f209fc143902529e256ac81a80970c0500f604580411f6e472c1078729058900ce026849702a201c200ac42f00b6010c00a917b00e643aa00ac043011601047db902b0072009403086ef0e5e00542384013811601047db8043205600e4003902f004a00f47ec80131e9a00cc02f902d22f6) (q (ReplayFast.packedGroup 6 0x3e5a039c0730186012431f81b113be0d242a08724832702b41b0418d8b520efa05dc5a9266101ce0d8807305fa32fa039d59f031a01cc0d8810313f501ce039858301761adc0c6866306e6595a039c073017706341b980bb2285063617e8a0500ea087410c819105ad01ce3368587054e064c158818d05fa301400581b105fa5ae459080732029064e0c9800b0cda161c04488db11f619d440690f500e6237a158c2a706ea239a0c9c21d00e903560c980d4837306e458c4255a5ea237c59f4253833e0bea127d2c924f6116c1ae82ad0f1e1da4372837f07024bd41cf90d084730cc404440c7889a031c1b441c58c9a16fc28887d90fbe3ae424c8550835b16fc28882eb0cea004cab693092126204c24c87df0dc2466c7cc932b089602a419d40e580ee0122063c255060d01f6526800b17b616646438bdd21322b8203bc24500fa06b403b407d83760f3c3a987fb012e4eb412280c70456093c129828d052a071422e807d2cea0394242407d824206ec9ef83270ce2203487a82cf05aa185c158803100f9071609081bb079e1fec2f785f30b6a15bc72281c50afe59d423980e4838b0f3c3fd93df064e19c440690f511be2f249958bd080fb04849ef83270ce2204c3ef82eb0be201f437c86f5233607c42a8856f18e621f41c286e6818f06ec1e787530ff6025c09093ad05d6513c6b585b50bea17cc146829508ba0394b3a93df064e19c440690f5059e0b5415880c704a600c403e86f9233607c42a181c4818f06ec1e787530ff6025c9d68d6b289e16d42f9845d01ca17d414680c6838b15fc07d9253043e081c46240e585d60ed41d7857f043a087c32b80fa818f04842c481bb079e2094175967527be0c9c338880d21ea237c16782b104721d346df8bd106d25a6203bc1bb079e1feca2785b50be611746b5824501ca198c34b851d0cfe18fc0e881e1058e15fc750821d040e087c0638657038a01da163d45f058e11ea1e7c765210d0f360618061198d0f06585836315c106be310863f240906760ce81ae874f06741d343bb833a13da1dbc19d0951053e0ce814e856f067415b43b1833a2d721d4c19d21490e7e0ce931c873b067423e4393833a2ed21b6c19d06d90e2e0ce8784870b06746cf4377833a44d21b8c19d26b1073e0ce81ce816f067405b426f833a09ba1b7c19d0da90dae0ce870286cb06749054361833a47aa1adc19d1db10d460ce922c869b067436e434b833a470a1a1c19d0d8d0cee0ce90c8867306743844337833a42a2199c19d0d950c8e0ce870a863b06743834317833a47f218ac19d0f490c360ce9182860f067448142ff833a1b3a17dc19d0df50ba60ce87f085cf06743f742e3833a1b3216ec19d22290b6e0ce9116819f0b6c067852f0b3215d4261880d21ea1dd41a281c100ea29dc151834f06e208ac5e9822d1c46032c09e89b485b7002c58181a581a24b72067c52f0b32002c0dd8575019e0b6c40684c2819f15d40dd852f0b32002c06781a50986203416e941714510b769d69640834b19fc2f78245244a0a8c1e9821d040e087c6c18eb31daa069400340cf8aea043c00580cf037614bc2cc800b0986203490a8b0285b71f54a0b8184858b47340d5959709990886a758ce480ff16c433f807e82fb0f2458140f589fa030a076c6970b02331407680f504e2030c26089df0186022c1e48cc90d6218f40bc8921198612cc06891a106a232ba07ac27101160f2407a817d0fb61f743df876904be233c0689249092505f604583c9240615dc54e40f581160f248708cc881db03b40be808b19920f2412f80f50c2e186429887db0f7e124c0618221055e0d0a110c00b0f3e2b4a0bec00b01ea0ab415a8ae481eb022c005825f02fa03d4061857709662c8caf48b1e81eb022c07a87c082fb022c49d84b30aee05f207ac08b03822a642bb84b3153a57a454940ed81da30d412f808b199256c407a893b11da12cc2bb82ad02fb24c4af4893e81eb03d45c683312cf2265207ac08b079214bc65e8cc90cb2022c20384b3060e0f4c9cb80f513de0cc4b3c40ed811633240058af501da0cc42bb82a115a6030c591918d096608844bf408b9992022c0be426380525af20beccc50b0605f20dac57b197d061e5938aa1275a34620bec57b0b31022e03b818709fe332403b8187011609c42cc80c3199232fc0be879f069e1ad400b85ab05c610bc0da408b811613fc1318d0c811709c404595b12d920bf45c788611279098ead882fc830f098c6634077999201dc0c3427f8526344478e418784c609c40c382c50afe2a8c68d8c0103820abc13f42c584e2061c2bf829b950a4eb465f418784c609c464d859914f230b45ea8293053606ec0c38c991a2202fa14dc263193601242cc407784e2098c641857f199201dc68d829b2b3e27f214dc29b127a12fc686429b90c22e3a03bc07705fa2e5c1568aa3038209fe8f7857919c901de8e485b52b3e09fc5518c0103820abc46f91ef0ece33943f294db00ed09fe9d6896684e3002c58742638066320a12fc4c101850976250936a84973e545cc824b20250936344869107362cd2124d37101cd080e18682dd18b106e60dc8202811f023c1ff423f8ca24a0211ec1970d860beca544083833a020a080c101273d06760ce8675101a002c3ba885124ea21ba118c4e525e906de38691e88363) (ReplayFast.packedGroup 6 0x2f72041c89f00f901fe03e889f16dd019e03f8067019e1a5c022807d001628a42c082c9191a321c0ac8af1095e036203fc06700fe002c570407f859201f464385810a220d8c067864d191a1fac928882300ae55ac246808280cf033c03e80f300ce03742bd8c8704be245c03f851106c61934ac9876d0dca43d43ba956b10564bd467b847f215606fc14085c91e590376079806706c60ab4067864d191a16fc3f5823f1046209487a87750fd21dbc97a822d19ee0bd417882f3006e02bc0d081ef29563cb4391851907a20bfc1d5956a80cf033c53b80f313520c9464685bf05d61a5c2a38bd7069e011403e863d0d7605e496685e301ba260403340f38212033c0938a4d1476050c5318961008a01f408080f28287033c0938a4d0d2e0d6406c80fa820316fc2f7854700fa1a1c2f28a7b0202565453141278b7e17bc34b8547008a01f431e8127139e0d3c0bc86950bc6019c774832100fa03744c0412780fa1aec4ea807d0d7a1aec3468bd7185604062df864d0201036628885bf215620245c8958d104a209c05281c50fae1d147cc87b92a01033e1a28325191a033c34b807d01f656040e082ab055e2cf432e83210acd034e149932e819f033c1648c870a22002c326869700fa034c64685bf26ea0f04570807121560ad4640882308f2200a069c5110016193403e825f122e08e457892f7055a1d9c3b086db0fb2123424140cf80fa0324069407f80e23202022c34500fa01fc03e80d3019e14bc2cc81271502011406c82932a1613b43c487f9248e0dfc8428287089e050a093c0451856033c0938c8d14ee07042d38c8b21ce2f4a093c0cf024e29da080c35902024f2a093c4ed0b7e01f42bb8c88819f030c297936300fa1a4c3428e97191a011461580cf024e208c2bb8c8927962f4a093c07d098251ec48b40458d261a1403e818f008a049c74b85ab0b622db42cc8c87195609442bb8ca284a322046468245262a020a093c25100fa15dc64482c9190e1664349818f064a323403e833100121a2c0938b6f09b24622093c2c9190e0ab4ac08a76808b042403e889f00fa0cc402282c9190d0116022818f0012049c56783072c9628ea093c127060f01f43458c2302d23aba093c045056a1a4c345833b064e049c183433b8aee01f2193c2b5194e024453e4045808a0422192c58100f901160228307a6c60b262be807c808b01f403f818f059200241bd807d0aee2dac5848651055a45d4022850714f90b2629785ef0b120dec03e82c906a6308c2d942c98c9a0112151c0a9012909460048b02831f01f4004807104be0942084c07d01a71604646407f8afa321a03ecc8f00fa002c03f8c870cea20343ea80d3162e05f48cf40d3991e01f403f9363190e322c33a864510162864067c2af17a501fe647812f191e01f4061807f0a5e140c07d407f801625ec0058b170af6323403f80730d860d240cb818e80ff002c27f8a29162e15ec6468af1052657c42b78b0880fb030c647807f0d06040c647807f019e19d440b878f0b323234005810900fa2c2c57884af2126207c99c882906fe16d426d8a2902f60a24ade8153160901f603f9363191e01fc6438675101a4eb4084877521ea0a8c03e8a6301a64afc98f811f0a4608ac2da8340854730ac1a78675101a1dd487a8bd3023f569c0bd811e8213323c03f80cf0d06002c2cc8c8d190e0a8c4ed897b137a26a40d692bf263e04244eb42a3991e01fc643800b12c24eb44bd40cf80fe246c06789ce81cb040c06140d38016321c2cc8c8f108a28a45408a7d00fa298c32283ba819f323c03f80c301ca19d4405908f101a002c2d38c87019e245c0ca8a77069e0a8c1649363190e2f4c3ba90f50faa034c08f8c2a81a705f457884af01a614c208fc359023d039633a880d0016321ca858b0280ff323c005807f064a03942bd8c8c81cb19d440986e1101a1d4407280490376025c183432580fe0bac297832501f604bc6474325991e002c27f8a28860f048457842e3837602fa16bd231049d01fe647800b00fe203487a8b69009206ec97a8b0280ff323c8458b6880d71b0c035968b1002360403f42cf8ca20d8c1878b52858f125c17141e183c20122097c0c30f3e0b3c097867d0d6a5a2c16b866d045e0b1c19285870d6a0b1c0bc80730cda12fc0af96bb1bda062c71c842b1daa10d46c1802f24810a6e03980610bbe19c435a93ad22d6313a097c12f053619d440690f505ae1ad40308073045e012461a8cc5037645ac46f8a52825f19d416b86b500c201cc117800b163204bc57a429b8016018414d8b0e85af08bc3cf86b5058e177489742cf80c2277a117c00b018601845878307059e08bc06186b50cc6190c30e82d702f204ec03a81bb235654da16bc307059e030c030866305ae4ebc65f4307859e030c0308663009206ec16bd1bb16e50b3e32c83cc85634a34286422f8cb2198432f8663018601841639317045e0b3c67282b10c860b5c2cc8d1b079244ac1568b9685af030c0308697080e022a167c2c700c2002c59442c780e6005a117c0c30af6018432c8d290186018432c800b1652030c03086590cc62e5c06180610cb2198467c80c30cb2197c6728061045e16dc692422f855a196432f8ce50186018433093170c861a5c0458d2507ce08ba158c5110a323512125c54d000d06c67ca824b1f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x35bc0aa8d61006a0582084c1890156003c6bb827700ae060c6ca80a9009e04242268336821306243208b19038a2cdc09781e71b0604040278045001e1b9c210821d0211079e06889588313060c6ca81011b1606246c88449009e011405585790be236740078d7704ee015c05480830c7e1a44344863d0c8212446b281e71ade1f146cc8d63073654d461d8c3918822bcc98582da83cf060c6ca81011b16364422480ab0152013c39d82b91ac106260c481c5809e07e20c4c1c5009e011405581831b2a15e42f88d9d1c2235eca7d8d73048e020c00782291aee2cd4175818901c10716a7d8d730106003c114804f008a02ac0c18d950af217c46ce8e111af602a430e86890c7a0dec197871f0b12110c97485e300c25aeca2284c88203013c2158044809f18fc203804f29e6013ca7d8183009e36542048d8f0c7e18f420385870aba36742278547015602a40078d7706ca35ca027c4070156003c0c180830c7e18f4320950d009e3a540808f0108163c342c385471dbe08740858e771bfa54142b6913d1b721ba410a810f022604540f38dd683030554073404f880e003c31f840f009e0f4c747404f881a103c0c0821d1daa013c76b4181815609dc2078407001e060c041863f0c7a08a42c38181038a39ac1d6881b00ca042c9938da91cfa377c6e2844f242506062a38277081a103c041950d080e541489194f5245615740858f071be6113c1a540ab801e060c041863f0c7a3b146bf8e832a1a07bc374913d0156101c207840d1d763af402780650b0e397ca8394908157060c0418ec51afe54340f786eb23321ba40078e83008a06047598133040e397c01680830c8210ac2108ebb1d7a49f41d18daf068602ac9b742078106087475941818306020c7628d7f2a1a06040418daf03de07ee37591990139060604181831d8a35fc0078e832a1a01140c081f9814601120c0c0831b9607e431e8641125a04bc0c08fbf255655b42bc88ba8303020c0f786ef0e5e1ba410781fb1bd2020c0c08e35029a52ac70a41fb82da059ca5f41f983de1bac8cc86e900a6020c0fc8dcb022637a40b98eb705060e140ba8ec883f3043c041863f0c824b3c0fc8daf24fa46f475d41f9821e1904073808326de055405e8e35022a37a20f7c0830c7e190438c8ebb03de018c5f8802b021e372c96791bc83df020c38c8ebb020318fc080400f8306003c07941e781ce055472540f384223b7a007c211040e020c0c181432a1a079c31f863d0b0e101c07990811d66398c75181ef001e3b9c0c4c5890bcd03ce31f863d0b0e101c0418eb31cc637ac37987b901e604bc56c85eb1dcd03ce31f863d0b0e101c7318deb0de61ee43748791005a020c75981fb0c421a3c10680f30b12243c0c481f90be23b9ca298edb2aa208662158ed48313188434782450311083673180831d66101c10680831d6617c477384071cc600b410c82491ac63b8c226836a84931874312868909de0c2210cc0831d6617c4773863d0c4609e413a8ed11d46358c7088446841b37ac37987b9005a18fc31e8641163235240e081f989f6024c23241f78c7a33ba079c63d01e5079e0a181830aca079a0f7c02d28961bcc3dc8ad883cf15e4108818e838b39bc73b418f80fa01120accf1108160f4c78141438422360a093c63d0a1242da08cc63d099a132c27e924a821718f409587fe8213362c6c78d730fea35da080c40707a503c613b81f72895020e08c80830c7e0f4c1118ed50106011407891d10446103c76f40f184463b5c1118083008a103476f90890107028c04182230201020e08584070c7a088c2bc820d044a086471c80071b06398c04f819f005a37ac374913d0106042449640839b0638e404182890d221a24347812f03ce050c0ef80f1024d050e71c82890d22032c0ae816d024f37b4ab1800d0dbd046611182251b05042e32080e70d221a24347810b0446077a085c63f0c7a190404240f18d2219040b680f08213360c71c86910d121a3c320808b022e05b40ef80bd0491040617b80fa81bb0e2c37440a3897e030a045c0dd1bd9020e106808b0af20114112810101060424087832f096a11d40518ede8213022c2bc822501061a443448109032208641118e631b060e6471c81730839042631e84cc81f718fc34886890c7a1a3c3208118814708642a38d83000e398c051840d042a3b5c374855d227a475c7734083810605cc0b48219044608946f68e631b06487471c4083821203ec0418b348213022c344810909f2554a084c0fb1da218fca9c80c3096201141e983c91da903ee085808b0c4a03ea080c575011503ee111832a81e7178c99a8ee68117022c31f863d03f2161a06ecd83022a38e2067c0cf0b9216dc6a540d99a7a265c69f40cf8772350a045c225044618fc6c1860b0b063b7c022840f29f9020e25a80c280ff35dc6c7854d1b3901f676f840d1dad011619d80451911019e1ae876d0f12208c86890e306fe49ec9648285014a13741d4404580fa019c03f889f00fa1af4022863d011602e44ed407f80ce01fc0418c9d0106011403e8681019e4b341a789da819f327c041c07d0cfa1664358968b139d01fe03e889f00fe019c5ee80671502002c58582af05d6560407d407f80ce01fc0418a81193e019c0058b0b186201f49ba8c870af6130464684b3122e0a4c64089811b1a) (q (ReplayFast.packedGroup 6 0xa604180050b061a24347860f01de492c929801d0042019424a8f011b163aec781844d00520d4474782111da900a6320810f022603a46ea400f810654340548d7e801b160c0224005809e0114051806d000a060c02b804f008a02ac007863d001a00a4015821d0af200b474a8e4b1cee045c09182eb02be0dec38a402d8106543401580630de21d7434485f1005a38b47148e5302460bac1268d630a1a030a016c5f10c7e18f408b892d025e00b44a78dff212500b631e892d025e190446d93ad0c3e424c497402980da0874006806d000a020c0c180572a1a013c02280ab001e19042bc80290126395c6e380630dd21bac107919901ee36ac9b78039017a383ca558de2805309dc01485f10106543431f86910d1218f40168e291cfa02141cd8e6706fa012c61c930918810216714805302e6358c6ef8e7901ba36c2016c27700a6020c31e8deb02461ba437786f105d61cbc3ae815f049a0dec0b98299048e00b44358e531c6238446b18e4721d2393a016cddb1c0a0e2c6b18e008053020c31e8e951c9639dc016812305d6057c126837b02e605fc6fe400d80da015c02780ab001e060c31e8641001a3a540428dd701ce00a40aa8e770e6e36e2042c0ab0306003c0068e9500da015c027863f0c7a190410e8e7702460bac0af80f9010900a6041950d0c7e1904073820302aa09140848db8801b013c0228579015600142f8806d0106060c02b950d00a6013c007863d043a00a403186e9227a003474e8e7d04ee048c175815f07123be41c283951e5205d4702400d8106543403186eb23321ba4107800d1cae027407b80f0813b395c04e80f71b5605348e58e0e813b18fc31e86411172262c0e588ba801b020ca8680630de21d7437480530c7e18f43208277001a027405a8da91b8a03ec45c898b261222ea07dd13d041e053470580af01f6396c708816b1ce643a473c40fb8c7a1e0c09f82eb1cce0e240af40b584ee020ca86863d02460bac0af837b0532091405a80f9832e030a05ac63f0c7a1904042833c813b07ec031400d80c61bac8cc86e9227a027432080e702aa18f46d4819f02460bac0af8389001901b6041818300ae543402780ab001e18fc320822903f23b7c0038277016a1ba43759151233203e40368ee301f603f4782815503d236cc12294ac81fb1a44344868f03be05d407e406d889a01b207ec0071bda02b40898dfb02d23b4207cc0b50dd2060c00780ab009e015c00280450af23b7c2f88ee7000e09dc0298e3907163b8c6b18ed102ea490c6f640b58306013c02b80451dbe1c6410c406d80a60c52025c63f0c7a19046728afb2566318a002c0830306015ca86804f008a02ac00786411632012c0028229037615e400382770202020caed8edf00a609dc71c81cf1dc601b41be81771da101b6320863d163231ec4898c6f01a2191c9544005809618f43208b190106060c02b950d009e02ac007863f0d221a2405a827701f20dec18c832f07360a7c03683530eb20ab48b8919b1bd6018c002802b005e540c16986550ec21dac1798db11c52370471f92cf07b503e60558183001e013c02b804b016a18f43208b19038a2cd4175812301f2052407e8c7b034a244a0a4c21d1c5103f63208b1905d6048c13b8053008a18fc0e7879506fa03f4097881f2566352a07ec63d1a6e12c46848d2908f201843c98d5e81f3087473b40b58106543474a8e2d029202d401580930266371a05ac0630dd21bc437991510eba1ee43f387ed1d163a6405a831f17de3a7413d844f06d502d631e864116322cd417582f91bc604541c880fd125a03e432480b521f10526716804501061a44344837b065e0e6c04980630de21bcc3ae87b91dca1fb474e8e990af2358a049c63f0c82009c015802f1b8e3a3c0fa80e88097020c0c180572a1a013c055800f0c7e18f4320804b01260dec18c832f071201b40a48e8b04f20a7c3ac91712972018c01580f0829309dc14f875922e2466ca5c8063000a00ac0068dd105de059c6de400d8c82039c0b381551b4200346da40f18c8236ac0c08dc68127012c0bd80830306015ca86804f0156003c0a480f10052018cb5e84fb0de63a5404987b908d100a60158029005a371439d8da881e3020ca86863f0c7a19041228161031235249d380f0831309dc3208b190c7e04bc33a93ad101a205c6338d4b21ea1e3c0d3919102464d5caa441618106543474a8e571bd61bcc3dc846a82930874025410980523beca5c40f18c7a190458c863f1a9204240a4944b01e21ba48b9913d0a2e540a0a4c02b005e1ef2084c63f0c7a35243208b190a223ae48b987dd176e1da418f8b3705a9012e3208b190106060c02b950d009e02ac00782290376001c13b804b0203043c5f886e9227a07dc8dd81f10cea43dc0d3404b8c822c6431f86910d121a3c02581df00562cdcb5e812f03ce4264068894a809718fc320804b01d2039c0f48155048a098c6d940579b06015c08481331ac9015e0c18d9500ae367422781ee80af081c02781831b2a003c6bb8057015609dc0808d8b031204246b2864101ce05846cc80451b1e15e422581491ac635846c38155033a35ba103c04f084201120f7cd83021235940c480ab001e35dc13b81831b2a02a4027863f0ebe119412287b30f6e080c8cd875d1ae60a7c24c837b05d62cd20b0c44d039e) (ReplayFast.packedGroup 6 0xd24023857b032e2c9c5508d230052013e877880d0eea47549c394ee8097030c66380731992277c00583490d86065c9388b17020a2ff2023ccc700e6332402481bb09164f0c5fc40398b6a16fc110402f87920112016c8170f1e20343ba93fb23d254c49ec402997f615ec5ff40158b6a011a007c00b027601d40dd91bb16250016322909323aa4f0c36f85c7006e091c0e44003800a000c04186890d1e003c00a860f0866087c11381290096084c7738007095600b42a68ed6802b003c001863f0c7a00542c382270426087c2a381290059003e014802f000a000c04186890d1e10d400780f50c1d003e00280030c3a18f40074029805e001400180830c7e188430e86250d2218f43478423005249cca7184a3008a1674265813922ca084c185801703ca3b52017c003005e18fc31e84330072161c027804b011e492a027c003043e089c029804f1cc5014e0988002809f000c09a802f000610cca7a8213044e011402780050d221a243478ee71bda3b8c76a81df000e38e413d805508b600ec056819f014a0c5c1e18332809f020c75940398a8e000c017821f086600140418227042600b40348e631dce3b8c7598007216a116c1cf8e38805f001400180830c7e1a2431e868f0c1e10d42c382270426087c2a380050106398c7738ee31dbe3acc003827b08b602a4129402d8006020c8e68e631d66001c2b68db2801f084c0d74005800a089c0014005818600540418eb3001e3b7c0548005000618fc31e85870426087c2a3855d000e398c76b8277033e112c17d4015886a000a007c003086211cc002c5ff00061a2421a80051dae1574acc8edd003a3bc42864005800610d40228edf0c7e1024ab28ed48007000c2c18004800700546c18015001e18f40018d8f008a53d46c584091b2a13f426284a71ad200142ff8d9d08b2020c6bf827b099a043c24a8127026635bc0c98d64802b0054001c00f0c7a000c25184fd098900a631e80788007003c00280830d121a3c001860e802b01140078015081e102c07a8f0c802b011431f83d3001e0014041863d00523aec77e801509fa17fc71f84c5099a3c1c24a84a7021e09ec22c8df306c23b5405681331ba9003e027863f07a6003c01c804f024e018c022802d000a020c3208065081600bc7218e35021602842ff8ddb1ca609ec22d821d1c52053c087811324f24b3c6e0402f805e0114205806d0bde19042ff807d00a6043c08b85ed00ae042c93c92cf1b79015e6fb81731ddd014e022840b00a6015a03ec5ff005e0114205806d00a6045402bc0571e2a09ec22d83a680af00bc03e845b08a6015c78f407d872601f413d82111d3901f604f837680db027c0418ebd0bfe042c7668de908b604541bb80832a0e0844741406580ca01b422d84531e0e3bfc75085db25d101b60938e3f00ca01b42ff8f0680db042c6f9811501063aec050827b029e08747354065824e38fc0418ebb0142014c77e85ff08ae3c1c1b6827b22c20c8c3e580651be6046424b8115026650146ea40658c7a04ac8d2849509c61a640b98eea80c7013c0228039005a003c002863f00c63804085815880c7049c727811501063b242ff8f2904f6028402294f51e0600bc20583771e22115478d80578aea3a82027c00f009e001201cc00f000a00e4027c46d018500e601c802d001e001431f804507a63b542058ed7095615d46e440398072003c925841b005a013c01780051dc6020c31e8eb30bfe3b9c13d845b00ae043c9f9808a80af020c75980a106ed013e01c800f2496106ca7f40399dc637b400780050072125c02580830c7e187431286910c7a3b5c20d94a31b921d8c2628ed5298645941d98017011a0c2a01cc005001e00b401c804b021e18f4262841b084a3b5c97f8ed4809718f48d2403981061a4431e803922ca469201cc63f08da0f4c022861d0c4a18f476a840b07663b5c6e48763011a530c1858016805b36640168d69001e001431e804f234a043c01c8407083610946c78d8b092e115c6bc879b21765014a938d64807335a431e84c50096363c24b80391b05012e31e863f07a6362c1d9804508ba0f7c025404f805a003c22e863f0c7a492c1ef841b008a0f4c6c583b3009719d490d8412805b366400780050c7a360c01691a5092a12ac01c842f099900e66c7845700b2020c6bf80050c7e11b428483d31ade362c1d185ff1b3a0db48c083f3042201fa016c12b1b05003e01c802d001e35a42558d8f1b2a00140258d8b08120032025c63f065900e6016800f000a020c344868f0c1e00e4025800d0d1218f420384cd02ce1432025c083000a1a24347860f001e00b401c84b9095604ac0c740398c3a188c6fe81b324960114032840f1be500b60028583001e001404186890d1e183c31e86ed005a35a426580d7098900b602286890c7a132c262850d024a37f42068df6801f001404186890d1e183c31e8583008a003c376803900fa132c344863d005900e600780050b061a2431e8d83099600b626281370a1900a677e8f01081a362a007c0050aea160c077924b1d4200a400780050bde020c7628d7f0bb23b02007c68f010600142c1857501de492c75086890c1e00a4929801d0042125402280550bde00b46ca8d99001e00e413b81431aed00e6226834c805b19042078f231e32114c0798e9506a2043c08980e91bad))) (q (ReplayFast.packedGroup 6 0x20e02a806500fe01f6097864b0ce2203487a90e5163900de061813b032a043c097807d220204f403f864b0ce2203440588170eea423c3b595d515c600dc5f6407f82760d3c09786751702203456890f50eea047c59f407d80fa01a603492b080fb192c33888170f1e202c847880d0eea1f5409783c9236214e403e8a2b254a2b8a03ed50b049e2a4203cc35d0c9619c440b878f10161dac84780371456213c8c8837f014a0a2c1d4406995a2542c51e4065808a015402783c90186019403080690276005c33683d30cde20345aa8c430faa1dd4036920318760de45df85572372005482b813d0d261c5a036c06102be0de42ab905680d319143258b6680cb013c61a406396aa2bcc97b8a6480ab013c031800b1872043c097805510a62b5c597835d21163c4c40f9093102e116c3c793a9014a09ec1d44055821e04bc02a880b102e423c3b58b77025e337c01bd223237600dc156864b05ea1e3c9698fed06ba207c88e824f2752434422d827b0a9207b4052830d016e4c42031c04f00a601760058b1280a704bc029805d048a015c02a88170f1e202c3b5908f11e220ccb5f891124f60b5c9a493a904ee0ec202ec12f00a6015440b878f1016423c02b88f110665afc468891124f60dfc8498f1305220a2c22d83a880af04bc02b4053825e018a027c04f00a60172031cba910c2253a02ec2fd124a01cc17e805780aa203487a84de80ab43bc7eb40538cda014c06194790d8612d406a84730561014e02782fd00ea06ec8dd899c809f002417e8b128097195c0224047856a0242014c00b161e00a412f8010805300a402389210022070406184bd0f820112023c0c3150a00440258577008e00a400180110d76277c0bc84b3198201146618367195d012e2c28010808f004466480ed005300442be8cbe804b41ac96784008023331c0298029004a331c00880170b12011c2bd805521dd011e0018029198e009400880170b4e19fc32289df01864894687804714ce211c5298a2d077615d454e4047808e277c0148cc7004a004400b867f0b4e030c687804b15a60ad457a85890bde15d459190ff005a4c22025d3ad198d011e66380250022005c01489df018619fc2d38d0f16864bec5724011998e0044023909904e1011e0da80288023002c4ef8011069e2f7c5878cc70cea20343ba90f5008e277a008ca53004a299c66395a70cea205c3c791e9014a211c01485ef263e09ec00885cf05b900466638675102e1e3c405908f10261f7c406877505d6191401485ef004a012c02b8a67108e294cad391e9263e482413d80a508b6013c18b8f89228200440d48141281d015e663867513be00a402b857b00aa169c33f80c32132343c58740578096331c33a88170f1e202c84788130fbe20343ba90f505d6191401485ef004a314c5fe8a9f23d24c7c904828b0522116c005804f162e091c46f4055901a43d401485ef004a313c0058bfb1642237c157802c8097000c4ef802900960a7491280c28097012c138404f86b24f6419f8617057a0aec0a0872722961f24173831d0bae01642a9404b93be0d3c6638675101a1dd487a8047804a012a014ccc7005213fc1388cc7025e33140238cc3004a331c664804f17864d7c14b8cbf0052331c664935f0cea202c84788130dc24d3c999844d048a20343f492b3037e55644439118809f331c664802513be00a41a78675101a1dd487a804b823e30d2014c047009601540148a85198e009433a88170f1e204c37093ad189e345c99c95fb052609fc1a98d1526be16d40278d0c8053331c02b8053008e012c6638675101a43d402a88df17fa4d7c6638675101a43d402a88df0596012c52982930051015e2728cc680ab012c6638025008e19d440b878f10261b840058af5162e28b406193392bf60a4c9ad835316464d7c2da804fa6d23322025c04b00162c9a025ccc70596061c2728cc70cea203487a88df17fd011e6628025186a331c023804f275a01542c4804b037e015c4238a5321de205c3c7880b211e4afcad3920923d24c7c14080a508b63e2202bccc700aa013c877880d0eea43d44ef834f023e2f7a027ccc700aa43bc40b878f101a1dd4027800b004a277c57a8057069e16ac02e8ad329ce2b9202ec04700aa015c2d5800b004a2bd466381ad15ca2c8c1ac852303fa199c0ec909480af00940058af5198e43bc40b878f145a0a4c8f48ae480ab331c029c12f1991011e0018cc7008e002c01289df189e2c840298cc917f601541a785ab0e4a332a02aca9b052601545c7864b06aa1b7a02ac66305363432029c04700162c840128c4f0b12331c5fd800586b2001495f404b998e011c025404f8376011c0058cc7161e012e9598cbe808f009461a8cc5198e04bc02e81bb198e011c6648645017e331c27f93c314a5011e27f800b145a19d440688130ea21b8427280968053009457a88df1785009601480471996012c1508029008e2fec0058b21198e01cc66489df0692065c4008353004a43ba025c029008e2fec0058b21198e01cc66489df06922a6c68681970096011c014804f02062e3a027c9df032e00a40238bfb00162c846638073199219141a48363061e38ea00ad0ef101a1dd48a280152999012e0278d16808f331c4ef82fd06320804061402993be00a41de80c28053012c66389df09fe14bc00580731992) (q (ReplayFast.packedGroup 6 0x4bc6764013801a19d440690f50faa003c03980130376237c0c2800f03a60c4415f8675101a1f540dd85330a1e33a40d68ce10cce024401440738cea20343ea800f00db44fc0dd8013802601d2031c00f0b5607f4333867510261b8414485f52aee16d40584013807a030a006c00b00c604bc00682371639003633a880d001a018c0dd87d5227e030c03686bf001e16bc405908f0eea08dc58b8ae3025a004c29a846d02f901b687a800f15fa024c4df40638052003c03a834f0b5e0274061402d8cea20343ba90f517ce2c5c61e811f19d90036006800f068e101c01681bb0142002c33a880d0faa06141e483dc805b0a941a385af00ea09cc18c9479007a0b12009c675102e1e3c8f4931b263d003e00982e1001d004e0168675101a43d43ea800b0026018c8cf84910601018e016800f00260bf455f81031551004e016800f00e6029c0098ac300c6296a009c00f00e600b433a88130dc2029c009807b0be620343ea8ab90af246840224013801e01cc01682fd0cea20343ea837b0a5e151c75c801300d901ee053807b001e01cc0168675101a43d43ea80d7045a0304031c07b001e0bf433a880d21ea237c0e18073005a08b405383190eea1f5440582eb0a5e191403180e101aa01b2070c6450cea20343f4880b0a2616e494b9441276a136c23b843701bb134c01440d7814e003c0168675101a1fa43ea807306f6298452d913f2ab2547c9af40d583fa001c0708e2319ee02bc13740a7801e028e07282fc80f7003c17e8319001601cc0168a35035a28bc0fe8007144a01ec0728b1680f70bf433a88130dc220343f482eb06f64d3caac82a326bd00b600782fd0cea20343f487d500e6030ca85802d0146002c18c8103162e06148cf85b90b7616dc59981fd000e2bbc8eb96510e7a0e9403d40a38cea2034a8581cc805b19d4406950b039a003c00582fd0cea204c37085f50be602a4406950b01861fa43ea837b02062c5c0c2961f2991003e00793ad005a04bc051400f94ca00b409780a3025e003c5484097851e0d5a031c515164a5102007c02d001e4acc0df81c30cea205c3c7880d0eea43d43ea8645006e297442181ad14b2018c36f8383265a52cc1af85c5014e025a031c02d001e19d440690f50eea202c84788170f1e4acc01b81bf14ba210c0d68a5903fa19140e187d505d60a5c14780630d3617141748579000e011418f83c511f60dbc068932080c700b40078675101a43d43ba88170f1e4acc01b8a5d051e0a5c0df8843035a29640e187d500c6424c1c085c5012f0ea42bc80d1008a0b441e282b306dd018e016800f0cea203487a8775102e1e3c959803714ba0a3c14b81ad14b207f442181bf0386204c37087d505d61a642f98385089a1ebc1748317000e0c7c47d80d105a20acc19983c508c5013e9af9297269e556414b844d223100de1ac95a723aa4afca2391e9014a02bc0a087270e9e1d7477694cb0db1003e0978037005a028c2478589122a4acc0df86711c561b7c406880b102e029487a8775211e0774166804f103e424c22d827b001e28dc420959a801f0b5c0078a5c809f04bc54840378c8a192c524402d8276025c52792b1025e025c01b80c30cea202c00580d521ea1f540168063009e08b4060c1d5158500b69588675101600dc0978097001603543ea846d008a03041e4919f0059035653a8a4b144e29bc32282c280c704bc51280631469025e09792b10186542c06a4037806e030a031c04f144d00de33f85a71a1e162401b86752562018c060950b14ca293c016d0f50bde0abc46f802d1521018e0308663012d00de95890f50a5e19b401b848f018612fc236867f0b4e15cc0af8d0f025e0de406093472a1624540ee80cb0cea202c40b908f0f1e035c94e817b0702018a06bc4db02ea140434f95c911b1035600580c195e62b8c58e80c102fa46c42ba8b14818311b4027c359009d028e33a88170f1e002c58c806b94562bcc57196e51639019625f8036809f20a4978881e802f0bac2ab96b0801f4a3c01482eb06f6005c1ae87770f16209451994cd070243f4b4c813d045605ec26d85b509aa513c31a800f2bfe442c2cf403d80ca00f4060804f0af608f48e6806b03560e1c3a14065acf20d2402781970542200419886c30a16002c1bd80c100ca0f4c01f83b30e8e028c0de808281830a84400817703ad013e36182e48083065425f8e4102ee05bc0278041224102e60db95b6816f15642b18078816b13c405a86bb0a1a19649d540b5897a13f497c85ff08e502b645c81db11764dd445340ab8ade32d2001c00302f1028e00195888143000c49a409d8006052a04bc00327fd025600187ba8127000c91240918006575a047c003071902360018b888117000ca06408580060302041c0031d2501fe001826480fb000c34a4079800618ea034c0d112ed004e28c867510261b841758e1f0b6e3dc4af881a1002602a4034406d956e2afc55781ad158501a604a83f080ab03444c392a8809f000c36180b9005100de005805501860114027866d006e0f4c03483c900da00a2034c037025e19d440690f5170224bc9c48b1c806f01940228055021e00dc065807f00f201f4034407980d23fb4848845b00f101fe027801700aa01140328037048a032c2c480830c8a43bc406880b21ea1dd43b5807f21ca0f248d8958515c5) (ReplayFast.packedGroup 6 0x2fe21e8028817713d401440b189ce00a2055c481005102a63408028814f115c163403d807a03aa052c00b0471028e28e80ba814314740c6408980160222004c581001102569e58094813b07f42bc80de80cf0d743c480670701004e15782ad002501860618011816a0184008408380aa070402b40098186160c2bd85af00ee0f4c0048f7f0106089c3a340098af6160c1e98077018600f40048191041205ccb648227011601b4073923b1e6502562b7807a800b001466e4039800a00e2048c0050799022e002892c80f700146724077800a0eca03ac005197501ce00289ea80db00144c5406b800a4cd2032c0052789018e00293ec80bb00145bf4057800a2a3a02ac0051635014e0028cea809f00146204049800a33ba01bc005112900b60028cf2804700145f54015800a297a009c005169d003e26a8028801b033c06c4005800a13fc061805d0cea203487a8005069e00f43ba804f025e003466f8c39023e2f8a002c0c3001e004c0028121077a015c4ca400580a6003c02790ef101a43d41188029002a014c877880d21ea003c00981e1009e00dc26d806b0046001402481bb0059008e011802128c90016009800f0af6014c28e81e10b12013c006808b1866012465c8077000a294201bc01500a643bc40690f5001e004c28e81e10af6013c097881f0dce16d49fb80492cea06ec9e182d501a200dc02a89a3011627da02ac6e70b6a01240dd93f70c8a4ae402a895f017e264202ac51d03c2022c055403789125b4c0a3899902a223ea00ac053001e004c2c4804f006e015400a856f005201ac26d92b9009201dc0068a6d000a296200ac03700a643bc40690f500261914007804f009206ec00a8049037602fc5aa4055806e014c0098645001e0154024895f05c6264202ac04f001e004c024807712c500de007857b13d2014c0078037001e1394007856f08f2014c877880d002616a428e857b009e04bc9e18055005201ac26d86e70f86241460d82d9063e092a01bd0ef101a43d42bd800b009206ec0dc401380a643bc40690f5001e013c009804903760952009c053001e15ec1758063006e2f9c5f486c306f643bc405908f10261b84322935f252e3a9c9a7801304f211341b480a9032e36fc41e831c80c70bac029800f0af600dc0318a4f17d243bc40986e107f60a4c9af856f1831018e877880b211e204c3708645149621a45e58bcd26be4a5c753934f051a0a540634057801e140c0274053825e2fb401bc00f0cea203487a81eb009d003e007804f001a00dc02980c3001e019201bc00f00ba030c01b832f001a013c02b8924806f0b7c720400f80ba030c027812f001a19d4406800f0692040c18c8e41231a065ca12835305120c3c60b8c1126be304a007c063001e00345f1400f809e04bc01b8675101a43d440b878f0eea003a031c00d1871017600689e2809f0bb4005812f163a00a4061805d0016013c58c812f00c6136c95c800b00ba15bc58a406380162c640358063162d01ae0f081c703a20122031d0ef102e1e3c405908f0c8a13fc005935f1d4e0a241a9880100d50176005800d1625013e006857b00b900de0068cde805b4bd446f898e802b4bd446f8a36802743bc405908f10261b8499982c1269d003e01b88de801b003409d800f091e030c33f80930b120bf4097824500265a845be8cf1112630fc338835d101a202c40b9093103e1dd43b5878f08b62fa4a1f93fb2106038c8f44013801a0bf40098b55025e310c007848f0b562efca3880151875004e006813b001e123c09785ab069e162412280131702192c338880d1016205c3ea87750ed61e3c5f695852c5e539a009d0ef102e1e3c405876b211e20343ba800d0276003c24782fd0aae5a6440f85b509b656f40098b3f27f647a40bd828902a62dca009c00d05fa155c95a8645001e123c2c4824505ae5614016400d809e00340978063002601b44d580730c72030c275802880e726ac014867f17d206b45f285230cce01e4007834f0b5619d4405908f0cda122404a84870d8a051403984cf00ea16d4ade85cb2ba101d6007932d05121d6c13640739c1a4d4c26b406d825e004c5f6404f8cea20343ea800d025e004c031806d0a62123400785331016204c37087e9048a2fb432286db03462f9c5f4886d009e2efa036c51317cd018e0518013001a003c1bd86751016423c40986e1025e09145f38be910da0adc5f6402d80162b8a009c00f002619fc2d5802d0106030a016c675101a43d4097800f005a27b466480c300c624bc3d6806c80c70d3c8cb8195023a2c72016c00d0026003c2d586751016423c40986e1101a1dd487a80c3005200b44df8c3f069e06b461d86670a4601cc7038063045608ec90685b51c1a10f40c5807515e608b49c38e2280eb0afcb5640738376237c57982bf03a6078c048406389b6003c031826c805b003c2d58675102e1e3c405908f101a1dd43ea920927f647a498f812d09b605ec14485b50a6656f40dd815300e9004e006812f001e004c039802d0cea20343ea919f078e0f2c89f86451016423c3f48a1903460af403d8c3f1d4e0cd4aac407b8cea205c3c7880b211e48249fd91e9263e532c22d80a504f6224c1b7402d93ce0d3c005802c80e704bc676812f0cea20343ea90f5233e1244116806d80162c72009c0130cea20343ea800f00da)))) (q (q (ReplayFast.packedGroup 6 0x4402b8071008e01dc0149056802f01c402391cd01223bc400d8019003a005c1f480730485005e008805700e2011c8e6800b002e3f0ca05809381a228aa00bc011002d0246035850d02e2056a047cce919e21724671408ba0c20e5c7ad407d8082030a00bc01700fa2e0203dc02f00f5008e0118838802f008c00b408580460aa2040c023133101f60118556800b577c002407b804654e203bc02311c501d6011891480e7523c002407189820012035c6bb0009019e33b800480cb19740024063804630ca02ec0231871015e011837880ab008c57c40538cf60012019c6790009009e0028033004d013e12f8004804f001412f8026809b00bc0064027800a09640138004805300a4002404984b20012013d063004e00a62be8058804f002c0878ee1004e00dc0278f85009200a43b1806327fa0f6400286770a7a0212014c04d2006014c28081650051014e0248037021e131a024c005001601348018037009e009c7c28ee1021e12cc02492cf02ae19e403e80530a7e0f62029cf0b0095013ea0f804d806e002c0138f5d021e045cb308fc9009a012c25592cf07f90126011800b004e3d74087819b01ce400c08b8fc8804f001401980270092037c7e4810f286501260028071000a00cc002800b021e00d47e4816d1fea02bc01391cd098e521c7cf815b016a0bac2c0803125563efc2bb8213043e100c45d8007203a41a406c826f2b1900d605e9488804f009c0b3816904260c12013c0050046043c220816702d605a47f2906d20b6009c8e684b7084641a424b8998804f043c7cf8049004e00d4037842d20c501260248213000d01260b38fe5021e05a482d82ef050605947fa80b302d641b43a490630092407410b9049209e108c053906880930bbc137839507420e8c3a090692176108c1fe849501fd011e25e8004808312cc002403f976637247e280c71f9100f680d901901aa3d2201cc64d0c9e32d201bc585000900b62be80048047030c00284c1007d005679780cf1f8d004e2bb800480131604002c073000a0d24061806b00820022002c073012200b4005800500a619fc027803900ee024400a801300aa008c02b8359069e16ac00186c5006e05ec1878789104647a49e5828900f6199c291803d096a02c405583eb01ba01e404080bf27c500f603a809d0c9e457201bc359008d00160278039002a16e401e80050a2601540118057055e0d641a787790466030c01b8047916e4dec09e80cb01a2574c045403786b200dc28985b902f60c3c3c4882323d23a9c35082970c9e0dc422684530b1900f600a85b9009e00e402a802300ae023c1578359069e16c49ec822b093a2e4201cc04f002a0a4c05280232dca3b2c3c681c10dc200f4002401580ee0122009c077009201dc05280230122004c02e804f059600b43288057002a011ca9280d3000a014c11585a90071004e027809100ca01dc01180a50026012402e834f018600b401b809301960344066808b032a574c187813d0eda1e2403380b9047e398404b82970b8a0ce2049c651069e0914116937b0ec205ec847876b0da20b3c9e5958480ef030c0058055009e01dc04a87670ec21f6484786d1004615ec00280730152024c05180570382099c29b80530b4e04b2051c0610059025601180730af6001446f81c10152024c02b40778b0615ec03b408f809e1dec4158094808b0304022408381063d6406790608107035c0638f5a80db01b47e2406b865e0022031d0631eba0354834403d8ade0fec03d40158092013c02a80830a4a0172007c0ab0176003a004c015001220040b7803c801300fc004807302e200f2004c009007e0382004c2a70d8659342bc8009007e01cc11796470079005601f80728013023c01f807b054e002c0048015077a040c051831301ce088c84080070afe428c7e3854d0bd63f3200ac2a7007e01ac03d80150ff20a9c144803f01b5005601f80530a320a8415380ad05121fa42c78063002a1b8406d4015807e0a9c14480150fae1fec06dc5f500910056413803f001243d411682a1054e0dec855801501b6012200ac03f0029036e3f490f521ca086a056c03f014b002c02a408f807e0a84005807b0012015400280570a22453a02cc11b124900fe2be8581097a0cc40058059032e0d2401f918d1c8206ac0de808e810f035480092411fc501b679780d51f8d016625984bd0aee0cc400580090d860dec073806d1f8a022404384fd0a12100c7e58eaf1f8e115c02c80d51e5e455c112821f042600047e08fb504fa001a044c0d708063f1a036c4bd07a50026071800b01ca02940cc806d066203ac0ed80ad0af6022400488b911b6229c01780da815b038c00580a5033201b407581db016a4aac056806986c601a2056c0e3001602940cc806d0aee22ec0728fbf016a4aac1fb864d0d3a208c41287d50fae3f542be88b90a22480c06b8f98814b002c07180e90aee02d425984c111764aac07581db00d202b41b188db014a26243f588250ede564c4bf40ad81c603a426086c306623abc2bb80eb001615f405640eb898212cc28f40e981c601ca072c00b01c612f425f806c80d301a447d40e38196065c1a4815d02de041a070c19700e5037e7f2811120050116208804481b30f8402240d78812011206ac40b0089033e2068044818f103c02240c187ce0112014c4d70051) (q (ReplayFast.packedGroup 5 0xc6c1e99067005e2c4a000c00b00e2011c8e68225043e084c0d88007000a00d400182eb1f8200041358fb4800b000c03292670119000e0048003000a05b40074005809e000c12e8173021a007c01080c50d92001405b81fe800b000c12e8005021a031401081730d92019c03c816728fa005400b801b005a004c86b8589003202141308257048a007200cc01300060434062802102e61b2412e806700f200b486b85890066059ca3e8005003208a4122807f04b6007601180071f36410c7e18ffd01320e3a00dc015069e021400cc00b005a07a411440178006059ca3e816d02ba00dc239802700060434010803707fa00140b98023005a525c00c401580fa000c01b93ea802301143d192028007030c0098041008e100c038800b0006005400b8041008e004400d801d00be3d6c82c802b02d24904800401d801601c400180e7121205a42ad401b8022005400b8003008201c4023800b1fc63f7c02f816912110046038800b000600540ed88bb00224aac00b8041008e00a4003801d003615347f480090bd500760388047003a3f8a014d1cd00164204102820b036209a4453401da39a41647ce803102d240040888302803722ec02f80c10a9a04449ce8062802b002c038800301ce0104023801108063f1c00a91cd043e0894109800100123ed47e08007013617ac0cf83b71f99005600580710006039c00b8fc3002205a47d58041008e100c7e38fa3002a01b47978f41004e027c46d83f509fa384c7e588bf092e018c65a88eb046a03641ce40178016000c03880e70082011c00880171f46006c797803f001600440388003002e039c02380411f46006c7978fc700da005401384fd0a12384c7e58f4111ba125c22b88db07ea018c475835b0469006e8e68001043e08941098fb51f82571c0034017a55601a40ed4003808e012400980410006011c2014003801200b400d8013008e005c038801d08ba13f40018f4100b200a2001c013002e006c0168009003a13f422e8041008e01c4008806b00164de401480431ebe012c0018329007a00ec0438f5b1e72125c65a802f00c62a546818d0101922e12025c0470022178c0268f60808701c4023805880530104038804700223ffc7f0906120ca125c1fa8cb512661f4449b401d808e012a00dc509002e004c02080470806012a00bc017008e012200bc2250022015c0388047239a016c020800b002e13f428495af02c601bc824834f003600741fe8029010201d40d88241014201ec03880471fc2419424b808a805301040388fdf2816572482e804320b1005e03880472866005a00cd05701ae416200bc071008e006482480168033) (ReplayFast.packedGroup 3 0x360618047005a0f4c00980411f8a02242398026800f0104023800b0b7e001402a80d315d1001690185110fa61f543e687f90a9e4d6c06080628007030c009800d00e6178c001802d008e00140038ce719e216dc676400d8006030c0168071008e002c07392ab07a63f14002c02f19bd000e00180c3005a011c002802f13c500160618047005a0f4c005807101ce004c0208fc507ee419c376906112fa034402f4003818600b4009804700e6178c0018005005e001c04785bf00a1001e02383d320cd0016061801300e6178c016804100e2011c005800d07a6419c02c80d119ae32cc7e680c10049000e03980470016))) (q (ReplayFast.packedGroup 2 0x4458a40078186004c0238041001601c4002800d259e1004016800319ae32cc02e8cdb1512030414980852099001600580c3008e01c4016800f0006004c020952f000e249c465892b125e19342df8004800f002c061804700e200b40078003002601040688093163a2c5458c8039000d003e02c802f2a59) (q (ReplayFast.packedGroup 1 0x18400480c3008201c4023800b002600b400183d3000a00349678401000e00bc830800103e62a2a000c047005a0f4c0098041001600043de8083161a) (ReplayFast.packedGroup 0 0xa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38185 : (runProg 6 (evenMask 217) (s38185,get4 s38185 0) p38185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h84 h93 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s38185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R Z7446 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z997 84),(R (R Z5034 u14 14) u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1815 u67 67),(R (R Z5564 u45 45) u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2911 116),Z6222,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z290,Z4497,Z290,Z290⟩,⟨(R u7 Z1145 7),Z5257,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R (R Z5654 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6404,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z522,(R Z4820 u93 93),Z522,Z522⟩,⟨Z1384,Z5351,Z1384,Z1384⟩,⟨(R u108 Z2487 108),Z5804,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3382,Z6610,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4944 u14 14) u45 45),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5463 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5988,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3610,Z6896,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7538,(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),(R Z5055 u14 14),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5581 u93 93),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2951 121),Z6272,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4711,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z5289 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2219 108),Z5696,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6452,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z574,(R (R (R Z4851 u38 38) u45 45) u102 102),Z574,Z574⟩,⟨(R u84 Z1429 84),(R Z5391 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2542 121),(R Z5831 u45 45),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3443,Z6672,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R Z4962 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨Z2769,Z6034,Z2769,Z2769⟩,⟨Z3656,Z7001,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4193,(R Z7633 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5217,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R Z5606 u38 38) u102 102),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6320,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4749 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5308,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2287 108),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3305 126),Z6510,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z4879 u45 45),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5422 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2599 116),Z5856,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3503,(R Z6783 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z882,(R Z4982 u14 14),Z882,Z882⟩,⟨Z1712,(R Z5512 u93 93),Z1712,Z1712⟩,⟨Z2831,Z6110,Z2831,Z2831⟩,⟨Z3715,(R Z7118 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,Z4347,(R Z7741 u28 28),Z163⟩,⟨Z1116,(R Z5234 u93 93),Z1116,Z1116⟩,⟨Z2049,(R Z5637 u48 48),Z2049,Z2049⟩,⟨(R u121 Z3056 121),Z6360,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z483,Z4796,Z483,Z483⟩,⟨Z1336,(R Z5328 u93 93),Z1336,Z1336⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R Z5743 u38 38) u102 102),(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3335,(R Z6552 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z703 u110 110),(R Z4925 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1564,Z5439,Z1564,Z1564⟩,⟨(R u116 Z2647 116),Z5954,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3563,(R Z6847 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z906 84),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1768,(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),Z1768,Z1768⟩,⟨Z2862,Z6180,Z2862,Z2862⟩,⟨Z3786,(R Z7249 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,Z7453,(R u1 Z10 1)⟩,⟨(R u84 Z1001 84),(R (R Z5039 u14 14) u48 48),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,(R (R Z5569 u48 48) u93 93),Z1819,Z1819⟩,⟨(R u116 Z2921 116),Z6236,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4525 u38 38) u48 48) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1182,(R (R Z5262 u38 38) u102 102),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5658 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R Z6412 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z535,(R Z4825 u93 93),Z535,Z535⟩,⟨Z1390,Z5358,Z1390,Z1390⟩,⟨(R u108 Z2498 108),Z5814,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3388,Z6628,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z787 79),(R Z4949 u14 14),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1638,Z5478,Z1638,Z1638⟩,⟨Z2719,Z5996,Z2719,Z2719⟩,⟨Z3615,Z6905,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R Z7588 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z5196,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1857,(R Z5586 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2955 121),Z6294,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4735 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5295 u48 48),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 Z2223 108),Z5702,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3259,Z6468,Z3259,Z3259⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4855 u38 38) u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1434 84),(R Z5395 u45 45),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2550 121),(R Z5835 u45 45),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3469,Z6706,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4967 u14 14) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),Z5498,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2803 126),Z6046,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3665,(R Z7058 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4225 u48 48),Z7659,(R u65 Z68 65)⟩,⟨Z1079,Z5221,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5621,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z6328,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,Z4772,Z436,Z436⟩,⟨(R Z1282 u93 93),Z5312,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R (R Z5731 u38 38) u45 45) u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3318,Z6522,Z3318,Z3318⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4890,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u126 Z1542 126),(R Z5426 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2626,Z5860,Z2626,Z2626⟩,⟨Z3519,(R Z6796 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z887 u20 20),(R Z4988 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u42 Z1726 42),(R Z5516 u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2836,Z6120,Z2836,Z2836⟩,⟨Z3753,(R Z7132 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4369 u93 93),(R Z7749 u28 28),(R u84 Z181 84)⟩,⟨Z1123,(R Z5240 u48 48),Z1123,Z1123⟩,⟨(R Z2055 u48 48),Z5641,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3060 121),Z6368,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4802 u38 38) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,(R Z5334 u93 93),Z1340,Z1340⟩,⟨Z2430,(R (R Z5747 u38 38) u102 102),Z2430,Z2430⟩,⟨Z3351,(R Z6568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4931 u14 14),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1574 u15 15),(R (R Z5443 u38 38) u102 102),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2665,Z5962,Z2665,Z2665⟩,⟨Z3570,Z6855,Z3570,Z3570⟩⟩,⟨⟨Z915,(R (R (R Z5009 u14 14) u38 38) u102 102),Z915,Z915⟩,⟨Z1779,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1779,Z1779⟩,⟨(R (R Z2875 u87 87) u103 103),Z6190,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨Z3803,(R Z7256 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7502 u28 28),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5044 u14 14),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5573 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4535 u38 38) u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1196,(R (R Z5267 u38 38) u102 102),Z1196,Z1196⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z5662 u38 38) u102 102),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3206 126),Z6424,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,Z4832,Z547,Z547⟩,⟨Z1421,(R (R (R Z5366 u38 38) u48 48) u102 102),Z1421,Z1421⟩,⟨(R u57 Z2509 57),(R (R Z5820 u45 45) u48 48),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3422,Z6642,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z794 79),(R Z4953 u14 14),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1649,(R Z5483 u45 45),Z1649,Z1649⟩,⟨(R (R Z2743 u54 54) u61 61),Z6006,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3620,Z6950,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4007 u38 38) u102 102),(R Z7592 u28 28),(R u1 Z40 1)⟩,⟨Z1032,Z5204,Z1032,Z1032⟩,⟨(R u108 Z1862 108),Z5597,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2959 121),Z6302,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4739 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1244 57),Z5300,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2273 108),(R (R (R Z5718 u38 38) u48 48) u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3291 126),Z6492,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4868 u45 45),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1438 84),Z5409,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5846 u48 48),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3475,Z6739,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),Z6060,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3690,Z7083,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4271 u38 38) u102 102),Z7697,Z87⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5226 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5627 u45 45),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z6340,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4778,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5316 u38 38) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R (R Z5735 u38 38) u48 48) u102 102),Z2336,Z2336⟩,⟨Z3322,(R Z6534 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z684,Z4895,Z684,Z684⟩,⟨(R Z1547 u93 93),(R Z5430 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2635 u52 52),Z5864,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3528,Z6811,Z3528,Z3528⟩⟩,⟨⟨(R u84 Z894 84),(R Z4993 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,(R Z5520 u93 93),Z1754,Z1754⟩,⟨Z2840,Z6134,Z2840,Z2840⟩,⟨Z3763,Z7140,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4393 u48 48) u93 93),Z7770,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,Z5244,Z1127,Z1127⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5645,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6376,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4807,Z496,Z496⟩,⟨(R Z1363 u28 28),Z5340,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u79 Z2437 79),(R (R Z5751 u38 38) u102 102),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3357,Z6576,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4935 u14 14),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1585 79),(R (R Z5455 u38 38) u102 102),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u116 Z2697 116),Z5972,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3579,Z6887,Z3579,Z3579⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5022 u14 14) u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1789,(R (R Z5552 u48 48) u93 93),Z1789,Z1789⟩,⟨Z2888,Z6200,Z2888,Z2888⟩,⟨Z3823,Z7273,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7523 u28 28),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5051 u14 14),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1847 116),(R Z5577 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2947 57),(R Z6256 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4665 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R (R Z5285 u45 45) u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u44 44),(R Z5683 u45 45),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3231,Z6438,Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4841 u45 45),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),(R (R Z5370 u38 38) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2518 57),(R Z5825 u45 45),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3428,Z6654,Z3428,Z3428⟩⟩,⟨⟨Z803,(R (R Z4958 u14 14) u45 45),Z803,Z803⟩,⟨Z1655,(R Z5487 u45 45),Z1655,Z1655⟩,⟨Z2757,Z6018,Z2757,Z2757⟩,⟨Z3645,Z6983,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4057 u14 14),Z7604,(R u1 Z44 1)⟩,⟨Z1049,Z5209,Z1049,Z1049⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5602 u38 38) u102 102),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2963 121),(R Z6310 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4745 u14 14),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1251 57),Z5304,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2277 108),(R (R Z5722 u38 38) u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u126 Z3301 126),Z6500,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4875,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1464,Z5416,Z1464,Z1464⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5851 u48 48),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3495,(R Z6754 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z859,(R (R Z4977 u14 14) u93 93),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5507,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2827,Z6082,Z2827,Z2827⟩,⟨Z3696,Z7107,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4325 u38 38) u102 102),(R Z7734 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5230 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5631 u45 45),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z6352,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z472,Z4783,Z472,Z472⟩,⟨Z1320,Z5323,Z1320,Z1320⟩,⟨(R Z2346 u110 110),(R (R Z5739 u38 38) u102 102),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3326,(R Z6544 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z695,Z4902,Z695,Z695⟩,⟨Z1557,(R Z5435 u45 45),Z1557,Z1557⟩,⟨(R u116 Z2643 116),Z5868,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3547,(R Z6840 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z902 84),(R Z5000 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1762 u106 106),(R Z5527 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2850,Z6172,Z2850,Z2850⟩,⟨Z3780,(R Z7217 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z247,(R Z4409 u93 93),Z7777,Z247⟩,⟨(R u7 Z1137 7),(R Z5250 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5649,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6390,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4813 u93 93),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1373,Z5346,Z1373,Z1373⟩,⟨(R u79 Z2446 79),(R Z5794 u45 45),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3375,Z6598,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),(R Z4939 u14 14),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z5459 u38 38) u102 102),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5980,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3594,Z6892,Z3594,Z3594⟩⟩,⟨⟨Z943,(R Z5027 u14 14),Z943,Z943⟩,⟨Z1799,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1799,Z1799⟩,⟨(R u116 Z2905 116),Z6208,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z3827,Z7435,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z7448 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),(R (R Z5035 u14 14) u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5565 u45 45) u93 93),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2914,Z6224,Z2914,Z2914⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4509,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),(R (R Z5259 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3195 126),Z6406,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4822 u93 93),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1386,(R (R Z5352 u38 38) u102 102),Z1386,Z1386⟩,⟨Z2488,Z5806,Z2488,Z2488⟩,⟨Z3384,Z6618,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R Z4946 u14 14),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5473 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5990 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3611,Z6898,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5056 u14 14),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u108 Z1853 108),(R Z5583 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2952 121),Z6276,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4721,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R Z5290 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2220 108),Z5698,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3242,(R Z6454 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1431 84),(R Z5392 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2544 121),(R Z5832 u45 45),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3445,Z6678,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z819 1),(R Z4963 u14 14),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z5495,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2770,Z6036,Z2770,Z2770⟩,⟨Z3658,(R Z7043 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4197 u93 93),(R Z7643 u28 28),(R u65 Z65 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5218,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R Z5607 u38 38) u102 102),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨Z3018,Z6322,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4750 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5309,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2288 108),(R (R (R Z5728 u38 38) u45 45) u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3306 126),Z6512,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),(R Z4882 u45 45),(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨(R Z1473 u61 61),(R (R Z5423 u45 45) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u116 Z2602 116),Z5857,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3505,Z6785,Z3505,Z3505⟩⟩,⟨⟨Z884,(R (R Z4983 u14 14) u45 45),Z884,Z884⟩,⟨(R u42 Z1714 42),(R (R Z5513 u45 45) u93 93),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2832,Z6112,Z2832,Z2832⟩,⟨Z3716,(R Z7128 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4349,(R Z7743 u28 28),(R Z164 u20 20)⟩,⟨Z1118,Z5235,Z1118,Z1118⟩,⟨(R (R Z2052 u38 38) u48 48),Z5638,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3057 121),(R Z6362 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z487,(R Z4799 u93 93),Z487,Z487⟩,⟨Z1337,(R (R (R Z5329 u38 38) u93 93) u102 102),Z1337,Z1337⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z5744 u38 38) u102 102),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3337,(R Z6558 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4926 u14 14) u38 38) u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1566,Z5440,Z1566,Z1566⟩,⟨(R u116 Z2648 116),Z5956,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3564,Z6848,Z3564,Z3564⟩⟩,⟨⟨Z907,(R (R (R Z5006 u14 14) u38 38) u102 102),Z907,Z907⟩,⟨Z1770,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1770,Z1770⟩,⟨(R Z2872 u103 103),Z6182,(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨Z3787,(R Z7250 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,Z7456,(R u1 Z11 1)⟩,⟨(R u84 Z1002 84),(R (R Z5041 u14 14) u48 48),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,(R (R Z5570 u48 48) u93 93),Z1822,Z1822⟩,⟨(R u116 Z2923 116),Z6238,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,(R (R Z5263 u38 38) u102 102),Z1184,Z1184⟩,⟨(R Z2131 u106 106),(R (R Z5659 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3201 126),Z6414,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4827 u38 38) u102 102),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1391,Z5362,Z1391,Z1391⟩,⟨(R u108 Z2499 108),Z5815,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3390,Z6632,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z788 79),(R Z4950 u14 14),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1640,Z5480,Z1640,Z1640⟩,⟨Z2735,Z5998,Z2735,Z2735⟩,⟨Z3616,Z6906,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5197 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5587 u38 38) u102 102),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2956 121),Z6296,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4736 u14 14),Z387,Z387⟩,⟨Z1235,(R Z5297 u48 48),Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z5704,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3260,Z6472,Z3260,Z3260⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4856 u38 38) u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1435 84),(R Z5397 u48 48),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2551 121),(R Z5842 u48 48),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3470,Z6708,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),Z5500,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2807 126),Z6050,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3666,(R Z7072 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4227 u48 48),(R Z7688 u28 28),(R u65 Z69 65)⟩,⟨Z1082,(R Z5222 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5622,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z6330,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R (R Z4773 u38 38) u102 102),Z440,Z440⟩,⟨Z1288,(R Z5313 u93 93),Z1288,Z1288⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3319,Z6524,Z3319,Z3319⟩⟩,⟨⟨Z679,Z4891,Z679,Z679⟩,⟨(R u126 Z1544 126),(R Z5427 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2631,Z5861,Z2631,Z2631⟩,⟨Z3521,Z6797,Z3521,Z3521⟩⟩,⟨⟨(R Z890 u20 20),(R Z4989 u14 14),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u42 Z1732 42),(R Z5517 u93 93),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2837,Z6126,Z2837,Z2837⟩,⟨Z3754,(R Z7134 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4371 u93 93),(R Z7753 u28 28),(R u84 Z183 84)⟩,⟨Z1124,Z5241,Z1124,Z1124⟩,⟨(R (R Z2056 u38 38) u48 48),Z5642,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨Z3069,Z6370,Z3069,Z3069⟩⟩,⟨⟨(R Z491 u106 106),Z4804,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1341,(R Z5335 u93 93),Z1341,Z1341⟩,⟨(R u79 Z2431 79),(R (R Z5748 u38 38) u102 102),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3352,Z6570,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4932 u14 14),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1577 u15 15),Z5449,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u116 Z2693 116),Z5964,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3572,Z6884,Z3572,Z3572⟩⟩,⟨⟨Z917,(R (R (R Z5010 u14 14) u38 38) u102 102),Z917,Z917⟩,⟨Z1782,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1782,Z1782⟩,⟨(R (R Z2876 u87 87) u103 103),Z6192,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3805,Z7257,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7512 u28 28),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5046 u14 14),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5574 u93 93),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2941 57),Z6248,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4541 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R Z5277 u45 45),Z1197,Z1197⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),(R Z5673 u48 48),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨(R u126 Z3208 126),Z6428,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,Z4835,Z548,Z548⟩,⟨(R u84 Z1422 84),(R (R Z5367 u38 38) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2512 57),(R (R Z5821 u45 45) u48 48),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3424,Z6644,Z3424,Z3424⟩⟩,⟨⟨Z796,(R Z4954 u14 14),Z796,Z796⟩,⟨Z1652,(R Z5484 u45 45),Z1652,Z1652⟩,⟨(R (R Z2744 u54 54) u61 61),Z6008,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3635,(R Z6961 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4025,(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨Z1038,Z5205,Z1038,Z1038⟩,⟨(R u116 Z1863 116),(R (R Z5599 u38 38) u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2960 121),Z6304,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4740 u14 14) u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5301,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2274 108),(R (R Z5719 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3292 126),(R Z6494 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4870,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1443,Z5411,Z1443,Z1443⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5847 u48 48),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3488,Z6740,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4973 u14 14) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5504,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2821 u102 102),(R Z6062 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3691,Z7084,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4289,Z7698,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5227 u45 45) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5628 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6346,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4780,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5319 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2342 u110 110),(R (R (R Z5736 u38 38) u48 48) u102 102),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3323,(R Z6536 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z686,Z4897,Z686,Z686⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨(R Z2637 u52 52),Z5865,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3530,Z6813,Z3530,Z3530⟩⟩,⟨⟨Z895,(R (R Z4994 u14 14) u45 45),Z895,Z895⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5521 u38 38) u93 93) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2842,Z6136,Z2842,Z2842⟩,⟨Z3775,(R Z7192 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4395 u48 48) u93 93),Z7771,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5646,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6378,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z497,Z4810,Z497,Z497⟩,⟨(R Z1364 u28 28),(R (R Z5341 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2439,(R (R Z5752 u38 38) u102 102),Z2439,Z2439⟩,⟨Z3359,Z6580,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4936 u14 14),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1586,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1586,Z1586⟩,⟨(R u116 Z2698 116),Z5974,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3589,Z6888,Z3589,Z3589⟩⟩,⟨⟨(R Z940 u20 20),(R Z5023 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R Z5553 u93 93),Z1791,Z1791⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6202,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3824,(R Z7322 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7524 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z1010 84),(R Z5052 u14 14),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1849 108),(R Z5578 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6260,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4667 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5286 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5685 u45 45),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6440,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4843,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1426,(R (R Z5371 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u121 Z2535 121),(R Z5826 u45 45),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3430,Z6662,Z3430,Z3430⟩⟩,⟨⟨(R Z810 u72 72),(R (R Z4959 u14 14) u48 48),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1656,(R Z5491 u48 48),Z1656,Z1656⟩,⟨Z2761,Z6020,Z2761,Z2761⟩,⟨Z3647,(R Z6992 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4059 u14 14),Z7605,(R u1 Z45 1)⟩,⟨Z1056,Z5210,Z1056,Z1056⟩,⟨(R Z1897 u45 45),(R (R Z5603 u38 38) u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2964 121),(R Z6312 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4746 u14 14),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1253 57),Z5305,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2278 108),(R (R Z5723 u38 38) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u126 Z3302 126),Z6502,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z593,(R (R Z4876 u45 45) u48 48),Z593,Z593⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5418 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2587 116),(R Z5852 u48 48),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3498,Z6756,Z3498,Z3498⟩⟩,⟨⟨Z864,(R (R Z4978 u14 14) u93 93),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2828,Z6100,Z2828,Z2828⟩,⟨Z3708,(R Z7108 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4327 u38 38) u102 102),(R Z7736 u28 28),Z141⟩,⟨Z1107,(R Z5231 u93 93),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5633 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),Z6354,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z477,(R (R Z4788 u38 38) u102 102),Z477,Z477⟩,⟨Z1322,Z5324,Z1322,Z1322⟩,⟨Z2401,(R (R Z5740 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3327,(R Z6546 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z700 u110 110),Z4903,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1558,(R Z5436 u48 48),Z1558,Z1558⟩,⟨(R u116 Z2644 116),Z5869,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3548,(R Z6841 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u84 Z903 84),(R Z5001 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5530 u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2852,Z6174,Z2852,Z2852⟩,⟨Z3782,Z7227,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4411 u93 93),Z7781,(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5251 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5650,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6392,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4815 u38 38) u93 93) u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1375,Z5347,Z1375,Z1375⟩,⟨(R Z2448 u103 103),(R Z5795 u45 45),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3376,Z6600,Z3376,Z3376⟩⟩,⟨⟨Z758,(R Z4940 u14 14),Z758,Z758⟩,⟨Z1606,(R (R Z5460 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5982,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3596,Z6893,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1805,(R (R Z5560 u45 45) u93 93),Z1805,Z1805⟩,⟨Z2907,Z6212,Z2907,Z2907⟩,⟨Z3828,Z7436,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R Z7450 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R (R Z5036 u14 14) u48 48),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5566 u48 48) u93 93),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u116 Z2916 116),Z6230,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4511,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),Z6408,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4823 u93 93),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1388,(R Z5355 u45 45),Z1388,Z1388⟩,⟨Z2489,Z5807,Z2489,Z2489⟩,⟨Z3385,Z6620,Z3385,Z3385⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z4947 u14 14),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1634,Z5475,Z1634,Z1634⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5992 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3613,Z6900,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3883,(R Z7578 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5194 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u108 Z1855 108),(R Z5584 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2953 121),Z6284,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4723,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5291 u45 45),Z1223,Z1223⟩,⟨(R u108 Z2221 108),Z5699,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3257,(R Z6456 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4853 u38 38) u102 102),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1432,(R Z5393 u45 45),Z1432,Z1432⟩,⟨(R u121 Z2547 121),(R Z5833 u45 45),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3446,Z6680,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z4965 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5496,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2771,Z6040,Z2771,Z2771⟩,⟨Z3661,Z7045,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4205,(R Z7651 u28 28),(R u65 Z66 65)⟩,⟨Z1076,Z5219,Z1076,Z1076⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5617 u45 45),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u57 Z3019 57),Z6324,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4769,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3315,Z6514,Z3315,Z3315⟩⟩,⟨⟨(R u79 Z629 79),(R Z4883 u48 48),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1539 126),(R (R Z5424 u48 48) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2611,Z5858,Z2611,Z2611⟩,⟨Z3506,Z6786,Z3506,Z3506⟩⟩,⟨⟨(R Z885 u20 20),(R Z4985 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1715,(R (R Z5514 u48 48) u93 93),Z1715,Z1715⟩,⟨Z2833,Z6114,Z2833,Z2833⟩,⟨Z3722,(R Z7129 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4357,(R Z7745 u28 28),(R Z165 u20 20)⟩,⟨Z1119,(R (R Z5236 u38 38) u102 102),Z1119,Z1119⟩,⟨(R Z2053 u38 38),Z5639,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3058 121),(R Z6364 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z488 u106 106),Z4800,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1338,(R (R Z5332 u45 45) u93 93),Z1338,Z1338⟩,⟨(R (R Z2427 u15 15) u45 45),(R (R Z5745 u38 38) u102 102),(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3339,(R Z6560 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4928 u14 14),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1568,Z5441,Z1568,Z1568⟩,⟨(R u116 Z2649 116),Z5958,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3566,Z6849,Z3566,Z3566⟩⟩,⟨⟨Z908,(R (R (R Z5007 u14 14) u38 38) u102 102),Z908,Z908⟩,⟨Z1771,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1771,Z1771⟩,⟨(R Z2873 u87 87),Z6184,(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨Z3789,(R Z7252 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,Z7460,(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5042 u14 14),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,(R (R Z5571 u48 48) u93 93),Z1825,Z1825⟩,⟨Z2924,Z6240,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4529 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1186,(R (R Z5265 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5660 u38 38) u102 102),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3203 126),Z6416,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4830 u45 45),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1392,(R (R Z5364 u38 38) u102 102),Z1392,Z1392⟩,⟨(R Z2504 u110 110),(R (R Z5817 u45 45) u48 48),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3412,Z6634,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z790 79),(R Z4951 u14 14),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1641,(R (R Z5481 u45 45) u48 48),Z1641,Z1641⟩,⟨(R (R Z2740 u54 54) u61 61),Z6000,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3617,(R Z6936 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨Z1025,(R Z5200 u45 45),Z1025,Z1025⟩,⟨(R u108 Z1859 108),(R Z5590 u45 45),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2957 121),Z6298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4737 u14 14) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5298,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2225 108),Z5706,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3261,Z6476,Z3261,Z3261⟩⟩,⟨⟨Z583,(R (R Z4857 u38 38) u102 102),Z583,Z583⟩,⟨Z1436,Z5405,Z1436,Z1436⟩,⟨Z2556,(R Z5843 u48 48),Z2556,Z2556⟩,⟨Z3471,Z6713,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4970 u14 14) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2809 126),Z6052,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3670,Z7074,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4239,(R Z7690 u28 28),(R u65 Z70 65)⟩,⟨Z1088,(R Z5223 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5624,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z6332,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4775,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1296,Z5314,Z1296,Z1296⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3320,Z6530,Z3320,Z3320⟩⟩,⟨⟨Z680,Z4892,Z680,Z680⟩,⟨(R u126 Z1545 126),(R Z5428 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2632,Z5862,Z2632,Z2632⟩,⟨Z3522,(R Z6808 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u84 Z891 84),(R Z4990 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u38 38),(R Z5518 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2838,(R Z6130 u28 28),Z2838,Z2838⟩,⟨Z3756,(R Z7136 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4377 u38 38) u93 93) u102 102),(R Z7760 u28 28),(R u84 Z187 84)⟩,⟨Z1125,Z5242,Z1125,Z1125⟩,⟨Z2073,Z5643,Z2073,Z2073⟩,⟨Z3071,Z6372,Z3071,Z3071⟩⟩,⟨⟨(R Z492 u106 106),(R Z4805 u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1355,(R Z5337 u93 93),Z1355,Z1355⟩,⟨Z2433,(R (R Z5749 u38 38) u102 102),Z2433,Z2433⟩,⟨Z3353,Z6572,Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4933 u14 14),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1578 u15 15),Z5450,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u116 Z2694 116),Z5968,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3574,Z6885,Z3574,Z3574⟩⟩,⟨⟨Z932,(R (R (R Z5011 u14 14) u38 38) u102 102),Z932,Z932⟩,⟨Z1787,(R (R (R Z5541 u38 38) u93 93) u102 102),Z1787,Z1787⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z6194 u28 28),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3806,Z7265,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7513,(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),(R Z5048 u14 14),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,(R Z5575 u93 93),Z1845,Z1845⟩,⟨(R u57 Z2945 57),Z6250,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4545 u38 38) u102 102),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1198,Z5279,Z1198,Z1198⟩,⟨Z2189,Z5679,Z2189,Z2189⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6430,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z551,Z4837,Z551,Z551⟩,⟨Z1423,(R (R Z5368 u38 38) u102 102),Z1423,Z1423⟩,⟨(R u57 Z2515 57),(R Z5823 u45 45),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3425,Z6650,Z3425,Z3425⟩⟩,⟨⟨Z797,(R (R (R Z4955 u14 14) u38 38) u102 102),Z797,Z797⟩,⟨Z1653,(R Z5485 u45 45),Z1653,Z1653⟩,⟨Z2748,Z6010,Z2748,Z2748⟩,⟨Z3642,(R Z6972 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4041,(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨Z1044,Z5207,Z1044,Z1044⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2961 121),Z6306,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4742 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2275 108),(R (R Z5720 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u126 Z3293 126),(R Z6496 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4871,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1458,Z5414,Z1458,Z1458⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5849 u48 48),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3489,Z6741,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4975 u14 14) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5505,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z6066,Z2825,Z2825⟩,⟨Z3692,(R Z7085 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4317,Z7704,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5228 u48 48) u93 93),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5629 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6348,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z467,Z4781,Z467,Z467⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5320 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u110 110),(R (R (R Z5737 u38 38) u48 48) u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3324,(R Z6538 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z689,Z4899,Z689,Z689⟩,⟨Z1554,(R (R Z5432 u38 38) u102 102),Z1554,Z1554⟩,⟨(R u116 Z2640 116),Z5866,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3545,Z6830,Z3545,Z3545⟩⟩,⟨⟨Z899,(R (R Z4995 u14 14) u48 48),Z899,Z899⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5524 u45 45) u93 93),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2843,Z6138,Z2843,Z2843⟩,⟨Z3776,Z7203,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4405 u93 93),Z7773,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5246,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5647,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6380,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4811,Z503,Z503⟩,⟨(R Z1365 u28 28),(R Z5344 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u79 Z2440 79),(R Z5791 u45 45),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3372,Z6584,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4937 u14 14),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u79 Z1589 79),(R (R (R Z5457 u38 38) u48 48) u102 102),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5976,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3591,Z6890,Z3591,Z3591⟩⟩,⟨⟨(R Z941 u20 20),(R Z5024 u14 14),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1793,(R Z5554 u93 93),Z1793,Z1793⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6204,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3825,(R Z7357 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7526 u28 28),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5053 u14 14),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1850 116),(R Z5579 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2949 121),Z6264,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R Z5287 u45 45),Z1206,Z1206⟩,⟨(R Z2213 u44 44),(R Z5686 u45 45),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6446,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4848,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1427,(R (R Z5372 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u121 Z2538 121),(R Z5827 u45 45),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3437,Z6664,Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4960 u14 14),Z811,Z811⟩,⟨Z1657,(R Z5492 u48 48),Z1657,Z1657⟩,⟨Z2766,Z6026,Z2766,Z2766⟩,⟨Z3649,(R Z6994 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4065 u14 14) u93 93),Z7607,(R u65 Z62 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5211 u38 38) u102 102),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1914,(R (R Z5604 u38 38) u102 102),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6316,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4747 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z5306,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2285 108),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3303 126),Z6506,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R Z4877 u45 45),Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5419 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2589 116),Z5853,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3500,Z6757,Z3500,Z3500⟩⟩,⟨⟨Z871,(R Z4979 u14 14),Z871,Z871⟩,⟨(R u65 Z1704 65),(R Z5509 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2829,Z6102,Z2829,Z2829⟩,⟨Z3712,Z7113,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,(R Z4341 u48 48),(R Z7738 u28 28),Z159⟩,⟨Z1108,(R Z5232 u93 93),Z1108,Z1108⟩,⟨Z2030,(R Z5635 u48 48),Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z6356,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z478,Z4794,Z478,Z478⟩,⟨Z1328,Z5326,Z1328,Z1328⟩,⟨Z2418,(R (R Z5741 u38 38) u102 102),Z2418,Z2418⟩,⟨Z3328,(R Z6548 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z701 u110 110),(R Z4921 u14 14),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1560,Z5437,Z1560,Z1560⟩,⟨(R u116 Z2645 116),Z5871,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3550,(R Z6843 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5003 u14 14) u38 38) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5531 u93 93),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2853,Z6176,Z2853,Z2853⟩,⟨Z3783,(R Z7228 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4449,Z7790,(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),Z5253,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z5651,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6398,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4817 u93 93),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1378,Z5348,Z1378,Z1378⟩,⟨(R u108 Z2485 108),(R Z5801 u48 48),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3378,Z6602,Z3378,Z3378⟩⟩,⟨⟨Z775,(R (R (R Z4941 u14 14) u38 38) u102 102),Z775,Z775⟩,⟨Z1614,(R (R Z5461 u38 38) u102 102),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5984,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3608,Z6894,Z3608,Z3608⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5030 u14 14) u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5562 u45 45) u93 93),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u116 Z2909 116),Z6214,(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨Z3829,(R Z7444 u28 28),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R Z7452 u28 28),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5037 u14 14) u48 48),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1818,(R (R Z5567 u48 48) u93 93),Z1818,Z1818⟩,⟨Z2920,Z6232,Z2920,Z2920⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4521 u38 38) u45 45) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1149 7),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R Z5657 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z6410 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z529,(R Z4824 u93 93),Z529,Z529⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨(R u108 Z2497 108),Z5810,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3386,Z6626,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z785 79),(R Z4948 u14 14),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1637,Z5476,Z1637,Z1637⟩,⟨(R u116 Z2713 116),Z5994,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3614,Z6903,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7579,Z35⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5195,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1856 116),(R Z5585 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2954 121),Z6292,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4734 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R Z5292 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2222 108),Z5701,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3258,Z6460,Z3258,Z3258⟩⟩,⟨⟨Z580,(R (R Z4854 u38 38) u102 102),Z580,Z580⟩,⟨Z1433,(R Z5394 u45 45),Z1433,Z1433⟩,⟨(R u121 Z2548 121),(R Z5834 u45 45),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3447,Z6688,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4966 u14 14) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),Z5497,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2800 126),Z6044,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3663,Z7046,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4221 u45 45),Z7652,(R u65 Z67 65)⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨(R (R Z1923 u69 69) u103 103),Z5620,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3020 57),Z6326,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4770 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z5311,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3317,Z6516,Z3317,Z3317⟩⟩,⟨⟨Z632,Z4889,Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z5425 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,Z5859,Z2613,Z2613⟩,⟨Z3517,Z6788,Z3517,Z3517⟩⟩,⟨⟨(R Z886 u20 20),(R Z4987 u14 14),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u42 Z1720 42),(R Z5515 u93 93),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2834,Z6118,Z2834,Z2834⟩,⟨Z3752,(R Z7130 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4359,(R Z7747 u28 28),(R Z166 u20 20)⟩,⟨Z1121,(R Z5239 u45 45),Z1121,Z1121⟩,⟨(R (R Z2054 u38 38) u48 48),Z5640,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z3059 121),Z6366,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z489 u106 106),Z4801,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1339,(R (R Z5333 u48 48) u93 93),Z1339,Z1339⟩,⟨Z2428,(R (R Z5746 u38 38) u102 102),Z2428,Z2428⟩,⟨Z3341,(R Z6566 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4929 u14 14) u45 45),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1571,Z5442,Z1571,Z1571⟩,⟨Z2658,Z5960,Z2658,Z2658⟩,⟨Z3568,Z6851,Z3568,Z3568⟩⟩,⟨⟨Z910,(R (R (R Z5008 u14 14) u38 38) u102 102),Z910,Z910⟩,⟨Z1773,(R (R (R Z5538 u38 38) u93 93) u102 102),Z1773,Z1773⟩,⟨(R (R Z2874 u87 87) u103 103),Z6188,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3801,(R Z7254 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7491 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z1004 84),(R Z5043 u14 14),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,(R Z5572 u93 93),Z1831,Z1831⟩,⟨Z2928,Z6242,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4531 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1191,(R (R Z5266 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z5661 u38 38) u102 102),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3204 126),Z6418,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z546,(R Z4831 u48 48),Z546,Z546⟩,⟨Z1393,(R (R (R Z5365 u38 38) u45 45) u102 102),Z1393,Z1393⟩,⟨Z2507,(R (R Z5818 u45 45) u48 48),Z2507,Z2507⟩,⟨Z3413,Z6636,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4952 u14 14) u93 93),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1646,(R Z5482 u45 45),Z1646,Z1646⟩,⟨(R (R Z2741 u54 54) u61 61),Z6002,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3619,(R Z6949 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4005 u38 38) u102 102),(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨Z1027,Z5203,Z1027,Z1027⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5591 u48 48),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2958 121),Z6300,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4738 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5299,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R (R (R Z5717 u38 38) u45 45) u102 102),Z2241,Z2241⟩,⟨Z3263,Z6484,Z3263,Z3263⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4858 u38 38) u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1437 84),Z5407,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2560,(R Z5844 u48 48),Z2560,Z2560⟩,⟨Z3472,(R Z6738 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2813 126),Z6058,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3689,Z7075,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4269 u38 38) u102 102),(R Z7692 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5224 u38 38) u93 93) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5626 u45 45),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z6338,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u42 Z455 42),(R Z4776 u45 45),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5315,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,(R (R (R Z5734 u38 38) u48 48) u102 102),Z2332,Z2332⟩,⟨Z3321,Z6532,Z3321,Z3321⟩⟩,⟨⟨Z683,Z4893,Z683,Z683⟩,⟨(R u126 Z1546 126),(R Z5429 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2634 u52 52),Z5863,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3524,Z6810,Z3524,Z3524⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1741,(R Z5519 u93 93),Z1741,Z1741⟩,⟨Z2839,(R Z6132 u28 28),Z2839,Z2839⟩,⟨Z3757,Z7137,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7769,(R (R Z189 u67 67) u72 72)⟩,⟨Z1126,Z5243,Z1126,Z1126⟩,⟨(R (R Z2077 u102 102) u103 103),Z5644,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6374,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4806 u48 48),Z493,Z493⟩,⟨Z1358,(R Z5339 u93 93),Z1358,Z1358⟩,⟨(R u79 Z2434 79),(R (R Z5750 u38 38) u102 102),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3355,Z6574,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4934 u14 14),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1579 u15 15),Z5453,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5970,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3575,Z6886,Z3575,Z3575⟩⟩,⟨⟨Z935,(R (R Z5021 u14 14) u45 45),Z935,Z935⟩,⟨Z1788,(R (R Z5551 u45 45) u93 93),Z1788,Z1788⟩,⟨Z2878,(R Z6196 u28 28),Z2878,Z2878⟩,⟨Z3821,Z7267,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7522 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z5050 u14 14),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1846 108),(R Z5576 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2946 57),Z6252,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4547 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,Z5284,Z1202,Z1202⟩,⟨Z2207,(R (R Z5680 u45 45) u48 48),Z2207,Z2207⟩,⟨Z3211,Z6432,Z3211,Z3211⟩⟩,⟨⟨Z557,(R (R Z4838 u38 38) u102 102),Z557,Z557⟩,⟨Z1424,(R (R Z5369 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u57 Z2516 57),(R Z5824 u45 45),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3427,Z6652,Z3427,Z3427⟩⟩,⟨⟨Z800,(R Z4957 u14 14),Z800,Z800⟩,⟨Z1654,(R Z5486 u45 45),Z1654,Z1654⟩,⟨Z2755,Z6012,Z2755,Z2755⟩,⟨Z3644,(R Z6982 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,Z7597,(R u1 Z43 1)⟩,⟨Z1046,(R Z5208 u93 93),Z1046,Z1046⟩,⟨Z1871,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6308,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4743 u14 14) u45 45),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1250 57),Z5303,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2276 108),(R (R Z5721 u38 38) u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3294 126),Z6498,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4873,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1461,Z5415,Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5850 u48 48),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3491,Z6743,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4976 u14 14) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,Z6068,Z2826,Z2826⟩,⟨Z3694,(R Z7097 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4319,(R Z7733 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R Z5229 u93 93),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5630 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z6350,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z469,Z4782,Z469,Z469⟩,⟨Z1317,Z5321,Z1317,Z1317⟩,⟨(R Z2345 u110 110),(R (R Z5738 u38 38) u102 102),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3325,(R Z6542 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z690,Z4901,Z690,Z690⟩,⟨Z1555,Z5434,Z1555,Z1555⟩,⟨(R u116 Z2642 116),Z5867,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3546,(R Z6839 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z901 84),(R Z4997 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1761 u102 102),(R (R Z5525 u48 48) u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2848,Z6150,Z2848,Z2848⟩,⟨Z3778,Z7204,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4407 u93 93),Z7775,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5247 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5648,Z2083,Z2083⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6382,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z509,Z4812,Z509,Z509⟩,⟨Z1372,(R Z5345 u48 48),Z1372,Z1372⟩,⟨(R u79 Z2443 79),(R Z5792 u45 45),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4938 u14 14) u93 93),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1598 79),(R (R Z5458 u38 38) u102 102),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5978,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3593,(R Z6891 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z942 u20 20),(R Z5026 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,(R Z5558 u93 93),Z1794,Z1794⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6206,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3826,(R Z7413 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,Z7531,(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5054 u14 14),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1851,(R Z5580 u93 93),Z1851,Z1851⟩,⟨(R u121 Z2950 121),Z6268,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4697,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),(R Z5288 u45 45),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2217 108),(R Z5692 u48 48),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6448,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4850 u38 38) u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1428 84),(R Z5382 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2541 121),(R Z5828 u45 45),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3441,Z6670,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R Z4961 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,(R Z5493 u48 48),Z1658,Z1658⟩,⟨Z2767,Z6028,Z2767,Z2767⟩,⟨Z3651,(R Z6996 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4079 u14 14) u38 38) u102 102),Z7613,(R u65 Z63 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),Z5216,(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z5605 u38 38) u102 102),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6318,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4748 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5307,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2286 108),(R (R (R Z5726 u38 38) u45 45) u102 102),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3304 126),Z6508,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4878 u45 45),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 Z2598 116),Z5854,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3501,Z6759,Z3501,Z3501⟩⟩,⟨⟨Z873,(R (R (R Z4980 u14 14) u38 38) u102 102),Z873,Z873⟩,⟨Z1706,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1706,Z1706⟩,⟨Z2830,Z6104,Z2830,Z2830⟩,⟨Z3713,Z7117,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4345,(R Z7740 u28 28),(R Z162 u20 20)⟩,⟨Z1114,(R Z5233 u93 93),Z1114,Z1114⟩,⟨Z2036,(R Z5636 u48 48),Z2036,Z2036⟩,⟨(R u121 Z3055 121),Z6358,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z480,Z4795,Z480,Z480⟩,⟨Z1331,(R Z5327 u93 93),Z1331,Z1331⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R Z5742 u38 38) u102 102),(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3333,(R Z6550 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z702 u110 110),(R Z4922 u14 14),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1562,Z5438,Z1562,Z1562⟩,⟨(R u116 Z2646 116),Z5872,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3551,(R Z6845 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),Z1765,Z1765⟩,⟨Z2856,Z6178,Z2856,Z2856⟩,⟨Z3784,(R Z7248 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4467,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z5652,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6400,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4818 u45 45) u93 93),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1379,Z5349,Z1379,Z1379⟩,⟨(R u108 Z2486 108),Z5802,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3380,Z6606,Z3380,Z3380⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z4943 u14 14),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5462 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5986,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3609,Z6895,Z3609,Z3609⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5032 u14 14) u45 45),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5563 u45 45) u93 93),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u116 Z2910 116),Z6216,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z3830,(R Z7445 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38185 ok38185)
