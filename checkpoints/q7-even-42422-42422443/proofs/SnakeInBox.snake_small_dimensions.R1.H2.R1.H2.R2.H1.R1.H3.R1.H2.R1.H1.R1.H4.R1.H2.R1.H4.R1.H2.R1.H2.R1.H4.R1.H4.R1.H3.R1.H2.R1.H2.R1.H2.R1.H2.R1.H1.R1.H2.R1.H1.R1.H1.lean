import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s34290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 7969939277134040809492) (lf 57349)) (node (lf 121506572230805) (lf 1409187) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 117657945423896) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 9298276011418640646208) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740061028098951421956) (lf 3227973) (lf 14764703824) (lf 9740061028098951421956)) (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 9298167905236374257692) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969261) (lf 1004393986301149204) (lf 8657969261) (lf 8657969261))) (node (node (lf 13892968591) (lf 3342701) (lf 1098997064119550032) (lf 13892968591)) (node (lf 96218744414351) (lf 9297861653864642740240) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 1008908582655885370) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 122609640030264) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 783709901133471768) (lf 1677910023) (lf 1677910023)) (node (lf 35737953443865) (lf 8855401004873196158992) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 8855401021365870575662) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 990866690986868744) (lf 974959) (lf 974959)))) (node (node (node (lf 1204359) (lf 3522847) (lf 118758665027626) (lf 1204359)) (node (lf 270351) (lf 136352529481848) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 8855193845887406506012) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 131956428636256) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885804043) (lf 3457359) (lf 16375513196) (lf 2885804043)) (node (lf 8486322021408760414342) (lf 16107724912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512453668770955282) (lf 8855220874082240544808) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332403) (lf 14966734898) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662170764) (lf 3187075) (lf 87970662170764) (lf 87970662170764)) (node (lf 7583637521) (lf 927836090902626320) (lf 7583637521) (lf 7583637521)) (node (lf 136904298930391) (lf 16107536496) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554793) (lf 1004421477447696454) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026202252887867526) (lf 1080971123154092056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 85772107743256) (lf 138001394393267) (lf 138001394393267)) (node (lf 1013431976714764448) (lf 117659958689846) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1958079) (lf 120955675049996) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 884792) (lf 9463472261)) (node (lf 1826967) (lf 1080959575597105187) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 95667980976156) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 9150593986731289870426) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206980094371930122) (lf 3539287) (lf 108857020432440) (lf 1206980094371930122)) (node (lf 15570641062) (lf 1117010368419266646) (lf 15570641062) (lf 15570641062)) (node (lf 16443482323) (lf 123156577386536) (lf 16443482323) (lf 16443482323)) (node (lf 1675405039932162148) (lf 14966997074) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12013723795) (lf 734172510832263184) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 7084369458605781860368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 1135030262943416416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1004423677276291154) (lf 8255135803) (lf 8255135803))) (node (node (lf 7969714099905612644488) (lf 1116999920441557020) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107373) (lf 963864888458526744) (lf 12685107373) (lf 12685107373)) (node (lf 1876131) (lf 131953878499386) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 990868891083964428) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 134153572876356) (lf 9597689991)) (node (lf 10805813393) (lf 1116999922186387510) (lf 10805813393) (lf 10805813393)) (node (lf 14765605060) (lf 8265006121918684200988) (lf 14765605060) (lf 14765605060)) (node (lf 7449927727) (lf 1004418174752014344) (lf 7449927727) (lf 7449927727))) (node (node (lf 11611119757) (lf 3514795) (lf 990895278289190972) (lf 11611119757)) (node (lf 6862972516324592599178) (lf 7084234350616960499728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990910679371776148) (lf 1008901985586118702) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2023543) (lf 1004423674323501094) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 963877532305375248) (lf 10268876947) (lf 10268876947)) (node (lf 65424633159703) (lf 8043645186436697161744) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567320846489067610) (lf 7896071250339426730030) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329235005) (lf 91268592222216) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 1080956277062172707) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 6863008534118911098904) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 7896134310629814681664) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 909808493555810324) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548869) (lf 3424537) (lf 990873289130475540) (lf 548869)) (node (lf 121506840682645) (lf 113262785298510) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 136349643374616) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 131955220676686) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432581) (lf 3162439) (lf 118761349382226) (lf 84122371432581)) (node (lf 88859811120685952419553314) (lf 1116999922857476160) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412305) (lf 819749701456150568) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541480) (lf 1004413777510744084) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5435957263) (lf 3178869) (lf 134148204101712) (lf 5435957263)) (node (lf 1071961176664260774) (lf 6862945479326081286160) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 12886310976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 134155384815672) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838659603) (lf 878304192119652376) (lf 5838659603) (lf 5838659603)) (node (lf 11511056563710617518104) (lf 9150566924451595370512) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778319) (lf 9150593962542034059310) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 81373255860236) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3260711) (lf 11946033202) (lf 1335435)) (node (lf 86441664369572614215221262) (lf 878304193596047406) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 837764099160358940) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803241) (lf 138554572243056) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3211601) (lf 846767994779959334) (lf 10403029131)) (node (lf 2751782921) (lf 963883583041880142) (lf 2751782921) (lf 2751782921)) (node (lf 16309248211) (lf 7084387486198430908456) (lf 16309248211) (lf 16309248211)) (node (lf 16443662547) (lf 13154902084) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 1369155863667081232) (lf 1080958478233501712) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 15101272217) (lf 1008919577772163150) (lf 15101272217) (lf 15101272217)) (node (lf 141303956185305) (lf 122609103142986) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 48929945329673) (lf 94568940011548) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 6715371531134182948888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 138550679928886) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 846753699786588172) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3162419) (lf 118759872987196) (lf 13221601413)) (node (lf 1318945) (lf 1116988376039227438) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 8855220867485170778140) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 9298276037806919712880) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 3359067) (lf 990902974870536248) (lf 9731940491)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 16443400341) (lf 8265105207707556298792) (lf 16443400341) (lf 16443400341)) (node (lf 16712114419) (lf 14967079004) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 107213927612432) (lf 14161436819) (lf 14161436819)) (node (lf 16443220117) (lf 8855256889685120040976) (lf 16443220117) (lf 16443220117)) (node (lf 121510733373595) (lf 7084369475098456277038) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 990910671653404760) (lf 16980598971) (lf 16980598971))) (node (node (lf 972865490711117960) (lf 94569274826792) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139100906021037) (lf 1116987275789402136) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892515) (lf 8043744288718243676218) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 103364025614356) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 118760544075846) (lf 11208351879)) (node (lf 12953329817) (lf 981891933633462330) (lf 12953329817) (lf 12953329817)) (node (lf 14765555852) (lf 113260167282716) (lf 14765555852) (lf 14765555852)) (node (lf 16175194319) (lf 74774039224328) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3260771) (lf 8117540273311982485564) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 8855121781696298680336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269854576788) (lf 837769597792239670) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986896983) (lf 122607492333618) (lf 7986896983) (lf 7986896983))) (node (node (lf 86321931657349) (lf 1080953530431176720) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 9298023783451228373008) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 9298023799943902789678) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 111059801817096) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 95669055676462) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 9150404799263056248856) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 9298086860234290741312) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 846758101054357524) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 11140726822) (lf 286739)) (node (lf 121508719730837) (lf 123158389948512) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 8855401009271242670104) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 123159664394326) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 684626317392527492) (lf 3293511) (lf 120960775323736) (lf 684626317392527492)) (node (lf 96218610196615) (lf 14362894422) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513262256791076880) (lf 981879288041783336) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753663541480) (lf 1004423673115541524) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5435957261) (lf 3309941) (lf 5435957261) (lf 5435957261)) (node (lf 4362461225) (lf 8855193839290336739344) (lf 4362461225) (lf 4362461225)) (node (lf 66526426882073) (lf 1008911881190768704) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122649) (lf 1004418178778546244) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10268893319) (lf 10200834072) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 9298167898639304491024) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 7084387493895012302902) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 9395699724) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 13153894456) (lf 7158066364012550996100)) (node (lf 1564833) (lf 11677319203) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 963864888726962204) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425576) (lf 9150548944137946316878) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624270987) (lf 3195219) (lf 846774591849726002) (lf 13624270987)) (node (lf 57727112241161) (lf 1080977171206242382) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 8855274917277769089064) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 14966898758) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 3408255) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 6862972500923845558288) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1008923975818674262) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 1099000918181838922) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84628054252200188107210772) (lf 878304192388087836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 8855193843688383250456) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 9150666024534118629430) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 7969840193544191967244) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 134153036005436) (lf 1006706695)) (node (lf 6509830173) (lf 864791188308672547) (lf 6509830173) (lf 6509830173)) (node (lf 15772377291) (lf 100066027552796) (lf 15772377291) (lf 15772377291)) (node (lf 1639371844329750628) (lf 134155384815679) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 95117487743109) (lf 3539291) (lf 120952453726264) (lf 95117487743109)) (node (lf 102816082665643) (lf 1117024657037197347) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443449541) (lf 9150593959243499175976) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 884831) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496389) (lf 837759150552727568) (lf 15944596496389) (lf 15944596496389)) (node (lf 16376021140) (lf 102264245534736) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675162) (lf 9297978763947629002798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 122610311331932) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 819747502097350696) (lf 3959644171) (lf 3959644171)) (node (lf 106115557073053) (lf 7084333434206809341976) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990851) (lf 9150666026733141884986) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 9932767252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13556645962) (lf 13356032135)) (node (lf 15101075617) (lf 1135014320964337722) (lf 15101075617) (lf 15101075617)) (node (lf 44535523106831) (lf 131951865233436) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 1004400582834143244) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3211625) (lf 990895279363031100) (lf 9731956875)) (node (lf 11611226252) (lf 6420169578360718196752) (lf 11611226252) (lf 11611226252)) (node (lf 65426915254295) (lf 963870387358842934) (lf 65426915254295) (lf 65426915254295)) (node (lf 113038991888536552793096246) (lf 1004418177570586674) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10268876933) (lf 1134996725959720976) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220062870) (lf 123154966773776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 123156980039726) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975676) (lf 120955406614536) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129237020685) (lf 100067102187574) (lf 51129237020685) (lf 51129237020685)) (node (lf 8657575993) (lf 7600923333064909127704) (lf 8657575993) (lf 8657575993)) (node (lf 7449944167) (lf 9150548936441364922432) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 8117459186528457113620) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 11140956198) (lf 1204357)) (node (lf 8117414157133615939732) (lf 131954482970736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 6862945485923151052828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 123159932829786) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 756688309946753156) (lf 3244363) (lf 127558113624156) (lf 756688309946753156)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 1135001675372658728) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 14966636582) (lf 8255348851) (lf 8255348851))) (node (node (lf 88520417976457) (lf 3424633) (lf 88520417976457) (lf 88520417976457)) (node (lf 7583834159) (lf 819749699845537808) (lf 7583834159) (lf 7583834159)) (node (lf 1549304248486510616) (lf 13825835086) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66527500640313) (lf 1099000917779185732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 963859940656201752) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 774704908015468568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 8855301946572114755638) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 111060070252556) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 14093533240) (lf 4630585349)) (node (lf 1564827) (lf 927848737299611694) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 1116987276057837596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 9298140915524447191126) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 1044938474622779448) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 981902379597906006) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564352197) (lf 9150449844055423057960) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 1564752) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 107212852977692) (lf 10134659219) (lf 10134659219)) (node (lf 16308986035) (lf 8264925050528321617936) (lf 16308986035) (lf 16308986035)) (node (lf 67626072694859) (lf 1117012565899018330) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 14966161488) (lf 8389615731) (lf 8389615731))) (node (node (lf 88520954912905) (lf 963877533110681628) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559227) (lf 837764098891923480) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 8855301948771138011194) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 990868890010124300) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 115461874925636) (lf 4764852231)) (node (lf 4362346513) (lf 927848737836482614) (lf 4362346513) (lf 4362346513)) (node (lf 14832722117) (lf 8264979100320919928860) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 14966390792) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 3408225) (lf 1044953867785797688) (lf 11611021453)) (node (lf 129205167038635) (lf 6198790635077291409424) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832672917) (lf 837765199745728558) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 16376389748) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891726479364) (lf 10939924496) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 31339772796967) (lf 9297996761853464100880) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 8855274920576303972398) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 630578718380752904) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 11275624488) (lf 12550643867) (lf 12550643867)) (node (lf 16980091037) (lf 8264925054926368129048) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 123158187999296) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 9932996628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 13556875338) (lf 9739988966106397196292)) (node (lf 417827) (lf 13087801408) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 8855364982673246896156) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 1099000914021089292) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3195245) (lf 1098993765584617552) (lf 11745222795)) (node (lf 3154468903) (lf 8043483056850111528976) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 1116992774689718326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 122608834625592) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286293) (lf 94568200822808) (lf 1286293) (lf 1286293)) (node (lf 66524816023607) (lf 8265069165716397735952) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 8265069182209072152622) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609204125884) (lf 882780298319167496) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127537679366701088780) (lf 107214867365946) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441922748) (lf 8855301930079440338968) (lf 140750441922748) (lf 140750441922748)) (node (lf 6912794663) (lf 9150593972437638709312) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 945837291111841812) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 8117540251321749930004) (lf 90117)) (node (lf 103914386186381) (lf 1409091) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 119856968712216) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 117661569302606) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 3260741) (lf 15570108496) (lf 84122371432583)) (node (lf 30239724216359) (lf 1116998268757737507) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 9150666010240467468316) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194641) (lf 1004400583371014164) (lf 7584194641) (lf 7584194641))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 120953527566416) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 774711504548462608) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 1080966176693944378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 118760074313784) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 783709902542848024) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 9150548910053085855760) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 9150548926545760272430) (lf 794719) (lf 794719)) (node (lf 974943) (lf 74774039101448) (lf 974943) (lf 974943)))) (node (node (node (lf 1335431) (lf 3162407) (lf 11409391658) (lf 1335431)) (node (lf 778273) (lf 138550009159804) (lf 778273) (lf 778273)) (node (lf 56630687948871) (lf 9297915703657241051164) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 136354475212896) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033287691) (lf 3490127) (lf 909818389160460326) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 16644333688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 7084369471799921393704) (lf 14698602707) (lf 14698602707)) (node (lf 7718199347) (lf 1564728) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170760) (lf 3219847) (lf 87970662170760) (lf 87970662170760)) (node (lf 7583834129) (lf 963864887921655824) (lf 7583834129) (lf 7583834129)) (node (lf 123709622509721) (lf 16644407416) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 990900776048754758) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 1116999920173121560) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 8264843990133075312664) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005191840) (lf 123157516910646) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445859000902036996286) (lf 127552744914956) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 16375513144) (lf 10000343173)) (node (lf 1564815) (lf 1080959575597277230) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 7600842270470639566876) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 9298239996915272777818) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206980094170578948) (lf 3178841) (lf 111056043720760) (lf 1206980094170578948)) (node (lf 127554691580040) (lf 1135024766928781398) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832787605) (lf 131952670539816) (lf 14832787605) (lf 14832787605)) (node (lf 1675407238955417700) (lf 14497079384) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161207443) (lf 878287698908119056) (lf 14161207443) (lf 14161207443)) (node (lf 12685041813) (lf 100065222246416) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357895706) (lf 1117024660526923888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 122609640243282) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490711134356) (lf 1135014318951071772) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12685107357) (lf 981879286968041496) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 136351925076026) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 91269397528596) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 111063962566726) (lf 10134560903)) (node (lf 12953329821) (lf 1135014320695902262) (lf 12953329821) (lf 12953329821)) (node (lf 13557596300) (lf 8855301932278463594524) (lf 13557596300) (lf 13557596300)) (node (lf 7449731119) (lf 1004421473286946824) (lf 7449731119) (lf 7449731119))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 1044938474622943292) (lf 6346382602072256233604)) (node (lf 8633913991695816810658) (lf 83572547584016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1098999269854691476) (lf 1080959579624177710) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147495) (lf 1099000915765919782) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 981891930814890000) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 8265006115321614434320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927516) (lf 8265006131814288850990) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68726792364093) (lf 9127264264) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 1080956280485314600) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 7084369463003828371480) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 8265069192104676802624) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 81369229623316) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3490073) (lf 11140530214) (lf 90119)) (node (lf 103914654638221) (lf 117660831809622) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 138548666662936) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 136353267253326) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 3211591) (lf 120960372670546) (lf 92918464454789)) (node (lf 88859811084653856798556166) (lf 13825064995) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 837764099965665320) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 122605479264276) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 18143082815497) (lf 3195253) (lf 1044953868054364248) (lf 18143082815497)) (node (lf 1071961176664260750) (lf 7084306408210998558736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 927847087897952320) (lf 1777753) (lf 1777753)) (node (lf 66528440393817) (lf 1004411581708681284) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5838921751) (lf 864774695634100248) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 9298140877041540218896) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843423) (lf 9298167915131978907694) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 666609716033650700) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3309863) (lf 118759201898546) (lf 1597579)) (node (lf 1319067) (lf 864786790262095907) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 864785696924631068) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 138555109113976) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476770955) (lf 3244369) (lf 1098969576328790054) (lf 11476770955)) (node (lf 7046766631) (lf 981897981551394894) (lf 7046766631) (lf 7046766631)) (node (lf 14698569875) (lf 102265856147496) (lf 14698569875) (lf 14698569875)) (node (lf 16443662515) (lf 13154115652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1116987275252531216) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1080977171810222158) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 1004418179181199434) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 48932092846101) (lf 107213927710748) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 7084306412609045069848) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 8043744286519220420662) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 76971183112204) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3195187) (lf 120958896275516) (lf 13221666949)) (node (lf 2214830105) (lf 1116988373153112110) (lf 2214830105) (lf 2214830105)) (node (lf 14698537163) (lf 9150368772665060474908) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 122605479125012) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 3391835) (lf 1098989367538040888) (lf 95118293049483)) (node (lf 32438747488267) (lf 1080987066810892384) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832836805) (lf 8265123222106065813544) (lf 14832836805) (lf 14832836805)) (node (lf 16980549875) (lf 15570821224) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 878297594512916496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12617924756) (lf 9150404794865009737744) (lf 12617924756) (lf 12617924756)) (node (lf 138003407855819) (lf 100067235512366) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1004423677678944344) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 107213927809064) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1135001674298916888) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 9150566947541339553850) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 107762072190996) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 120959567364166) (lf 13355835527)) (node (lf 15100813465) (lf 1008913531397734458) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 117658213859356) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 12818939916) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 3309923) (lf 8560262131081817030716) (lf 5301723147)) (node (lf 103915460059277) (lf 9150269686876188377104) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 864791195556511798) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1004411580500721714) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537345173) (lf 1080971122617221136) (lf 10537345173) (lf 10537345173)) (node (lf 855784546461073558) (lf 113259361976336) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709890977949) (lf 113261375242286) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 9127460872) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569883) (lf 95669054890030) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564847) (lf 7084387477402337886232) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 8043744292016778559552) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 891794095449096212) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 118758396592166) (lf 77978150488493595035746308)) (node (lf 121508719730829) (lf 131952938975267) (lf 121508719730829) (lf 121508719730829)) (node (lf 178127595151426) (lf 8855446045267516456984) (lf 178127595151426) (lf 178127595151426)) (node (lf 66528037642281) (lf 131955757547606) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 756683911430455428) (lf 3342663) (lf 127557845188696) (lf 756683911430455428)) (node (lf 127005338443943) (lf 14631067738) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271052884099088) (lf 1008900885806055464) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 17181843688) (lf 122605479493652) (lf 17181843688) (lf 17181843688))) (node (node (lf 5435957257) (lf 3252619) (lf 5435957257) (lf 5435957257)) (node (lf 3154452497) (lf 9150341744470226436112) (lf 3154452497) (lf 3154452497)) (node (lf 66526963769369) (lf 1080969475228827712) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 1004421477313478724) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282175639) (lf 10939990040) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 9150666003643397701648) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 102266795671606) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 103363488743436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3506473) (lf 13288128568) (lf 1089541)) (node (lf 1826977) (lf 11678277678) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 981879287236476956) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465768) (lf 9298122896727891165262) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476885643) (lf 3227987) (lf 103359462211640) (lf 11476885643)) (node (lf 3825541129) (lf 1080977173353726030) (lf 3825541129) (lf 3825541129)) (node (lf 133605092909203) (lf 9297996775047603634216) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 13557555274) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 3441023) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 7084333429808762830864) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 1117010366875762774) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186392) (lf 122609640030288) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 84628054252200188107210760) (lf 10940022812) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 9150341748868272947224) (lf 68723839311931) (lf 68723839311931)) (node (lf 876611) (lf 105565599039546) (lf 876611) (lf 876611)) (node (lf 8658034753) (lf 8560136003903971360780) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 108864805060676) (lf 2617319431)) (node (lf 2214797329) (lf 864791188510081078) (lf 2214797329) (lf 2214797329)) (node (lf 14698504331) (lf 8855256896282189807644) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441600868458) (lf 1004384089891045384) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940485) (lf 3277149) (lf 127550328799288) (lf 9731940485)) (node (lf 96218878664843) (lf 1117024662070427760) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564237461) (lf 9298167911833444024360) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 1826924) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182728842672787832836) (lf 878304191582781456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134153036513428) (lf 8264979093723850162192) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 7084387489496965791790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 1099000919389798492) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 878304193193394216) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472877) (lf 95667712540696) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990819) (lf 113262583201856) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 115458653700116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 115462277578826) (lf 7305658333200028598407)) (node (lf 8265006124671490523280) (lf 12885426211) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 43435743043599) (lf 136349911810076) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 122604942393356) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3228009) (lf 1044938474891575356) (lf 9731956871)) (node (lf 103365704237196) (lf 6862891436130552741904) (lf 103365704237196) (lf 103365704237196)) (node (lf 47834326425623) (lf 981884785868357686) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 1004421476105519154) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253525) (lf 1135014318145765392) (lf 1253525) (lf 1253525)) (node (lf 9076653868811560468630) (lf 131951059927056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 131953073193006) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345000124) (lf 127552476479496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569877) (lf 100067101401142) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 7896071238244798824472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 9298122889031309770816) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 891794097328144404) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 134151559610406) (lf 1335429)) (node (lf 8117414157133615939724) (lf 136350985551907) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 7084306414808068325404) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196222757368004648) (lf 131956025983066) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 3260747) (lf 14764834908) (lf 1138699)) (node (lf 6715398561535624495238) (lf 16107044899) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470512453668972421186) (lf 7084333443002902364200) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679251) (lf 12819185706) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 3449251) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7583686673) (lf 837764098355052560) (lf 7583686673) (lf 7583686673)) (node (lf 15101272279) (lf 14362706006) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950943320) (lf 122608834707526) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 963877532842246168) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 6420169582758764707864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 9150449851752004452406) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 9395896332) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 14496235576) (lf 1409392645)) (node (lf 1826971) (lf 963877534318641198) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1135001674567352348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 8855446079352376918102) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3359063) (lf 1098981670956531768) (lf 1155085)) (node (lf 10920940896786378440712) (lf 1008923977362178134) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443449555) (lf 9298023796645367906344) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867123) (lf 778320) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 13087637539) (lf 10403094675) (lf 10403094675)) (node (lf 16308920467) (lf 8855220860888101011472) (lf 16308920467) (lf 16308920467)) (node (lf 50033349713947) (lf 1135026964408533082) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 134155384815696) (lf 8389615723) (lf 8389615723))) (node (node (lf 119307280490633) (lf 981891931620196380) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557187757) (lf 864785696656195608) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925349) (lf 9150449853951027707962) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 76973062357004) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617434119) (lf 3178809) (lf 118760409858116) (lf 2617434119)) (node (lf 6509830161) (lf 981891933365026870) (lf 6509830161) (lf 6509830161)) (node (lf 13624713357) (lf 105563585773596) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 122604673761288) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3440993) (lf 118754504278072) (lf 95118293049477)) (node (lf 129204227498123) (lf 774702708455309328) (lf 129204227498123) (lf 129204227498123)) (node (lf 16443482261) (lf 864786797510000686) (lf 16443482261) (lf 16443482261)) (node (lf 16980549861) (lf 1004410480183771174) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891927830532) (lf 13087408144) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 31339772796951) (lf 105562780467216) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555816989) (lf 9150422825756193669166) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 7969624018563054534664) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 13087604776) (lf 14698127515) (lf 14698127515)) (node (lf 9298023808194401632412) (lf 8855220865286147522584) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315726437) (lf 131954281152576) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 134150351650836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 134153975529546) (lf 9740061023700435124228)) (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 8043744272225569259548) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211053) (lf 12819005460) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706443) (lf 3244397) (lf 990910671452045392) (lf 13892706443)) (node (lf 3154468879) (lf 8264843985735028801552) (lf 3154468879) (lf 3154468879)) (node (lf 119311441748167) (lf 1135007173199233078) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 111055640977464) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220741) (lf 94568939978776) (lf 1220741) (lf 1220741)) (node (lf 31339772715033) (lf 9150512881256066826256) (lf 31339772715033) (lf 31339772715033)) (node (lf 2072797) (lf 9150512897748741242926) (lf 2072797) (lf 2072797)) (node (lf 1056863) (lf 74772159856648) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 105564660326464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 9150449835259330035736) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040927463) (lf 9298167925027583557696) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 972858889278717972) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 972858890620960788) (lf 155653)) (node (lf 121508719730843) (lf 1597612) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 123155503644696) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 119860592590926) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454791) (lf 3293509) (lf 884816) (lf 92918464454791)) (node (lf 56628540153895) (lf 1116998271643877440) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092016033906830) (lf 9298239962830412316700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161873) (lf 1004410478975811604) (lf 7584161873) (lf 7584161873))) (node (node (lf 1187857) (lf 3457393) (lf 1098999263142838352) (lf 1187857)) (node (lf 131403384938639) (lf 6420223621556246741008) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 1116994973712973882) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 122610042732600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 878297595049787416) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 8265123208911926280208) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 8265123225404600696878) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1098953083654373384) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597575) (lf 3211559) (lf 134151828045866) (lf 1597575)) (node (lf 221207) (lf 138551552737404) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 783720903631814684) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388457) (lf 138553498501216) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033517067) (lf 3539279) (lf 91264834273318) (lf 5033517067)) (node (lf 1384489) (lf 16644595832) (lf 1384489) (lf 1384489)) (node (lf 16309215443) (lf 100066832859176) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 1826872) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662154376) (lf 3375485) (lf 87970662154376) (lf 87970662154376)) (node (lf 1369155862459121680) (lf 981879286431170576) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 136903762043033) (lf 16912842876) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283625) (lf 1004423676470984774) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48930482233365) (lf 1135014318682636312) (lf 48930482233365) (lf 48930482233365)) (node (lf 102816351084699) (lf 774711505085333528) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 131953610063926) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 9396125708) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 107764756545596) (lf 13221568645)) (node (lf 1826959) (lf 1080971124630487086) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 8043564128240474112028) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 9150666047623862812768) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094371930116) (lf 3211609) (lf 945866977925742648) (lf 1206980094371930116)) (node (lf 127554691580040) (lf 1008926176385433690) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443400389) (lf 136350717116456) (lf 16443400389) (lf 16443400389)) (node (lf 1675407239156768868) (lf 14967046232) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12013756563) (lf 756694357259911184) (lf 12013756563) (lf 12013756563)) (node (lf 16443220147) (lf 7896026197850478526480) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439179) (lf 1135039059036438640) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 1098993770618060882) (lf 16980599019) (lf 16980599019))) (node (node (lf 972861642219094152) (lf 94569274605603) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091067) (lf 1008900884732313624) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 138550948364346) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 93468420816916) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 13288210502) (lf 11208302727)) (node (lf 15100813469) (lf 13087752250) (lf 15100813469) (lf 15100813469)) (node (lf 14765605004) (lf 9150449837458353291292) (lf 14765605004) (lf 14765605004)) (node (lf 16175194347) (lf 990866691188293640) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3162467) (lf 103361341423676) (lf 1171471)) (node (lf 8633859947400709554314) (lf 7895891089861657165840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098997070428668052) (lf 1116988376643207214) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147479) (lf 1004418177033715754) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 1008895936393117712) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 8855301925681393827856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 8855301942174068244526) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419772) (lf 103363220307976) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 1080956277062393896) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 100065759117336) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 8855365002464456196160) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 846758099175309332) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3522841) (lf 103365233573926) (lf 155655)) (node (lf 121508719763613) (lf 119859855065178) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663171) (lf 7896134288639582126104) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 138552290541646) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325701) (lf 3227975) (lf 14093746258) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 13825761358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192721) (lf 864785697729937448) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175186152) (lf 1004418175557320724) (lf 16175186152) (lf 16175186152))) (node (node (lf 1140957193) (lf 3228021) (lf 1140957193) (lf 1140957193)) (node (lf 1071961176664227982) (lf 92368640737296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769431) (lf 963875884916981824) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393785) (lf 1004413780731969604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84023517546404981246148614) (lf 864774695835664408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 8855446040869469945872) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 9150666020136072118318) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 7969660049559096819724) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3375401) (lf 134152364916786) (lf 1335443)) (node (lf 1319063) (lf 864786790463569966) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 11544002588) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063144) (lf 8265105228598277226574) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3342673) (lf 801734197529428010) (lf 13624254603)) (node (lf 31338833174537) (lf 1008919577168183374) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309182611) (lf 8043618178033072422952) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 14966882372) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 1135001673762045968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136904298930329) (lf 1117005968829251662) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315284712) (lf 1004421477716131914) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48932092846089) (lf 878297595318222876) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 92369177608216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 8265105215404137693238) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 972854491232010252) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 882786900221427845) (lf 3277107) (lf 127555966140476) (lf 882786900221427845)) (node (lf 2214830097) (lf 1116999921649516590) (lf 2214830097) (lf 2214830097)) (node (lf 15772278987) (lf 9297942725255005323292) (lf 15772278987) (lf 15772278987)) (node (lf 1126030764498567338) (lf 1826879) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10537246859) (lf 3440987) (lf 115454224498744) (lf 10537246859)) (node (lf 10994736874783047434250) (lf 1080987068958376032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443482329) (lf 8855419032465845207080) (lf 16443482329) (lf 16443482329)) (node (lf 2007283) (lf 15571083368) (lf 2007283) (lf 2007283))) (node (node (lf 1220629) (lf 819744752043212816) (lf 1220629) (lf 1220629)) (node (lf 16376103090) (lf 9297978747454954586128) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956933029675210) (lf 8264961095818015064110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 122610042896472) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 783718705078321192) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 6715398552731947221016) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 8855446063959214129210) (lf 1925315) (lf 1925315)) (node (lf 17248821441) (lf 108861583835156) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 13288439878) (lf 11208417415)) (node (lf 12953329809) (lf 1080971125435793466) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 119857237147676) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 9396019212) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 3342691) (lf 9002983988851651575868) (lf 5301723143)) (node (lf 103365704237196) (lf 6198808649475800924176) (lf 103365704237196) (lf 103365704237196)) (node (lf 48934106587207) (lf 12215222326) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 1004413779524010034) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537345173) (lf 1116982327450206224) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220161190) (lf 117657408552976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810651) (lf 117659421818926) (lf 1810651) (lf 1810651)) (node (lf 141304224522429) (lf 115457848393736) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129505521677) (lf 107214062059566) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 102264782405656) (lf 1581121) (lf 1581121)) (node (lf 134155989721284) (lf 8265105220901695832128) (lf 134155989721284) (lf 134155989721284)) (node (lf 3195149) (lf 7748524305053594992660) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 120957419880486) (lf 1106053)) (node (lf 6936696433977169445004) (lf 131952939393136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178125514752004) (lf 9150666008041444212760) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282196226605860044900) (lf 136353804124246) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 756688309476966532) (lf 3162443) (lf 14496399448) (lf 756688309476966532)) (node (lf 100616656707719) (lf 14631329882) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756624) (lf 1080958479844114472) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1990771) (lf 1099000914557960212) (lf 1990771) (lf 1990771))) (node (node (lf 82209907356971112272592904) (lf 3309943) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583686697) (lf 9297915697060171284496) (lf 7583686697) (lf 7583686697)) (node (lf 1549304248956297302) (lf 1116998272247857216) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077753) (lf 1004423676336767044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429659287) (lf 13087473688) (lf 14429659287) (lf 14429659287)) (node (lf 94902964506261946789871642) (lf 9298239956233342550032) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555800657) (lf 105565330604086) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056415) (lf 107761535320076) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3162411) (lf 13556596792) (lf 872488965)) (node (lf 1269911) (lf 11677491246) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 1008900885000749084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621449384) (lf 8265123247394833252438) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624369291) (lf 3277139) (lf 972880879511109688) (lf 13624369291)) (node (lf 7046897705) (lf 1117005970372755534) (lf 7046897705) (lf 7046897705)) (node (lf 8929206034056095482002) (lf 105564391079976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 13556768842) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 16308953267) (lf 95667175669776) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278171) (lf 1135024765385277526) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410180968664) (lf 122610042732624) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 84122774184073) (lf 13087506460) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 783720903363379224) (lf 68723570860061) (lf 68723570860061)) (node (lf 876579) (lf 7600923351756606799930) (lf 876579) (lf 876579)) (node (lf 8657969249) (lf 846753703007846412) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 111063828348996) (lf 4764803079)) (node (lf 4362346521) (lf 878307492667850806) (lf 4362346521) (lf 4362346521)) (node (lf 15772246155) (lf 7084387479601361141788) (lf 15772246155) (lf 15772246155)) (node (lf 1639378441399517284) (lf 12818907144) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 95118293082253) (lf 3318163) (lf 7248412728) (lf 95118293082253)) (node (lf 129204361732267) (lf 1135039060579942512) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443449493) (lf 9298239969427482083368) (lf 16443449493) (lf 16443449493)) (node (lf 16712114405) (lf 16376127604) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891927830546) (lf 864780748316999696) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16376103060) (lf 8855274904083629555728) (lf 16376103060) (lf 16376103060)) (node (lf 9224371956382669815962) (lf 102266258800686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 134155384815724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 864783498371137576) (lf 10537361555) (lf 10537361555)) (node (lf 12684992669) (lf 7600842268271616311320) (lf 12684992669) (lf 12684992669)) (node (lf 1597603) (lf 117660629778496) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 118757188632596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3473729) (lf 118760812511306) (lf 1122313)) (node (lf 319523) (lf 12886237248) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 138548935098396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 1004418175020449804) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3309929) (lf 9003056046445689634876) (lf 11745239183)) (node (lf 12617883788) (lf 7084252365015470014480) (lf 12617883788) (lf 12617883788)) (node (lf 103367511432038939215151174) (lf 1008906383632629814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 122607492759602) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 878287699444989976) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 136349106503696) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 136351119769646) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606779068) (lf 9127690248) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569869) (lf 107214598930486) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197728417) (lf 8043645190834743672856) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274535) (lf 9150566950839874437184) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 9002902902068126203924) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 111062083518506) (lf 1597573)) (node (lf 8117414155484147122316) (lf 136350985904248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1876165) (lf 92369446043676) (lf 1876165) (lf 1876165)) (node (lf 136905372803303) (lf 136354072559706) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3293515) (lf 134155183489116) (lf 2885787659)) (node (lf 8486322024707362447522) (lf 16107462768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470404365078690807826) (lf 95668786282536) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679219) (lf 14966669354) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 3506553) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362412049) (lf 864785696119324688) (lf 4362412049) (lf 4362412049)) (node (lf 16711885015) (lf 14631141466) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 945864779774967878) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 6715317487938654404632) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471083827036192) (lf 9298023804341949300790) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023615) (lf 115458116829196) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 14764703800) (lf 4630618117)) (node (lf 1237135) (lf 981891932828155950) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 6862972507520915324956) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 9150666042126304673878) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 972885277557686328) (lf 9887580933094851559428)) (node (lf 128104447402121) (lf 1080981569252753494) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564352149) (lf 113260972589096) (lf 14564352149) (lf 14564352149)) (node (lf 13724936103172250681444) (lf 1826896) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 119859854393379) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 9150368766067990708240) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072629275) (lf 1080987067414872160) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615707) (lf 972892974609006674) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307817394313) (lf 1008913529384468508) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115557187741) (lf 11543969816) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 9298023806540972556346) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 8117540246923703418892) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764917767) (lf 3211577) (lf 120959433146436) (lf 4764917767)) (node (lf 6510092321) (lf 1008913531129298998) (lf 6510092321) (lf 6510092321)) (node (lf 14832722061) (lf 7600923335263932383260) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 891817738707189768) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3473761) (lf 127550597431352) (lf 10537246853)) (node (lf 102816082649227) (lf 6420151563962208682000) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443285653) (lf 11678351406) (lf 16443285653) (lf 16443285653)) (node (lf 2072821) (lf 1004418176765280294) (lf 2072821) (lf 2072821))) (node (node (lf 86321931657363) (lf 927831143100301328) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 7600923328666862616592) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 9297996778346138517550) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 81372987424776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 927848736896958504) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 9150368770466037219352) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 136352327729216) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 7969741118750436147220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 14093533264) (lf 9740061028098481635332)) (node (lf 1400995) (lf 1080969471201902627) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 9298140883638609985564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 9932890132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 3260781) (lf 1044953867785797712) (lf 11745222791)) (node (lf 61026049777679) (lf 8855139796094808195088) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804250415303) (lf 864793394579767354) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 122609103093816) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 94568201084952) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 9298086833846011674640) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810589) (lf 9298086850338686091310) (lf 1810589) (lf 1810589)) (node (lf 1007735) (lf 972852292208754696) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 107215270019136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 9298023787849274884120) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577798375) (lf 9150666030031676768320) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 990873288056635412) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3375385) (lf 9002983966861419020308) (lf 286725)) (node (lf 88521223348365) (lf 113261241720910) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 131951596797976) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 123159127523406) (lf 16577781959) (lf 16577781959))) (node (node (lf 92919001325703) (lf 3342661) (lf 16375513168) (lf 92919001325703)) (node (lf 88858040197222780681601030) (lf 1116998268757762112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192783) (lf 783720904437121064) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 1004411578487455764) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973581) (lf 3482023) (lf 1099005860212703312) (lf 1140973581)) (node (lf 855780147877691534) (lf 6715371526736136437776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061472918) (lf 1135009372222488634) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 14966161464) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 878301993096364056) (lf 3691175955) (lf 3691175955)) (node (lf 66524279021593) (lf 8855419019271705673744) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 8855446057362144362542) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8117540244724680163336) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3227943) (lf 107764085456946) (lf 1204363)) (node (lf 188431) (lf 878301994572759086) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 819749700650844188) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899561) (lf 136355548954736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3178833) (lf 972868784883171366) (lf 9597722763)) (node (lf 3825541159) (lf 16913031292) (lf 3825541159) (lf 3825541159)) (node (lf 14430134419) (lf 9150404808059149271080) (lf 14430134419) (lf 14430134419)) (node (lf 16846332147) (lf 12819333180) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 1369155863667130384) (lf 1008900884195442704) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 16711950553) (lf 981897980007891022) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 1099000917913403462) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31337759285257) (lf 878294296783290396) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 6420223625954293252120) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564909216) (lf 136351656640566) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067577) (lf 134149814779916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3326257) (lf 12617121852) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 1116988373152940067) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 8264925057125391384604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 9298240000213807661152) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743115) (lf 3277145) (lf 972888576092618808) (lf 95117487743115)) (node (lf 15570641032) (lf 1117012567442522202) (lf 15570641032) (lf 15570641032)) (node (lf 14161584277) (lf 138549740404776) (lf 14161584277) (lf 14161584277)) (node (lf 16712114419) (lf 14765514844) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 94568939913232) (lf 14161240211) (lf 14161240211)) (node (lf 16443138197) (lf 8264961079325340647440) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139083) (lf 1135043457082949752) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003))) (node (node (lf 972865490711134344) (lf 94569275613224) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 103916399599773) (lf 1080958478770372632) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892547) (lf 8855364999165921312826) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 9932570644) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 115462009143366) (lf 13355786375)) (node (lf 10805780625) (lf 927848738104918074) (lf 10805780625) (lf 10805780625)) (node (lf 120959836651660) (lf 9298023790048298139676) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194343) (lf 1004423672310235144) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3228003) (lf 1098981670956695612) (lf 3154255887)) (node (lf 8633913990596238000266) (lf 8264825971336519286800) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1098999269451923604) (lf 1135002775152721966) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147447) (lf 1099000916034355242) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 1008913528579162128) (lf 1220755) (lf 1220755)) (node (lf 93696104730988573316399126) (lf 9150449830861283524624) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 9150449847353957941294) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 107761266884616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 1080971124227833896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 8855256894083166552088) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 9150512907644345892928) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 7969840197942238478356) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 111061815083046) (lf 155659)) (node (lf 103914386137229) (lf 123156846370912) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 8043744270026546003992) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 119861129461846) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001391241) (lf 3260743) (lf 134154512400466) (lf 92919001391241)) (node (lf 100617059377319) (lf 13826023502) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513271053890756686) (lf 11544100904) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17181843694) (lf 1004421474092253204) (lf 17181843694) (lf 17181843694))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 8264898028930557345808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348761) (lf 981890283426496576) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122665) (lf 122608700489796) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 9150593946049359642640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 9298276001523035996206) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 666609717912698892) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3408169) (lf 12616958008) (lf 1597587)) (node (lf 1319055) (lf 878307492130979886) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 927836091707932700) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 8855401038958056620110) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 3162451) (lf 846770193803214890) (lf 11476787339)) (node (lf 57728185999399) (lf 1008919579315667022) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 8264979106917989695528) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 13289119814) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 6715398548333900709904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1117015867454570648) (lf 1135020367338766414) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153058410315284696) (lf 1004423676739420234) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054144109948558278664) (lf 878301993364799516) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1548349) (lf 8264898033328603856920) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 9150593966940080570422) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 846753701128798220) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3309875) (lf 12617351228) (lf 1105927)) (node (lf 4362346525) (lf 878304194132918326) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 7084369465202851627036) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 122609640030271) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11610988683) (lf 3490139) (lf 118753162035256) (lf 11610988683)) (node (lf 10994736881380117200906) (lf 1135030264486920288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832836757) (lf 8855446054063609479208) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 1564780) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496403) (lf 878301992559493136) (lf 15944596496403) (lf 15944596496403)) (node (lf 134153036513428) (lf 7084387473004291375120) (lf 134153036513428) (lf 134153036513428)) (node (lf 8191345281055680184474) (lf 8855256906177794457646) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 1099000919121363032) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 878297596123529256) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 6862972505321892069400) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 9298167921729048674362) (lf 1925283) (lf 1925283)) (node (lf 9482761497348356702400) (lf 111060607123476) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 134153707094086) (lf 13355901063)) (node (lf 15100813457) (lf 1116999922454822970) (lf 15100813457) (lf 15100813457)) (node (lf 61028331806791) (lf 123155772080156) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 14966423564) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3178857) (lf 8560280145480326545468) (lf 5301985295)) (node (lf 12617883818) (lf 774704907478597648) (lf 12617883818) (lf 12617883818)) (node (lf 48934106488855) (lf 927841590339813430) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 122607492530226) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876933) (lf 1116999919636250640) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161174) (lf 119856431841296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853149) (lf 119858445107246) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 118756383326216) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537050976269) (lf 100067101294627) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 105563317338136) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 8855401031261475225664) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 7969885233938512265236) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 127554489745446) (lf 1138821)) (node (lf 8117288054694580748428) (lf 131952938975299) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 774711505353768988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108807751488355205487820840) (lf 138552827412566) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 756688309946753158) (lf 3195211) (lf 134154915053656) (lf 756688309946753158)) (node (lf 127005875314855) (lf 15033720928) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 1116987276863143976) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 12819152934) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362461201) (lf 783720902826508304) (lf 4362461201) (lf 4362461201)) (node (lf 1549291054346977304) (lf 1135012670757371968) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 66528305946681) (lf 122608700719172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 9298275985030361579536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010313249) (lf 8265006136212335362102) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056383) (lf 108861046964236) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 655416) (lf 1409359877)) (node (lf 1269903) (lf 13087653934) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1080958479038808092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 9150566962934502342742) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3293523) (lf 990895278289027128) (lf 13624500363)) (node (lf 7046766601) (lf 1135020368882270286) (lf 7046766601) (lf 7046766601)) (node (lf 14832836819) (lf 8855301938875533361192) (lf 14832836819) (lf 14832836819)) (node (lf 9224480056519836713138) (lf 14966931530) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 12550824083) (lf 7895990169053459496976) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978123) (lf 1008926174841929818) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 122610311200848) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 927848736091652124) (lf 119307280507017) (lf 119307280507017)) (node (lf 68723839311901) (lf 819749700382408728) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 8265006138411358617658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 972854491232206860) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 13153992772) (lf 2617368583)) (node (lf 6509830169) (lf 13087719478) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 102265050841116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868452) (lf 9127583752) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537279629) (lf 3375457) (lf 134148203872312) (lf 10537279629)) (node (lf 102815948431499) (lf 5756068777307456864272) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443482309) (lf 819750801236213806) (lf 16443482309) (lf 16443482309)) (node (lf 2040053) (lf 16375513183) (lf 2040053) (lf 2040053))) (node (node (lf 1243006692703223812) (lf 878307490117713936) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499191) (lf 9150422809263519252496) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 8264979110216524578862) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 76974940848136) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 11274616867) (lf 10537361547) (lf 10537361547)) (node (lf 16980091053) (lf 7895990173451506008088) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 119859653066816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 120956211920916) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 120959835799626) (lf 22541666230281)) (node (lf 352291) (lf 12885450816) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 7896134290838605381660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 1004421473555382284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3178861) (lf 1098987168514834502) (lf 13892722831)) (node (lf 1433647) (lf 85771570872336) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1080963977670688822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1099000916571226162) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 756694357796782104) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 138548129792016) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 138550143057966) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 134149546344456) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85835946946058649289785356) (lf 102266125443130) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115624304800) (lf 8265006119719660945432) (lf 106115624304800) (lf 106115624304800)) (node (lf 7986798631) (lf 8855446067257749012544) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 7969903248337021779988) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 11409162282) (lf 1138823)) (node (lf 8117414157133615890572) (lf 136350985551939) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613957) (lf 8264898035527627112476) (lf 1613957) (lf 1613957)) (node (lf 132506789404841) (lf 138553095848026) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033271307) (lf 3359055) (lf 15570141288) (lf 5033271307)) (node (lf 8486285992611741450374) (lf 16107044931) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12470512451469747699730) (lf 8264925063722461151272) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896979) (lf 12819251250) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724123619464) (lf 3539321) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583834153) (lf 11543904272) (lf 7583834153) (lf 7583834153)) (node (lf 14564384921) (lf 15033794656) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 1004418178912763974) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 1080953530968047640) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 7084252369413516525592) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564942040) (lf 113261912113206) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1958111) (lf 118756651761676) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 15570108472) (lf 4630683653)) (node (lf 1564823) (lf 1008913530592428078) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 7084333436405832597532) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 8855446081551400173658) (lf 8255266891) (lf 8255266891))) (node (node (lf 1206973497100812292) (lf 3490135) (lf 909835981346619448) (lf 1206973497100812292)) (node (lf 11342758024) (lf 1080981571400237142) (lf 11342758024) (lf 11342758024)) (node (lf 14832787653) (lf 117659019165736) (lf 14832787653) (lf 14832787653)) (node (lf 1675407239156768882) (lf 14094426194) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 14161191059) (lf 123158389325859) (lf 14161191059) (lf 14161191059)) (node (lf 133603213598867) (lf 9297942718657935556624) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 1117015864433901664) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 1004421478253002834) (lf 8389615675) (lf 8389615675))) (node (node (lf 720660063086346376) (lf 1080971123422527516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139101174472891) (lf 927836091439497240) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 123157785346106) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 8560280119092047478796) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3309881) (lf 13154222148) (lf 4765048839)) (node (lf 10805813401) (lf 1080971125167358006) (lf 10805813401) (lf 10805813401)) (node (lf 14832672909) (lf 8043645193033766928412) (lf 14832672909) (lf 14832672909)) (node (lf 7449960495) (lf 122604673957896) (lf 7449960495) (lf 7449960495))) (node (node (lf 11610988677) (lf 3490145) (lf 972880879511273532) (lf 11610988677)) (node (lf 129205167022219) (lf 6715299469142098378768) (lf 129205167022219) (lf 129205167022219)) (node (lf 1098999269854691524) (lf 927837192293302318) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007269) (lf 1004421475300212774) (lf 2007269) (lf 2007269))) (node (node (lf 10268876947) (lf 927848735286345744) (lf 10268876947) (lf 10268876947)) (node (lf 65424633258023) (lf 7896071233846752313360) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 105564793733166) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 666607517010395144) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 1008913530189774888) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 9297942723055982067736) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 138551351017536) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 846758097833099284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098951421958) (lf 3195205) (lf 14496235600) (lf 9740061028098951421958)) (node (lf 1466531) (lf 1080969471201927232) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 8855446047466539712540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194665) (lf 14966489108) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706439) (lf 3309933) (lf 118754504278096) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 9150287701274697891856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 12483657786) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 14965932088) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910035) (lf 107213927677976) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 8265105194513416765456) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353181) (lf 8265105211006091182126) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 972852292208951304) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 1409059) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 113259898847256) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 9298239982621621616704) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 81371108868116) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p34290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1d342a184f60a8214ec27b05390a8e13d82a285cf09f417344b5881e12d214dc27b053510e620584388a13163c28445078b1e141a282c58f0a090dae1f4836a86df0fa41b7434184fe0d02174c27d05d110de20584368867102c2194435881610d2280c58f0a01140e2c7850287f30f941fc43f787ca0fda2d1c58b0b45446633491188aab16342aa45518b1a15422a7c58d0a9d154e2c685528b43162c2d0459f8b16167a2d2c58b0b4910ee205843aa3b309f48ec45d58baa47ca8a8c58f22a145761f4915ca45b048c034829ea45706c4914c8db1013246c404430b85360a84302830a903320641145227825e106245fc8e1117d215648d8854a44b19ac345522384ce048a910c6c10836487e4428910a43b04b420c521b9002244290cc6090c021cb2182c7a3060a091a21dc0710c1610ea90bc0fd01f200c290ac5c7004a0a7a909c3e90df2064c1b7520f8b061ee42cc51e5a41e47945d6921186ee32928f2c38123c9483e5f78d9506f632d2906c3eb01ea44ea905c24f076248260e681faa40f078c902c0f1048d205643d8814a407099c0df459d8b061672900c6010c6147fe33386650bad47f61f4819306d5328e46d8919923624625f1cbe319462eac1bc8ba899470e141bf8ca297c70e1c1be838317c518b6300862ca377049443e4ca78f121e443b74419880200fc0ab91bb08312ece6538bb2a3eb47d461c51fb83ae032c10a51f98f7a1dc28fbc40d0c96175a8facd15076234128f9c5c7004a0a821d4c3e70751366e1158235037d32e631d809d0b6e0b34476883990da20e2653ccb907020ddc6534cb999720dec6cd51f1846609040df4bb397d22ecc1ba8bfaa3df47ac8f6c065054147ae30486050f450cb613c832ca3d3097c0df4d678636359a8f3c749075147965f2837517dd1f9e46a87e6a3c7099c0e351e186e2064c0cd8094a3bf102c2ff8436a3bb09ec300829c87570f9c1d551db87ce1d241d551d98c9602dc17351d784c20354090430d87d60c328eac3e504c60fda8e9c5df0c3547465828b0b06322c428e7c309239b19cc33785d6a39713b428c51c98a22143c71143fd8f9a0ff28e3c511238b35d46ee831716e93d6608881131eb1470e0ca8504882f00f420b51c1845608d40e042cf84ee0294167488591aa22128dfc22b046a071a400c8d5100146f61c386c0a377221c401c86d100546e62e185c50ea946de2dd85bd0ea9446e305911aa36b1f3413883faa36703d409051b18f820fea8d7c7ad07e546b62c187b5091a166a8d5c401082f178c20b512f8bc244ba8d4c68320ad469e8ca87bb0f45464613791908b4f1f342d34849814a0b32092c9211091047e092822f023d469618a831f1665169e2c582710b4d072682f85e120c107160e2822d0391468e0a484b486c70f841b151a18fc621fa8cfc039082d42b613b8279215920ee497883aa33b160c2cd81f923372364408c929102146660ca81c6a32f144c48b51958e8a1d0c2eb519384da464607a8122853f09ec14f511b84f6446a8c7c3e50f8e0ff28c6c3e507f9462e0e78542890316440808480a3131d2c2548550a30f21dc46fc8e111bd461602381390061460e3a081d3073146061f387510cca1e8a10fc27107f9087610e822b043d45c62db91710ca945fe0968158a2fb17e402f842c8fc7248c3f147358cd61a3a398c7350f121cc28bdc7bd0edd45e615b8f7ca2ef1d7432a51758fa621f28b9c5b722e323dc49088e4a2df1d74361516d8c72194220dc401083545ae31d8650a2d309a40e147ff84be070a3ecc8830fb21ffc0ac5167882e19548b2c88111f7244c47d420b8416046407151638ebe1b0a8b0c67f0c31457e3ec890f0d854576381819f06dd225644a892110f9456e0868f7ca2b319fc3285157837206d412351558bca00fc20d5153825e05628a8c703033e14128a7c2510452166440b892f11ad453648187fea29708a446589291031452644a89210fd5451e39087250f4545160f880c4a287061437281b30e3e450640588e1123944fe334868ea27b08bc116830d0f320dc289dc66b0619245e1f081830dce0d9438f8853125e245a04cc0ab01c5025e04c8015012d1a4e2c585a68caf1c8c39487a28ca7195c2d486528d1b1a343c58692a26f001c0029136827304ec09c8246890319d4240513987d60c2a3bcc5910cea12123bbc7770f0e1de2892c0090006449289bc69d065944d60c981bea2671644240489191aa2242444c92111291f4e3e98888a03b18ec31c901c906b248441a51319116225a897c75f0ca944b60ca8246a257216c1c548b58fb222d2894c0090002449e2f9842a91e3186c3eac7d511e121363ec884c91171f5444551258c72111a459c899122622ca891c7dd106d227644a892111ed20964918824860f0fac18347dd8fba22727d1c7af0e393e567ca85e91f45208e49088228feb237448387f4a24306640ce8030a23f066c0cb8030a23b06440c7803087f70f941fd511b80e20a8288cc58d0896120288bc861125e249288ac085011600c286ec6850d064372889c5dd0e2a1af2540c27b004a171c1514a458f1e1e1c0ec83a8945f29145408957063628ba522d113148a0c5c4b54b3186320c8c59850f38d061a14879511386320c8c4a5511180d201b4123510f86320c8c59e441588021052886c25d07e5) (ReplayFast.packedGroup 6 0x21a241ec86310794bd62ef841aa5e7011c07152f185a644e22a1d2ed0a854bbe1ef88610fbe0e640be832b06dd4bb64368868a5d708dc2a952e7851e0c24183879925cd4ba6147830d25cf08f41b852e58c1601c421c52b187764ac291fc2d1106f040491f47db8fb620da971c7d510fd4b8603a82810c1a0b12954c26525514b7e02191a500614b769188598a5b708dc09152d98c9644ca96bc81103f94b560c981c2a5a703c409052d183ca0ea295ac7bd0e694ac695a82d107f608ac11792b0909b22ec46b859c8faf237c2cd4181830205fc196884d0fad4aae0e692aaa59f07540eb8030a5570ed495551b184da46c2966c7f312014b2e37d87a28d5f1abc3d152c984c61f2c1fd52c78f160c32962c8772587237c2ce52c180ce024295fc2d1250608dc8ed52bd839a0ec40fe52bb849a4adc95cc3b50cc14ade2af87ab0b354ad616887870f160eac11b9282a56715dc3ba52b1a5064abe3c983aaa55b0734955c73f07354aa63e485a4a25b163c89652078f92481a953c7cb0d214a964878870a54705a40ae8030a333148c8cc52a18f9a4672933c1db24cd4a7e2ce9229036505de06e8177042d48ce3da923323594a763ea88f8a53701d414082c2a5331efc2bb9246a52f0c1c186866f05cd4a5611e81be81a3022c068811ea48b0fcc92281b2a527447c1b852918ea61552376c0d1018e00c2330c73f039a0f7c2af87ab04a2160c46b88d910c22044487839b073207ec0fe87690ece450c04e863b0d3a04b432888f7106a049441082cd065a1bb433088e6a51f023c946c26702354a2e0c9836ea5131f24943c573248d493e32d924ea50b03d4941c2d1227124ae22b8462902b2054495528183a6150a93fc33d06d549f617482f0a4f70b24178527981ea475a93bc19306e149d6032829ea4e70b941d652718c020a7a903c265240d49be2ff847ca4db076c2a9526b8cb611d208ec237023949a639e8542a4cf112c2a9526584be498e0b68216a4c3113c05c525f8896120292ec1e50ea6154a92dc0f724b30364090525781ea44e236cc6d90edd49568cd81fca4a703d49205251a30e166a927c0e908e949362f38630a4871ee4921524ba43e104a924c0d908d1491e13785a4a48b202c43b52438702233a920c66b227148fe33a9138a47b14a42d1523b8c0247b291cc5e90bfe18c291bc73d0a8148d611e81c6a4671da4918c90f11b148be1f283fca443035c10b52078af2169241cc839103d47be0b081c2a3c3239c46b51cf8fbe235a8d7c263231946960308063048d467e3ed881ca33b09a48c65197845223aa8c5c669090545fe2f29220a2ef033401849138e7a244a8b7c7ab22cf157c2cc514f8cd60c228a2c86b11c5450e3b385e10ed10c161f58304997309dc65c513d8b06453a893c40122cd0c2e13d830aa21b0fa48f04be387d6473a5d9c27b23dd24de128919c926b14448a149338076451248bc37f122d24c62f0916e925f17848bb492d86fe465a494c58d240d249e5f18bb292470c848d2492187ba46ba48dc401233d21263208848922b1f2c34749138b0a462a483c2312279087e3e4821e91c3100c893420b8082082a46ac03f22fd0b3613b82cc8b37160c2cd44278806109a216c40308590d961f08364851b09d4146428984ea0a22145c27505150a1e13a8286888f1014223436787c20d9a1cbc3df072d0bfe1f182fe865f09e419748cf87ba44321f9c3dd07e521ee01f841488271004209449f880e127a214c403085110ae201842a8937101c24d449d880e127229fc5850a7d150e2c2854288eb162423a481790f6205a43cc87b10f121ae43d886a90b321ec42c480d90f62032114c8e10451204e470881291472384451486d91c2233a3fbc8e10fed202e470880a802721b4009484790da211a3f9c86d0fe51fa643687e890a321b4428418d91aa06323edc8d50fb51fc646a87f0916f235445b4905920e2412450c907114120fe483883e9063241c41848bd923622f2487c929124d232e49488ca90c724a443148e7925e239a3efc92f0fbd232649788c8917724bc45d489f925e227a430c92f10c1214e49788529207240c48748d39206234a463c903118d22ae48988aa9133244c44c48439226210a462c923118922a649188a890bb248c42e4821924220823e8c9210fa122be49088ae8f0b24dc3c248ed92621e12475c9350f0923a6499878491cf24b43c246f1922a1bc22dbc8e90b6d239647385b6904323942db481f91da16da40ec8eb0b6d08a640f8228903720741144817904208a2402c81b04511f7e40b8228831b20140c640138fbe004a3edc7db00251f5e3eb80128fa31f44009439587be0e521ccc3df07310e6e1ef839a8a8316142a044f58b0e13d227bc58709ed13e62c384f888ef162423b4445880a1112224c4050891110e20284428943101c25045998b061662907c25d241d0ff613883fca3db09ec8f651c38b1e470a8fbc27d23ed479e1f391e6a35b096c8d642cf8c820b3a8f9c26d2365468e35a91a2a2ab10048aa518387be460a8bec40322f946262c69188a2770fac89d430987d60c22187c3eb061d12162c8848485c309f417042e584fa0b92171c27d05c515362c6854c88af103422b447f8b2211fa23ec59108f9120e2c8848286db0fa41b6437187d20dc21b9c3e906e50eb61f383ac874f)) (q (ReplayFast.packedGroup 6 0x39542f294330836221c3f4807b02263ae2a1cc4dd1da90e3e1c78ed4a86f178c767438f868e3a7c1c783491d4d0e3e1f48e9707d6477415e8e5527ea3abc75183e70f42090c11883e507de120c75c812302262d3c5ae838f08da50d674d94071d6550ce01c8e54a86336541bf8ddca85f172c174542d8e4e18aa7a2c12f07ce0fa49f083410d563d12a15c12d025e3a7c9f08ebea853043473548398072106c8d0807a8c83224440e42cf8c8220e41675427857200e4443887f0fd21f5403e837f23a550963f4807ca8470dfc1c28ceaa7e30f9c1f483eb05c64fc417054219d96177c754541f90aa2012a0ecc87062e3232a0dc3e707d2506609e8340a82f010c0dd8090a82b0dfc6ca541392061b02a08c05500f9503e26a8732a81b01540d3807ca81702ac1745409813a02fa72ed3f507d20fac2f785f30546019472e540787ce0faca02c64b016e0ba2a01c80102b150063208446a58700dc73d4857a586215a9ffc5131c694ff609793fb8d36127a216c42d27f3127c45a888e9c83143c7204b7f8a22144c5bf4b8397062bac2878b8ea7ef1624077822895bf2b7c1bc8ae0a7eb0fa41f593f38c1601c415153f18b86007c15153ef835a01f29f6c67d0ca14fae0338438a7d302943208448a7cf1c4c36053e5910a106a9f1c3b51b654f861f383e927bf052435a8340a7bb02ec93d53db9bfa0dfc6cc53cf87ce0fac9e753d99a2a0ddc67c53d78d3a04b49eb832d109e04944008909237b46f40ab53d786f60df49eac15724361b029e9c1bb0e5d4f462ed9158a79f02ac17053cd80aa10b29e5c5f323a54f260dd82bea78f13ec9e2c5ff08714f0e3518137093d4f0634e86c0a77f05cc0e153bd87d20fac9ddc06505354e262889388a7730f7c39f88e6a76f214c43753b3a7664ed69da8e0709162dc29dac48d090e2daa9d9cb731c12122471053af8b8a10dc9d753b184fa09ec18453af896614229d6c7cb23391ace3e186290d151abe35986aea7571cfc3b453a98676052c3548350a5e300c490b92f0a74f1f2492353a5a2720c3416a82930bad4e8e3c48506a74309bc3e48692a73f08bc899539d8f121e64345539b8162029c23148a184b603a4450859ca73309a41fb539780a600e403e91a108291d4e0f287530aa11b3e3dd86cf0e5d48c63d59230a72b1f14397539381e203cc01841d583ae07549c8c089010600c29c7c1cd271b1cfc1cc530584e24c129a7c26d231d0ff613680f507fa4d3a9c5c55f03f94e260c286e509ed4e1e1da92ad26f62154432538584da0fda9bfc32b0d720d4a31ac1cd076a18d4956536f9ec60adc81f52f78abe4ab442cd1450b31175642c88e287fb09b407a91f301561754181827d07fa4cd48c683f70f120ee41e582e70b9a034c8c9d11f00620ccc1b745d5861a1e2c1fd83b907964a5a1fec3fd23e602ac13e80f504da4bdc1fd87870f160c342ea9193008201948f680310b864dbc17381dd26e30cdc1d4536f81b247ca97bc3fd23e602ac07a83b907964a5c17385c323da464a8c2c0ab04fa46121fec26d231a1f1c1fb91f301561f2c1e580f50f160c3414983b905ce16ec1fe862b058d0ff68f980ab04da0fdc1e583b905ce173407a918d0f160c341488293079a0ebc3e3878d0f0e1e243d283e507fa0b2413e80bb236201040479115261e051c21b93711a3e4bdc9bf936f18594bde6828c3925ee34e29c1ce23267f4cfc7135381890e31c29bfc50b0a2614342808c00a6df09449be8e1f0abe166446b886126dd4df612881cf0ab6495692a8598a5ef094497b535d86fe4d729bdc37f03061b9c1b25379980a4dde8e48e109f1b07cc0fa8f8ca6eb4dcc69d855b18754dce2ac855f18654dc68ec827d0aaa02cc0ef82e70b9a00c29b7cd1d185a33fc39e81cf07354db6691850d1a354dae9b5850d1c3a1564715536b98d6157c70b5369a6c232fa9b3c19f0a114a7e12b929ea6cb095c0d95363a6c238542898c00a6c314342878c08a6bf1b9438e535d83064d429adc3cd23a9051e0a38143048d4d662518500a6af4a2c0c9834303854d56136918ca6a7005c00f8094a6a31ec412b8513253d4d3e89c934d8f1646329a5c26d26931f2c8c651b1879e46c29a3c6250d194d160ec83aaa6872dd4713848b1c154d063e5913ea5b30b9433692d8a67f121c705533d8cea0404241533b96ea4cec713526181f64982989c18b26254cee2468e22a673218c438533796ea122470552f7839a1d042ad839b0c6b4bdc0fe46338c6616e431a533581fa0a64186417182c205c401853338082038a998c4a30a094cbe2c1850f030a473c2ce532d80a60a328bbc67522ed4cae1839329847a0dca993c64905cd4c9639e8768a6474bdc0fd53218086024298fc19706d5228623a88a111b905960ea8165042d4c760cf8506a637065428352318b3248c43b3531990b21e1298bd21706194c4698884a30f22154298ac40f081a153a8bbc101061905de2be82350322063c932817722ed4c4e3778362a623128c2a7850508a64482987c48123b220da986c45303c6154a985d30b038e07140b8911ca617021c046911d23de00c2981c44b2605229640b88a4a613062c3779196a60f077c12353058f9a1692981c7870f164c062a992ff846e44ca6e5c73f0e7a372a97ed18d25f71e243c592e8a5f320540fe52f79026) (q (ReplayFast.packedGroup 6 0x1644763529d8b1a164490dc0b70c96115a8f3c6891d5d47460978851807e21448aa40ed803e038a075c0eb01da1f423b2d2a50ec946ee2c7858d1d9544c690d86c2a25f21ec428c851110d44a606c928e9e8b1c1c2c5858f0a264dda76ac06501293b3e09f84b49ce339d47388ecb881e468a763c06708693afe31c8eb98bc64742350c6a10e7e0cba759c27b05810f161e291e69d5f4e046344ea9a5c618625c1c5df0e320abc30d411d845604725bfcb7f17053a9e2ee93e69d3f017c1454e9b82b239ae8a687ee9cab11ac2494daf85e20bd41e082e897d3027c05f4ba7813e2e9a5e8c53109352e9e31c84468e931d243b8491fa55a1eb442ed33907e52146401815690971b6c3b848438e064d9a413c28b064a210c4134825876a1b0a40fc3f3050e1c7234cc2f919ad195609b86a309410e269fb88ea851318ec32a428790f2247a11cc90311f902861978851103d015e1098ea904723a8a009c2750142015c0094239a86e3a7c1448e7b04720e3c1ac83891daa1a6475f82871d711a6634e838f06b20fa41f28137065a213c09288b71212128436186c10e2e0e147618179099e313c2ae8ec687130e3c1ac878f04620fa426484db09aa3afc76185a30d4604dc196884f116e127c2878da2847339ec1c783590f1e0fa43ce8239026e3afc2648ed5097a3b0c397871702e62fa2143ced50f1e08c41f4879d098612f476385a51d861cbc38b85951b5d08e673d838f06b239ac14382390d323b5211cc38f06b21a7411c4287871e0d641f4800128661a6476a869d226e212c092882510ba242436082a70e2e0a1c1c48ec305f20fbc0dd8e9b176e0bac753469989923afc351832d2376104a144ce9f1cd60a24735803f025a0e3c1ac82a70d32010420c8ba7009e019c75785f9051a2ea69f2882a8d330e3c153814d050208fc11883e91caa06fc15f81a717510a2674f803f025a0e3c1ac82a70d3207a406a8159279e1fe474d8823024a0be414487db8b5e0cb234cc14d07ce0f941a5835101b21b741ed4239865a4f94427421387ce0fa49618ea91cd6084c76a83470d560d1473d83411d463a9c7a2801900421a6474d8239071e0f9c1f583e505f20fbc6a98c3f076a1b746b442399cf63a8c75386991d3608c411c82190fb63a8c73d838f047e08c41f583e5174e0be41f78bd1099a070a5d3c1a3034e024472a47db81aa3b2a34cc03f07ce0f947598ecf0c6e0fbc20d88871102200c47d815927c61952109cea9258639ac109941b1cf600fc1f383e90682049c9f08ebf0d364fd436091551d9e221c894880302b2055c12586991d45084e76785cb1d663a6c9f08ebf0d360e3c31d8213001e50ac73d83431d4e1d7c3618909106a0be416642138b963acc74d863b27c23afc34d82131cf60d0c753875f0d86243447d912e84274f8475f869b226224443618757029a172c7598e9b0676174413f838f050208fc1f3823107d60f943af875d1d4e3b1c1098ea307b60a9c17c80cf0fb6010472a81bf057e069c5d347db871e3acc74d82f9007e100413a8031009e4a7405287db10914fd68988910a7e3069c20c52c3a86e3aa28e8c41b22c74594328516181220afa7a2c1271e891a6635c93e106560f9c1f483e506fe0e146c881cd09ce155c0fe880f10c20e649c786990d8544c64429154a2531a6c8b14ecb871e0fac1f282f907de336a759c3e707d6502a74bc7150d8124be31d892e9cbb027c29984489bcb1f548b04dc78be631e6342861891c312ec399438f871e3b2c76788e10c7618e4a1a48e19d2e31e41f483eb00ca0a8c2e291d111c239ac01d8e7b28363a7c01e8ea91d9e01d472e85db0012001c9e888f710421a74a1c4c7991c2474472a80351cd523ce2369125226244a2470c8f31d9e4744000838f1d2e4fd41f387a104861e3c1f28ecb1d5e50cc75488e108b63a6c2418eb90d123acc9f882eb0cfa11b40708ea71b8e37941d88c7891e73b3c8e88003071e3a5c9fa83e907d64ef403282a505463b2c75785ef25863aa422d8eb91d6618e42369421088e226447952c39d2e4ef4767838f1d9619fc2ed83e907d6019415185ef054a186447a888508254a7622e8eb2a3a33b3c1c7929d23a20a949618e9727ea3b2c7578ea908b63ae47598639285150862ed9160a53b0e3c3d0878f07d60f947658e6b1d9e176c94e8e9b0c760bc4345867f19c6344c3288317280f508447f529d871e3b2c33f91d1054a0e3c7658e9727ea3abca038eb30c72176c2f9929ca853176c2f9867d253b186494e8650a8431fc4a0451d187ce0fac74b83e9053a170c14d801f05d24b0c74d804f071e3b2c9fa8eaf1d524ef44708e551d961e84121878f046250a408d868b23a1238622d8eb91d663b3c31c846d014a23848988446a3a30fac1f282b723a14b0e208838f1d2e0fa41f59441277a019415282a328423b2c2f792c30835511e18d83231abd511618d832317a1510e65a831719395106208838f1d2e4fd4a108ecb1d5e39542f982b712364b0e43f87d50c3219fc767438f9d2e0fa41f591dd0c020af415282a3009e0e3c72a8ea31cf64b0c0d3942b00fa1f948a68156a87f06ac0ab543d825e055aa1dc68f0c550e3e1c786b91d2e0fa41f586010546013c8ee82a5057a08fc3c782310f3a3954751943b1d52134c0e3872f1d861c5c0d68c08a877) (ReplayFast.packedGroup 6 0x1e3430686890b1616347a18f330cfa165471f44418e1e03ac22f8f4b08b63cb42628f3f0a6602f4210845b08ea3cb2075c0eb1cfe132438784408fa322bc24f453f89da4f0a220c441017913be10780ab05d64bca220c79b0c1a1e343998ec50f3e1e342c5858f0b22183434484410e323854711933f09da3cca220c79f0f1a1834344858f1e023c1c77f84ed0cfa384a075cead01d611048dd84ef025e3b02277c5df083111060758ead0bbe10640938153025e04b477841538b1e163435484b481d73a6407580651d5a1c3c05e85df007e106c43f87d50b1e16340a986a9096a006476281a31e8a025415293ca82a71c3c76280bd02a613b476041538b16163c708858f0a261b5c70a40eb8e1e03ac76281ab0352396a075c14d0e1e08cc12081c1017a3ab42ef803f0836221c3f4880310fa162c2c7858d0b2230046018bff180a26443f0881d01d604bc79f86d726c103ae212840302a603ac3e88251039e11042778e63056e5042277c58109de13b4727914b0a7d20762c6858f0d524ddc25a47e1829a163c2c685570ab613840a986a9024e12d2387c70f09a23ab2387c70f1da51e163d8937c8e1f1c3c15a8ea48e1f177c0c384d51cfe00fc20d8de510fd1c263cf878d0b1616448f38c6e8d7b103c8d183508cab00dca0640bd8b1e164405e463f8e0e18f60d1852e8c2b04bca1f45b58b16163c0a691f10a5d16ce2c5858f27c9165e41187e0830f163c2c881868ac702ac17244759e6a11d479045378fd2224a27ac5911e863ccc7958f1f0cfa11b470444738fa645f2004c0091909030e0889408800f39fc7698007253a3b3474e84731d92030c75684c71d8213d4762853709ba3b6229bc5db0e261a6c4978239087513d6766929d1d3a11cc76480c309a63ab2061c1ed1db200f431d809d0bb6449c20d887d110e22bc3f9834701863a842ae865509923b02239d29d1d3a18ec2ed84591d5a00f420d888111f64fb475e443fa5c6474a21dc75d0d7907b6200892f22ca105a008c2f9104d0026721855b1c8d001e0088e7f03da3b3401a84c31da6001c7958e61254a3c7c4798f32800f13642ed803d0012001c7868edb0c72456447b88210d36136c78c442d88da44c2203cdb90636354a0f6ced31cfe0044766840709b2136c79881ed1e31101e76680111cfe136426784070bb616b42d986391e1a3cb433f84170e26185443f4407802239fc26c8ecd0bb6130c2168f2b1e1a101c33f9163082d10b63cd86b90f1a004473f84cf0e5613643cf868b1d9a130c20281ed0bb63c4476d8f130d361c4c8ac867f11ee2b4441041ed8cfe3afa0c4d2a51d61061e2fa85f3017b3a6421d8eb0802302ec766858f046608ec2c0859127fe10b47488e891c96085c74a8405013e17740088e85007a106c43e888710fe208c44487e90fe61f54274850b103a10fc22485b50c7a18fc0c48e8708764a947408e5300a602f415887d123a601f414681870e121c5438787850361062674a8e911d0a177401e841b10fa222404f80bb046608ec10b850b087e112431f863d0b6a16c422284050b1e163423981ed1c1e177401e841b10fa10940c487d083db125c27341898312177401e841b1106234c4818e4b0b1e16042c68e8d081e468c741813303da1b9436041ed89ee230445e881711d207b42cb8562887f20742ee803d0836220c481887d0fa61014725858f0b02163429985371d1a103c8d18e8304f21a749e087090e1e208431e843f11d622fc44d84f509ee0174215489b8b16163c2c88e2d0ab631da40ec58f0b2217d42f98e8108763a1a008ce951d9a1e342c5879b00223a3c39587130fbb1f74639855b1c451f762c68e1c8023177425c8e8d0d361f7474385f300211f762c78591086617bc008c0110c723a4a23ac58d0b2211b4702442da7fe10b49fa87dd103a134c263878d0f361cac23a858d1e7e14cc70e481d885a4ffc9fa87dd098e3b34269881d0bba1c4c79f869b1d9a229472085f5113522962f9889b802218e47a6481d8b1616347a78f470a6638642c7858d0a1a383a406ce6711ea3d3a3eececd1e6220343ee87151df920363c6879b0e591f7623a84d31e5911d62c5858f0b1a38747118e1526c2156c0b68c728217229423a40bd807a07b408580bc8f0b20343c240118a66101472e889b0fba22d440e801109413b6e2c785910bea17cc76d843b1e153b7e0b9852e9ccf1c543898f049c83163c2c88edf08763c8247ac7191e1112662c7858d1d9d10b679793ff013e3b347a9842d27ea3b347a985dd0f1a1e6c26384d31e821cac7a58713283610142c5858f0b1a164478a84ed1e4a10ec9528ee11cce09d402982b10c3623bc47a87d10fce1264720807c9e2b163c70a442da8360004002803d006a3c5473384c709a64a947a08f4b1e4a1a6c276842ca837163c2c885f50be63b8421d8f24a7ff4ffc73f46158faa18529ffc4dd27eb02ec23347d98fb210529f3c58b0b1e068c9f2c6d70a5d4f8e2c5858f255b38442438e12a263017c2fc842a91a31a6c8989152919b095c3d8859910d7328c38f46a180b21f42009c69d1006179420088d5025a1b0c360824b039e1a84197832d0aba15041da8183119a234442a886b102e4dec00992aca7c3162c2c7858d0a224ffa9c0c18504ae143c3d5922b0b314dde0938418a587014c3e852a58b1e)))) (q (q (ReplayFast.packedGroup 6 0x376c7108c710abe461aa15c071053d3dce7b082ab1ee550a67b782a92025508671385131c414e9607c93a4a76f1ecc12a93b6a8370fcc143871ea81b01bc27f8438a1ff43f433f90fea8130ee41e78d031a8a157c3308598a7ff0d142f653f782223e7a9fac5131a794f463738183232d4f0684982ab20254b167bb92bd8226421a8d4cf9b021a3daa8d1c7b104ae144c2ce40ed802a03b20f6c1ed1a41456628985111a61427e5e48d3f0a1e34ca811c8a31239080e10180e29a7734ec18a8321162d3a365da8315174934ee581831b190d0c1669d8683060934ee84f8685210930ee12e92c48d03390458f43058cfe420a0f6c305075e16ec3c5879927a20ee41e783cd245e46349aa822b045a08bc13493f127824fd42f385e903da0af41b886810d0640dc34c9297234630ec1bf8adb06362ed261dccd706362c6234cc01725791a0682090190d3219d4171868120460be45da4699a7664212340d1a305c60dfc34c902283db0afc8ac8e8d0d0640dc5de86810d061e4c7b5901f2352421c0d681a720fe3f4426784bd210215443ae81ed1a7635049be8c3a9d1b349458f8cff185a3a3468f53f5858e0b040328091008a1b7c2f653f1991e4f4e1908b1e9d1b1cfc74653d1a3424fc49e893d2a7c7148c98d53d3a3424f049f182bf1a46342418c837927a633729f8d3c127ca4f8a9f6c34322b94f9669183851a114f8e8208683206d4ede9bd93b707e54f4e1478ceca7971b7c9e553d19c822ef40478b1ea79710742f653c386f22eda9e0c78b0f321b54313872c912320ac448917ca6ef09549bb53af86fe0e1c64452e3a5c62c7a9d2c0ab060d48ae915859ca71f2eec1918adaa7174e2c18c831f190d4e2e646831519b54dde28992c4a30f483c8c388cea58b1ee496288cea6cf342418c8cdca6c33454997c32316551d063a091e0a5c70c6c66e51a396560c6c67251638af61dba7b2cf6506360c6458e4f6599b60c8c58b43058f16468c18283f90f264b8c6898f6507de40fc2f3877122c6410a7b2c78b07f2344c826902f0bce3d9464a86271a860e145e3931982e60d527b2d02f0f160fe4689879905660e041c18f65178e350c9e98354a5c71e2c1fc879326324cbc2f3877125c6349299fc19f051e0dc2971c5e70ebe4b8c821532f8d06420a98ec28f24ed4c663419046818b1b9c38f40c18ee23492001c0c500060302978c06723bd413e8278b1d063e2c0a8d0cd09063e323a827c321064632325d9d1a112352416651859c86d307641d44305a3461e4c3c5904f120a1dc41fc909f20820fbc18286272082428468b8d150ec20d5438b909b099e4252182d1a3209e241482090a107de1e2c1fc87930ee21e7c3cc8d131a2e32343b08355069a0acc18a82a721363dd466d901917660cc41b48cfd076a30ac1048201060924162f3909e91bb03d4183468791ba241434351a3a3464bc2983c31719c54bc63c583f9209e4104971c3ef1a114af600f8090a56f1a1469052678b5a4f4292cc067086d48ce39f9318a3e3044459451e78cea396a754c03d1d52106a8d1c67f1a4146660968474a3170c7468951638ebe35128acc30305c5212e3c9878b1095452e18a8d20a263177c9f842cf880a0b3a893d3b125e13ede8e693a49eb7095c9974e978bba3a5a21dc5e10875228624488a09ea709449c54177845a05da5d9d3bd17653d467838946933709444cd44218a1a10825c1c5f517053d2e01e841a9e8314ac9df4f3787c64fda36cc57b0db124b63d8892c9d230af47484e4f8336393a6f2c7031bc93cbe1da938e9e53094495b4f2584d64662790c57124cd105e2008416909309dc424421f87ca087a467c7b9119d3c6607b918a9e2b08ac11b81209e0f0c4c4e34ef193f60c444e34ee78bbe246a770d36f056a3dca166c09d0c760b3276dc5e508350b8694b82e09d2b113c07d847e9d271c0c98e4e918bce1c9c9004e8f8bf617f43d14e8d8abe48ca1b1c6e706c53a2605580a722711c2e38587669d0f38645b784891c093a160ed85509d0709942d04e818f321e4c35b91fe9cef115c2304e6780de10d2731c235045a085a730c02103324eba72ec64308ad396e30184369ca701ac1234e4f852a0dc2721ce431c97044c0888f5a9c873dfc0868fb69c830c8c6844e3f8bea0a2a70ac59101ee091a6f2d367033e12ec283499b8ab616624ccc9991336175a56bc24f04b2095456b4c858e0e4de2384c50d0e1131de33685d69807159c2258ad1a6061694115822f0aa61e4c899499181d2122c32d8476925309c43e685a291eb02ac17348f384ce24a49c8858d260d23063e3919c917f03dc452c26d24b1226e36b8730909b1e7c3c6868e903b09440fd47e184a207f2387c24f25791c263d8935e89eb3cc494e8ee688eb1a7419644418b16163470c8c6d0abe387a210c7b104ae21349c440eb846608ec306870f01d610842208e77000e053426b82170c1a001c7a581f10c1a1c2479a444181d6135c76480bd084203ac22084ed0aae163c119823b08ea31ac26e821688eb13b42c5858f0b1a383c2ad8e10888303ac2628ec0884303ac26280bd08be110422d879f0f1a163c2c8860d0d12108479b8f411e5e3d4433e846d09da38ba210c4750f3e1e3430686890842163c2c884f509da14cc70193e31e5111d62c7858d08ea13b470744758f3e) (ReplayFast.packedGroup 6 0x1414280819d086d1096257842519e2427c0f686812936390284fcd0906ee33b2720c4f904ae1ed433786730f261e2c6768183245605346848a051876175c1d786c9069e0ce467f83b3018134e6207840b0a0133c68d081ed0f320a3c1b6837104fe08f46784425884a12bc3da91a10cd619cc0f68ced293218ac6918d33a536215a67cd42327b1109612b87b5095e4684152866f0ce619d40f686590f320a3c6848a05140234649f294991c82348c1ee93770bae1a54a3d84251a3533c619a8331239a00ac94b453984fe103c35a85d6895f19d451084af0a72347c3c5919d0f6a2ef46788cf38a1e346a678d1a11322160c8c782490b3a235c676878b07f219641e783b91a36349467f86ef277114e668f84af0cea468451089910f16467432c85830f6a14e46998bc91a5a427c67c818504ae0f84377859d11b6235c45e88e709ee125c6789355165533c62c187930cb203a445087df087a14f40e585551a7114e61fe87b5095e19d48d08a2113221e2c8ce85390b061e4c32c8bbf176e2b6c5e083e103161b9c12d80e90a1a167445088db11ae10f445e88e70fbe13dc29e81cb092e15545e145398f6a12bc33a91a1144226443c5919d22b2095c2ce88db12320fe48c6822b29d2095c2ce88df0b061e4c32c8cef19e22c6421086e51142125c21e855519e614e447583df077233a24c8d2fd051e241a257c675234228843c5919d0cde19cc0f68799267e26449a7918f049208b4117826307f251dc68f87b5095d51de21b801f052251da257c5830a0e1424285840f0b3a280468c8bbd19da2c7c61688d70bae0f840c180e9095e1f7c0e78d1c9323348c33a89911443347c2438d189323347c510879923424cfc3c5919d0cea2ef49aa85130f5e095c2ce88db11ae246444f899129d30dfc970c85726ba4b840624991963226446774a219442347aa73c3cf07f1288627582f723420a94a2987af0f324cfc3c5919d177a215c6764a1d92f625fc2eb4a09943a28842eb4a07940e28242eb54e5866a0dbaa71c0410129537e364872ca2bf1bbc0c587930f3222f442a94de8fcb0cd49454425a986236c48c88d70a26160c372842526be1c7c47387e50bba1d648af536f8f161e64a7151a18cd634849b791a0a9c71b24397536f87fa4dba9a8c40f08162844280850f141513e613e827b11b9109612b94c311b622f440485130dca061427c93510362109401b807aa9c3448428354df89ee4c4c24b832b0d6d4dbe335936ea9b712948e153f18772322a9b7d3f11a4125264a489470bad3b8677082b326dd5366595831719c952fea5f8b269a17536466e41ed9a1607b433594c729b553762ab855f0ab230ac68780d703b6085aa6dc1ed268e323aa6cc317163d535e0818246a9ab094457a42cf859e0bfa685d4b51a1552e6a5c8c16a96f52dc64c54d399ce32641888d16902b20540fd54d18e7e0e5aa67c57d08d14b7696e93aaa6ef0e149bb5275a4ea14baa66c4b90a11532e1db8c349a17342c9a381ec9a1707b43358d0b2993323ca63cd0928b70c4466e4d0ba8b6342a93ac4a3108548b693a922c856f0adc15490169a17342c58f54bb99b60e149bb83af07660edc66c8c2503b20ea41958331292a335a685c1ed0cd652ec66e83171a11337e685831719bd2ed65da8317177552fe688831719c152ee0f694bb0c4a19ac2dc878b0f320fe48c682c7058208b403282a306de0d14a5f54c5a986351c7948c38a987144ca60c7b10b3952fea1b85eca83b5074a5f8b1d06222c5aa5fcb03283b507418e831319b552f6198915ca977323c58f81ed0cd60c4c66e52c9879a4b22a5ccaef06263092a5bcb2d0626339aa5ac78b233952ce0c18809123206cc15b80c4a5374a6c9ae54b1a3361662a57c34106a152b6033847ea957060c3d7935d26ca1a14405891d018952a62b3859ea94f08ac2a854a58f321e2c3964db1870a0ddc6d854a39a8a30dca50c55f076e461aa4fc5730b3d527614782c0a937347ca4cc48726ce19d468c549783064a7aa4ac18306c549463dc9251119d524e3d88856a9231b9427c545f90de233a42bc25710ad4e2e3da859c90af4dec28988569ecb3d945949307a60e344a671d45f2716344c1888ce2a91f4d9c690548d97762ed418c8bc6a9170d4419b83daa913034c88f54878a263772a42c6e706fe1c7a343c7b50d0e1672a41c145048d385607b80a9015a3854a06847ea903128c297547f86323382a3ec4eb0a5d51ee0cf8370a8f31484399547787724a5aa3ac065058151ce0108090a47b15cc91e54719a160c8c590546f86060afaa36d22f276551ae2a98b608feb1fd408a4e9f8bf23a7aa34c6811a41519e6758323163145668ac909ea8cb093c1db8920a8c746846905461919621c2932c57d24c9517e9c58c94a8bb09bc090545b8f164d52474c73d11d1089611281faa3170f7c0e6873f27a134ee69d8c9516520c4c671504fa09e32548c58b28a8b310dc07e8306a3cf50ac03891e6a8af0ee417354559c8a305471ec50f1c79514e2fc805f11220a2aa28c52f096e1422a27cddb1b4a0ddc603544d83ba4452a25c39d06a151262ab8468a883437486a867f21a550fe1c38bf8a87301b41504f6185660a9c7b0524584aa4912101c0a904050ef647a83bd013150de0228090a86b018c28454339c4e301c71085131c52)) (q (ReplayFast.packedGroup 6 0x289423b94e5045a08f40cb81230242032488a49e98a2607b445e94a1185922f628987b104ae1e4c3cc89fb13fa30ac8ff855f066a1b342cc84f70d6e236c6868497117a4e224e5d4a31a2525fe9dc945e92fb07641e1936c92f7468468649798f261e2c8b1489f847a048a42bc8db0b3119863c593550841059606b857d023e048478a8165042e010c9c9453b847a048223bca23144a175a210c421163d109612b94c319464b82210c0c10cc225e44bd94bf04ae5074152873903da1964983866919be03a424494c311b6235c48c889f08ee108467c885725c20c5c6754421818225eca5f82570e724c1c3348cdf0912530c46b87b10cb2144c450843d01d2160c0f687930f324d44212838519b627f41f191ff29ca05f411a819f0fbe343421084970a762872212c79926a203044bd94bf04ae1ce4983866919be1224a6188db10aa144c3d881ed0f26109418b8c3b13da52ec67383af23fe539419a86cb02fa0d3c0a6922a884b1e649a882572986236c48c879313fa47fca728335033e34342108709092e10924bdcbb515b525e6a6c8d1490af095ca6188db0a261ec44f689e919ae47fc42b875928a524ee42a89fb13fa33ac8ff81830eb20d8c686832b09ed198639c80c103da1e2c49d8d43143e286c5958bc91a7e19a412d8d2d091246341fc8263075e30e49ec83cf1a0a351c33094c492771ce406081ed0f1619643cc893b1a7a2c9c6708a0f14222f14334825307c647fc6948589231a0fe41168263186a4f641e78d011a8207343d3873f29ca33d40c186e7071124ee39c80c103da1e2c3cc87b1231a0fe4124822d04c60ebc49d8bc715b625ec4bf897912fa2e6433491ff27b20f3c5df8bc117722f2c24486610b3924ee3c583f9075e463413182490f62160c39c80c103da1e64289893b16522c5c577866907c64f641e78b2116362cb407781cd0e7e157c2cc913d11ae060c9778b189277144c3c583f9075e4634131822d04921ec439c80c103da284c33489cb06fe24ec61389ef13e633bc9ec83cf091233a450b8cfa92771ec42898a130cce19a433283af0f324d441b78f0707720cd450391ff09120ffc49d89ab13f2285e33094c293971ce43d8878b07f2463412482630a26284c334822d03da1e644e58a17135626a461791ff0912530c46d891925c253946134a178e721ec43c583f9231a09241318513142619a41168583018207b450b8f0707720f3c6838ce71a5e33ec1ef81cd01ce12240c191cf29853c1e3cc935106de0f3c19a8a2523fd285e39c87b10f160fe48c6824904c6144c50983af045a03040f6855f0b32236c46b88091232218450b93d91e0e060c970811326c93c1e4f98f06a5c3144c3d892e09e0f33a44f78660942f1e649a8836f06563cbc1dc89f9066a47fa4e5c7390f621e2c1fc918d0492098c2898a13045a03040f6879929723c1c4e5938f29ca47fa509c3af1426285ca048c369783142c2868bc127c71294282538f83da030469d93d90e721e4c3c58f0713964e3c8ff94b70d9a0f3c3b853d98f160ee49b6822b07f54e3e28987b104ae157c2cc88db27b2322c1da938ea7b30c4ca598cd6a71f271464589c90cc1272e4f6831313953c1e78389e8a6db19943c983a9075609fc19c82e5005647fa9a2c2a3057d468637293b89d0b149c36b9394909f1e4c1e19345267e085239cce852341053e28982570b061b9c0c183e10f5e157c2cc88db11ae202442a93b911ce06c41b1937b0e72053c01b832f00a601ec3f3884ea6cf335c18c8cea9d0b1e2c9aa8e84a6c307641e1833107514d7e2be821ca6a309ec13f836ca67f19142b152fd8f261e2c2bd8772844b092c2cc88db11b22024408822503614b8e79783b5039a4c8a947c5fb0c55468606093669e4b1b5c3974e8581824b8a63bc67118ed390628f94da9a8b146c7204d3586720ea2687cc37076e3512060c0c10cd63482340c6c9272909c6138918e81830304340878b250d2c8e2548e8492934f8c92c8f248d03030491786808eb324648af86b926bd01ce14880728a7b0a3c4a444f78f261e6425286cd0d6d12be207840b1416210c4fa40c18182347a212c6b90d6d030625791a1084a030434080f509f22ef4947808f140a0324069911d0a56478a060c425095e030429e936d09ed14f6257949a89ef07b4339866f09ee14f43da8d0904ba4e2c46d88d71646348c48c83dd0b061e4c3c586590dce0de44738c3b0e3a0ebc35c875922be1dc469a4b238f3246845de931d19d9252619a836c8a7b13e450285d689ef468433786730cea07b43cc936128e24e3c4a4931d28ce13dc2868d0d06462c8a27bc6e7090e1ed427b832304ba0de4591938b11b624648af86b90e3913de1f084870f6a160c3c98659163a343412d80e91142062c9c5843d11b6235c45e88e70fbe13dc0e5853d092e28762aa8d0e81831094257866f0ce619d40f6879901824bf427c8a1d0a16390297ec50b0cde19cc0f68799271e536c4a440c1895e526c25784250f6a160c8d087930f1619643cc8d09177a348c1ee825d263a4e2c67688db11ae1b9c1bc891911ce1c7461d86b90eb20ebc0604a1d943a45662eb8195081e102c2844425a2b233cc212529b8f161e64a6f494992920c8c4fd89fd0bad4566257866f0ce619d40f68799084a142c9a8868109f2175c720c4a519e3) (q (ReplayFast.packedGroup 6 0xbd41e083d7075e0bc41648f07011e2bbc60a8bb51cc230cc5dc8dfd1ba23924a1083f125ed2ee678380c118ae0bc404782f5078250145dc8e8188ca118c69884cb1ff519de59486770c0a0b02619caef182a3a046198bb9982a2bbc5dc94869d035084740522b8a262a5a8d0c27f028a445271ec43908fd38ee3d983f29a0331846db83b51bf5315e06c80c0986738ac63994a11bb930461d98c5697e751545f98c1118252fce28985111c7529565f98c3314aa3404608c50d182130ce5f98aef1c7a30525f9cc3314aa34042868bf306322f5a52ac5130a222952619caef182a143c61950e3a1ca19fc871515f81ee11fa740ce811bf9445e3d9941a9b630c6412a824f17352f9e6d88c1517ce0de45fc4db19b624f6a885c06d143143fe25385049ff743fc342868322153c1e5ff80c09a2f345c6ed8e27070a301a740caef176a52847244e6184ba094412b8b9e9a2f342c68b837f06ee3772722ce4f232537c632282e89bdb069c7fd4dad84de1a4a6d0ce9319f935162f3928e9a6317a49474d2f802e49f208dc26101aa046a686c603086530566868c149a5319141774d179b2a0c646a54bb5976a3192686cbfb06322f72685cbef06322f4a683c0711cb534066098bf706322f6267ed36326f133ee0c281831b4133be1eb86cb23f133a669c94e099bf25f4297489f845a227a4bec7990a1225f420791fe878f0bc417a83c705d1336e3f3884499472fdc1258c60990b09f41784c8397723772619cd83063237c256dcadb1bb1295652a8d7e98632a9454c850d15212b6e56d8e20985f1ecc3db8e26985731c4614c3191881309e2868d6c97ff036408f4bc18a1a37525dfcd750632389a5dcc3191ae92ed6625831919052ca63d087930f3e1e2c747928f0b7619da591c6e71b592c862f18838962f1e4c3cc85d10d6e12b40184a198f421e4c3cf878b14312bbe7228df90632362256dc3191ae1295671d83191bd928963d0879f144702a40538246943f01240714a1d80d610da50dc64505c928668f582a2917b447445e8030942f08ac96d43c586620f14509c23506dd28463338669023e49643cc91ff1cc225f49c9822d0241283e1308f15042d27de28989f6941715b42a64a078a260e14a50453b845a14ea4fed117275520f6140832b107913de33386690f3214444ad895909ee2db24fcc4f71ad927de33386690f32142c6428cf115322a5c4fac4a523fd20f617f883d07291d062c18741133521663cc94e506de4d448ff832b12e6254c797855f10b127ce2ad81cf227927c603a81b293df157ca588f5293d3007c07e9296935309440e6938b228a0e524c7c48717fd25f6252850892f70dfc1c28d9892f30f0c1b4c33906d120162b78b22829f053ca55442586fe109239cc98f06fe29520f6c27d04f609fc99541d98f32393c8ae819f1cb614e428440c183da076439c8805018123a603a81ae900b18a4333866525361d665028a010bad0306060878b26aa23a2060c0c112f63372330c7930f320cd435b84bd06a107ae2fd862e83b3348c0ec878b03d611de135923c83d711dc0ec81ed0e7226a43ac866104ce023c4be811f2446039411e80f301e207ac0e08a0f142205c23acc1ed03b21ce43cc89a908ee27a4133808f023e488c072823d01e603c44f78d1f03d7272c3cc86650cce25e46848d1b04ba0f743d88583140a280467691ff06f2062c3ac887311b6201406b88cf241e07ac61649efa6a206fc26784d302e2103423049e988ee19824e5c6670cd21e6472081950a3e34e428391ff004610da4d4c47711d125fe0b981c492fb023c0c991e292f72c7c1898c8e92f3347c5028a010a1a175c7208d1a9277342c68448e98182532239cc7391a4122f60af81be90af09ec15f484f84b612242ce4477a96a07660ec84770f164a1c330cd090182342a27bcd4523fd11de91781d9977a348c1b181d888430ce496843638dba25e20ecc6610e7203040f686590f32076469e8d11141e28446a086650cd21ecc1c2825523fe34a42c4836312fa34041d983f310de4ee437386e519ea34c40cf94e486c716246888255070a1ecc6a08ce10f26196461a83b707e621cc43b886f10aa20ec2108cf503061b9c1b18f3727720cac0e581cf1a0234dc1d682e5016e12a42aa442181de1e4c32c8799066a53941b6817d046a0a0479b82ff039a0b241d68d0083b31984210873903da1e4c12b851303b20e14a118d131a2e22f4130817926c225ea0ecc661084211dc27b826113d20304130817903b207b439c88570f62160c32c88e913e627d442789f891d31ec42c189f113ee213e37383b312fd07660ec884e90af144c3d882571a26345c49d94dd10ad13de23b85130cc21ce40f689cb1a4a144c3d885830cb227bc1ee94a1184e26ac4d481830dce47fc27b832b06720d8c9198c2889ef26a44d591ff0d9a196427b8e81186212a48af88e9186527be28987b104ae30ac49d855f10ad11de33084210e7211dc4f78d250f324d443c9936102f2098428987b104ae160c0f6865912f627cc207840b13f2210c1d98a0b119e1b949dc886e93e709840b2497b8f62160c32c89fb13fa537467e91ff0b320cd446b84f712f527be1308a15143205924f4ca23144a05920cdc36f06da066c14f44778a2619842108739018207b43cc89cb0cca199c4f494d31446) (ReplayFast.packedGroup 6 0x202c48b496d81360c5c4b691c713f125b618b838504a635dc6a58b5f188113de04d8ae31ac225b4312814f0bf6183404d80c10f3213dc9a88d810cc31e2c3cc94e5045a198434944f78cca1e4c4fa836913e213dc5ad49f18f261e2c1eb92b289ef09549b184f716ee2d0c5af8af690170a0448e82bf101627c24fac025150227dc15f496d8cd2199431280c10bf6026c3c9879916ce2bac4b78b3d16f625b41ee825523fe0da42c480ef19de2bfc5cb83b70f5a289456e87df10de0fcc4fa8ade95bb05f40c194e5169528960e781cd1acd212e1eb884a92f705341aa46618d9a19824abc3d51a520da20a7c5fb01361e640a78e4f12f627dc4ab8a250c4a19940ec852f19fa37e468b80c10f260e145ce8a7906d1255e04d8799029e393c4fb897b0bf62894312866503b22b7457180c101361e4c1c28b9d12ae0da256ec0c101361e4c575896f06d22e72512c09b0f32053c0608a2f13e927de020809093eb4d4406789f492f7053c4bd852f13ee07662fd86250cca19a40ec49f7829e25ec297915d06621e640cf93510182026c5178b290cda502c17783d504e628944fac0df1c8925ee04d8d83265627d481d414f813627dc2858b2f17262b740a7897b070a4c1a0a7cbe1029d2cbe29785fb0c4a19a459782bf0d32010492c8091004a008c9024b2f8cd209ec683910b19bd053e2fd860d013603041528b931702053c3154a4996822cbc5a4414f8f261e2c32c80e10db2053a4fbc09b1b064d844fa903b1bf24a5c5f78379062e2f324fac6690c4a17ec3cc910f19fa27dc69c8cf1149227d29b0c09b1b064cac56fd36115be4d8e1c2837f16814d865b38aeb06ee2d2a995c62501362dd481d89f7221d4c1e1bf8b411a930c6c6a4529b849e528488b86e7168d0a1e3d98e3b050e4a6a542d2dd23fd2926542831714914bde4b2896723fd4b7651b831714f12bc63d987af16c9053e56e8af125ba2d9457a8b41029e2da26a7c3171a9d2cbe18c8b2ea5bb37bc18c94a115f90da61ea836905dd37be59f831917290da613e940b06d2175a6f6cbd31b630c5c5f749f98cd21e6451b8a3313f136064ad91fe9acf2d5c2108b889ac32f845edc09b17b52bc65998b3b15e22cbc59f8db116bf1b9c1db9116966f35845af8b369703359c5c04d619ac20c6c18b8dee9acf359c19192dc9ac335841918d80970337b45c64b5f96be0c645c0510f8bf6026c6c18625238a37f488792f71bb20c5c6b852f7a5ee0c5c4e58bc0a5ef272c613510f8cd21e6467e8d39221e33c2970cbf7062e2f62887c99313e937f65718b710a1a272c5b64df99bba363618b8d749b0f362418b8df897f72fec18b8bdc9b072f6c5f0d44717c1359e6fb83171b0d2f6e5b98b5b06322cd25c9cb9317b637f418b8d8c97b7443c6b34b939b062e4a56ecbdb288a2b8418c8adca5bb0c6c6b152db84ba535294dc71f018a2d163728b4497b72fe4574831717b53dfe2b684b509c93c1e5718c0706362f4a68bcd1715c537b659c831916c5360e8878b669aff143c6c14d458a2614446bf4b7f83462dfa641cf7f1bda433a5cec0c1173a068c67e852f013635141e582c70182189468b8959190535165ce81a319fa14bc04d8d45058d38f66b8831716e135163c583f901820bbc13e86251906345e7b78d0b822641fa641c79316ea2d6c57b8b7112b60e14a5091ff19de2dda496c3350d6d1a16342892c973b0b1c5ce80c10f421e4c3cf878b1d1e2ca417a82f1078250146f8801f015e38f25cec0c1173a0f2c0d18cfd0a5e026c81d8d0b19060e146af831b16b52e765ce82c69a172dcc5f0cd73062e376a5cec0c105de02ac6f8878b1a8a068c67e852f07f2068c81d834d0662345a508cb8f172e157c57f409b8182026c06ac0d50fde09f44bec3d505d91fbe06a82610afa05941f8c40908d1026e1f892891e0e0fc4060879901360364346853b057a0dc204dcf07010a0fc43348e5b011e0414060878b1432284494d93550582189406c8c850a760bd41788cdf12fa0ebc1e082c91a1650146f88cfd0492118c232809b0aae135c25f84d906a20cac6048b9d17c207341ca8869102607f40fd803b017e1fbc8a68157025e42225cecb9f06f22e725f0cbeb06f22f82968c73906f2261a94dcf07010a0fc43348e5b011e030406c868d190a14ec3128cdf12fa33f481d4a89849e445a210c3c1084128463c5935514222a2494bc37f070a3652544c0c11e0e0fc450880d9190a2a24346523d8f4e37ea544c0850cd2396c04786250a7627dc66f903a94233c1c1f880c1142237741bb8da694c32a241bb8a60942303645089233881a10242314a1181b2369c6ee8e2303061ee43468c850116023c03a862505ea28441d78cfd24894816890897c931f263c6024e818abe4b72724c7a10f3e0504a4143f18f164d540608c5707e237461ea82f49a171e843cf8df117724812619c1e1289919de17886450ced305613780f702410fc61f88c5701820bc417a83c11be203c4a2e4be78f6e0fca5dcc0b31be12ed693d82fe87e3030462b8c851e0e023c3cc82f105ea19141e08df1005603c41f88bb517ce19dc090822d06e2539415e93cb18ed2ed61f88c5701820bd41eb83af1e0e023ca194aefa5de21ba1f8cf07011e0fc45778c5701820bc417a83c1280a3a02577cadb0a26342a1f8c0c118ae))))) (q (q (q (ReplayFast.packedGroup 6 0x218c41f88ed05fe1b9c1409277168d06360158dd10f2606342ab855f0ab24c3457c418d8f1646746e892db0e7e1eb41ee86690cce0bc432282f5075e32140d186590f3206349a3868d08ca175c4e58dfd0c1a15b43f2828724622bdc743870d0e81063639f87ad0b064b6c094c59b11ae236447193b9121e21e43b3870d119d016e3d683dd1a2e2bfc4298b3d14222d5c2c192db25560734077873f10d2219c430886311be204c79b883f124a23b42cc881d02520bfc3b385f706c213c402d8697031a1bc2194c78b018a467404d86590f322c041948b9116d22cfc5be8b5904a207342c183dd01de1f5c43788cf06f22d3493b883d25151f5e32c8799107621843ef82ff072a0a041ae9277169919de0a780c105e2191417a83c105d200ac5dc940505920ebc3308dd1190a1e2c062919d01361e4c5c98b8115e22d2496d898b0e7e19dc4c689f519be2d845b28af50736156c6b388690d061f5a33bc14f0cee03024faca1313ea31da509c78b233a1e643f28e4114262d0459b86e706f21834286911693eb1074231498d8ada154a4c5cb3116a9031606080c5029e3742062c14f0182198406249838912374a330c3d705e9031606280c1029e0bd41e08bdb268e3214333866505e237c401586610bad26067d5810d1ef51986060809b029e2f6c33282f105d2007c34c82bf0cc22862435c27d05d9214e5bd8d7b062e379a194ca85172d0316060878b084203120ecc05f051905fe2448d6a818b05fc06292e102fe03145408bdb0cd234cc4fa8d490182026c0a78d870cca19643cc8253065236dc6308de307be073439f858927a234a472781d9058e34bc048432984a634cc1ee8385062e311c6ab8d79076e073439f8589124221dc437822903064bbc6a640c58182053c5ed89f502fe361c33486790f6239840628bdf06520c5c5f88b9f17d626344c5848925750ca65cd898113062f3c5ea855f257212242cd40c59cc227d43d880c1029e2f6c0bf8d870cd219e42898a83065203141bf88530d1a07663cc8e4f17b619940a7809b018234bc0ec80911739214e6278a2d1b0103165ed86791cc228ac28986690cb2031434686690c1a076443540c587c6144c3d88583018a31546278c5d0e7e1b9c8f0884e818b144c3d88d8111b6235c48c8a2d10a603146da860d09122cba516ca5314a24ae46c84a2b987e28ac5168d851aa50ca62c186690cb21e646f48dbd18ce35a40748489109e0f7c0e68f5b11ae37cc41d87df03060ca4a3d828117692a0e2898385062e2a1ca508c3d18860ecc5414a87989a35746be83b1150712249bb4a819bf60c5c6c543299b3a0c5c6a8417f93ea2f6c334809b0cb21e646c7817f16c62b9c59c8b9115f62d4c5bc8ad7070a2bcc6a781cd0e7e16240778aef124105fe6c789f501822f6c334814f0136398457187b10cf20a942898b771ac22a0457a8b3306522d745a78d810abe0f8c42080ef039a1cfc46b913d024a48c4430885302fe11d47974a818a260e148c3855708ca292ea0282f093eb2f6c33c809b1a2e39844fa8bfb15ba2a143d5855f1b1e291c5408598948f2a0c18b8a4b148e4ae46ad4a8395062a1c95c8dba9b1f03040a78d869b1b4bbc46b4d8787820bd26c2d2b91b031e9c289916696632cc45a74d67a556218449293ab0aae1574a354d6195e62bd41da8b4e90a7214c430937b05f24aaa4fec9fd2555292611685a29427284c524414f97b6053c3464bdf97be0c5c5fe4d4f9a922d8c5bc8b91168e2d4c12a85890dce0ecc9dc886f1c7535263d9923c9a6703a40738d789a53365c18b8d4c9a2f361c5c74d0799d233f2677c5531b09337e5b081cf15e92bce1d983b715e52f8629181c297b703045ed878b08422f825edc78b018210845ed4c4ba1a61c4c86b4bcda19e440438a90fc96bf0f041d54b4b85920bfa5a4cdef16d12d0616382c100ca2862509ca130646353a597c7b11a652ca6724803095bb319418b8c4a8feb1fd42cd4a859b1e0c5c7004a819b1a521a435cdd91ba637543d886e510d6213a509cd491b31216650e8508829f03043c5814f08430f2c1fc436982d647a20a7c14f0182026c3cc8d610c4a19941b492770fca064c9a8928b10160af48ff940b05de0f541eb8343038a06fc285824904d64b743cc935123fe4bdc4b789430f6221621b4c14f06d21e2c23b43699ac2053c0d180c10f262a041b483d70dba47e21b4c0c11ac2189450983691bba19a43c986591bbe1e9c96e8dd91b2a29d46e98583109e0f8437391ff11ae239c9dc873d1b6610846eb43699426358431280c10f260da467783d705de09f45424369829e1e2c23b836892db408c38d43698bf6053c6b086251426363418b81a3018218346bb92dd06d231044b68a818a16443a4b6c259076e25b46a54a1381362d6c6b08625029e030404d879313ea284c67783d705de09f46c04a138c4a068c060809b0f1611dc3068dfd16ee284c0708af694270edc94d8379168527d604d8b7493e30f04a57495798c60c6c61f480b8f261e641e084f78662284c1d443698f26255a0a7c14f0f32358431284f706d24d443308a8486d313dc6b086650c4a053c06085fb0c1a026c3c989f506d227c44058dec944b0ce41a549f9876e25b63738379222d202e6fc878b12da202c285949e901750541298d951bbe1b9c0c187a70e3e) (ReplayFast.packedGroup 6 0x35a612e92509acf0fa437c87a29ac71b843cc83651abb0a041864d5180e235426add39f0b41356613585a087b30f643bb4d578c4618742eb4d53a2220a8a6a8c60b086d353e37f85069a9b103c25392169a930e8c9934d338b8616ec3184d2f839a4c8c9554d29803e03e4150913a8d5b1ac435687a2943b477c2ff8a1d00e244ea68bc60105411a9e45588808d4b1a9c35287a29a1b058c0ba92169a071f0c39a4d01876e207266fcf051e06091a65bc6f50de6175a651c7c7235d0d1e0c9826b0df2484c0e18347272932865f49149174d326e37c931c98bb06142889490960b1ed412d848d0b3902061f489271d4501fe37b850680030204000807e87e32c146508b11062e32da0b4cc5d04ca15e40b58217240e05a4651821d1cc60f3464d945d06d20fc4046904e87e30fc466f904e99df3a3c3154cdf810e4b3c2e485c10c563aca668cc5f0c65332630082be993709942bc8c5d046e498a582cc9b06460c645824c9b99360c6c58541d7a5ca0c3433a8d0c82d31f1429685a282bb05a40ae83eb242e091c0eb92a299534ec4018921700ca0c32652c27b061d01ce043807299470f540b5821c9903021c633c5d10ba64ea40184c61881a10242304c5f857e18043154c5da40e035c07092a128d131665008a050061313e2e28a1c989b024c03080670905312621c806b2265311e0338092988b1b742bd877698871e4c3c3868e987f05349054c3d8c3e18948ca40eb81d63b3261bc26b0a5a307e3e2869282b71f0c348415582b600140aa4bfb8bfe18ba5f8c5fb28592f7e1d98c1897b70f2c8da4bd5816e50149b88030979f306c65d83b519511c2e3858d0097730c0c5944bb58f6a1eac6ff4aff9996334c2ae8c1e85af0b5c57f4baf8df64f8a5d1c7c129cd2e7637e94e48a7b1bf429e4b9b86fe5252402c74b100925e63a6897897031bec7204b7d8e0651ea5bdc60b2855042e2c4810a814309e40504b79a62a4c420c0c18303012d86033943496bf00fc75f4add95ba2d7c1be83831b29181630291e696bf369c1ba8ddc96bb14ec9df4b59a21a0dc4020853a96a714242974b4d8f6216625a4d165082523e645488f896830abc80a4b3f8032008404a4b3d80ce025259cc5fb0bd218ba59bc01b00460252599c48715392cc60338e5a965f33446648511175d290e5218b2f1ae60c446ed4b2f862a0c7c6af4b2980ca2982591c2350aa111ce239887c95ff07845af4af38c0a0a72578c2d116bd2bbe8bc90d895bb32d4662837919492b5e65a8cc5070a2eb2510ca211a412af66468ba5070a325a551d0411eea0ab480c4a879912324c5d2935d192d263e4c78c06814b0294a0047d78fae344a542c05f233d2a0e13e82ee95034474901499f933e2af42878aca856f0adc7b94a618c0a0a7a529c03922fd29464818a478d361b0a521cc9d196a0c646614a41998a33042868cbe90cf219c0c64a2d998a33042898bac94573f540d3903a943309fc5944a1381b21982508c03f22fd27d62f181c893271b748b1495793263422386c70d12ad27c667c8bba93970ddc62849a39c4e0de46d24993985a0ec467f498d99f24f0c5e4498ba99a14ba4abce61194521e612a83850dca445a3ebc7d7186d1ce69f28bbc82ff1ce40bf481d839e156c40e47e59bb21f946ed4867954648ac4c948538dca2c8a425c50719f91ce696883850e7120f66d284871b3d205612a81ae8fcb121c6e947e18da21cb23ebc3b11a051df63be839a8ed30324a4447419a3e144c5de470d9cc209541278ba28e171c2c1d983b718b11c2e6e783b119011bc606c84628d2f129c29745f78e7e07342fb46778f26077472483ac8bef20543b444f181b25172203c2d107820bba1cbc3d70f261e2c3b8884b0d9647321b0cf29228a4aaa17fc0d905e906362858d0682ff29844d1414f93e20d52094c3c10681031604682c6813739048ac405b818a053c06087a10f3e1e2c17a82f1078219141748bb9015e016c13582470326442c15f81b70d25016e0a780c105e2191417a83c105d22ee4a0282c9075e19840628dd10f16467404d86590f32016c0c6812902fe19e433484f10f4e0d841ef873f072e31846998d631bc64aac2c4886710c620fc47682ff0dce0a0493b8d28872f1e9c334878b233a1e4c2c1839711ae101c2ab855f0ab2154c62f440784b6260c2cd43978e7e1e9c32c879910c24ee495583970dce0cac9458c4e86c31e2c8ce8db282ff2e044ab855f080e4aac0e6886911be204c79481110fc104a63c580c5233a026c3c9865907ba0c5c12c83230f5a0d8433484f10252311c6ab8d7925561cfc2c4886110c621bc49288ed1c761c343b385570aba33ba094c66904b21e4c32c8d550bee05fc09445f78aae157c2ac930d188904a639f85830f5a04a2278cd1715ba4cdc5238f2886c30c8c18b8b81148629046248d5906534ae495581cd0abe3ca4143c8690222204c3f0418d8f1603148ce8ddf062e35da02dc14f01820bc416482f507820ebc33080c51ba21e2c8ce809b0cb219dc334832900b62bd45b18b3316ce2d3c12892ab0abe160c3d583e30e7e21a4430886311be2494476870b0b31016e060814f1ba2031433082f5075e0f0417882c90cee19a4194864505d250143c5919d0346026c32c879907ba1eb402d8b510e7e063457d8b3916f24aac2c480ef10ce)) (q (ReplayFast.packedGroup 6 0x2cbe9b48b2e8e931f043a44dcf84fa019c20580411b9d0dce37c83729acb359415a92509acb405c1539250818700f40614b3b8b964592491c92316760c4c1888b6496772cec18e8d64a4cf0f2c9cc5263814e44ca92ac69d065d48ae205827b0c1648ac88d5251a0160aac81f4f7f9efe13a2926c66b00b52c1e5858379160d48f617a80ab05dd18669338618a4572e742eb45a98b52106a905c26926ae4e62902c0f5061947e607b8dfca3cf065437b85250a09478e064853aa3c31f142908daca38f096ca604d598a5235628cfc193287145e6060868aa2cf323c58f8077177910fe21f8ee6a2cb0b545f15163835a50428acc053055a4fba8a4c2f7059945163118cb6a22f17142de862aa2230a848ee80692271443e4008154a2170a3c18651018df249da87ec183283e2e6a0fec1cd076a07f2869c6690862120a65dc017008249f25b4cb69162a0c8c65d4b69863e0c845b450238b1e4b2a7b9c5c50b7a18c27a4c0e11ba10a1e2af8f29039a0a1c7974f3d87720fe279bc6af06813c8e3e4868e9e3b03d42784f0587820bb2781c69b025e4f5276bc1df0956153a1cfc39f0681365e0218d969da30f840c188169d6b1f1c1fc4eab8f960fe2741c4891e5134d63a68d3487a70f4c6c24e7d87960fda735caf323ba1a422bfc57f07b1362e09b8d8a9cd318a43464e578c42189c2eb4e418b92170431549f1931a27c271cc383287d38de2e185bb0c55075688e81d5048d329613e8ca49c673a4c5bd8b7c9c631be41b74e2f86660daa707d2cf042937be8ff868a9bd7149c3984de38f861a3a4c6c3ed13193786393924c9b93095412c8ae69b7b09142c582330b2204849d94dab82421a3c9d94d919cd6055a542c2751509356e2c78591085d31ee05f916b020a4ed2607c46d09da380a606c69b09412b460ef814a8f9b2dec0808d508eff157c12892308ef708b48c6456b8dee14022b4c6d30d8e175a23dc3490385043e1289254809f043c027442f8bfe10ca111c5a104561314568404f885e16242c28e050f9a088c23d822b04d615a456884a3009d15a62b387cc88f71f342b385a0844710bc2c487cd0ad631a2027c7cd0ad2169c217804f0d721dfc2c482230ef6161c6f08e33181a0edc2b2859f1b7a1f241c2847b1c5d15ae2b58e828ad31efc2b4859e95a315443c3859e83c7078c7344a938082378a522c25f0381207e97c87668f9b3644217cad1085e15b4981447b8d061d9471d442f8b0a160c70c85850b0e383c28d804f0dbe2b442c28a930f1234e423d878b0ae6356c2d0844d045e10bc2eb47838ae6124613785a088f72b446f787bf0f8a013c24886b90d5611ec3e6850b0a361e243c1858504461dec2c38e391bd638dc522881f0b0e16146f58c7b181d124623d8e31092131ee1bc928b1b5529162c28587075e0edc1d98c7b148a3722718cad11bde013c35487891cad37be6f7847b809e1aa4568878b0f0e112c23e847b226537ce720848295a337cc2b68ad09be739f46f74ad18b062b4473e8df295a338c422584a315a13a8e22593009c6338c473ec5731cfa146c2cf4e7d98061242607c5850b0e37ac1c28c0e9cdb112c2304e498bfe4faa217c671085e120a027c10f009e3924a54810f009e392473687890aca4cc411685a09cdb16242c38e031c92300c0274e6983be00c2724c5890b0639247034a0b88a2282a724c04f1c92128c7184e618f1619a4397928e9c93013c225804f0ada2b4223dc23708f61552027cdef0b0e16147078e49021e013c72bc505045a395a724c10f0f12527a027cdef021e013c73085730b3e16843c4878b045a103c2c485850b0e383c7028a93094a141c899842f1c91399637b93949cc3043c1178e578ae61682724c44d0bad390611e85089c63161c2c18e109bf711f423f879325d52b462a6854f0f264bfa0f2c1e52521043e08785850b06386408785890b06381c6fd8ad11c6244cc23e823709f615b42a74e319bf62b443c984a314152b462c385831c22043e2b9851b092237ec568851b021d38b63a5874f0bad37f633491329bf7161c2c48dfb0896380c6fd844b0a3636426fdc4910a3637ba6fcc0f7090537ce2c28e189be34a3c31585ff090537be2c285831c3137b63cc84790a1137a62fe86fb0bad379e3de868e9b7b16242c385831c6238b46cec7c50b3d22ae455888c91a7231448545619152225a027c41d009e3aaa248c5850b0e383a087c5890b0e380a027ced7009e234c2b08e5710fe22a443e88890b12160c7688d9d0922043c736845d1d69234e2ec891b1cad158644188d31b7a39a42b08e649b7b17640898de6809f3b5c76885d90b12161c6f6804f00ce104c43e88830fa622bc46984291bd2158478e8f23098636f26f6c5d91bda21f42094ded915e37a47688ded0bb236f40218091034606ec209888311a6231c2c385830a2e15847a484c31e7936f676885890b0639f48aa887f115236f26f6c1050bb2379a6f4c5850b0e1a6c24d4de78b12160c24886a7082515862c285830ac1378e05680309b9f02ac01845618eba15826dec683091d36d605380ad226536762c485850c72110a456c07b0fd222b26ccc8c70a2d365e09f80309b23160c2c48e069b1f1f242cf4d8b8d460cb26c2c7c107f135f604191e2889318e42244d7b8bea014c43e942710464cb26bcc52500fd) (q (ReplayFast.packedGroup 6 0x1d40de915d0a0a0cac2a285410a323e4415d811110662dbc5a88b7710da074c93445198bb2146482d90611f2a1c5c0888b57172e2e2439f928125da534228cc41b110e220c43f88030fe6231c45485191bfe3e7c7ea80bf001e055a28cc51909261c5c0888fa68a83176483f90871fa2415c842903722aa1c5c4418881120623ec36085b10ca10a1e18f8b310d1e00a418f891f068e340c33c82f700ce0a1c04b809529c604140218045064a210442288af110a00cc3e48a2d0d1a48042f385d909d6150427d841b1f9641849fe90588a83416c84a84171f3d0a1e18f87bd0f9200a448f87cd24820b241a3911b033e23cc598928327624a94033840b0c22024c020851f2662141424b82f5075e0a1c6578cd319961cfc0e9839b10d221b42a090f315fd0a1e033840b00520c7c59893b1123e1f341a3911b11e6490430880930082182c17a819f0a3e0b5404d933105924a0c6a8868d075e011402187bd0bce44cc274843d0aae15f41a8832b198e278446b8b0d19560a1c60e49e190c22324a688c19122632b248fc029063e0d1c03391770c0a483421b823d012e181c48f851f0a09247e18f8029068e48340338605045e08f404b8093008613ec0e145ed863a3762292d33928c90d1e97291771d8d0c7e18f85ed0c6617fc9f5802925e245dc91d9303020220dc5fd85c1068e16eca5e82e6868f019c205801726a61844623431f805217b4978883722ee48ec2ff93eb0c6645741998dcf065652f417a8dd10cc20ebc1e5891f012e14948f38347092e0c7c82689e513c22c446588ccf18422bd466a431f906e0b2418f8b95171a20dc1648a7d063a2bf45aa855f0e7e0734955886910da497c2a08b8694fb2d9453e8a7f1b72318c57ad2b9050d0c7e18f832116d22d3c57a920b16c5247e2f68bfb00524bc441b9177247617fc9f5863322ba0ccc6e782f507960ebc3308dd1297a0b242e081012606019c205861123c248ac48f831f1bb2377c62d920b1b65247e48f8c711c52301c6e08ddb25564ce4921491f8e1a304c6fb8e471b9a31fc1c0891ea457330c6608cab183a331c905c9fd1cb71a0c1b045ed805217b404b80f503ae019c302911b033e354441b8095008a538c8ae94bd24164c3a2f6c02900ce102c2f69177020220dc13d92e50c16446c8cf88f30c224a2c0498041008a396c827920b85aa48ac9ff82f49cb700a42f6917725ca446c479851f241517b601485ed00ce10dc6a88e5b0b86181418480f901ea496c93394572731496e661904d996a0c8c586500d8032005c10281e68c230fac1338089225a02cc97c928a8c0b45dc72d830c8bdb3594972911b033e23cc30885051aa2403403394e3012a011401488370c0a182c3e6913308d213042f68baf23ed18461828d6525ca1474308503f866238c2308d00d012e00a41fe8e271aca3544806809700ce538c60a8095008a04142358e21209a38e481f861120623e447a586a78d4e124a826cd5100ce025402192e52236067c0148837180e376c690937705aa0ebc91586df06a940366b292e50a3e4032666cccd16e60c746ed500d9aca4b9488d819f11e600a46a888370c0a1f349528067081614148268093201a010c8b4504d87d6099c0448247028e02cc654500d9aca4b9488d819f11e614140148d51106e182c13d80670126413c020804505aa026c2f684c108d1361e82682ab2019333618f832116b522fe18a8b34805300a404b88bf1a76307e9d6941c917f019c01480930082361c01480670126010402282f103ab50142314029917e0754033802929c62fe61e582f493c7528460e48bf917e323a479c6070e064faa45fc9e316f63592014c02919ba4c1c45f81d5a5a2290a014d2d1148600a418a92d11a4222fc9834029a60e03dc968808904ce278c60f8b7b254a019c205812124b610e42e4860317f244cc014826701ee048406c818f0b92099c07b81210176022497b83e511e6075422e930514824d543d29385075e0c14666525ba60e4b445bd93230f12496c9aa92f6a4b7099c92d4ccd9842333c9be8ccca6470654133930701ee048404492a500ce102c99183e514462d640a389d900614c8e133930701ee04849688b7b01b24bda988c48719794c1e763851f04ce06549df52d193c61a325acc51f2385278e60f8b7b254a019c20586330bfe4bc46998b3127d618c407b91f90b82179c34787890f1e1f243de87cb13c6538c08c8a93225a04e40a2835093c703dc090826104ce02544f18b59124e531c96853038c0e1bdc9f5454b8a96139a60fcc1f19774d3c5214c1f8f861a3c598c6691661278e6c38cba93ab09bc60f49cd93c6273418c89d496f315b45bc52f7a5ee338a980c51303060dfc9b240298082009c0148bf8a5ff288ca6b52f9828a00c297bd04f018248125d5cbab06420c7c57052eba30e2c3a6ffd3f720fd2e565ca831d1bfd3c161688f04971b2e3418e8df6a5c30f5410e4ae995d22ec296dc7870d6d27f63d5855f13f94b465d28c93191a305c64b8c990a265282965c04108d14ace0a49150a53708bc3c59138a4c715cc2704bf980ce102c0188a9324c52ba6574831d17f12eae56c8bab06462ec25ead40507822f5287fc6f721fd4a5e3cc878b0e654a461e891d4a4a34fd45e35165889a44ca879c25f02ba070a871cd15265e350a80bd0f321c5) (ReplayFast.packedGroup 6 0x1f36270877f2462095c4ba44e18812102c206840f0a1623f449488431a72140c3e689e70f121e4411685a30a9a137c27089bb0dba0d2429189d3207926ee207850b11fa10244fe49998f8a168a494c929081e142c47e89ba925323f42858a6d11fa142c52e8a67157624a453c85cd0b8e16fc2e889990812103c4dc84df09c2278456086dd06920e1456183b7205d299e47e850b13c226542888aa494bb29c454848fd94ba2a4447e8a7114cd23f652e85731862142c47e4a7f88161034243915f151d29f63dc87ad159d29c6287899494d71cfc39e8a6894cf15cc54c49a188161034243848d1341298e17a82f107760ba24c2c32306360bcc53c89851182293252ec50b13ce1f342b989951532144c55248a3914649aa528c3751ad123f6204840f0dae23f2527c7bb0da21dc2517c6d72631279e205840f1059277e153901286db1be41b6489588da3d2c44a8ba691fb05cc27246a194a223f2051c0a30d410fbe1d783ee93a70fec0bf49bb881205cc27047eb8f5627ca1f7c3ef273229e2308d2dd12b516a62059069081a41d483f846d13a62bd4308810501b23e7c01e809f017e1fac3f98889110e16a42234611881641a4206907520fe11b44e98af50c22257c4dd8679212a178c31c865111ee23fc4448885224a106a4ddc40b20d2103483a907f08da2acc4dd8aaf0b4e0c8c53c461188161034308884108fa11fc3c5822f145e0f2c1fd49d38812416a4d2c40920b63dbc2068d0b12b62bd44e99075013e26924e9c0d91f3d270e3d589ee934f0c7418982f3146d269601e80bf0fe6221c20a49a1951e457c4ad499d8bca20e203ecbb300f9265e3c887870e5d07662fc81d893131e443b8484587da4b72420c40b081a150a176c0d905d9205e3358f228a4720bc42289c285e70bcc1fe8a7885e729e41798523102e4b244da481792b6205c9ad89bf10820c844d348418c2226dc245922f137a10944e087c7084226aa40bd35b12ea499c4d5452385e629e44ad85230c22102c207880f1086264440b8841137e279c55f8ca3079a46bc03b818515a646d43d28511070e2b344dd929e90830c849ad89a6902f00ac2e6866b1d560aec9a483b9045e2102291ca7905e6148c407d35b135d148e53c899105e6256c2918975134e09a49a48321137d148e9ad8a7885e729e4630895b0aae29fc5028523101e4ac4308840b081e2f6c1798ab714e2298c56780e907be073442182bb09122b0c56a87b51eb50bce30882f314b2264415d89dd06422aca179c81717b60f2c1798a5d13220aec4ef42f3849a1224794836111b20b2440882f3130f02ec0fe4817a562293c4c882bb13a5203e2918a052562256c12685570c22103420783e103060f2c5ed8817101e299c535858901d2122479488d70fbe072c0e78a690aaa1e1c210480f83060f8412685570c2207341da880f155e1eac4c3913d020e27ba4c3c5130a1e2ad453e8aa8901f07340c183e1049a162407487df0452203c43481fd255602ec16482ec902f0f2c1268ab714e22b3c2c480e9039a3b4447191ad1d562b52291ca0512b6184429180e924ce265a291c6110a462814958895b049a155c40b9267134a261c4c4873f076a07341e58bdb05760fe44ce89a10f1236348d648178c22148c9588817039a499c4c445238816103c2c185870b122abc4cb8aa90a4620b240bc611102e238c9338997134a2f6c741899c902f0f84126881702fa062c2e885bf0b9a171c205840f24ce2664284878908412bd601780250056007462c4ac9881a103c53281e515292b161dc91b494ff2e8c53c496191d61b9c372894f1086258253ec51d0f9929b6204840f13fb05e427049e5879a0fda422c845159d2786204840f0dae137a4e9c9d3064229b24efc9df06422b324ddc489091a2aca48fc7c7084121d64d78843137121b61da89fc908b156c564484185ce44e2419c22f248120c695c8f28905f20bc2ae855f158920be4de8559137520b60ca85028f9b1bdc69c477985920d82386c3310699184633a840b081a040424245d58816103433484848a8719a423e454183b64c5228cc1010ef10d1e37c836f045a463a193c5b90b8a18746f7431f84ae36042ea8b9a85770f2c7554287a23645da019d44b06a900a60148033191d00a61438d510052446c019930f297a0d1a143c03300520c7c5989177241a4bc49538133963e0c746844033806600a418f891f0f9a446c68180670d1a48e409992cb012504ce598868d068e340c91c924111e64ec4033840b0c22538c2344033850e00a418f891f0f9a4904164911b11e60d1c59893b106ae354494182811a0619e417b806700ea102c2ab8033020a184479191f90d1a475c34792b5122a538c21e860d0f4a0bd41d791190a32150415d870d106620b4417883111be2184487887507e60c9c4208125026636ec62a8beb1b0236da2a0d15d065615041c38383173e2fac5fa8f2f039a1cfc2a145419812372c1c08c651b7637d479781cd0a85146628c854118120e047004541870e0e0c5fe45198e1a0aec418887507e6377a099c73f29a20e6c3b3813308e900ce1438029063e247c3e692410592446c4798d5108d62cc49418281068e340c33c83eb00ce025c04980330082010c02282f522664ad4346860d2402179c28c912d0a92403228cc43d075e068c2ab819f09d6)))) (q (q (ReplayFast.packedGroup 6 0xe041ee840f081a0794205903f06620f140be8235047a0db44ed828f02560b3c53e8523090a257c38483888a47014481f8235066200ac2e6870c871313845558aaf13e626da167c0510df23a12095c18100a21be42e8838101de276c742838d15920144198836d051e0a0481f823502fa1be41e283dd071a138409589731296259c2ac86630a82483c4a188d7078620ec5a583a68257014437c83c514fa0cc41b6828f050240fc11a817d081e10340f2840b108604ac12a83dd071a1a7c55d8a3f127e2b3c331873d0e1226f429181cf076e1f7c40c881b07122494465883f0dd21bac8a182cf12251c2601585cd07860e9c06a82e48d3f014437c83c514fa40fc0be825507ba13844f9869f0b32155c630469f80a20cc41b6828f207e08d40be825509c2236c404869f078216a41a7834d0e4e053447482c68d3f00ac2e682e5074e0f0c4d5418180a217441c08181108a1742077c0ef0ba217561bb8a5681df17441bb838101de01440c0c33106da0a3c4ed40ef8d3e03bc072805100561734205840d01ce03a451c903f06621c7a077c0510d3e1be407281810f8617543e680ef0e1227723e6c0510f86273c384c6290dae1cb20c0c69f01ca014401585cd081610340c0894b207e0cc4384871f846a1214386c793101649ca0c0c181146e1c26077831915651a7e51380e701de253c0c08a588a8313844b987eb0a81197e37c83708c231eac2cc45f1a69e01422e8ca7907723ad4028407d807201f22b7c319146d1506206840f12c607944a9438987c60e22257c7910ee511be1b1868e88132184797832b06a10ffe3cc850880a30a2c02843fb92b612242468a8f10822a821f7c7b113350df69148b4c85fb0f7c1f18a2885171024206857b08c107ee07a910a80a31024207805102e607ec294926283f7014454c828b154e0bf457a837d03f605cc12e87ab09c22a9454883fb0b32236c46b891910c20fbc8c3837914ae0d3c14792e714ca47f4164832b29a10fbe1d783ef06aa1ae4384437d87da05cc1be861087f7155c2af89d313690df601285c704ce023c89a9344869f0f04198834a85fb0144165ca7904d20fdc53c83cb14090ac6047920285172a9c54c828b13b62a94028825f05960ac412e89e514f10b2e1c1837d05e629e490a91af0f1249dc52b42b180a207ec54881af00a21eac0b984e10812103c54a85590b32236c48c87090d720742145c9b5154a2a642e385bf0c62276c270827905e648546b24279870652820fdc51f13cd06be2b785408257161c2c28ab880a301440958a988303102c206915e82ff0e14a3241518646256a095c57318c101464ca8aa700a223f4095817f05e629e4270855f0f5609442cc88d710c207a42c183ff035e2b1c49e8a3d07c607ec0a6815104f229ac53483b51e5e4aac0e687cd0d3a0b2c506818107961f7c9c280e712c509e61dc827914b60c7c195834e84f30ee4198834e83f713842af87ab04a2166446c881111b62024205840f03f629a413c81b12702060c494427987720dfc3868a5a83f70ed490441af89c2157c3d582510b3223644088409081a103c2b684e7262a15340a681cb04561e1c1fd81fa82ff13842af87ab04a2166446c88110812103420794a1070a2b1c0f2856d14de30fc273412b82560ebc3d584e104a2073c4f780bb246504ae4bd84e10abe1eac128859911b220442e885bf0b9a171c680881d05e629e41d7812b149a28249c2896f06360aec569412b89c2157c3d582510b32236c404812b14ae060c1bf81b082571eac2af81cf09c209442cc88d910223404179881d0e7a29e41d7812b02fe07e446d88090816103c1ab8843057609e40c2810d035d09e655f831b13c105fe27082510b32238c2c189ed07c6039c89e8ed1030a12ba095c12b270a3aac4b5412b89c21eac2cc88df0b06102c207938512960f8c32e896080a323f4204840f00a20bf44ba405191fa1024207805105fa2702028c257154e1eac47e85930b061384204840b081a103c0288807101222ec46d91a30b32155c273817910ea20bc0f293150a9a37ec4d882350f2226dc9dc850908de31744dc4051954e23f4204840b081e0144421812b05fa164c27089b9030a4d9403a852f134904ae1c282f314f24d6c095894302fe4e12095c9ad025605fe1e589aa82573aac18d89be80a301441bf880f02fd014612b87ab09c21024207812b09ce155c2cc88db12320144980857d135d04ae270814d02f206c40c189ae80a3095c3d5858309c20ffc204840f10aa014409585f103061b9c5cd948526f606c438e8279025a177415885f500a6053401b915309ce1fe42ab8823024a20842cc8e3f0516235c32f93b88be3102420789af05fb05e40e8c57d09cd04ae34f86bb0e39014642a84e104ae01440d8818314ad014627082570f56160c204840f029a00dc27385570b32235c4718051025605643fc812503a22a540e98a5705171b9c5cd92550e3907461ff840d081e07942b789b1127226bc0e892c326f501464648557006e1384206840f246e2a540f2856f136221d44d793b90e3e2e6c768937b05fa17c4096805105620a2c0ac8801105523f627088fd18c12786205840f144e210c51d48758816103c37286e710e90fee1d783fa8713198c1c449d38a82156450689bb81c24b82494cab91086296a47ec4cd0b51) (ReplayFast.packedGroup 6 0x747074953803a32a24a8c01d259d253e00e8c3c929b007465b494b803a34320aec01d02b9251e00e9292928700746ab4941803a2a0249fc01d14311da600e8768927b00746194939803a391245ec01d117924be00e91a09253007463b4165803a0592491c01d2721244e00e912691fb00749c948f3803a3eda474c01d2325238e00e92a282e300740b848cb803a4612464c01d239905de00e81769177007496f46ed803a1bb244ac01d261521d600e91fe90d700745f14845803a469a420c01d232920fe00e911e9077007488e482f803a448240ec01d222900c600e80308baf00742eb481b803a451c3248568902b1d74329480f86060bc4060480b920645348de4807925e08e421d47f585860f2c4aa47e18ae635623e6ca8d16662a5a050c12d0d3a02822e7c5cf08c50dce13f827b06e5184612886108f5709444e1477b8bc622523acc3c9257d1cae1568d7a80e703f4039471f8bce2fc22dfc7c50b7d1c7628e90fe8e1b03fc869439f828a0e7a384c1911af91bae12e8dc88dd3065c71746d38f722ed234fc04f1d75161600e82f703da485a009c58500251a061f093d08bef0ed42fb466384b61fd2308c7ab1d01174e2e98b16877b0bac1de45f1849636022eac6f30d0117461bb93b68b9f11a42b884568b9b03dc89945c78a26468c2d4c37f0816236a161ca83058515d62ba8a75062207b22bac1ed05ee27321c9cef103d90e4613f827b06d90d7e7a881ec86bb09fc13d91fc86b725dc8fe89d0856f06546bc41ed94660adc0f684f90b8e0d7c24485cf12d107b615b8a33072209fc13d827d09f24ec48a783070f3219643c5879312d2039411b822f03da0eb48c687b5128e255412e8951129a160c1c9835d07ae25c41ad83d512810d6e39f825d07c2160c0e68f290abe235c6b488610fbe0d6c1cc435d87c209fc13d827d216242bc1ae90a887270ebc2ba85cc872328cc1c88a75276209f413d8307045e4d321c8ca330646173c54e435f8b5209ec13e914f15610ade15b8a330b9e2b2c13d827d09f24ec418389650f1608bc191918d14f50d761c8839306ba0d7c8cb45cf84f609f48a745c7856e28cc2d485cf0b8e25922e7c2b7146616a4246848b155917364aa8951076225022e3c48712b916fe2b985270b3d16a6080867519490b0e2e985c10b9e17243ac42b7946613e49d8827b04fa453c183822f0f161a4c01185c104f6006c2938529251e024415b82c313b11676734924c8aeb0384435456f84fe0d422a0c27f0a4705cc1a844e18ae6149c2714485803a099c242808327221bb49694485803a047c91180f30dd909961328575042d103e1258f2f0abe21a497188df03561842206c3d506a9102e37381831012215448c81b117361c740a6937e87e3180415e91ec871300fc2f293d685e719242b142ed8a3a01fa165ce2518de157470c428ba5ca23cc93b41af8f321e2c3954151808a024a095c01d0e9a1d446ab411b8bf22a12077cfaf21c207c47f2405192460fc2017c19f0e065144749402b97562ba2012c01d0d8e1b4c7db401d81de00ac0178025003a31640288a990256046c18c8f1d146d03be0a8812a80a3281402880ef123e29e2077c0ef02a3054408d40ef80a206bc2708593051603bc61d83af05fd0a2e08d89a11531046e205840d0236276c550895b00a21f0c01285c7054248349aa8a79062228da08dcaa107120bb408d89db063a256a08dc38905da0b2c0288025003a0254179865f242a205c07a80ef09c200bc012802b003a316454c811b136a52841458aa685e700740128095113d0bb60288a790f8e0bcc17692150ef6197a176c2ed00a218a455042ed858e014453c82cb004a00749a78090859713842d4852b00a106061e082ec81df281416580ef132a01440c0934f14f2103c5508319146e03d4894440f8596014407789950302023c31482c68597060407780510e0e26544ad82cb07da261496e8aa10f8618a491241818302256c206c9a713b506060c0805113b6295c1ba81ae83030144077899504ce064c7a040ef830203bc4ed83810be229e2077c0ef08172a84734805081df0604028934f14f20ddc0778a57059e15ba1c4c0510dae1be455087c30c521cb20d7d34f14f103be0c08051269e29e41bb81a3004a007404a80ef058206bc1c4949d14be0fee3e192248713014401285c705461be447e872d0f862a820d7c0ef030201449a78a7906ee068c00e8025012a295ca4e856e81df138450285a9034600740128095030201449a78a7906ee01d40778629057a1c9c55083890f6e138412a805114ca295c54c8a7f06da197c2ce81af065605f446d88d71012218440a814d06aa0ebc1eb83990e7e2a9a1c4c18100a24d3c53c8377034600740128095057a281452b865f047a13c217ec7bb0fc106060d180250b7e171c00e809103020bf490a89db07020dec53c83890c5e0ada1c4c0510f864634116865f14ad0bf60c082f30702276a0c0c025003a068c048818105e60ddc52b82cf851e0afa0c0c4e1004a00740d1809101de102c20782fd0302210c532895b146e2a440d7825301ce161c0c287df11ae0b3c54c83fb0b3a1eac96e8ba3154d0b3e27089a50a4e01420e9c5f9025e2a120d7c1d3039a2a540d789b483031754095ca7900a21f1c2108a0481df17441bb8a570302014437c80ef0ba2)) (q (ReplayFast.packedGroup 6 0x247648ead0bbe489c76084c123763b6409a8ea08d83002422e8ec88d1304bc34d88b9115e200c48489e102ad18f67508e7f1d5a06a409a461b80123b2476084c31cfd16066ea850f17dd10a600484bf1d9104d62f2921c8263002476484cd09ae3c4a03cce4d0d3600242c080bd004a01548e5849f0852145c03c8711026204d4074848904b6473c2cd4441a3763bda11dc009099a3b220a9cae715ca143457540259d8213b405e4009804a054c26a863d0012068c2c5858f0d1100960a9863d0012068c2c5858f0a5e054c0128ecd101a05e40a9863d0b161f720a9c0090346054c22091bb06a1054e0a993e70011054e73f80091d4a06ac762400982a600947668ea51d5a08ec76c800913da39bc00381f11d2e443c488423b804a09043c6858b0b1e08cc3cd84dd09a21ccc0e1868882a708ec0128ecd0bbe186c01f8e5902a6104c90f86c082a7009473f863d1d9a03ac26a81531d89186e0128ecd0bbe106c441887f12061f5475286c101d6186c5c184d51d891b0675280251d9a1e342c5879b0b1a1cb476c871513da387471185592225186e75280251d9a177c20d887f0faa221c4018187055e2e0c30d8ec50e2a3b6425d898c847708ec73f858b0c7a163c76f823b1cfe18f403a82410b16163c11981c70d1333f4762463d804a1e343cd940f0e5908ee012878d0f36053431e868904762384396423b829a18f434491bb0466090403a81bf006e009476682450b16163c11d852f19fa3bcc66f812d02ae44c44008f13122213147a7869d1d2d1a26119824100ea06fc012878d0b16163c3cd84411e021cac78884d10e6633f479f463d8466090403a814d037e125c22086d70466090403a81bf004a3b343cf878d0b16163c2978cfd1e9a1a2479a867d180d110601285570f1a162c2c7879b0e5a14bc2714025804a18f425c8ec10d821104012863d09a21e343ca85570ede16342998e1e8883009431e84d10f1a1e542ab876f004a18f42698557046608ec75b845b08811b06360875d1da51b06012863d09a23b6231ecead10a205cc31e802510a213542c5858f0a5e1c1c76c89ed14a6396231ec63d054a3a9442880250376010c76a82a71d3118f6428863d109a27b42f280250b1606ec2c7852f0e0e1b042f2924a909b009426a8ed88c7b009442884d51db20094426858b0b1e17944f68e590072246c8bf88870e0e1fa431e941090a3155c51384e723763ab473f8a051cfe3b648dd8ea122aa21f4092812d10a128167848ee90bca2812428c69d233217948aa885111060dfca094a27944e3ab401f8e7e944f3ab401287270976162c2c78ec11cfe04bc29781a3225d2636760943d1cfd21366ad8eb0893306b41569396805706ac20c4025909a12640158025048a1e7c186878d046646343cd824106e2162c2c78a19144e28a452a82450b1608cc2c88f3527661f9409080d9131928a61208233277d289e12282410b16163c119823b0b22337c67e808f27663bfa50cc78d0f363c924e9c0d71b05126601282450f3e0c343c68233231a290a015c025048a1e7c186878d0466463415f812300a1009601582bd004900ae015878d0f363c94900402b8bce1262012c2410466071c13d879f048a1e342c5858f0f3616448c681230d1e274c9d98eff1e6a06b467e94691b0600ac012872e941b3b2c78f44998aae16f42f484988883085c2204a098c0218ba4e6ce25139a302a502c4131106240c44388030d3a235436181e90eae11020a9d2a51d62177c209887d0fa627f47608153024e132473f917d0b16472420c47d9807e1f624fec4ed22f911ce74c8ed31d623ab47378ec11d8a105c27684728883162c2c682cb0882156c2ac8c7493e716542768e1093df11240078c0c93db1a6c34e89db93b63b024f3c6390c763adc94e8e9c93cb163c2c68eed1d963caa4f0cf450d8127762c7858d1dea3b2c7a140099db23b342ab879f0f2a1e342c5858d0b223af43b786891da64ecc3ae867d01ae00224edd1bb1d41274e122858b0466164409193b31cbd27465808af90ab22bea4dbc9b718e9273e9b5870a939b143c70b49c39dda3bbc2368eea8e573b34075872b1dcd23463ae88d089bf007c049449989d2126426f49c18cd60b4c99a88e88a97151c2a549bfa68e26f643a868e8cdb1e643c586710cda26e62b4872e936f304462d49b58766461a4d8c317063a327a4d7c2c1012d03fe07d80ff02e126ae0d38f0292b304bc24f435f92b207b41898959054a0d7a4acc9d903da256418d8317135e28544d589fa935f07b44ac831705860f2c53a49ad8d720d424d5c02304f6006c9d6916092ef1bdc397435b84fe09ec1ad489d8aba25da144c289113a4fa24a2c4a30a051fd636b835086bf25140f6835f06221fd22cec59d1e45266e41d81c08ae315c40ed899a80df01bc72949a784c2035c2be89a592a2085a4d0c0b70c960b924cdc2612441265612f8d9b0429261607f803092ef073c91b946128c91906320842a92eb17242e08630916f22dc47f41e58ea611740f249738aca146c2d1822d266125c62558030912322440ec496f8c92175a00ec01d17a925ae00e90f2864f00741934969803a4c5a1cbc01d072d259e00e914492cb007459d4963803a365a4b0c01d1cad15a600e856892bf0074549495d803a38b24adc01d1bd1078e00e81e292ab) (q (ReplayFast.packedGroup 6 0x179c3478cee80f309840b2405d84be398c0e14059929a1cba015d02b06b2404a012c46d00aa22b42494013800e01bc21b400b800e191440d4009801e001405f40078b220024764807902621044119800b002602ec01e800725e23b4c73f8eb1098618f43bd91ab1d6e11cc43e929d087e20d48a48e9c802739bc09880130bc63b4a009c6c1001608cc09880091d92004c7668e7f030e130c75b841310fa1f4c01580bd08da109c01284cf1d8900ae0988233082621f43e986c11d6e01e421681888027164403c92f10d820104005823302621e7c00983f1087e0d5c7588eb71cfe186c209846d10fa04944448d8b014a3a8474e813d0156254a009c59100f24bc474c8eb10d8208cc0988eb7082645d4216400b802608ec098802b007e002c20a887d106a1b0494e84970b2201e402c92f108223a742398ed31cde0b3417b843e8027004c76c400b805604bc09880130b2201e402c92f1007e08cc20080091d92162c2c7858d00ba3cc47288f2708da002c20a87d910fa38147018e07151613cc2bd80a30fd6383202ec23b026200ac01f8415110e200c02e8f2d0c2a3bf202ec131007e00ac20a88871006164403c805925e21cac30a8ef9001704c4015803f082a21f445788890fa608cc276846d00162562015c0130b2201e402c92f1026200fc11980091d9202742f191ab10fa1f4c44480c300ba130478f8f2b08da10b431c84471dba003c748842900563c0202ec0c3026200fc04e91ab10fa004c7988f4700ba1102061c131007e08cc04e91ab110e1fcc009843d0d8203ac27a80c31cf103ae360929d026200fc119809d2356221c3f980091d92130477280c31ce9027600980091d923d542608f4280bb04b411980130b2201e402c92f11e4e11b43e98125111210b40058ee300ba0cb2005c5b10b5e002a02ec35707e1004e00981310bca1ae42c5858f0b661a6c913863f1421004e02e89dd0262179401f841b1106240c443880310fa049402c860d084601e403a858b0b1e163434e8135025a0e2423a88d5065e284436183e1104a092c3d38013126a4f843088e3480bb04c42f2803f083621f4444859100f20164978858f0b1a017404e80eb04ee18ec14282ab0d8239c2155c2330b1e16344f280a5138611b450642858262179401f841b1106240c43e8125110e0164306842308021a7409a812d08ea2844361882107c21e9c142801327c2245a075c05d0262179401f841b1106240c443880310fa049400480eb0d3a04d409688d5065e1b0c12586348017111c005842a81d7276c04ec1310bca00fc20d88831206221c401887d115e0164306842300f201d4097869b22a6291c913880b12b22844125875b1269017602e80bb0262104474e929d08c5017609885e5007e106c44088fb110e1fcc2c882330b16027463d4059826200fc76692f5110223ec02c929d0262177c1198e9d1da619f48b540599d6e3b3421182ab1c9a08cc098803f1d9a4bd443f88a91106240c43e88890fa6177c0c38423017a03ac2368ed9085627b4005800d00ba01647538a110d8611143ec86130fd6123a211c42310f604c2214c0091d923d3c2608f3e8847108c2148707093221fc3ea823302623b340c385df18f110a643f87d5026210a4766818723a510a621184290933221c401887d0fa604c401f814d00123b2476c84c11d8226340d184990e5708ec76244998b2201e49788eb10b16163c59789fd057a3a62214c423110e200c098803f00123b2476c84c10e4e3b0476286151d49108e39584291d6204c42f2887d080201e44f68ed313ce108c15e8e9904ea1262211c9ed0262179443e84010b1e164465e8cbf13ae108c410472b90fe1f542148eb1026217941198dc71d99090634d81d284670904119807900123b242c5858f1d8a14bc0dd84cd096e068c73f81310e563b62388d34915b916ce098814d0822125c272423384661c4412085b31d891c4638380091d921e343cd872f099e3a2c39981308d1305cc67e4429a54a01e2120c58f0b1609042148cfc887f019415e92708853142c5144245876e35a2120c50b143108ce12082331e8104c63cf878d0d1e002476482450262117c6de4131848a10fc0988f3b1e723cd42f0868908523cca21fc43f04891a2609882451e761a6c0048ec908be39cc03c92a51e3613b426c8e8b025e00ec344849e8c7b00242678ec8848b1e7c3c6868f1e1e3c5c3418f0f0b2201e49528f0b048a3c342c593b308da1bc469542458d823c3c3cf82450f1a162c11985911b5516d62e285bd0c5d12662fc882082631b5c2c7858b026233f40048ec909b613341208233038510fe00484cb1d9101e60048ec900f239fc26d80791cfe10fc72c8ec51d4a00247648ed913da1c5c26c8a531d5901e621f8e591d8a0024764814d00f2126426091bb0c7a3b6224cce591d4a10fc76281ad00f23ab401b814d1d822634097922709321fe42d580250fa101e672c8037087e3b1475281ad00123b242148ec10c2a1fe43fd87d3115e1f8c462915900f2135c76c443f9cb23a940048ec90b6a10fc0d384cb0e0e3ab43888ecd0e4e1cce76c89ed142110fe2da87071cb239fc21f8ecd0e4e134c76c8ead13da294a2dac0091d9216d42678e7e8e574744760443f9cb23a9415c81870c1a0024764814d000e39bc22f8ead087e1cac38a8ed88e23) (ReplayFast.packedGroup 6 0x207439582e1127a028c417814113ca48142e988c893cb4f3c2b1933f0b861924196852f274e18aa413c105054e0af415292f11fae3f647e68fc31cf61a0c13a805f0bf200447e2827d104e3e2408b80c908b6046440e8fcf027216dc7e9482784fa041415280bb08ca209c05b921b0c960bdc40e82e913c312ac3a9477fa5e212fc22f84cb08b214ec281877e8f7f401434187be91a7234c28a49dd86f22fba4edc79d0f1e1cba4ebc6f719e1270e0488cfd00c6140a02cc56900b126c66d789f0931b0d7c15e85bf0fc24a3c048802112d1062605a80b10311260e4ad8b60926b49dc3c486fd11c2175a48bcadf122e0c8c4d149179ba6122c6ed48d5922e2112153c8d5054e025c3f093b308f601840328899126a260c48bc98d0912245a4c6c9b11bb1260e9d68096926b4ecc04b93ad1089245e5b58cbd062635aa3dfcfef1fba40147fb9007200217e413a87be91ab245c49a845f023225bc24888d513051ab617286ad1a65235623d92f100c6195c0308065113217a44c684dd231e2354671498d8106019403186310c6633f406085fd122a0dc4493903a930724d422f896f092211ec04192f100c6195c4c18cfd1fa9260e23d802300ca018444c891712de4d3c671861d0f861a3c4708799137125be49a845f122e11ec97880630cae0184032889912d725ac65d863292d7020c9d3852f0e520304347493588f601840328899122e4bc4031865701065174090826d126a338c4acc0c11bc51ab61728a1b0b861ab249ac0650a5e33f464789df2075245e23d806100ca226400f80d9114a232c52148e5a312115a465c8cb1b5e1f0c47046578bd20bb432b8631097217f428448e18cca1a3a465cd331b5d0a9e4658fd109a641fc26c84d3092211ec04192f100c6195c67e84dd004601e4082934f054e23563e1872f11071e6434742a7a5e211ec031865719fa17a431785fd0d9e0a9c4418c6b1c2e0edc6ea48cb812e05cc7e848bba1ae43443ae90d4915b18cc4608050913344ec59c830c90a332fc660850f175921366ac8491012d1a7634e9170854f2134978847b00c6195c032885120fe11ec041806525e233f44418e171c2231ac65f855f054e4d3c6ea48839132143c4418c0a91333894441d06509da41f426284bf210e42043ae9084854f35a4153901090a3025c83f8b6d16ee2bdc5868b710abe14345ba88c122022d6c5288b42909b11ec0118079012e05b403187fe908b2cd45ad8311161920d61788465280a1d4c90d400380763a6c00148258f1a1dfa410cfd520d241d408d9088903742143bf811b20c9203632384569017440431885fd24ed1d1e232874708ad1fee84290810ec6411a3f5cb0d091232f23f1cb430912367a3eec98316b51f665bb8e0d09123892144c5e10eba0a223e8c95d0aa51a862f0875d0d4220523dfc639080a178434d917322d904ae1f3812b0149074e20181d28f4709d42db479f8242119407888fd0956115a3cdc189014606dc27145b78bc218e420285330d3623942db8899116a27ba08dc12f080a18e43cd8c0f210e3e6c08d90108f3718e4097840520263e7c84b811b813e00ec34d85e102351e5601d8d9117d1074e34d85e1013e00ec31c81d28f1b41d4839907b201e418c276812f0d364fe44fe477f9fa23f3c7ea8fd3181e3f32385c3e50f96061a0a1c4e30386050c25a82351076114c2a946c3a10207c47cd44859f2240f40f88fc688f70544022809504ce05cc24284d108f60364361447b82a2011424284d10dae18cc9d086af0c02483404a826702e617f4978931b0dba135c2e489a70bf61dfc08b80c908b61a3c41d80311dae1e3c3e5847b014607743ad90490e1642449b994d28eff02543bdc2670d8714ec0e1448582a2011435785c9012a099c24286330d863d023adcd231a36143468f47338abe1564636472b8242117c06484e3027200c20f0c1e103ba00c2242c151008a1abc2e4809502e6269c2fe86010bf617142e18267221a1b0c0e184cb09724d2c133868f0f0e1e3c3de872b01b2121478a8465004e154422b472b86a20d541cf83db01460cdc47e46c3a3c620ea357c045012a17a4279862f0a561f0c35787991e491b0606c853a8d5f13cc2f486ad9bc618ba352c5e90cfa01142c8467d8cd207aa32bcd4f00fe13ca31fc5a10b3e08b49d1463d832e052a30dc22f252918561f481930145057e0af816f0b0916ce13380f5014516466fc8c4c8b1f330c5868cc11bf24c422c6c64b04fa1e243cc85fd129a50ea2c5c95b19d115de8fb846289eb128c50542dd85ba0784957913889e717a431844998f7e15dc2d1448f84d606545f044738b0a0c3a223c06d00d2028a222c1ff014511066d1837f180910ae28987b1290a450498044298166028a213c73f076a1dfa211c3e5068e08cc0b2896e882b051449144018f32181c2e6843680df01bc20081ad03523f1a200cf6303563d72037ca2b1edd001e003806e8713001c97f432f800e25aa196c0070cad0b360038f368557001c677415d800e0572142c007144509de00386ac848f001c352423b800e354a119c0071acd06260039156830f001c7474165800e1aba0a3c007119504e60038146826b001c45d4131800e4692096c00723d503ae00388448187001c8a340bf800e460205ec0070271029600387a28147001c123409d800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a111c47b034a008400f8009029a011426884cb0972119415385c30b8a17f422b910d0ea652ba0e9c0c1061a3c8c7b2405f8a3a14243c487910f321e7434782aa809f074c02f8009009e116c22c85e9008a0694111826524360bc413a4265829a1144402857103b640dc1af82650bae187c9d94275829a08741d786b91402347403c8b1f078633fc1a883cd07b20cac6848d2523061eb412c885c8483122468f4223829a12141118c2d13660bc405b921b0062078c255903723121d4c2a891f7280a1e4c30f9205131a4eca111c08500c2007c111921b08ae0bc41838b1f19ba0c5c18d8d091a421f2c4704223810a008c35c814d08a240dc4f782230946260a111c0870046088c2eb862b09524934271868f0f9214ba111c0850042007c30f85fb2766254c9178d8283a7017c22d81a508f60a9c00f80610b8622646d78c8e80bf40dc0e9804f034a4bc48199035201611b413a85f9207a088c285805e8447410481e903b0b6e12e481c41d3809e069400492f1097e117c0e99033206a41047c8846d174e225c445842d2015074e85290c31f56430486a81d32199027e04f86390bc20902027c1a525e217a4027845b08b2410c26884c50876088c24e82f10d9a1b5c3158d8f1402175c47087890a02126a24ec27d2436192c8fb87530ad24624a02862b046e44ea111c45908b6131402284d125e2170c31085fd0a02088c90d845705e2007c238849b8eb640ea238c4910b61088e26885fb0c3e170c22c845b034a114c1119037276648146d78a208877131422c845b034a11ec00f806111320a9c2e184570ea650141788c8e854f11ec011801f08b2116c2f484f30c5e1f0c34788e11cba21d402c91890a563c5404b41a580ca180415e86ae809f40dc02784d72085013e027800925e20a9c86590bf21463bec86484d1098a431c862859509da017c09789fd112211c444788b5118e127429f85150a2e14d40d290fc854f4bc482184d1206611b481e805f2075002600482a71f8e137482142a7801240dc00482a7057a4bc421d849b207a136422c8fe089373f1c26984c7201640cc81d9039208227f4341888d089323ec40a443b80124bc48198fc709a61364263903b207a18fc81c405f8b2a381c2488a268023032440e40098022131c26e84d909a60a9c15e92f100be126c004906f213a423c7d3901b212e421c850859502221a0c4fe88ab0929002697882a70022134c26c84dd098e017c24d82bd08764244835908b1f424054276869b210204444fe8893111e1fcc45a8009093d10ee978801109a6131c224906920ce1c5c34d906520da1a0c21d823910291126978801109a6136426e84c700be126c2248f9d211241f4846859502221a0c24a88f91029112600884d3089241fc3bf909488931a6c97882a70022134c26c84dd098e017c24d82bd054a1c5c276864108924214403843b203e242490d88af17a1112634d900f1f3241e421d89091222243441188af0fe223ec74f849f08922052320c4ed0d36165428a88c3118a1f4c48589fd0876406224dc45b20f241ec83a907120e641dc831871709da165434d88d30875017e00884c709ba136426982a7057a4bc402f906f213a423c3f1909680bf101424d908120d6422c80a909b08da1a6c13a805f0bf218e42f086408937126c834906d20ca419c38b86830c7217843ae869b087608e4327449b8936423483e90890d0611b438b8e090c52382a24dc49b212a404c13a85f90b6d126e34d85330e2e13b424d88b1115e222c484843b210a10b480c47e3a10e18fe236863e88930c6c0044011889212e47e992f1054e0a9415e844909a2132c25c8fd100223f5c7e68fc31fb63f3c13a85f90b6e3f622d8cd590121004622d80111fda3fd47f8877f1fe500462018fd71f863f6c7e98fd91f1209d402f85f90d361a0c2f0875d022220548b8801111ee23fc7e288af0fe202dc00485b08f7f19e4350477f8d061a822d8c5b10c6e1284298845688931dfc7e8400f911222bc224800f09391dfe502877f06be0a9c15e92f10bd201144f78a1109ae15cc22c93b30f7e187c926868f13861f2c4f9882d126a288c3f18379178128a69178d590b3e02443c487c91c9e245a508c2a7057a1dfc50889ef140a0a947eb8fc31faa3f4c2ca84ed13fa27cc448888f06fe366231fcc0f0b2a18fc7034a11940a1dfc15392f10bd201145088ff509ae4bc47f58fef1fe216544f782bd1446289e91785a10b3e08bc3c587c9061a360a511c9f306be0af497893b31386187c9268915126a28666ec83791b452846153877f25e23fac4f78fef14171c5c4f94a05a5e23f347ea84c50efe0a9c505845b140927ce9a1933713e528369268f22940b3f447ed8fcf13de1c5c5024a0b898a1dfc1538fd11fb63e244f7871702222dd2502c46d1c1527ce2ce8e2293df18a44f6c5bf27651dfe3bf8fd0904f20bc281477f854e021404792f1008a1dfc26884c509ae12444f680d9022e116c08c89ef046a153c4138741144218a469148279fde400c80088271fed27be28186d719fa3fbc761900320023fdc051846d0a6628040f18d2693db1dfc26b84d109221314978853b0a063f5c7e68fd513e63f4a413c46d0a66349a3bfc77f104e3f6a4f3c35104fe24bc40e81410145279608c80c9022e0364042808f057a17a4022827d279e) (ReplayFast.packedGroup 6 0x1194178921b0ea61544a028793240914d60678465016e0bc213ac11b06be027425c84d102520694004814d0bd2011413a81bd0936021c30f803106a2051419d89bf0bae1e3c4b281030f3509d602285e9034a013c08d85b113de027425c92f10952017c297922f0b3a245a04ec1a5001205342f48045013a13142b882750d3216c429a4275813a04a402280d9190a119413a808505e2486c05b897084eb036464280450ae2013c0d2847b08764d4c03085fd128e09d22b8c571011e17ba2b8c11b0936310c04e804f034a17a41af85710876202c385861d15b915c61af811b093613140d28009029a17a430f89350a6b14d41e08354813b046c2b8849b1886027224dc7e12766126c2f7c08308f5027608d857125e204a4004814d09c6027402781a50bd217bc6f389150d1e1e2439292770c7e0d7c36686410c3e175c3278465093a0bc2327c14d0fc226ec3ec80bb08b615343268e8705d60b643278d610cae1564825465793e637641bc8b468c9f193c50c89f28c9f4cdc2448e0318d21f7428683b70f091906094811b0ae21f840d285ef122a18fc1af804508f600844b488d48c7f036490688348bdf04a4004814d09c619ac2f780d9106917be2f4835f0d9a21d22b8c12900120534271811b009e4bc42f480450ae2008c03085ef08b6038406c809713de28a49d9861f0bf2310c92680970c3e2454366863f0bae0b6432645f992ba15322f7c129034a17a423282f1093a486c2fd8753061a50122b8c4a909c6025404880d9190a119417882f5016e486c40e834515a112a603186c1012102762818501047e1e243c887990e420272094d2f1008a12fc22f84cb025220b4281819d095104a60948009034a013c08d84d7097e117c2b984cb08b215c431492f10bde06ac67e808f0f1a17e40978c0f1f2e04443ca45f99416423a2f7c14d0a7d15c60a692f12766126c29d8503080614fe4109094880706ac4c7412988be3214265857309ae046c02781a5008a11ec21d801f0bfa251c201863327661cbc3e381288807013c022847b003e069422f8c850236132c21d85fd128e018444c85fb004215cc30e8915124e248c46a41298106479208dc1a50012053497885e9008a046c22f845b019e03642b885b102521314201847105d60d2a238d08120ca41c483e901f20fe40a4299853f11664fa2201c45f08b601142f480cf01b216c4094834508be116c02285e9019e03642d881290d56131436b86dd01c2116c22f814d08060d0492e87fb210241c483e90470a6607cc63e440381b2038422d845f008a008476b8337028211c44fb850322d2420482389cf20fd04a60a684e3210225ec175908508061ad40a481288b630d7c41f83710a2e16363c48882880742b48089065210e407481485f9080617843ae869c8ae3046c22d845f09a212e42b88289a10a4204838907d203e421c29982888ae3002408d84d1029a0bac1aa44058042052c0c789f682af077c5689189047a23ca04fc4d7097e132c7cd803b210e1e34842901120ca41f4202809e823732140d28009029a17a4022857102ae17bc26b84bf0ae615b4265811b0b1a11ec04b801f0b62232a2c6c2f507960f046e88c8505e20534978861f0c52163431f882d104a206c83e463f8d32024413989c30042018c76181e7014517be0ab84648b1b08dc11e8061015e319c08189650bad055e2b882f50782321417881a5001205342f480450b1a501489d920d1382018429a8157012115c617a83c1190a0bc40d285e90ae217bc22c921b280a3c5407a830d231223222f7c5ef097e11922f7c57102370694004814d25e2119429d84d70996140c412908520ca046c83e457185ea0f2c2b88009029a0bd41e080450bd2069428b853506be0bc422c940502ae025c048806111e61b348438f9b0076421484086c320fa1784468415785e2486c29880b705ea0f04a0281a50012053402281a30b62134411190871f36021c01d8031024e055c3fc88af181a41f22b8c009029a06941af85710b6e16c46c145b7899611922d8c5e9008a0bc4169883b038608ac1178899190223ca2b8c0450bd2069428b835f0012053434c809100420bd41e0857106a20d042e285cb0c5636bc4b4878b08ca132c02c4571808a17a404b809100c20d7c36688f31b0514d626293df06a1145e15380630326024228ac22f112913ce3158cfd0b92162c6a7853b0d3113b602284b90a5e14245b084a98a76024224dc08f0fc24eca242c3cb27090a9e32f83710bfa18aa13ac8a523c909963b18761221109061208d18809f069497885e9009e0a9423d806100c6226432b826508be116c13a84d109720a9c06c896a854f025c3f0852b115a18c49d685ef11aa429486190d121aa435c3d190cc84eb013c152847b004610ec132845f109a4bc40318657034a018444c801f00120534022903b206e09d4153808319fa187465d42a7812e1ffc071427588f6117c42680630012053406c809722d2069423d806111322352132d2f1009e0a9423d80630cae069403088990046007c111903b04ca135c2b9843b054e09d221dc5e909e618bc1ecc7c311c20162153c5c31b5d09960d2804f054a088c81d92f108f6018c32b80611132007c004814d08ca213415385c308ae09942628daf04eb17f43ad861d0e5e1f1c671426589c61d4ca0282f10dae)) (q (ReplayFast.packedGroup 6 0x4d648dc473d8cd60bdc0f683eb0f862534052472b8a163682389c74d0bad0d4e00a83528e23408c37f85d68e03175c41d8c668d87095c57046c18ea2175a357c54524351a763b680a48d0b1c0437e85d682a72dfc0a946578ad206ba327c647014919062b483508c7f107c01845ef8f5e1ec471045df804e06822c0c5811bb1154e34294928a7f45742974517845e08f40af81be89e72df4297443b887613cc87a871721d513ce38a871921d913b629481c2896b1a5c5a9449b82d6265223dc3f707f208bc963447182c623f2224c113164110ee85d90b90e2642d217eca4f0f220bf2201c0a901c50fd61618237045e252c10a43bd83ba028a1a9c02112a5086611b822f04310cfe3c887870e590796055864b23b2079422b42a7848e05941a94289801200a435241e9867e175a075c94d01d5009601b8024839f177c75441a584da04820bbc267024105560db81bd014504a62b494a4818704b415140b992a2028a058c13d0061026e2f18b490ca1013e0e7873d103d00ae03094ac801300ac36b809b025200ac027934f010a188404e8009029a01141a8835504fe269c05883db073a0cdc19c893d11fa00c44b08455017102c62f4857b0f76027e420876e813700240a6809d025200ac027809b0192045c08c845b010a011436b835104fe24bc49f881d02824ea405189610f2e193204dc45f0c4209f49e789e50017002c2b4404f825200ac314809d034a17a4022804f0d32024404d80e3194600841af89d312d227a44bc88c8813704a401589ef25e20114027809100c60bb403080210d321884314809d034a002404f835f029a17a4058846507ca1f1c060809b065a2574406409b80b2172c3238451096a030c271404f86be04a40158629013a069400492f1008a2304295849b009e026c44a822f016303041868f648137027c23280b701620c1c7b2404f8a5623040a6804f274a3d92027c35f054e038a015c129013a013c0d280090bd201140158177077a0fd40aa89f101361f8408d4155a75a3aac9a486990415026e02285e907ea0d7c22d845f0cf205344f88cf90136038c0f482a702aa13443fe9085210e1124840409b9886187c0a693a501564c3402d868f0c9a1e242eb809b0d9a1af414443f586be187c2d889350d310ef60bb802b0252027402781a5011e03249a589f114021ba440e42a790761ffa0c3cb4316ea0de45ad41778bd20694027809d025200ac0bb835f030e1f2c4de802b009e04a40c39349045600240d2809d02ee4eb434c821f25e2172c08d809f2312115c2324187801205340d2804f013a04a4015817706be187c2f48045030e453c335913b12d208dc117823d00c202bc0488895099612e40a582a70b960cfc17342a7a3ee11920c3c1a5009e0274094802b02ee0d7c30f85e9030e24d415383bd19ca0c5c68a43bd9a120de418b8cd6854f2c7458c83791655061e2f480450d3216c44f84177811e4d2c29d89f1028716341b8402b813a013c0d285e90056050c0c381770a760a9c4f8427589ae0d520bbc187028600ac2f4862b0b9234c404e804f034a002497880450a2e245c0bb4187828600ac2f4862b0b9234c4094809d034a00249788045011e126c0bbc09f08ca3d944b4830923b2278490d4143805617a431585c90b8634c4094809d034a00240a6845f0286023c0438275008a02642b188f504be05dc4a8832f12d2086425c839d0809050e01585e90c5617f42e4809d009e069402281430192251c4f841438a2e27c2015c5e90c5617f42e4809d25e20114917802b23aa4e149cc93b30d32038c21d402b834a04a40a1808f07ca17a4315847b030e0fd491785fd0b8600249788045005614ec276850709e60ef409080f11e2a17242e1845908ae1e7c2a843bd829a119426b84bf0a7d00ae0d281290286021404783e50bd218ac23d818707ea100c027922f0bfa172404e800925e2011422f845b022e032440e818d1dae04e4015852f105e1422015c5fd0b92251c0a689a7245e0f943958d25068a4244015937319e9050e1f285e90c5611ec0c383f5245e17242e285c31a6202740d28009029a4bc402293b30bde117c22d83bd0406154c184813101220e240ca818f036e050c25a834508e117be91793b307ca17a4315847b030e0fd42fe85c90b8604a404e92f1008a10ec04385ef0c7e4c6c3ad907e8c7f16dc0db80b1016a028a2f7c895099612e42db84570ae3078c2a8443b808a1a640c6843a88f748bc2f4862b0bfa172404e92f1008a1e1c9aa919d231a4ecc34c818d041610ee276907e88070f942e1809d0af61f046c29355233a46340c3869904161d1a13ac3091ec9088e1188243024104a6094896f0446013c094824108f6020c08292f1004606940048045087617ec2fe910d124e275430e840313be163a111c04f0252090423d8023010606940228223087617f488691e484834d3c9a58632813f117c22c809e844702742f4847b003e069403088990d5a134426584b90446116c1444129813a11ec0d280611132018c004814d012e04a42958c1f0c6504a604b81c304d2507208dc241163d027602781a50bd2011408d809d025211ec00f8275012e16c429581bd0e22126a13ac5e925e2027425c812908f6018c02f8061009e069404188a509e214bc32f91e48253027425c8129034a14d413a80d91e2a) (q (ReplayFast.packedGroup 6 0x27400e80790a76047c2c6868d06e21d5421f925312220b4c37884570ada49220b7c55509861f420a1d351128d027603c80d9003a1a342378142803b01e406c81d50f2a05bc0ea868d0c4a187c49e8079190a0bc400e852f013a496416d853b00bd0b6e2978697094a207416d85d6813b14bc03c82f105ea321415e920d0c4a187c8fc8f1923ee501405b84ff09fa13ec6218f15073a207435b84d50ff1007603c81d505e2321415e920d01160214259809d00f20bc46428c431e2a0072259c08b010a189430f91f91e3247dc05b84390b1a207425987689097142c425493d9cd2075249acda3180a0ddc6ec492f85b60bc20f4c2c303d20eaa48bc145014507560ea80d900f107560ea816e922301e416a925283ab01e40ea82f4803b0074231490b97d24b348b648e58c3a1f0c4b389b883ab1a340ea875580f202743aa87c3227d075603c82f10d1a0fc490681d491ab0b0c47e4897983a331c1db8cb49107461c2ab8a0e90af215c5e783b7076232ca42bcc2317be306a1d3c337074d14967128c6f1bb2149442b47658f5a1d94490485798de4aac6df41d5878207523cac08f02dd07a616c81e907511da641785048e230ec46e246ad90ea220a348c08b103a20bc09c8508850702cc174416f97fe01e61418079011e215c133922301e203cc0b7861a88df0a3c906407988de01e40adc0c11e4501e60ad934b0e7201e219ecd510bfe2df42194143823e14ec21f814280f3056c46a934b067a280403c4611884a33b20adc69102b61842348c629050518463e1869102523acc4e345d18e220292193c7c3064d152e140838f00ca285c22343ad875a2f12249c3b50c210eb65dd8bcb29422e6219ecc2d1a4a347ca508d088507323c0adc2a50506056c1d6833d0c02467c24942a99ec60aa4805449385020e3c1338a1709250eb60ad8ee0872719ac579415b850602240418267054a0cf40ad868d087e34cc68b925301ea225c30a415b854a0cf43ca93bd0506022404187c302b6187421f8d17233e494c2d982330c92225a19ed34b241a531a141c46f01820e4c14182a50d1a174408f889f0192034c69989750b1a0eb4929920d053223d4018833d06dd0eb614183930d1a1744152889f023e3c8c9a588d518861da469988cd0192035c50b860d0d5a23945bd8f19075a0eac2a5802f24ea39da2a5ce9312ae152a472c5d10506227c0a1463d896e133c31e48a591ca175a3b4c2a50bd248e490088d12851174634685d1087e205c03282a507261d541418915119a2354a718469207600a401745d185060a9459b858d0ba2010445245d18b1a0a0c29d837087271f0c141868d0d1e19941c9889f06e62e744a14393854a1f0c3478735166e2ca414186f906e21da429d43118a163a4c469428385064d2c684428388de0a941f685d107260a0c9d088170f92142c7358d650c1a0c44a698ce5184a335c12789f885070a942e8839306ea0a0c4858911241a446c81d8f190a5e1a346998601240234a4a1c85e90b1a514428484612902115a488c31107da0a94a698ce504f23092485c5d111610a0e2e8839312160a0a2e8c2a50ba24834a2d45d18f86340c7354471858611c41aa437587020dd45db4283978a34fc67a85d105020a0c9068ce087270fb4152839300f1243661c83b71a8d1dd63c987749217532c6a0490982c605d401848f9a80e45aa2a5cd230a961b9468d48d58a164e8445848d3977a33cc68f41e187ce0782468c52f0e06262a466c8cd1a2a0e045e448cd87060e1c5dd48bd92a222f2458c7411a45191e6468ba506ee3222094c6650cce04a22a5cd091a462a24616412d871e04b213bc0a504ee152c323473391622fbc1c18c08877b0104a7183bd006111c60ba847085970b2c3998c750ab6387a465ccc71982157c60e41e1812a07840aa45df8bbe028a3bfc0d7023a1dfa463c331251523160228b3c91874a1c2974835833220d23cac66b165114de1078794875b0f6c19883ac885b14dc216402f805e14ba3cac3430f2906369a9818c914b3b5445248bd83c20f6a2a4c4570a9211a245ac0b503c6115a353c0371355158635391aa892716cc91644438926158422148b38a262332458c38707023772452d353128d1d5645280088c8f191c3aa48ad907600c405e81c29157136423248a5a4721a92396c64901491a2e3e18327273a1a2c39688998cca15a215cd09305723dba44bc0b305ce0b940ee866b12a50b8e69482e29127224460489dd17c911be3de846e912350c41bb83851b4d208608c8820911f1a141b7488d80523a4c1f8488b896e11a22b3c5671255222623184690ace486a349c7c904d61a4a441c64d0bad217605982e6909b12b435b4835894e140a416c61b251920965ec8d451b111ab62b185bb0d59208608b80bd1039207e06980c912811d362f289f521411b061d6874d0d8105be0b788bc90371e643c5872e900f015c09c47ff8e0624e23a8c74d0ea225823fed2b322b91c4e6a882be817f02fc38947fb82ce00c23fcc69702950ef641d83bc8fe3055434c47e3a4321cb437c82a28f470324417479f8f7a1a2a3cdc1dd014605041d645df803e177a3cac3ad07b51e3622791328f0b3a345d8477f84c2085a3b5c37718751a763b5869c8edb08bc0af9134854301a41504353803e0d4a3b0ca41196a331c4f18cc08e8f) (ReplayFast.packedGroup 6 0x142247ac2bf13c11cb69e7872d11e927861548c8e93bf1f2c34782bb0181277601e8eb88c7718ec75c49d388d211bc25b8df28fbb1f746ec499393260f6a0cec50b057e06724e7d3ad138f00741cf419d833a1a324e1c0db0196050a1cfc39f137d06760ce86ad8f92527a1c0c9c307021ab24e1cae107062baa224c5e9240106764bf819c80a750a47be90a700a611221ecc34d28320d520cec19d0c4600741af832707b1112685e90db0892433a4dfd443161906760ad82bb0e6640ec5168cfd1302480430085e902b6163435f819d223605ec4e1804c833b067435f911b0cd64cd44df49c585663daa4e1c0df019e1d5403881429383037c02646bf9d261afa4dfc755137b009c48949b98cd62332035c439085e01ac8b2490d989210ba15cc0211219056e0ad82b9245e518a41fc83f191d056e0ad82b883533dec0d48fe29133187444c881a936b05e41aa44339aa210ca3f5c7eb198126ce334801d1b6a4bca005c27d001526ae3c886f309f5269e117923486232c1c58942b992fe323c18882b90622226c458499d938a324c4e48c171932322c4c6d2b90e3920fe5de83871a450c461888c8f067b3dbc159903a8623323c4c088b111a618040ce883f06220cf4a5e930e930713cc23149819ec20aa24bacf59130125c611991dc8c5b17a4316496f8d0a0dc2219cb7d0866399c303837085730ae4577495595b22c4c1c28b0a92a70ee475549178c024442455c8ab08c5243600f81e7088d22962f48a088d8b3dc41569014868305041a0445388a6229235fd4390a0d16ae36285ab0d7d23462b68ea2918b01544ce44ff89fe221c00694248ff705ec3fd483fa23650e403f480f8aba2e12406d15122361404281860928710676719829b16f60a740ce8d4e8f0b17a45fd47738f324ca23a3c92908f9151e23484630a8e2032381c57308d115ee2bd84688c8f377c6ec85591bad08361eb8c44840b083410280a28053025c3238029012e007459f9353008203044a9465792ba1542327c3e902824c7a323c0d90051190e0f689c7062a2852109c2130283050448b43d187a208722bac91111b9159e35782f0877726841dd940489e7190c32742b58c8619c432b428781ee06920f5c2b5210506363dd8772812b43847dc81ef1ff90206143933c805f3ef40f79002805302040c6922f005223140228095012e018c9a793550f12262a014c18d245e02044868075012e4d3c120938507fa0f2c01493bb1aca1e1464b8c95150e4ebc86e4029805200bc234418d810224340c6802903d61a9402284d1294a25520f5c1eb121a159c9a9897109e645dc23744f3921a4d4c0f5856712e2063404087230e52203c04b802926a613ca0f5c18d00524d4c04b890d03d60bd417883c108c65014325933d08dd07ae0f58519a8823482279c22308d2118c6fc80a50a8e115a1d2c3a5285e0d0226fc83723b214620f5c53b0182338c0f5925708c640fc8ec437b87ae0bf21bac6f90ea907ae1ba8646831b0204014890d0aea025c9a98b3f031a249c1bd855505ea0bc433083c103d50dee02288fd107e23420f5c09703d630541bd82778b8616ec26f41eb87d24d4c486852f005e13cc3e78b7d10863794381846700ca258c13b418d8102025c4868b3f0aea00a429d818d008a025447e945d13161e644b7418d8c6651042858a431bb6348423492791e3a31c471094a10af638a2040c1eb118a1a9444d81eb008a2314352890d1daa02047fd93c11985020604b81eb008a0254079945d166e2cfc4b588c5031a1e6404045678b8616ec3174081921a18cc04b802928ba1cac67e8a2d116224342ba8029279602046b282f505e219849dd91ed07821f3c16a86090e8e17420f5c5670f1603042108567121a25d40f586330daa206a4bdc569103525d62b380c100521e4c3c58799121a4a5c04b8a431e2a14ec1b18dad15e211a442585571ff6330c4ba8e391c4d159e4868567012e4e141fe83cb1281159e04b80291bf22434521925708c610fc90d437b88d25174078856686eb0dd4675837b177525d66ed8e291c4226d46e049719b5e338a4aad353167e25524b7c35314850f0e1e1827292a7254c4a0496b91fa06924b4c79912cb1e4c35b89288d5f118c357846892af159c234495592a6290a4a8ceaf18dd252e3e285271b59251e1db8db292870ff44a0ccdd2296323a49ec92909051cce3998ad689e72ee427948d1a8ba2342488d3bd00ca4eec07a830a921b007404b409b8c72026a424c84922464fa2479c01d01824a9ca0e412b8f8604aa474c2c312a9057612f815c911b0af444648cda76225a21cbc4f9072d223e2dd896481030a94040486b89f223ca422c4f910d51c76128916e89eb1d3c27a46a58d4a002216ec0f905b916ce1f585b2832f065c93f448b8916493a039c19100e506660cc871c89f313e41af412d850204b22c3c58726111f463cc8e6081030f940404795876a34ba3aad35111d11ab61c38b668aef243468a4555919a2af22a4c0ab05d6502c01881e983ba07a227fc03f225d13ee00e835f0d59137e2e5857689671524231446f88c6115c21fc56d08d10e7e4228313063a357a1cec351073e0d5216dc01709bd0076944801c813b223c13d836a80f30bc40ea82e8803b01e406c801d013a3c64014811e803b01e406c801c83ab0bc41ce82f4803b)))) (q (q (ReplayFast.packedGroup 6 0x4e140ea40b5850602d2120c5c904f617043178d6513b105861b5836f0c1248b205ac41502c202d40bb808304ce08f407881c3190a05c205ac415011202d413382410c2a058464288fd016a017423483330c79090605a8415036e16cc0b0805d04821bc41dd82f0848314ac28f816100ba05dc12180f101ee00742bd86f108de1f3c2e185cb0e0a13ca0b0c415011202d4352824104ce064c1ae861502c2070a120c64307fa190c20a808f01060a6c12089108d4b190c1f28415011e022404180b5003a14ac0db81550b664d543c486a501e21d52352c29b0c662442321c64304ce2d72321c415011e02d400e81b70e11148e2668522882b05cc416416182c223f2141c5290f0502d608e823504ce05cc0e1805d08d2118c26680b50a82105429141d5803a290a02ec05d01ae07520f0c16d10ba07142658e6280bb075406c801d113e023c02e81d50112099c32181730386032441d405d83aa0364269889f03aa045c047808901060174133854106a20a0c0f080c9006205041f2878f0f2e264a0eac1730ef61a9402e826709a60d4409080f50b6e075452546a58d4a058400e889f011e022413381210c8623f2352c77b003a227c04786a50112017413384d3024203d42a0835111fa0ccc9dd89108dff3b1c92c86ff16b124466b28c8e913f099c44f885d838e134c0df474f8ea64764173874f0a9902ce051814101651c262d98ce28d4b17a4352454f811e4eec8f689110b66170c42e405d89ba135c268854f01ae01722a7c6d7003a17ac26884dd038a023c352878304ce070c0c98195047a08d438484d7098a293c36e83fd053629a40d2848508b635942a78a5a94d329a481e8b412131293e36b84d109ba1e0c13381c309ae131436e8a4f0ef608d422d854f059529a65209090949f099c0e18193038a023c56e903c8d4b2fec35246eba6ea293a361c6eb0d8529763758a5d04a62d8a533c6e71689299664c855f1925052e11e814b01f5297e16c82ee94bb1bac3618bf694b7324464985591931296669e8d43178e33dc92887b1292d295e01384a70ed1295614791768d87096c3614a53a4820a841844a51964a2c9c2ac8b2c938b339c6128cd9092633822efc9c5206d07ae0f59036825b04b415141e9804e07a4174428383760d52057c2e9050602bc2ef49559f0e04347de43d1845e08f40af81c2874b03841e840b381660e923a4c7c512a90efe1df8748864f1724193488f89f2223a01ac0351f3502c613f80b0942b0d7c00e8a9c8a930d7c00e8a14893b179c24e415789f2055a1f3c27d0a910ef61f383bc88170dfc205416f92ba05ba211c7c70845013e2ae804e8b0f0f842c34a4f9a8234dc2ae8c34949b1d1c23f833b01f503be1fc929b07ed0256077809494933f7c85b81f11f51291e0d581ad1ebd28fe1478b7c8337171437e819a91931614464913885334cd414c87990285278e3c489e2947b2f3462587170e32441a51dc789149128e6899847f0ce210e251bc6b5029228ca0a8c06502a128ce07d8929226528167e8803b1f3503be50280ee886315ac4eb84310f1928b607f848286070a441814a2b8522244a4a3cd510902251a514c13f104d289e5bb8ddf064638a2511c01928e522d611b84831169286607d848293eb0edc61489f489cb12942724a1785a62802508c27d24361e3601880fb0f192096412815306362fca301c60327d5257e07d895f08fd283e0f68a9d063229d24fec43527e5211615c829e886b20dc42241d783ae03f40808434908b21146a885b928b1256e4ad931a87a315f41e84825904a283c4fe8bdc941f20946a28d7e941708b42844a0583e607d47c54a018b0a0c1a181c303122527f6286851317ad15e62bc821c93f3033c3fd49b7999a496a4cdc039007e3d7206dc27d05260c0c07540cb8196036c01848e38196036c12f88e31335251e972915127e5211641b8d51108a313c1834711936e1c444a3838d076a26da4facddb1c520edc63844879c5238942438e0c930b2c34661848d198123ae32e88ea81f703ec4c244af80d2120a104c789095d08061048201014527ce0f78fbe93d3377c6bb83191c511c463888dde8ba31e243c887990ba1279601e8f9a93c71e443cc879d0ba1057614c819302ba47a24efccc11956331c1b08c1c920b1ec448289cf8f621c6a24dc9df0935014e0298173139d1dc64208770802744ec49d4007800e028c00980fb0061278601f8eb889370f5424d49df82d6277a342c68524ed273e029861b22760afc4e749df81b6032c4e3c83b23d110a6057842893570374066883a92ab1bdca3c419da2b63eb2029c68d033a014c3148d03138d0e061c08954929f253c8bd43718dba45ea029c2bf00a61f247b985730b4a08bc116822b0e06118405686ad033a00742c6868f188644fc1b885fb1cba37842a881d3097a12ac0a7419da45e014e0ce8053133b0074345c35f0d1523d66ef8c0b06ee36a237ad09f1779171e37a89aa833b014c00e86291a060e7c029891f1d560ee45d18ca300a618a40ce867913022672029c0530b8e0afc399483f81be1d522e3c2bb057e20fc02942a984ae171a029c68d11ea0ebc4ef819d003a014c4ba84690aae0aa415f92eb161523d602982f511e9014e15f819d00a6163447a89df003a0d7c06780df0a5e20bc1cf801d06be45dc89d8a1d1a9a) (ReplayFast.packedGroup 6 0x15c0428147269e068402e80d90393234c83f41a1897a265c37b82ed0d9e08d4141834d01b214da05ec0bb00ae02f428e89d6817b0174014808501160a0c08c8117017a01740148085028e0db40d08285104207540f641a580ba00a4042801d0192065c3e687fa832f046408b80bb00ae279a0c0c2c306aa0d3409e881c8023017401480a50c4e022c07b8181017604640cb87270e420044013802d100e1da4724802d01ee1b2449e4011830201740148011014a06049a781c8832f02940cb87a113b637e428e8e48832f017401480a5269e18840c081970116021408c81a50062072606c835703d906966da8e151035065e0c08119017603dc109805d005203dc04281810232009c05d8807014a022c313802d032e37e498185cd014a017401480f7023200b405d880703921e5c35b81a4839301740148027005a20841a841978f3224fc4b2418180ba00a40528627010a022c1118181004e00b40cb81c912520cec2e941c9814a06046fc81991c9106962268960832f00b439387210e4a065c2e6824709e625820cbc02d0cd9060602e8029011602140c08031014a06369a7817794ea285418c81ec814b065c05280c902ee0606227846282ef0174014808b003a390405280c9004e25ac0cb80d702ee118c05b82f11162152483f4177a5e20294064805d0052022c00e8e41004e25ac0cb80d7057a183403a805d0a5e2df428580f101920484130853b003a11a4231857b0aae514405b86e111ba0bc44f8828b075a4e0c459835a814b065c00e8e37014a03dc08b846e814b035c00e8e4100ba00a404580850062065c0bb852f105e1a5c0c08e37014a4bc4237805f096a04643c487910f3a4d5436c80a310420632052c05d0052035c00e81971c82022c042803102ee0af42978b7d105e45dc6f880a5023202ec2f3911700ae028c410839c814b017434b852f003a3c54111843f08d2118c2bd81a5099e37b43e782f30ff213f40528337236d065e00e80090bd203dc6f84177832e060400e8e4100ba00a404580850062035c15e81770dd240ec02e89f1050e00740e44177832e3b0c0c0801d1c820174014808b010a00c406b81170232208400e81770bce37c40e4ca2120fd05de7618176832f060402e80d71161060600e8e4100ba00a40458e3701ae036478a81810a1633f45bc83ff1b5d060606c82231e2a0174014808b095200747208085006238dc06b82bd05d2065c0c082d105fe072403c83c907461f3c4d882ab207617a43fc8573899e11a22a4c05d003a263c9c187e5070a40ea174c0d9003a38dc174927d07ff007471b805d00520af48bb800912550ba602e8029011612a406c801d1c8202140188e37057a152425882f105d203d4902860507fd152606c801d1c6e035c02e852f24fa036402e8029057a46cc8f9903b120e224a145c05d003a27c452c80c1240a0d6c14587b5292e4d9a179c05b090504e617583d881af035c60a945d04460024078813913aa1f14391898312ad04e606b801d182a38dc004945d01e230544ab40d781920174014801d01ae20744a58e4081af15cc06c929904de045c09c922f0b4a1e1c3c7879b017a05041a580d707b504e6137805d00520af413e85490aea045c0138085003a0bcc1f592050c0a050409c87990f161e4c32286911b5a1c7c35b896111850bce2ba805d005209f42a4802701b200742b18a1b279e0bcc71b832d13a915d660a854f801222222a4c08b11fa2074055945c8a471e2c3ba4511812e056a049c02900ba024a284c565094625cc2d18791294d12be9f984af054510566908b1f091a347a1f4c0190042024a081c06102050f865e98db115c5052e11b814a877b0f841ee8d9486e731c457b832318b50d7639f858684371e2496d4201a55a380a0bac2610436058c0ba8200805f0d747c6802e86bb3f9c7d881f121d10cce07b917706650d6e688947f1a790d5e4fd83190a910cce05592d885f316dc23142dd85ba00c2170cc7318d614445d042b19a1e344a14dc05d003a33b46918d1f177a154c690428da796278a145c05d003a5232133ccfb1802062c5f242118bea0a32100c21111aa0802121c18f23dd07260d280f114c5063645e82f882ef05041a841618e9a072205ac27b00e200c2047c7270c65022616188410319020e4f1850880bb099c00e80b502ee0fa40c982850486020c044808f022e0584319805c82c3064c1f4852b06e622b202ec0b50486045c0bb819304ce0fa4142805d0112020c1f48267115a09ec14d405d816a090c08b81770326099c1f48285053609ec05a8243022e099c041808f02ee064c1f48285011200c40a0816106de1e6489c851f05164cf409c805d01b2079429184608537023c1ab82670346193c6b2835b1245090e0b9824282ef02d406c80b50536045c0478089010605dc1618267056202ac1de883b05c10be60a0834a85c3153c17042b185360074047857512810a6e05a8177058605cc40f417782e605da141c0c9016105de05a80d902ee090c047801d1285090628f8195038505de0bb80b50176090c08b824100ba015c1414241816a023c133801d0386063c12080c912450a0e04780890106007429581550c660a0c8f68910850717142e4839d0dba22f2121c61b2445075680f82f9202105de06c80b582ee08f405a82c301e603c40b882b101ea)) (q (ReplayFast.packedGroup 6 0x493433c835f25722d3479485f10a16309c24483e112fe470c6b58087011a129c3c641f9873e360c0edd24d0d1d072e2af81c39e520d8446c82c91022261c178412980ea126a073c0e70a1604a46c1839f249a2d6c49d835f1e4637640e18de71bbd070e33c8f4918b6070c05d825b14ee29cc2af871d11b24ae44088db30782297c2d18d35039607e40a68a24838729dc539866105ea377c1e085c90e39039e6c1839f025249345ad893b06be379c9a38ddf0d1e1e1c3e48dd904b61a3430f81db01ce04447a48c5b03860bd417883c1059218d46d941c396b6360c1cf8129249a1a3c3e48dd906be24ec6f393470f0e1a3430f81db01ce1f74089860d0f12471406780df12723654257842b07c220ec15f808709fe070c115822f18ce37f422685a283b737646ef85570abe191c62d926d03b612d4228845281cf2d6c6c1839f0252493434787c91bb2096c3c38789238a24ec6f38ddf0f4e357c0738a7714e619e41af859b0b82316c95c8db30782297c16b82f50b4602ec06f8d350cc624e40e580751b2a24dc154814d23820f822e4d2b91b6504a61af8d83073e1acc31481288b8b0e7c2ce8d828b833d2449d45b38a5222522d1c68d268e187c2eb457b803a1faa2bacc5f058d025604a8c2c85db01740088162844724a42e642018186168a0cbc7a30a75030e2ba820100ba00a404280d90a76088c0cb801102c6354402e82ed083a15ec3c487910df6030c07a886a8af7262c283457581b21bc421f921b05e1159e28285030c0e10da1b7c4bd094a053a100c43301b2065c74988430972159a0cbc01d0b460364100857b032e01744c787e5070a4e0c37c8011005214ec2ba903f06de0bd41788345280a0be439845a3803a28822c2c2a5005115ee00e938507962882243cbe70b45080600e820112a20074510801d0f9a1fba100c05d003a263c2c287e504aa08040c2801100ea28842438873101215ec0d94487803a1f94a328a13090d168e4678e208b0f03645104585890a0074136801100ba16122bdc57b19f916168c7852f19fa4adc86c457b8a16226a2bad49d032d152612f89a4817b017405e4547980a2b8c2468c068a1b37642468dda89ff05c499044fd808a1f8404844db8ce211f42ff860b0b9a120427e82c109b513f63389133045e11f42e6848109fa17fc3468e7d00a113f633884fd08f90b164d782c489fb182c2ff82c089e72dcc6b983131985136e4798d3a896b112c790846108ca1d2c0248ed71465078612f81e080670d4401993de8907178c47c4471865a056a1ffc35301250eb61cf89b9136d0b966d782e4873b1e0448242a1847a0dbc150437d82f2134c26792f3015a1182185c82f01050a0e920830b05060a8a1b6c55f101d0d8e2f1807c847f1f0c39742319bbe331c18e8b7680af02ec02b83630462134c4ed423186da08fc3c782310f3a0fac1f284d3098e136428285a306fa01746c1437d99fa3b0a1b6c7a10f1e1a3a1b1c4d51d8608fc3c782310f3a132426d85050b461b5c344435b852e1a121abc9f700ca058a19fc05d06be238a19bc0e10b9d0cce0eb933c85fb3d8c81988c520850bce22c909085d3060417e4135845e08f409a42b1a5ca4cf425742ab8ba21402145c22f047a070a143cb7516da14345b842838c3e0b1a130c5ff048f179ca1642138c66480402941d586be010c5168a23143106c603280410125069601b84ff10f5068606c8b0c831b33741898b1e83030b0c3dd86210c4e1dc20bbc789131105d600e9201012e014a0a3c76f028e1d143a1896082c70b040144147867e1dba09ac043038500be10e802f185904868bb8a1c81d703043598f6481af02342c240bd8052047a052c51304ae0df40d8407f80ba00a2008c05d005202140528011001201fc07b845b1472173428e86d7103501fe03f805d005202949a7808b0c4e004400480f7010a3c5429d80d702ee02f206bc00924c21c9c28e84d31c92319c1a8827f127901fe02e8029011602943138011001203dc15e808504fa01fc78a853b017a14742698e49127a3a5463340bd817a3924241936f127902f60cc8baf12521e3203fc0d90665004602e8029014a0af400892f1017a051c0c6807f01ae017401483191f2203ac01e903081d70a948059043206640c474f85e51751035e0c680d7014a00449a7801d01d501fe0c680d7014a00449a7801d00fe03ae3f2903680ff017400e81a1180e063403a805d00520af406b80a500224bc405e81470a76197c1118f150c4e4d3c310801d00fe05d40908135075e0ac43eb82c303020d8c07582df23b504d63dc924503063692090c2231e2a0074130812101e211c41d78c3b11061f340b1813482eb007402e8029014a004497880bd0a76063403f87b900ea0af406b81470cbe088c78a81a503aa10341ea817483ab2544a4b8c52834b0074052801125e202f429d818d00fe52841068e2880ff142c287807f1c25068606b801d1c41065e02e801d131e1f941bb883d00ba00744c783771b45063602e8029057a029400880bd028e189c310808501160634231827d016e192c8fb86af0062151c4a6833b0d6d063629d865f269e017417886f4828f088c31087210e4a06344c18568817b029436b801125e2017401480a50c42035c15e80bd0192065a05ec1a5017a0174014808b097a045c08c80bb034a) (q (ReplayFast.packedGroup 6 0x41c21a0c3e10681173e1f087f085070f84141418987c20622214c3e108510aae1f082aa81670f8405945c987c22112003c3e1000d0a9e1f082a685730f8415c400b87c2002a0a0c3e1028108161f082048b830f8445645b387c21a720aac3e102a9111e1f0844687130f841c4432d87c20cb2166c3e105990a161f0828484770f8411d416587c20592098c3e10261028e1f080a28b634cc42518b2283fb157c1288f29233607f22d5ccdd163e0c6c69045a3847a21622cdc8c1145e01742cd904f19363d922cdd213068a1be4295823e8b2f291c641447187c211c205fc791017d162600b8027065d158e00b85628b070e1471d436590e621bc42a88610efa0d92279c8d91022235c43084f303f9050e14792e705a6050a05cc3e104be02e22b1c027142d14ee1f081c5011a22b2293c26b0b65143e1b3865901ca35721f1c3d70da20d52197ca2b1199035e98e828f0f320afc18686e901ad09161b086bb0dc632e20c9c193065d06062af8244814b19ac8c7818110650286289871d11b6246432e88df11ae157c2c187af06fe0c7c37381830aa652149dc8fa307c602942fa860f0e760282284c3c114bd13ce9ee92aa88ab115426b8465003a0d7c30f85e90d9a175c226800909e5115626b8465083e13446c7858d003a0d7c30f86290bd21b3443a85d70d1e113422a87cb12720024721897f15be046c86744f389a2135c6c7862912fe22c21bac04506e913b613584ec896b0a942798321117d125e1e8913a875b00a402e83e90759121e2e588e51ee5114e972819901691116008811e88570304a34925701a1108e36b89b4837f021c0df440fa75617dc492814d08110fae33480e70a850f8e1f188ea87cf0a4450041d98b2e07621f2c087011a00c21f0c3eb07ca03420f7c1ef18590ede07094ce833709ec43a866b03360e4a1d3c011012107d64f1876883df07bc7f48f8f03ea40221cfc10d02263eea1c8c11316ed07be1c881f303de3f021c8cfb503e243c21c7c38f03e607c47d9438f93e643ba1bcd13b01a10146184805084731d7c32982390b550dd60338092826704cc647405780ae2082061c6d101850a1e1c88286862f006452b42e98dfa24b2057c3ed015d0b5e3e4913e8553011496042978a3614220eec1dd074d09fe52e85930d8509f6008809681c7011c071820700ae1112133c0110b61055e255815680bf017c28141f987ce158a0d9c27f149906be020895e81b70fac06d406b8bfe01aa0c0c27d084503ce27c88c881e309fc51b40e78bfe243206ac5d708a213ea068c0e7003a034417f948e81a3039c00e948f07aa039c057801d291e03441eb8dde81a302bc62d80e7003a283ca478a4301a2155c2af855d15b6375c2788bff248e03cc078808b0f0e2074255857081a3039c00e80af18b6523c06a818101a202bc0d7851d1ba906be28580e700ba02bc5f7801d1bb6357c0c281970a4e2b6a0cbc1cd0f520f8c249913d0d060bec1b0418181ce0074a4780af01b2376c3d4805d17de316c1258d5f0cba283c5218ddd03022b6c60a945d17fe374c07280f1011616249438789078224e46d9918b1b290356073801d291e02bc06c805d17de316c06a8ddd03021e0c56d41818be2235c1e088611b6649ec95540d581ce0074a478297113503461e08db2818f149c4cc40af81ce0074a4780d101aa02bc2858782815f0344073801d1486523c06389e900ba07e40578bbf070a095450782a9124221cc404805d01b251743c18bff250e03c428d807501161e2449c826703650346073801d018e27a402e81f9015e2efc1c2948f15b6035428994a11855031e073801d1426523a061c3d705d102be05780e7003a283ca478a4301860f5c1aa82f500ae031c4108181058d030e36880af8dae039c00e948f01aa02bc16b80e7003a2b6c4f487ad00ba07e412a8a0f291e290c06183191882157c0d78487230e35a4438850b0a1e1a0c4878d6d01a2065c99286f7266235ba0d7c0e7003a02bc56d89e901860c64620948f01b201740fc83771a960bd41e083171aa9030e073801d291e036405782d715b627a402e81f9141e290c63880c3289e0bd41e083171b81030e2af801d230e35a4285850f1c2603445ff81990186004404281af0f190c5e207832b0a7638c216bc0e7003a523c06a82a981ce00744fa89e8815f039c00e948f015e0a5e0088bfe850f1be449c41f997a60c6460340af8e921f14073801d14860b1c04282c10fc6039c00e8a4301160214a47826f141e01740fc85c3052e0364140838f05ea0bc41e080ae83f315a41518375018e24ba073cd83073e039c314868a81cf360c0fc87bd0f12039c2e28e3d238a0aa418b8b7705ae170457b828706f2281c1f043798abe09743d988c725162d44195873f1e5e21a443088df10de24945a694650e2e1d9a143c0e705520c5c2e08af71b0607e43de8b770f12171471e91c5030e528428582870a260f848e18497094622745b742d79b0607e43de80e705520c5c5bb839f12760d7c1d783b707662bdc5a8897914be168a154c93b05523d2462042a983f21e1c3c4893b055235541e082d709ee352a16bc93b01ce171471e82a91aaa0f041cf8a5f1b0607e43de8d77238a0d7c1bc94a10a26309c1f08b810b450aa66c181f90f7a35dc07385c51c7a157c5188a35166a1e2412e91c5073e) (ReplayFast.packedGroup 6 0x741af855709a2253c25c86250c52187c0868003083e134425c855709a6119402f8079889e02ca02fc7c90f161e1c3c4801d06be155c4a786250c52187c09080790ae203344e88e630a92017a03cc01f004204c4178832f00f104c6596811b0eba421a090c0b10e25000e25c800309a2155c31286290c3e00741af894f1f4a04362ab801d06be116c0ed85f90f9203344e880e114a103361b68b8b0ab62e42001c4d3211a3f6409781f1000502d60868f9c816712e405886250c3e134405988370cd2310c00e835f0996119422685d705d212bc15f40b398861634312861f003a0d7c0599177267a120403891f70d6e0cec31f40b38c4a187c621858d05f201e64d091f70c9601e2058c6250c3e0af4009858d188602c405981bd036e02d41788429019a12e400485b7089a45dc8fb807980f21ada066c625002602cc0468087037a06dc05880b505e210a400e835f0062310c2c682bd0c3e03348bb82f108c609dc8fb80791099033605981bd036e02c405a82f1085209dc23740b5816a02cc2c684b90012116c5ac8542816b02c405982bd0026189430f801d06be16c40db81bd037602d422e82410a860234043835f00620d440a28389111e1c0205ac08d010e00c40de81bb09ce12ac12086bd09cd02ce058858d00260af43128629003a1a6451180b30082099c035852f06de082a059c6290162007434c82f10b1a02cc29780b5019a222c231878b01620bc42c68013057a189430f91f70c96086c03c812113a5033625c8b61286d02d689f868f0012199423740b385ae153a058c58d057a18a400e80b116fa49dc727852f13ee50dc38140b1803a02c42c682bd0c5202cca0b84bd00c22d84297922f03a502ce0588013057a18a430f858d003a49340ed87cb0f9214bc49d830922ee44ec01985a2816306ec0098355016206f40dd93ad010e0234009861f003a0d7c00484cb048219a42a1878d089a253c9f5845b291622d493240b18376004c9d68087011a1634314801d06be49342d98351117a05549cd8031291605240e840a9977a348c67694931a3d020e0b9808280d701ac791406982ce011c1a1923d05de1fec18180690165020e04e8629003a020c05480b1008e02d429780e105760d7c4498273033e0a143ff40b5803a0d7c9178893052a27e2058c629013a020c05484d30e060bd42978bf927da224a054cbbd1a461ce41bf821f1d560d0c29f8cec8107020c04e84d30ae5020e04e80831d5602a426784d501c240bc3bb8711080e0342054c01d06f9020e04e801d06fa033c00e84ef013a011c10784bd068618a4312835f0b3a133c29784d522ba20bc81e894f13fa020c27a82ca813b05cc058809d0c520af40b3817b019a02d400e80a8819b18a415e801d05e202a658f80a9033902c604e86290c4a0af430f801d0cf205cc0bc80b105e22c7c4ff8d2314061ce4616821f1d56254c1e787411a3e33fc6928e4b257502c600e80cd163e348c5de873906fe087c75583cf19da1d049f680b0819b05ec0b380b597f20c0c06840b1a5ca4d241158eab2592087c152801d06be0a3c1dd816f059604c426c895481531ab4458409d819a027400e80ed05220aec068409d803a0d7c3fd82bd014e02ac141809d0156189405680cd0c3e02a462184fa815302ac05486250c3e00741af86cd173a0cd4174834d045a1b043a19349019e0f6a04ec0ab0c4a00741af80ad015202c430f84c9016a172c35a86b1013a130c1168371069a4d240678536816b05bc76740b1819a189415e80b1045a08bc05a813b01560a0c749915d086626cc1a1923c8277011c00e835f006204fc2b387690cbe37f205ac047003a0d7c00f80710b1a33a2058c0cd008e189415e861f003a0d7c0588235027602a420180b5006225142c58509057102c6023801d06be111c05880a701560a140cf82828163111c41780b10062028c8ae813f047604042b340cd840e07fc223801d06be033448441319ede416c84a906900aa342c5904013803a3a4426684d502623aac0ba866d0b624ccc10c801280bf4aa402f852e82eb05d409882f500820bbc30f84bb099a3a44268801d06be179c62184610c9612748bb866903f207a43044131840604c474882eb229e0f2c068420b96c227da101c4cd09a2119c0ba813105e2187c2f386cd23ed04c600e84bb09aa19b41af80410b62080c105813100620d14202417589a2179c39381751bc24eb4333866d00820ffc068466d89a21334234406b8c524932011c0230bd217fc3c292390f86206c4bb806b00b1198e05593328cbf278c22685668cbb05b467e464f8d3e465a323c69f0d01191634f93b88c871a7c977463d8d3e2062114c69f045118d634f87de8aff1a7c47642178d3e239a0e0c6dd0afd051e3dd81468173398c12f81c1042e08dc05c45b38b66253c3cf462f80c64c822e7cb2700ba2f1227fc35f09fd16c605380a90b9d0a5e14b87890b6117962808a3b0a0516c63c385b08b5f179476d917f10fe16bc47845218a42399219fc649065902ce0368295016502e602e835f011a021c05c421582d629140c891c104be0f5419f82148b6b16d4379823e8c2b157c279460f87960d52304c067143112c601884b10ae1181e36d86cb10d5181600494748ba740d481c853320790e660e683988ba30534247454389b64fac2a143e188ba))))) (q (q (q (ReplayFast.packedGroup 6 0xc00e835f007e33f4458831700fa12fc25284a30a6a175c433882f0146116c07084fb04e60b640f38006807f00f420f858d0c524934001801d06be00fc22d805f22660fac18b80fa80bf000c01e803f08be424484a907f0c52076c3de8a0d0c4a187c00e80090fb23dbc3ae8113212e1314086403f80063f5483f803d082218a450686250c3e007433c8dff1f3e00ec01f811b05e2017c05a921b23ee07c44028af680bf3e7c84a846520ea135c48585e1212d00fe0018fd51f3e00ec6ff9095007a104431481db0f7a310c506924d0c4a187c00e835f0cf211ac4688ca120ea116405a844d089e01e449985d71cc61fcc5d78901066620541e38455212d00f63148a0d000a189430f80030cf20a9401f846300be42546ff8f9f20b6105c01e8eb9110e18ec31b884720420c9405b82f705c9017e2318cfd010647dc36684e4807f18a40ed87cb0b1a283492680050c4a187c001801d06be00fc67e88b1062e037c02f403f803a0d7c33c9095007e117427486cd0bae18dc05c403f807e416a066c2f5005d02e682d89e11fa902d6179905a81630bd445840a38d5a33f42c6841f00fa12fc252846523ee020e17888b080fb00741af8cf10ed2113c6788505047a37f2002c629249a028c002845b010601f2002c00312fe028c00280ad00064eb400e835f057a22541178378807f41d484a8b5f1fa9001600180050cf241d482d90951d7e00fc0b98fd4814718a40ed87bd1886028c00186ad249a0014312861f003a0d7c0588459016a234400484510bae46fc8c440b5816a01e66ff8079212102d60b680b88163028c00280030cf210fc82d90951f3e37fc83f8417007a18ec43f90211152395490d40a38c52493400280030cf201f484a8f9f20ea18e44ee905b0107002423e861f000600741af93eb0012021c0468b3101061e32002c0030d260012041c01d06be20d418b92590f1244fa002c07d011a021c15e80830c4a187c0018629003a0d7c92680a3086e256c41a88cd00620014067892e814718a4926808d010e000c00e835f227e1e343c4831680fb000c03e809b813a0afa041c00312fe18a49d68003003a0d7c15e875b01a2158c28a913a80fb000c0e2407b8086162c0fa806712c501ae00b801f0312024202fc32f01a100de17a821d03dd001600e88b1275a24ea001c09b006e02c415280031eea3f6482081a7034a3dd2001c09b006e02c44cd80030c4a187c00e835f0cf201ec75c40038c5202c4001803702c200147ba80390836221c42382a50cf242140ed81130f960c9417b80d0800b19e40588003006e01f40b0805f003a001401c841b110223ec8b58653102a40943b1905108d24b141758b1e800b01ac31486790162000c01b807d02c23ddc40a88f711fe22bc442841b22aa00147ae8083279212f42978f6d09d64fea03ec629141a00dc00180b100be3dc4314909b02c20a9433c80a320d6015401c841b1d7201f443e85ad03461f4ca3e93cc814700dc058805f1ee200e484d86290cf2076c84087cb02261584068846b143900de001803720bd026e00180b10106014a01bc00300be00741af8037129e02c482e8f6720c2415c3ae8390806f017c0018469013612ec26a8036813718a40514037800619e431480b100be02d404d8fcb20b204bc7b3905d141a00741a290270d46035432988f711fe22bc40084a1006e14c4066811320ad035600186250c520d148138fcb20b204bc02f80b11ece4174506861f003a0d7c06e88b9100600dc2af855d1886415c0898b850d9a035201bc00301623d9c01b815881bb41643518fcb025e417424f84a109d615742ac852f0346415c08985cf076e2bea05ac05f000602c433c84bb09aa02d203dc63700f502d682e8f671f96411482c80370ec607cc0978653280623fa04dc6290136028e3de81da81370bac00e84ef015618a4506805f000602c41af84bb01361d3c325905d1ece3f2c818905920aa1bac0d3853301ba271c5e1409b8c4a007430f835f00f71b342eb405f8c52076c3e580d10afa187c03d940d0c52076c3e487cb249a133425b84cf000602c4312801d06be28740eb81010a3e1c34139805e80f718a40ed87cb000613340b084cf01620a9433c80d105ee01ec2098887108e0c9405190852352026c1f040a3822604447ba8f57013611747b4407b83b61f2c15280d105ee19e47b38fcb20a6415c089803700aa0c9466d807a80bf44cc051845d089a01342eb878d028a086a012c01d06be481c29781e113560da2001c4cb00be0124012801d06be116c6fe80fb024e0fac27584b909a2000c84d867920ee422c84e86390d36127c2f088b70ca1017e02f80258996000c26980b1016a116c15286791ee2420408982bf1aa23f5c83b802520d502d600184cb0c52310c00e924d141a4204232811b0a6a0bc490d864b016a12e42a8841f03be0cba05acdaf0235000e0018121016a044c84240b582621d7405a84b90aae116c621854d027600741af86b9129e18a43068e2b027e0b2c0708d24827f155c285930525521f8428d8ddf18ea302c70b81f310f102d625c8131000604841cf86790d42048405a8002827712e409881210006134c33c81131ff21a847ff41318006048426892bc824302c426884b91eea3ddc3df8f6c81673e143ae8f8280f303344e8405f80f21192001c62903b6) (ReplayFast.packedGroup 6 0x116c22f804913da06cc07884e30a3a4b9415f40d58172421c08981a1007502fe33e847c8173003c7bb808188b601242f48289001200ac04083510006136c0d993c501e2479c315400f88b605cc04084c709a6421c22f909d212e41ec850908f0b2a18e42998683258a125422188a708d611b4007906f09d610ba040c049001200ac1d3407b904604943ed932c80d7134c1af85e9001201ac22687d100f639240ea40478bd20a24004800301f637c2021c04105e9001600187350f1202fc021815b000a065428392f1261e231c040400580861cd406a87c9000a1d6a021c0bf008602e44bf4043817e1cd43c480050cd64cd4945927701ba010c023801900820bd41a280031ee60a244468f7e808f19ac00183fe8087010c02340dd8cd64cd400e835f017e269c0e2924105a605c206ad03b017e1cd43e58003003a125c09980bf07a219ac06a8353003a02fc39a878900061ef43e587c90f4a0014920928305920b4c1f8928b06560d7c0c982890eaa05c402092d5049237fc17a83af01ba038c07b94490b32235c43094d1072a073458040f796c60e0c5c740e3969e0e0c5ab40dd961e2bb458a8b090c2a1c7206ac0bf0e6a1ef43e58003000a19ac00e815b134e44ec92092830c02467c16981c704be035472181c506be0cf4188933502e103560ad82eb067a215c82440bf800600a40ad80d501be19ac06a8e89017e000c39a87cb0f12001406e903a81ab02fc00180290e6a1f2c002801d1c860e0481d40bf80061cd43e587c90f120014335801d017e48e406a841f0052056c071801f1379038e014835f19d2054c4ba80dd924e4cd43aa40d58e6a000c00280bf24721f243c4866b003a0d7c74480491a0d02fe001802902b61cd43e48789000a014c30080bf223601c406a82d3107e000c014805301aa001439a87890f92180405f8071223619ac234846303ae056c40687fd098615144e08a1081ab001400187350f121f2401480530c0210d405fc6bf19f902e6001827d07e2125a05bc1cd045221a41cd400587f61874001801d000a1be411f800b2482453c15083d1068a0bbc288400587f6188c30e80030cd600741af8a530016265c39e82d5000a14441f883ff026a0c3205ac0030075029602e835f0b72170c1ad409b848e000c6f0403b814a02d404d803b245e324a01dc0b7014a02d404d87c7007619e406080b919124d3c8c783471d6a08cc69d8b03045e098c19583af074244e42468c2d19160b244d440b9814a02d404d88c1174a060c05280b501362e8c75a93f107be029405a809b193223045d2825700761ed42c980b71946463c616826d0e3a073453283b51606235c08781070c6902de05280b5118200a4285815a816b323c01d93d3017200ec052805d04da00a41fb815b2362142c05a8e8d016e0c546728613070e339c4f58ce1075e0f341dc8c2d19b227140e687ab0abe109c34185e1048a22ca05bc05d007602d4746802902b6142c052826d231a1e241fb83af236202e44e48c971926321c64c8257079a0ee46168c8b0142073453285f10e7e32240cb88d7044e190a01dcc8f007634844a980a4807700ec616935b014900ee0528d21275a2ef4690803b2682029201dc0b71a4202e405f80a5275a00a404d80c101aa0e1c06e8b1b164e07343d889811d562e8c1d78b2d0be2157c249873f0f56235c112803b10c24a9c1cd84490906459c7bc40dd817203541c38077014a4eb40148f6281ab02943e5809b1656341469f8d2d06261224672918d045e490416483611746351a05fc0a50a16169c05293ad013622c205cd22f014902de00e805d014a026c01486331dc102d61fe80a582660074a3140058f86188c30e847114a602fc324800481370a9446080291dc2026c3e3913f054a029405a891f1a7502d604d80b5106e1f1c1fc82a5118200a448f815b08e20e8c26f851d03ad02d648f80c0814b026c15288c1005203dc136812281371f1c05a809b123e45e204dc0b50136247c00e818c81371f1c8c6822f07f202d43118327054a230401480a50cd64904694891f013502d615288c100521f1c9aa922f2766177a051c5cb046a08f4417834105be0eaa04ed1030ebe4412012cf49004a000c9648554804b000c014802500a6180400e835f01461444391809d0c46000c014802500a600741af80b510ea0cd40cd40a3814602d40018029004a014c33586690cca298400f8336816b1f0c62182328147188c3e18179000600a401280530c0200741af829d0726245c16a83d5054e175a04ec29d0726245c694847102564c9a012c179004a26ec22f8dd0804b2564012409b9a9211c2041c4d309ba1cba012c5e9000648040018029010600940ad83d50b1a270c17a40258bd2000c9008b7d0049020e9ad892680fb4b5c31e407980061a3202fc80b0051011e09e8912807f0cfc4b040078c4600741af86f312ce1be42e382d90271001617182e68007000c003809d000a007415f8a23008626e401f8047127500fe01f8003000e0274002801d05ea0bc41e082bf1446010c4dc94051155011e3e5862903b500fe003801d000602740028047007e0afa023c2bb003a0014314924d000e011c001809d00be288c46680d080bf000c04d8006807f1a64317932100c2038a01ec6eb21f5001e01e841f0c52076c3e5858d1886283400286250c3e)) (q (ReplayFast.packedGroup 6 0x21601583550bd60114262801d00ba1e0c0428113006e016c67e90de80b70b0c42185670a020aac116879101460d2a01bc02b1aa20bb2017c7e10f06025a015c2c3005e0254066805b083a011422d845f125200ac01b84e3095a129407d8a38806f116c0158799008a131c4b48037027a180c0d7405b805e116c01580450586025425c80cd083a25a404980b9012219d4295805a8173046406480b8819b025406684d306a9033601780950586011422f845b005603fc23e878d09c6129c08d4095805e011416184d109ba13142f5845b0056043c26d93eb006e1e64200913301da024201bcb590ed20324105402f883a0484022812308961164161802f05120dd4049859100c61e2c2918929056a2ebc2cf904b05964d7c32e9048805f048c22c803709ba033417a802f006e137416180450246113c41d91690fc2017422684c503ea0ccc0758100805f0b0c0228123089e113401b84c503ea137422c809509220bd4469802e812b0b0c0228123089e113401b84c503ea11640488a230552018450c893d0f161b1c2cf8cfd209100de0918459058600dc06a82f5012a007433482a903a9035604380d4812b048c22c803700d6405c690403785ea025401b8683024a00447c9800323e104963468d20824722ac13a84648243134c26883548237136c9f541178f0613f207fc02b0b9a44cc07f9320822708049d94095843a0252087c74708fe1aa4355814a811f361c66240138026023a006c12510460d641578475001a0842086c5e70079040617a875a81ef0c6c6ba40f18eb605cc12040ed81fe0a2a037c2ad035a1c5c1ac838b10b6217c09287e7226e4562035c5e900960044144800900d60d7c00187d100dd039e38a85ae81c717fc01e40dd9906165c0d440d5831205c205fcb751c4e0c8c6ee40b9903a045c0a040b580ca02fc504409f986e4eca037c0b9013d000605a90370042345c00182a50c020a8c1f88027003200042f4803d0b7e114c99e93b317fe2882000cfc701aa4b942758f630226410c818915510fa221c45787e927fa000481c93c700dd035606a81131ec5035617e9030817f001493840b58dae179c053c6010079020e07480b68103159414b40698b8616ec01e405996ea2ddc5b88b5b04f22bda028c2f1085501263c385a4808f145c186403d8c62000c3154025a6320092019c00705e9009600382f5016a18cc00185e90c56180401282bf06be01145118046804b17a400e802380223342007c22f10d5001e024845b000e003c001809f00460044064915f08a60afa011c007001e116c001809f090201242f4835f01721e643c587931252035404186b505d206cc04093f3057d003e22d80490bd219f405f85cd2266039c91c835f014d001e00380dd001217a400787870d1e3342007c007001217a4007800318bd003e01d80070c6617a4318801d0e164804012802305d6453c4df400781ba0094004800f08b601a4019803d00b211c419680d905d6001c452805080b31e443c380e2807b00cc03480dd004a002400783cb0f8e11c43c880e2806701a406e80250012003c2f4845b0c4203b401984d301e2265c9a787c709de193402c40338e0e01241a8803d097214e44cb864d01560a1c01940f188be03b431080690bd216fc012800908b6134c263817902e617e44eb81c9019e03641e087fb04e60ae415f40ed8c42000c03485bf03da0d7c2b78541269e134c26389d720fe160418c899e80d3008c06e85bf00d227bc001858680d315ec03440dd8012008c00785e90f321e2c2fd80dd167218c400e85bf0fd6038e383872f010612e401e40dd8f161e64004800f0bd2000c94787070e5e020c25c803d18ae27ba01ed0850bc23dac81b8fd10d4e41f2012c023001e17a401287990f160374001803d251d03762fd85e9167218c433c801d0e0e16fc3f590470472421201ec08306a9009601e845f0eee008c00780dd208e00ec06c80e30c661c1c48f802481c724540714025a08e009484240e388be1ddc011803b01c2225a06ec069003a1a3c3e487ea80d31e1431985bf13da04142c7403d8bd200f406c80e100060b0c0048cc90c5616fc1a6891f06aa4c641398069057d00f6001845f0eee0b0c00485e908b60afc3008d510c560d5498c85bf0846134c2638a210ad617e4469803c817302e423e40d5903612e44b440b9a266039c053c19901f5027e2f48d3124de18aa04cc7510659009611c875f16d1008e01182a50512177a011c2a5051217a401192011301008e1528289004622944c040238bd2012422f845b054a0a2401180b90a56147439485bf01aa12e42b7800f003a18741f585f9013e1f6474385d3004a287c0768099014e0374551875d0d890376920829e81ab12e41aa845f0bd215bc152828908b6038406c83cb078226043009201114a17e42df852b1a0609cc2e440b986a20a94271815b017203c406c93b31302001c9004023854a0a242f4845b0092134c263817302b602e406780d906be1fec01180bf104e4ecc003920119fa50a2003c007047d02e635685bf0c65003e05c800f0566410a007c0b9001e3f6c843845b0bd2035400180dd0c5618042ff904320f641bc80d842d0ca90376001800f06a20d5422f85e90ade0204843845b0b7e051c06e877f01b24d3c1ed83390446288206ec003001e0d4404090870bd2) (q (ReplayFast.packedGroup 6 0x9626c801f09ba00b4873401f89b241fc26e8777003e00d426e82c30096131c66380251b3a02a40b989cc804b1374012402d84ca027200fc4dd003e3ad440d89970e6201ac01e806300ae00cca34401f89ba13640368cc500a20b1c0b9817902ce019400f9437270a124401688b1179215dc8fa903b19f208241e2402d85861bb417a400da0ae026c006802d09a641fa036c70700d900b601687070a161374036ca3d00a317a4053403d914a00143e18970805b00f403884c709ba142c025802d0e62114c8ef844f128d00b601e860b00e205cc26384d909ba01bc285827b0096251c21c8437181211e40288e2b194e00b43c64051816606b445d403d82e6131c26c84dd0a16012c01e8731198a01442d384911b1e02fa028c50b04f61cac67e80ab0a02140c3c487910f3201b4096832f1a4500f60bc86010bd205cc26384d909ba01bc285827b00960d0c01e87530bf2195c4ae822b046a078c2d08945000e047403d800305222094a02918f00a101ee66280b901aa47da01ec4dd0c0217a426384d90a1609ec025807b0006420405682cb028e00f2056cd9d0b4e167c2488b9321c61e2c052c167065d01ee285880d014a2142037c06f0692421a037c50b0d7201ac841850b0d7201ac39890850cfe1a3471340358e6228f41608cc4801b415c00684dd210d00361a19057013600d481b9083202240a438a85dd001a17d447783050c2d00d626983490686001c83f84d300d600d47b59037202201bc814403589a601ac86b8f85215640b401a835900f61c1c07190f703b2458a03dc1ad00f604dc26390f88153188440d8199086102966ce8d8f0c59026e15290570bbe0a240f54069850200ec2d5828f015101262e0801b038900de373803680574d6c616402389821334282401784a200aa009c4bb09a2004c00182610e4e179c04d8069222e4a3c2668601014a008c99e846908c2005c22b804910d607941874049846e08bc0248550804702b401185c5014902b691780a58c1a142c39380230026000c13084d10136179c94785fd0c02135405280ad016a38847038b710636040c6b840b58d72034c58f8b6b22ee03441d28af701ee273c48e88df016a0fbc5b740f78dce1b945a18de516d9034e35c80d31c12348408180d1074a31c407b86e70dca36946f28e1281ef273c48e88df016a0fbc70d40d384b61ae418d848d120a1b9c37280d302064ba46cf40d39ada37946a540ad9c16389c5ba810301ed029604d84bb0026000c13087270046133403484d10a16179c35c860d08d611a4230843d015a115c052811b1c4e2dd40698e22823711ac9d985ef0242046c12d839d114104862f7835f1c422dc4090896d091504863738853024233d208dc123120a046c1288d21076e2bf2091c35f0dce299c58c812181be0c2a08dc7b10e36241448e82211145029605292748027134400987270bce084a011c01d0e4e179c01141198c0200f4080c3d702ee4bf408085bd0b760bd4177923d28160f6499a811900361d52080c3c925fa0efc080411987ae0d5208bc52d0baa0f44435407d839a02dc9ee807c821f5274973853d05aa2582081c29322ed038e2f480e2814705ac12f80a3132a023447440b381663e02080c75901a103fe5ed83cb0a5e282c1fb407b86b201ec89540fb8f4e092c2f885130b5103b602e835f042a05ac1ea825f010e0a2c8fd853a81d70c0c15f40d58de61ada069c65b0f6a2282066c3070ee60c22064ce27070a376a05cc2f1007502d62b68e6c816305a46ec40ab804e28a200ac0150531028e0c881be810b00541f34017802e021204cc2550b0500b601683168103146c040409584f60572049d1b5079600ea048c5210665023e36486d510d5021601380ab08e501fe6d98bed06ee364a00dc0150036005c3fd40678592277a031c003058d017e7148b77063635da005c00b0022000c04b82db05121f0c89f87c311c2340c259810302a9002e0088003012e002c2cd806307d20a243e1835f1132121c02f82cd0fe9017e1af812b0dee1c847bf400b85e2188c00180b500be004403183e90c3a002c2da814e80c700440018097036a06e47a0405b93ca415a022c3b9078500de10b88d6805f0ff4017803b0182481414081fb053646440178037018200ec0fd8cf9003a004428c402f805e00de02e8bbc805f252c017803700760304902829124ae13e408f8e89008a016c3fd80dc80b71ca404c87230e59015e003811e808b0b1c01d40378182481408f8e89003a28846fc80d308a500be02e80c1007600449a781fb005e0074690402f8dea5102015c4f30e39007e090802b0012226c00f84dd0056002421d803700ca00bc04740378056002400f84dd087613642638045012605cc99080572092016c01b85e50161016e3c18cfc80af007401580090586015c91e90171a8500be0158604803f00ac022801f06ea019c1aa8085098a1bfc048401f8056002400f9047005e02141ab8087012900be015800900fe06c40178d870fd5007e022802b00120d542f584c5003e016c049806300ca361c8248a410f0613b404b405b812a4124043935f008a00ac00483550bd6131426b801f1f920b8452480a3071d007e1618827003e016a051c7191f9206ac05180871811028e042804501224e6417a875b0d5a438a04ac02b0012045c823868d0225) (ReplayFast.packedGroup 6 0xdcc00c8b730f6e00e4a3480af07ba0d7c00d867b0d060bc40e582c905a62dc4955886110c621bc2bf87fb28ca1b8400a8e851125006e00d814d07da00c41b98b730f6e00e4a3489b7015e17dc2af816716e20cbc3cc81431d0a00d2018c3ed1e9251a200cc3ed136e51a4057835f007a00841b9804500320b5400d808d018a0134a3782bf038a18040288729007e0594320402187aa028a00cc0af07da26dca348021007a19845bb835f00662d4402282d302e20064018404587da51a401e82f08033035c1f6835f05920b54955886110de51940c38019008a0b0414983010c8215a40a081bd0e61011631089610676190200cc2c70c4e0062010c021010e0cbca378084807b0fb44db9469015e037c07080cf06e6011401e8021010e03aa01ec3ed28d2011417580bb015e26dc06b835f02e200f41aa86d7030d011605d835f015e0fb44db946900662d4406b8435106e01cc0b8803d030e0f8c04f8b7703fa30dc5b8403d86be00c40b880af07da26dca34803316a20ec441d80d7168600e45b98be710e621dc4378855102621843878557007a0cac989918307322db45b78737096100f61af80af07da26dca34803316a20ec45b987b7007200b41a88b770d72013c5b784ab15a100ce78280df006500e61f6825d04aa093c5b8802502d22bda01bc2b71c2500d61f680bf00360534a3489b7015e0f741af8033006a003412c83231b4a268c0bc83730762073471d8877102607dc0838229030605cc012403587da2d0c0c3803502f22bda01ac35f015e0fb44db9469003600cc5a880bf0dce30bc12783b11c7621bc05286590c8a0e5c5bb403385a20f040ee808505b900b61eb834d0696057c303402786560ec40e6838d07da26dc1918259015e1cfc9c6886510d22184431885510de519401389a301924bec1478a55293a009423b8008804f1eb41f69469136e02bc1ee835f004e043ca2740278656326c6d293df23ce384c377818b0afe143c114402387da51a41e083ed015e51a416882ee801b36cc1918dc080070034001899d001a1f2c0ed400d806a51b40168023004e003413887c70842347a016c023132248bc0194027958a00cc9588d1e801b008c006922f1a3e36fc711935b17460f2c2208c6f1c4a0ed48594023807a008c01a85932766003401b8f0704ae4d6c5d18421079600b402f87890f0e0fdc0e5822b004e13dc1d4804b0656011418d8da5084a389a01bc59327664ac401b8ae317da096c9ad8ba300722e8201bc5932766095c02a92b113224d6c5d183cb084a00dc0778c730ef238aa02ad2b11322364c9ad8ba318a2072c6d4403d804600d42c993b3001a16ac5de8d2313221842011c0350b264ecc8c78ca30f8e08bc48f80c10b5630b489c8ba31e7a0b2401140398396302a01ac00d26b62e8c9178035123e0f2c21083f70f4a1e243c38249045600e4783805f005a00cc01e802709ee0ea4195804500960c6c713831f1b49012e5a180fb16e901166ba831f1a9500f62af81cb002e144c99d4039a2ee295491f82810072302c7148e2b1c4a154c6d44039906e0b248bb828114aa00e47118dbf18de30149c38da2807320dc1648a550072151c99d925f0a260b2c5a688db11ae102c4308d932556314201cc03706c231cc6288425174100de5f68dc3084a364a01ad22f17464d6c00685ab082a347c6928c2d22ee20dc03482c91d6a463c1b0804519fd00369cc919d25421f04006935b24ce0ee461685ab082a347c6928cff0ef220da019ce2116e20c6c6b8402d95ee31c418d8c40804f37045a8831b1aa900368ce87c10f4a4a8413493991182499c1dc80f10b56348468c8d1f163e34946918cff1322196c58283df0e7e00dc676400180120af40068001004e14ac0e24027801a000ca34800107c6002415e80d1059e4ecc13f802501ba142c0098355081a0ebc1e08a27004e316c6ec81cb1b65009e0138323153638846388dc1153e20c2013cb430ed62dc2012cbef180e0c8c5714019804e006428b8d9b031e319c4354001800651a400482bd01a20b3c300800d2766445c2ba8051021a053c2ec9057024e000444884191fa1003600480032766003484285e31aa20af401282a520fe40dc7b59065035a01541b19084804b000c9d982a51ed6246c44387e900720d7c0048d5120ca0154a088839034646a4012829113f20df2012c5ab01a2247c21084bd0f1203fa004c00327660afc97880090b56034448f9267079610841fb8789045a212c83f801301fe12f4307400980064ecc15f92f1054a00248329011206e0d7c30682f71d3e20ac4148885120600944478563005a3f4427f808700c20d4c00a86590f1617ec2108935289e09fc449897b12c2023c28584cf0d2a421c3438931210100b643d9056804b0304a34830d061211ec9ad83b901f2198c13b82e6804734941b08cfe8023036408f90850022420c0119057004a11640068a05002204142ed8f9b20e20c144854025a102008c006809b00220c147cd81051fa224cc3f989010fda1f5400890830bb61862011cbff00ba16145ff801101b200b402e8029011612a420881631d66009497282f101b2004413b8469051a008a016cf9b210641942f98305039d009606c841100b6421c81b80e72105007e33a9284801b003482b809b09a6009426c801f09ba00b4870875d21c9)))) (q (q (ReplayFast.packedGroup 6 0x344a3484071b6600546ca802516b6094c0008893017e0ef400c8ddf00360f541b9800f021240da00dc00301a251a420380150002224c7a48711205d003e1da873f039a060c3d780b70c8e0b2432d88371ba5000600189b701a2006c1499469001a00c40008ddf07ae1b4408080888003000ca3489b700420dcc00680151b2a0004012818316b6094c0138db3077a006401a8031000600841b99469136e0344006855f1bb21b5c7428deb018e1bcc313800e806b1cfc1da80d100fa13cc07280e9235a023c6e980911bb100c60019469136e00841b9800d002a3654000802503062d6c12980271b66034400d8293077a00642ab80c31bbe1c4439f80310d0601f40e180e501d237640478dd30a4219d415840318032000c00689b728d200040618ddf0f52008401387110aae0dcc5ad802504a636cc36b840e8043000c4db80d100360a44a34835f01c20f541fa897d011e0b4c484840c8003000400189b728d203840104001800600340138db3002a36545ad946901a200641b9824d039a00040188435106e0adc6e98dd501d2196c1bd8ddf0f520d72018c003136e51a400080c5004e034400d82910526005416a82d306020c0c1af82c70ad213fc3988641037a0cec1a04001801a000c5ad8373049a009c6d9801b28d226dc06882bd0c4e145c08b886b1bb2143400085cb039620dc06d8dde804f000c0689469136e0d7c019401b800626dc160800301a245dca34888f136e0d7c4b086f31d0a000200ac00328d226dc068835f051e223c00a8c9b007e0b1200ac00328d203444db828f0ac600341af801b0b26009c05886e9057e0f5400a80cb264215e2013c027000626dc06b80d0804f000c1b9800d004e36cc0e683df16b6093400c80bf0f5e26dc0688a551ba6196c0749469051e158c0128a3f002a375415f81850dca27dc327873f0cc2377a013c00328d203444db828f05a20cc4066401b800626dc0688a5500025272001c019000600ec00d8b0d063632749588093130a2e8c1e591d500ce03ba00dc0190642000c01d84b525622d4491783d325222dc45bb8af700360b24011ce5b10d9006e1e580ee8033003454d8d21153e376c0018cc3096a4ac46e08019106e0f4c714922f252238849d9883118e100660068ddb1a42000c66184b5256237045b982c9153e348454d922f07a64a447108e2918e20ed4194400d86be0fb405789b728d2006412c83230046003400d803d1c521eb439f8027017600c4434886110c61fdc4378921007200d416482d5006e011401240379c1203a400d825907ba0d7c06b8da51346015404f8c710252045201ace0901d209641ee83ed25ce00dca2789a30afe027c32c8115227201d428b4031804e0064191803d1c521eb41f68023001a51a44db80af06be00d401c8e0900961964337867300624b9c01b944f134619144bd88d7186e142c4278e20806f0fb421a92e71b4a513c4d186ef006d012e05783ed136e51a400c8323004e00d4011800d007a38a401892e72272513c4d1822f047a3d02018c2c9255600c201cc3ed22ee19d40818a55106e0a442c4944f13460b5417581710ad20d5201ac3ed0032008c0068323007a38a439f801b015e012c1cd82c9106e382407480af07da26dc00c8023001a0c8c00d803d1c521cfc025839b05924b9c41b8435271a0cac12c87ad07e621dca3483dd0452013401c80251c260adc01a834b091e0f5471093b303020dca026c2290736060c16492e71b49012e013801906460fb4011800d28d20734018c0e118e1009e1f6804b06e600c400c8323007a38a4011800d004e1cfc00d825928d226dc05783dd009a3694027805124f601560e6873f255602dc434818b1026384c7a981f70ba23882028c04f07da012c1b9803100320c8c01e8e2900460034a3489b7015e0d7c08480e903fa382471086750b12149a027c01906460f7405783ed136e0964011800d003600f4714873f00960dcc013804d0062513c7c8404d851e2954973836b1c120b240be808280970fb400c8023001a0c8c00d9469136e02bc1af83d5004225f401282d5205e0116a2780c9293a00fe29e896080630064088810707da008c0068323007a38a439f801b153e2a6c12c9469136e02bc17b83dd06be009c0e692bb1c4200c42ae8e1b0102300c7098e09007202dc11482c9109221dc08594650cb24b9c2c48527289d00e600c832307da26dc05781850316009406b8da480631cfc3d6801b05e20b24955879510c2053449289ad0ecd006e1d983b11c520704638401987da51a40578019080e2d4200cc3ed00620dcc00c802500722dcca3489b7015e0f741d881cd003602ec01e8b7701be033c01f80bf050e2d0c1bb818317ce21cc43b8855102608a47a980e516e2358c742403f87da51a400d80bb007200c41b9803d16ee037c0e683b1003200944db80af013221dc437881310c21c3c0fb8f2f2556155c2ae814d06560b245b783510dbe1b340ab80f2807b0fb4106946880370fb4a34801b0cc22dda00dc3ed00620dcc5b987b70032009401e873f076200e400d803f017e0e1404c876510de1ae4204403f871a1b5c1a8840f0abe2dc474284e10df24f7a01ec73f07da00c41b98019004a2dcc3db803928d20f7433d868305e2072c1648b7125562184431886f0afe05fc3708e85017d006e39f83ed0062) (q (ReplayFast.packedGroup 4 0x16400dc179081900663468000802f000403c8b710bda330200ac0d11a060002006c001102e0342001c00101a2205c001852b0019003e000807904610036001851f000201e401d80d100060024285866b001e2b740b98015012a1db4941800c802b000403c803b03620d3c6e8800d801a331c6608c1d1196005c655400d800219e402c831d14e629dc0068dd8801f000c000807900760344004850b0cd619e400a81b102a206dc1ff804305e20b24168830100321d8400780588033081423440158006000403c803b01a20024285800101a219ac03c803b0cf20d7c0b9849b0c361d84920928300b20b24007c525063a29cc53b800d98b636cc4c68dde801319ac3cf920100260402001c0d100020014346400186be003400c800301a226dca348b5b002a365400080bf0f5e003c0198db300360f440768373049a07340108dd90a1a00240e58ddf0c0e046451e402181a20f440198db304d6090c0108293052200942c483e50091009613587990cb219d46e98499129203a46ef835d1ba900862b183e5057d006e2858003001a0d7c06889b728d2003c0198db3002a365400080bf0dce2d6c29481730a3e37642868dd504b6471c0c588db10aa00241408367065600b41a58ddf07aa072c1b94009a2ee0024160400f800651a41068003001a) (ReplayFast.packedGroup 3 0x16137945d0cee152c376400380021214015800100ba2ef49178d1f04ae00bc66e934f1a4646c469288b1003a348450193550f120ebc38e80a111ae33b41dc8cff0e7e008c0e682fb0c850006000807900760aec000868d01a20004002801300f200ec001913b01fa223c003802907d20eb4a0b804100163dcc0a7858d24ed001e0028013227608f4335835f00a6011c4c085e9000e2c3465a8bad12de48444ba400380020344335807900760054001800f0f3e00240024003801a005c001800100f20054399809701a200ec00c80050026142c010801b196a2fbc03b8f62803700ec18e94a100363072010c757161a))) (q (ReplayFast.packedGroup 2 0x1a005c00101a203d401783af00ba007416482eb088a02f48d9945d293a0924005944f00fe23d4011893480170004068802f24f2017400e852528821b4c6038dc11bb636941f981cd03060d92004c0f522ee0c1c00382eb28b9001e008801d000d001600880f5003a4a1400f82d111ba0014003c11317fd) (q (ReplayFast.packedGroup 1 0x400180d1005e0024140801d141e0014008927900ba0f5c00382eb0016111405e8c5b18e22e84a4e89cb21b9001e000800301a200bc07a883709e2) (ReplayFast.packedGroup 0 0x8003270a034417f802e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34290 : (runProg 6 (evenMask 217) (s34290,get4 s34290 0) p34290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h24 h36 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,Z7158,(R u1 Z3 1)⟩,⟨Z704,(R (R (R Z4274 u22 22) u36 36) u100 100),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5015 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z5752,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3635,(R (R (R Z7274 u18 18) u82 82) u104 104),(R Z167 u36 36)⟩,⟨Z917,Z4544,Z917,Z917⟩,⟨(R Z2027 u104 104),Z5189,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u24 Z2874 24),Z6108,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3817,(R Z7826 u104 104),(R u79 Z346 79)⟩,⟨Z1167,Z4767,Z1167,Z1167⟩,⟨Z2236,(R Z5359 u22 22),Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R Z6472 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4061,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1411,Z4891,Z1411,Z1411⟩,⟨Z2401,Z5496,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z6865 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3467,(R (R Z7197 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R Z4308 u22 22),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5070,Z1765,Z1765⟩,⟨Z2682,(R (R Z5783 u36 36) u100 100),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u1 Z206 1)⟩,⟨Z967,(R (R Z4580 u36 36) u100 100),Z967,Z967⟩,⟨(R Z2108 u42 42),Z5219,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2930 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3866,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1201 24),(R Z4791 u22 22),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2274,(R (R (R Z5379 u22 22) u36 36) u100 100),Z2274,Z2274⟩,⟨Z3099,Z6584,Z3099,Z3099⟩⟩,⟨⟨Z562,Z4112,Z562,Z562⟩,⟨Z1480,(R (R Z4911 u36 36) u100 100),Z1480,Z1480⟩,⟨(R Z2502 u104 104),(R (R Z5611 u36 36) u100 100),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R (R (R (R Z7236 u18 18) u82 82) u92 92) u118 118),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4357,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R (R Z5092 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z5864,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3724,(R (R Z7653 u92 92) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4688,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2168 106),(R (R Z5273 u36 36) u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6212 u18 18) u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,Z4827,Z1287,Z1287⟩,⟨Z2318,(R Z5414 u22 22),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z613,Z4184,Z613,Z613⟩,⟨(R u90 Z1531 90),(R Z4946 u22 22),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2529 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7032 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R (R Z7256 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z4464,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5144,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u63 Z2824 63),Z6008,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3763,(R Z7714 u104 104),(R u102 Z293 102)⟩,⟨Z1070,Z4740,Z1070,Z1070⟩,⟨(R u106 Z2184 106),(R Z5323 u22 22),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3018,Z6280,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z489 106),Z4028,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1361,Z4854,Z1361,Z1361⟩,⟨(R (R Z2369 u38 38) u42 42),Z5458,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3196,(R (R Z6748 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z4241,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4979,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z5726,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z7110 u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R Z7168 u118 118),(R u1 Z7 1)⟩,⟨Z710,(R Z4284 u22 22),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5019 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z178,Z3642,(R (R Z7278 u18 18) u82 82),Z178⟩,⟨Z939,Z4548,Z939,Z939⟩,⟨Z2039,(R Z5195 u22 22),Z2039,Z2039⟩,⟨(R (R Z2906 u104 104) u118 118),Z6140,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u24 Z363 24),Z3842,(R (R Z7832 u104 104) u118 118),(R u24 Z363 24)⟩,⟨(R Z1177 u88 88),Z4772,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R (R (R Z5363 u22 22) u36 36) u100 100),Z2241,Z2241⟩,⟨Z3073,(R Z6492 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z525 15),Z4076,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1415 u26 26),Z4896,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5504,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R (R (R Z7220 u18 18) u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z741 15),Z4324,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),(R Z5076 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2691,(R (R Z5787 u36 36) u100 100),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z225 65),Z3690,(R Z7346 u104 104),(R u65 Z225 65)⟩,⟨(R u24 Z976 24),Z4628,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u106 Z2115 106),Z5247,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2946 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4796 u22 22),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u106 Z2281 106),(R Z5393 u22 22),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3114,(R Z6604 u104 104),Z3114,Z3114⟩⟩,⟨⟨Z580,(R Z4126 u22 22),Z580,Z580⟩,⟨Z1496,Z4924,Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R (R Z5616 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z6971 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,(R (R Z7243 u18 18) u82 82),(R u65 Z68 65)⟩,⟨Z758,Z4362,Z758,Z758⟩,⟨(R Z1896 u38 38),Z5099,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z5872,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3733,(R Z7663 u92 92),(R u102 Z277 102)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R u106 Z2172 106),Z5299,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u90 Z2995 90),(R (R Z6220 u18 18) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3988 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1333 90),Z4835,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2330,Z5432,Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z6675,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4191 u22 22),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1535,(R Z4950 u22 22),Z1535,Z1535⟩,⟨(R u113 Z2533 113),Z5693,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R Z7260 u18 18) u82 82),(R u65 Z126 65)⟩,⟨(R u79 Z790 79),Z4496,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R Z5149 u36 36) u100 100),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6023 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,Z7723,(R u15 Z309 15)⟩,⟨Z1075,Z4748,Z1075,Z1075⟩,⟨(R u106 Z2188 106),(R Z5340 u22 22),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 Z3030 63),(R Z6404 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,⟨Z1381,Z4858,Z1381,Z1381⟩,⟨Z2377,Z5463,Z2377,Z2377⟩,⟨Z3201,(R (R Z6756 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z671,(R Z4254 u22 22),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4989,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z5731,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,(R Z7126 u118 118),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R (R (R Z7181 u18 18) u82 82) u104 104),(R u1 Z15 1)⟩,⟨Z716,(R Z4300 u22 22),Z716,Z716⟩,⟨Z1712,Z5044,Z1712,Z1712⟩,⟨Z2662,(R (R Z5775 u36 36) u100 100),Z2662,Z2662⟩⟩,⟨⟨(R Z189 u100 100),Z3649,(R (R Z7283 u18 18) u82 82),(R Z189 u100 100)⟩,⟨Z949,(R (R Z4568 u36 36) u100 100),Z949,Z949⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5203 u22 22),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6156,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z369 24),Z3848,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1187 24),Z4781,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2252,(R Z5369 u22 22),Z2252,Z2252⟩,⟨Z3083,Z6548,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4081 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1464,Z4900,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5587,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R Z6905 u18 18) u82 82) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R (R (R Z7228 u18 18) u82 82) u92 92),(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R (R Z4329 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R Z5082 u22 22),Z1809,Z1809⟩,⟨(R Z2697 u100 100),Z5826,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R Z7581 u104 104),(R u65 Z233 65)⟩,⟨Z980,Z4638,Z980,Z980⟩,⟨Z2122,Z5255,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3882,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1262 90),Z4801,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,(R Z5404 u22 22),Z2295,Z2295⟩,⟨(R Z3121 u92 92),Z6628,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z588,Z4144,Z588,Z588⟩,⟨Z1503,Z4934,Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z5650,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z6987,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,(R (R Z7247 u18 18) u82 82),(R u1 Z89 1)⟩,⟨(R u15 Z762 15),Z4425,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),(R (R Z5117 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z5950,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z285,Z3741,(R (R Z7669 u92 92) u104 104),Z285⟩,⟨Z1051,Z4721,Z1051,Z1051⟩,⟨(R u106 Z2176 106),Z5308,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u90 Z3004 90),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z470,Z4002,Z470,Z470⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z4839 u36 36) u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2344,Z5442,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z6696 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4202,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1540,Z4955,Z1540,Z1540⟩,⟨(R u113 Z2537 113),Z5705,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R (R Z7046 u18 18) u82 82) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R (R (R Z7265 u18 18) u82 82) u104 104),(R u65 Z130 65)⟩,⟨(R u79 Z794 79),Z4512,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1984,(R (R Z5154 u36 36) u100 100),Z1984,Z1984⟩,⟨(R u127 Z2849 127),Z6052,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R Z7728 u118 118),(R u79 Z328 79)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z4753,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2199,(R Z5346 u22 22),Z2199,Z2199⟩,⟨Z3042,Z6428,Z3042,Z3042⟩⟩,⟨⟨(R u106 Z500 106),Z4046,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1392 u92 92),(R (R Z4864 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2383 102),(R (R Z5469 u36 36) u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3225 u118 118),(R (R Z6760 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z689,(R Z4262 u22 22),Z689,Z689⟩,⟨(R u24 Z1624 24),Z5004,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2595 49),Z5741,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,Z7141,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R (R (R Z7186 u18 18) u82 82) u118 118),(R u65 Z21 65)⟩,⟨Z720,(R Z4304 u22 22),Z720,Z720⟩,⟨(R (R Z1736 u36 36) u42 42),Z5061,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2670 u36 36),(R (R Z5779 u36 36) u100 100),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z193 u100 100),Z3665,(R (R Z7287 u18 18) u82 82),(R Z193 u100 100)⟩,⟨Z960,(R (R Z4576 u36 36) u100 100),Z960,Z960⟩,⟨Z2096,(R Z5207 u22 22),Z2096,Z2096⟩,⟨(R u49 Z2917 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z390,Z3860,Z390,Z390⟩,⟨(R u24 Z1191 24),(R Z4786 u22 22),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R (R Z5374 u22 22) u36 36) u100 100),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3091,Z6568,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),Z4098,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z4905 u22 22),Z1470,Z1470⟩,⟨Z2477,Z5605,Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R (R Z6909 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R (R (R Z7232 u18 18) u82 82) u92 92),(R u1 Z39 1)⟩,⟨(R u79 Z749 79),Z4340,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5086 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z5856,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3706,(R Z7640 u92 92),Z244⟩,⟨Z990,Z4676,Z990,Z990⟩,⟨(R u106 Z2164 106),Z5266,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2965,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z3902,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1268 90),Z4809,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2312,(R Z5410 u22 22),Z2312,Z2312⟩,⟨(R u63 Z3125 63),(R (R Z6648 u104 104) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z602,Z4168,Z602,Z602⟩,⟨(R u90 Z1527 90),(R Z4940 u22 22),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2525 113),Z5660,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z7018 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R (R Z7251 u18 18) u82 82),(R u1 Z101 1)⟩,⟨(R u15 Z766 15),Z4440,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1955 102),Z5134,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,(R (R Z5964 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z289 102),Z3759,(R Z7679 u92 92),(R u102 Z289 102)⟩,⟨Z1058,Z4734,Z1058,Z1058⟩,⟨(R u106 Z2180 106),(R Z5315 u22 22),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),(R (R Z6232 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4010 u36 36) u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1343,Z4848,Z1343,Z1343⟩,⟨Z2351,Z5451,Z2351,Z2351⟩,⟨Z3184,(R Z6719 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4214 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1545 90),Z4962,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2541,(R (R Z5713 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3324,(R (R (R Z7051 u18 18) u82 82) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3619,(R (R (R Z7270 u18 18) u82 82) u118 118),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4516 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z5169,Z2015,Z2015⟩,⟨Z2859,Z6100,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3811,(R Z7822 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1130 24),Z4763,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2214,(R Z5350 u22 22),Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z6460 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4057 u22 22),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1401,Z4879,Z1401,Z1401⟩,⟨(R u102 Z2389 102),Z5484,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3229 u118 118),(R Z6819 u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z693,(R Z4268 u22 22),Z693,Z693⟩,⟨(R (R Z1654 u88 88) u92 92),Z5009,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2610 49),Z5748,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7152 u104 104),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,Z7163,(R u1 Z4 1)⟩,⟨Z705,(R (R (R Z4275 u22 22) u36 36) u100 100),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5016 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z172,Z3637,(R (R (R Z7275 u18 18) u82 82) u104 104),Z172⟩,⟨Z922,Z4545,Z922,Z922⟩,⟨(R Z2028 u104 104),Z5190,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u24 Z2875 24),Z6120,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z349,Z3823,(R (R Z7828 u104 104) u118 118),Z349⟩,⟨Z1168,(R Z4768 u22 22),Z1168,Z1168⟩,⟨Z2237,(R Z5360 u22 22),Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R Z6474 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4063,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,Z4892,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5497,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R (R (R Z7200 u18 18) u82 82) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z730 15),(R Z4310 u22 22),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1782,Z5072,Z1782,Z1782⟩,⟨Z2684,(R (R Z5784 u36 36) u100 100),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z207 1),Z3686,(R Z7335 u92 92),(R u1 Z207 1)⟩,⟨Z969,(R (R Z4582 u36 36) u100 100),Z969,Z969⟩,⟨(R u106 Z2110 106),Z5236,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z6186 u18 18) u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3868,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),(R Z4793 u22 22),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2275,(R (R (R Z5380 u22 22) u36 36) u100 100),Z2275,Z2275⟩,⟨Z3105,Z6587,Z3105,Z3105⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨Z1482,Z4917,Z1482,Z1482⟩,⟨Z2503,(R (R Z5613 u36 36) u100 100),Z2503,Z2503⟩,⟨(R u127 Z3263 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R (R (R Z7237 u18 18) u82 82) u92 92),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4359,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),Z5094,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z5867,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3725,(R (R Z7660 u92 92) u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4692,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2169 106),(R (R Z5274 u36 36) u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6214 u18 18) u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3980,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1320 90),(R (R Z4828 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2319,(R Z5415 u22 22),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6668 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4188,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u90 Z1532 90),(R Z4947 u22 22),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),(R (R Z5670 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R (R Z7257 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u79 Z787 79),Z4468,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5145,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u63 Z2826 63),Z6012,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z294,Z3764,(R Z7715 u104 104),Z294⟩,⟨Z1071,(R (R Z4741 u36 36) u100 100),Z1071,Z1071⟩,⟨(R u106 Z2185 106),(R Z5324 u22 22),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3023 63),Z6292,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4032,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1364,Z4855,Z1364,Z1364⟩,⟨(R (R Z2370 u38 38) u42 42),Z5460,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3197,(R (R (R Z6752 u18 18) u82 82) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z4242,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4980,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z5728,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R Z7111 u92 92) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R (R (R Z7176 u18 18) u82 82) u92 92),(R u1 Z8 1)⟩,⟨Z711,(R Z4292 u22 22),Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5020 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z5766 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z179,Z3644,(R (R Z7279 u18 18) u82 82),Z179⟩,⟨Z940,(R (R Z4557 u36 36) u100 100),Z940,Z940⟩,⟨Z2040,(R Z5196 u22 22),Z2040,Z2040⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6144 u104 104),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z364,Z3843,(R Z7846 u118 118),Z364⟩,⟨(R Z1179 u88 88),Z4773,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2242,(R Z5365 u22 22),Z2242,Z2242⟩,⟨Z3074,Z6536,Z3074,Z3074⟩⟩,⟨⟨(R u15 Z531 15),Z4077,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1418 u26 26),Z4897,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5505,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6894 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R (R Z7222 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z742 79),Z4325,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R Z5077 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2694 u100 100),(R (R Z5788 u36 36) u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R Z7382 u104 104),(R u65 Z226 65)⟩,⟨(R u24 Z977 24),Z4632,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u106 Z2116 106),(R (R Z5248 u36 36) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2947 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3879,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1235,(R Z4797 u22 22),Z1235,Z1235⟩,⟨(R u106 Z2284 106),(R Z5394 u22 22),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3118,Z6608,Z3118,Z3118⟩⟩,⟨⟨Z581,(R Z4128 u22 22),Z581,Z581⟩,⟨Z1497,Z4926,Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z5638,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R (R Z7244 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R u15 Z759 15),Z4363,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1899 102),Z5100,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),Z5882,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z281,Z3735,(R Z7666 u92 92),Z281⟩,⟨Z1037,Z4710,Z1037,Z1037⟩,⟨(R u106 Z2173 106),Z5303,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u90 Z2998 90),(R (R Z6222 u18 18) u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4836,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2338,(R (R Z5433 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6676,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4192 u22 22),Z618,Z618⟩,⟨(R u90 Z1537 90),(R Z4951 u22 22),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2534 113),Z5700,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R Z7261 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R u79 Z791 79),Z4500,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,(R (R Z5151 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R (R Z6034 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3773,Z7724,(R u15 Z315 15)⟩,⟨Z1110,Z4749,Z1110,Z1110⟩,⟨Z2189,(R Z5341 u22 22),Z2189,Z2189⟩,⟨(R u63 Z3035 63),Z6416,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4040,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1388 u92 92),(R (R Z4860 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2378,(R (R Z5465 u36 36) u100 100),Z2378,Z2378⟩,⟨Z3213,(R (R (R Z6757 u18 18) u82 82) u104 104),Z3213,Z3213⟩⟩,⟨⟨Z681,(R Z4255 u22 22),Z681,Z681⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4991,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z5738,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7138 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R (R Z7183 u18 18) u82 82),(R u1 Z18 1)⟩,⟨Z717,(R Z4301 u22 22),Z717,Z717⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5051,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2665,(R (R Z5776 u36 36) u100 100),Z2665,Z2665⟩⟩,⟨⟨(R Z190 u100 100),Z3651,(R (R Z7284 u18 18) u82 82),(R Z190 u100 100)⟩,⟨Z950,(R (R Z4570 u36 36) u100 100),Z950,Z950⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5204 u22 22),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6164 u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u24 Z372 24),Z3854,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1188 24),Z4782,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2261,(R Z5370 u22 22),Z2261,Z2261⟩,⟨Z3085,Z6552,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4082 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,Z4901,Z1465,Z1465⟩,⟨Z2454,(R (R Z5588 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R (R Z6906 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3514,(R (R (R Z7229 u18 18) u82 82) u92 92),Z35⟩,⟨(R u79 Z746 79),(R (R Z4330 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z5083 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2698 u100 100),Z5827,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R (R Z7636 u92 92) u104 104),(R u65 Z237 65)⟩,⟨(R u24 Z987 24),Z4640,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2125,Z5257,Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3883,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1264 90),Z4802,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,(R Z5406 u22 22),Z2300,Z2300⟩,⟨(R Z3122 u92 92),(R Z6632 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z590,(R (R Z4150 u36 36) u100 100),Z590,Z590⟩,⟨Z1504,Z4935,Z1504,Z1504⟩,⟨(R u49 Z2519 49),(R (R Z5653 u36 36) u100 100),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3271 63),Z6989,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R (R Z7248 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4427,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1906 102),Z5124,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z5960,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3746,(R (R Z7670 u92 92) u104 104),(R u102 Z286 102)⟩,⟨Z1052,Z4724,Z1052,Z1052⟩,⟨(R u106 Z2177 106),Z5309,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z3005 106),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4004,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4845,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2345,Z5443,Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z6700,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4208,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1541,(R (R Z4956 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u113 Z2538 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R (R Z7047 u18 18) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3616,(R (R Z7266 u18 18) u82 82),Z139⟩,⟨Z810,(R (R Z4513 u36 36) u100 100),Z810,Z810⟩,⟨Z1990,(R (R Z5155 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6076 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3795,(R Z7730 u118 118),(R u79 Z331 79)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4756,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2204,(R Z5347 u22 22),Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z6432,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4048,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1393,(R (R Z4865 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z5470 u36 36) u100 100),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3226,(R (R Z6761 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z690,(R Z4263 u22 22),Z690,Z690⟩,⟨Z1629,Z5006,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z5742,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z7143 u118 118),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R (R Z7187 u18 18) u82 82),(R u65 Z22 65)⟩,⟨Z721,(R Z4305 u22 22),Z721,Z721⟩,⟨(R (R Z1737 u38 38) u42 42),Z5062,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2671 u36 36),(R (R Z5780 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z194,Z3666,(R (R (R Z7288 u18 18) u82 82) u118 118),Z194⟩,⟨Z964,(R (R Z4577 u36 36) u100 100),Z964,Z964⟩,⟨(R Z2104 u42 42),Z5211,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2920 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3861,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 Z1192 24),(R Z4787 u22 22),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2269 106),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3092,(R Z6576 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),Z4100,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z4906,Z1471,Z1471⟩,⟨Z2478,Z5606,Z2478,Z2478⟩,⟨(R u127 Z3258 127),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R (R (R Z7233 u18 18) u82 82) u92 92),(R u1 Z40 1)⟩,⟨(R u79 Z750 79),Z4348,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5087 u22 22),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z5857,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3716,(R Z7642 u92 92),Z247⟩,⟨(R Z994 u18 18),Z4680,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R u106 Z2165 106),Z5267,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2966,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z437 65),(R Z3910 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1271 90),Z4810,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2313,(R Z5411 u22 22),Z2313,Z2313⟩,⟨(R u63 Z3126 63),(R Z6652 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z606,Z4172,Z606,Z606⟩,⟨Z1528,(R Z4941 u22 22),Z1528,Z1528⟩,⟨(R u113 Z2526 113),Z5661,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3581,(R (R Z7252 u18 18) u82 82),(R u1 Z102 1)⟩,⟨(R u15 Z767 15),Z4452,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1957 102),(R (R Z5138 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),(R Z5984 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3760,(R (R Z7680 u92 92) u118 118),Z290⟩,⟨Z1059,(R Z4735 u22 22),Z1059,Z1059⟩,⟨(R u106 Z2181 106),(R Z5316 u22 22),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u90 Z3009 90),Z6256,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4012 u36 36) u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1344,(R (R Z4849 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2352,Z5452,Z2352,Z2352⟩,⟨Z3188,Z6726,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4216 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1550,Z4963,Z1550,Z1550⟩,⟨(R u49 Z2542 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z7052 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3620,(R (R Z7271 u18 18) u82 82),(R Z164 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4538,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,Z5178,Z2016,Z2016⟩,⟨(R u24 Z2863 24),(R (R Z6102 u18 18) u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,(R Z7823 u104 104),(R u79 Z341 79)⟩,⟨(R u24 Z1132 24),Z4764,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2217,(R Z5351 u22 22),Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6461 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4058 u22 22),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1402,Z4881,Z1402,Z1402⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5486,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3235 63),(R (R Z6822 u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R Z4270 u22 22),Z694,Z694⟩,⟨(R Z1656 u88 88),Z5010,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2621 113),Z5749,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,(R Z7153 u104 104),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R Z7165 u118 118),(R u1 Z5 1)⟩,⟨Z707,(R (R (R Z4276 u22 22) u36 36) u100 100),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5017 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z173,Z3639,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z173⟩,⟨Z926,Z4546,Z926,Z926⟩,⟨Z2029,Z5191,Z2029,Z2029⟩,⟨(R u24 Z2878 24),Z6132,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z353,Z3829,(R Z7829 u104 104),Z353⟩,⟨Z1174,Z4769,Z1174,Z1174⟩,⟨Z2238,(R Z5361 u22 22),Z2238,Z2238⟩,⟨Z3068,(R Z6476 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),Z4064,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z4894,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5499,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6868 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R (R Z7201 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R Z4312 u22 22),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R Z5073 u22 22),Z1783,Z1783⟩,⟨Z2686,(R (R Z5785 u36 36) u100 100),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R (R Z7336 u92 92) u104 104),(R u1 Z213 1)⟩,⟨Z970,(R (R Z4584 u36 36) u100 100),Z970,Z970⟩,⟨(R u106 Z2112 106),(R (R Z5237 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2940 113),(R (R (R Z6188 u18 18) u82 82) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3873,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4794 u22 22),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2278,(R (R (R Z5381 u22 22) u36 36) u100 100),Z2278,Z2278⟩,⟨Z3108,Z6588,Z3108,Z3108⟩⟩,⟨⟨Z578,Z4120,Z578,Z578⟩,⟨Z1490,(R Z4921 u22 22),Z1490,Z1490⟩,⟨(R Z2504 u104 104),(R (R Z5614 u36 36) u100 100),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,(R (R (R Z6915 u18 18) u82 82) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R (R Z7238 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z755 79),Z4360,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),Z5097,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z5869,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3726,(R Z7661 u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4696,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2170 106),(R (R Z5275 u36 36) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6216 u18 18) u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3982,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1321 90),Z4832,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2326,(R Z5416 u22 22),Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6670,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4189 u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u90 Z1533 90),(R Z4948 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),(R (R Z5671 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R (R (R Z7258 u18 18) u82 82) u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z788 79),(R (R Z4476 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5146,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u127 Z2834 127),Z6015,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3765,(R (R Z7716 u104 104) u118 118),Z300⟩,⟨Z1072,Z4745,Z1072,Z1072⟩,⟨(R u106 Z2186 106),(R Z5325 u22 22),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3024 63),Z6328,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4034,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1366,Z4856,Z1366,Z1366⟩,⟨(R u106 Z2375 106),Z5461,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3199,(R (R Z6753 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),Z4243,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4981 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z5729,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R Z7121 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R (R Z7177 u18 18) u82 82),(R u1 Z9 1)⟩,⟨Z713,(R Z4296 u22 22),Z713,Z713⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5030,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R (R Z5767 u36 36) u100 100),Z2647,Z2647⟩⟩,⟨⟨Z181,Z3645,(R (R (R Z7281 u18 18) u82 82) u118 118),Z181⟩,⟨Z941,(R (R Z4558 u36 36) u100 100),Z941,Z941⟩,⟨Z2050,(R Z5197 u22 22),Z2050,Z2050⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6148,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u24 Z365 24),Z3845,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1180 u88 88),(R (R Z4774 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2248,(R Z5367 u22 22),Z2248,Z2248⟩,⟨Z3075,Z6540,Z3075,Z3075⟩⟩,⟨⟨Z536,Z4079,Z536,Z536⟩,⟨Z1447,Z4898,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5506,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6896,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3508,(R (R Z7226 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z743 79),Z4327,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5078 u22 22) u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2695,Z5824,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z227 65),Z3696,(R Z7416 u104 104),(R u65 Z227 65)⟩,⟨Z978,Z4634,Z978,Z978⟩,⟨(R u106 Z2119 106),Z5253,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2952 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),(R Z4798 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2287,(R Z5395 u22 22),Z2287,Z2287⟩,⟨(R Z3119 u92 92),Z6612,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z585,Z4132,Z585,Z585⟩,⟨Z1499,(R (R Z4927 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z5639,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z6977 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3559,(R (R Z7245 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z760 15),Z4364,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),Z5101,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2750 u118 118),(R (R Z5886 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u102 Z282 102),Z3737,(R (R Z7667 u92 92) u104 104),(R u102 Z282 102)⟩,⟨(R Z1046 u22 22),Z4712,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2174 106),Z5304,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z6224 u18 18) u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4837,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2342,Z5439,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z6684 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4194,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),Z4953,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2535 113),Z5702,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3300 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u65 Z128 65)⟩,⟨(R u79 Z792 79),Z4504,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,(R (R Z5152 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R (R Z6035 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3774,Z7726,(R u15 Z318 15)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4751,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2191,(R (R (R Z5342 u22 22) u36 36) u100 100),Z2191,Z2191⟩,⟨(R u63 Z3036 63),Z6420,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4042,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1389 u92 92),(R (R Z4862 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z5467 u36 36) u100 100),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3219,(R (R Z6758 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨Z686,(R Z4256 u22 22),Z686,Z686⟩,⟨Z1606,(R (R Z4992 u36 36) u100 100),Z1606,Z1606⟩,⟨(R (R Z2593 u82 82) u118 118),Z5739,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3373,Z7139,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R (R Z7184 u18 18) u82 82),(R u65 Z19 65)⟩,⟨Z718,(R Z4302 u22 22),Z718,Z718⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5054,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2668 u36 36),(R (R Z5777 u36 36) u100 100),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z191 u100 100),Z3661,(R (R (R Z7285 u18 18) u82 82) u118 118),(R Z191 u100 100)⟩,⟨Z951,(R (R Z4572 u36 36) u100 100),Z951,Z951⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5205 u22 22),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2912,Z6168,Z2912,Z2912⟩⟩,⟨⟨Z375,Z3856,Z375,Z375⟩,⟨(R u24 Z1189 24),Z4783,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5371 u22 22),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3086,Z6556,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4084 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1468,Z4902,Z1468,Z1468⟩,⟨Z2465,(R (R Z5598 u36 36) u100 100),Z2465,Z2465⟩,⟨(R u127 Z3255 127),(R (R Z6907 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R (R (R Z7230 u18 18) u82 82) u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R (R Z4331 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z5084 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2699 u100 100),Z5853,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R Z7638 u92 92),(R u65 Z238 65)⟩,⟨(R u24 Z988 24),Z4644,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2135,(R (R Z5258 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),(R (R Z4803 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2302,(R Z5407 u22 22),Z2302,Z2302⟩,⟨(R Z3123 u92 92),(R Z6636 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z593,(R (R Z4152 u36 36) u100 100),Z593,Z593⟩,⟨Z1510,(R Z4937 u22 22),Z1510,Z1510⟩,⟨(R u49 Z2520 49),Z5655,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3272 63),(R Z6990 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R Z7249 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R u15 Z764 15),Z4428,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1907 102),Z5127,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z5962 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z287,Z3756,(R (R (R Z7671 u92 92) u104 104) u118 118),Z287⟩,⟨Z1053,Z4728,Z1053,Z1053⟩,⟨(R u106 Z2178 106),Z5311,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u90 Z3006 90),(R (R Z6230 u18 18) u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4006,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4846,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2347,(R (R Z5444 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3175,(R Z6712 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z4210,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1543 90),Z4958,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2539 113),(R (R Z5711 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R (R Z7048 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3617,(R (R Z7267 u18 18) u82 82),Z141⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4514 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R Z5156 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6080,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3799,Z7731,(R u79 Z334 79)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z4757,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2210,(R Z5348 u22 22),Z2210,Z2210⟩,⟨(R u127 Z3049 127),(R Z6444 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4052,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1399,(R (R Z4866 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u106 Z2387 106),(R (R Z5471 u36 36) u100 100),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3227 u118 118),(R (R (R Z6762 u18 18) u82 82) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z691,(R Z4264 u22 22),Z691,Z691⟩,⟨Z1648,Z5007,Z1648,Z1648⟩,⟨(R u49 Z2598 49),Z5745,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z7144,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R (R Z7194 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z722,(R Z4306 u22 22),Z722,Z722⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5063 u36 36) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2678,(R (R Z5781 u36 36) u100 100),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R (R Z7289 u18 18) u82 82),(R u1 Z200 1)⟩,⟨Z965,(R (R Z4578 u36 36) u100 100),Z965,Z965⟩,⟨(R Z2105 u42 42),(R (R Z5212 u36 36) u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2921 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3863,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u24 Z1199 24),(R Z4788 u22 22),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2271 106),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3094,Z6579,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),Z4108,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,Z4908,Z1478,Z1478⟩,⟨Z2479,Z5607,Z2479,Z2479⟩,⟨(R u127 Z3259 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R (R (R Z7234 u18 18) u82 82) u92 92),(R u1 Z42 1)⟩,⟨(R u79 Z751 79),Z4352,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z5090,Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z5860,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3719,(R Z7647 u92 92),(R Z269 u38 38)⟩,⟨Z1006,Z4682,Z1006,Z1006⟩,⟨(R u106 Z2166 106),(R (R Z5269 u36 36) u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2986 u42 42),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z3954,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1273,Z4811,Z1273,Z1273⟩,⟨Z2315,(R Z5412 u22 22),Z2315,Z2315⟩,⟨(R u63 Z3127 63),Z6655,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z609,Z4176,Z609,Z609⟩,⟨Z1529,(R (R (R Z4942 u22 22) u36 36) u100 100),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z5662,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7027,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3582,(R (R Z7253 u18 18) u82 82),(R u1 Z103 1)⟩,⟨(R u15 Z768 15),Z4456,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1959 102),Z5140,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),Z5994,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3761,(R (R Z7685 u92 92) u118 118),(R u102 Z291 102)⟩,⟨Z1063,Z4736,Z1063,Z1063⟩,⟨(R u106 Z2182 106),(R (R (R Z5317 u22 22) u36 36) u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6272,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,⟨Z1355,Z4851,Z1355,Z1355⟩,⟨Z2358,Z5453,Z2358,Z2358⟩,⟨Z3194,(R (R Z6731 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4224,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4964,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z5715 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7063,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3632,(R (R (R Z7272 u18 18) u82 82) u104 104),(R Z165 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4541,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),Z5186,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R (R Z6103 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z3814,(R Z7824 u104 104),(R u79 Z343 79)⟩,⟨Z1148,Z4765,Z1148,Z1148⟩,⟨Z2223,(R Z5352 u22 22),Z2223,Z2223⟩,⟨(R u127 Z3057 127),(R Z6464 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4059 u22 22),Z512,Z512⟩,⟨Z1403,Z4882,Z1403,Z1403⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5487,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3237 63),(R Z6824 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R Z4272 u22 22),Z695,Z695⟩,⟨(R (R Z1657 u88 88) u92 92),Z5011,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2622 113),Z5750,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,(R Z7154 u104 104),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3432,Z7166,(R u1 Z6 1)⟩,⟨Z708,(R Z4282 u22 22),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5018 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z175,Z3641,(R (R (R Z7277 u18 18) u82 82) u104 104),Z175⟩,⟨Z938,Z4547,Z938,Z938⟩,⟨Z2038,(R Z5193 u22 22),Z2038,Z2038⟩,⟨Z2880,Z6136,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z356 24),Z3830,(R Z7831 u104 104),(R u24 Z356 24)⟩,⟨(R Z1176 u88 88),Z4771,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2240,(R Z5362 u22 22),Z2240,Z2240⟩,⟨Z3071,(R (R Z6488 u92 92) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),Z4072,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1414,Z4895,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5503,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z6874,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R (R Z7217 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),Z4320,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),(R Z5075 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2688,(R (R Z5786 u36 36) u100 100),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z221 65),Z3689,(R Z7338 u92 92),(R u65 Z221 65)⟩,⟨(R u24 Z975 24),(R (R Z4588 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u106 Z2113 106),Z5245,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2943 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z4795 u22 22),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R u106 Z2280 106),(R Z5392 u22 22),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3111,Z6600,Z3111,Z3111⟩⟩,⟨⟨Z579,Z4124,Z579,Z579⟩,⟨Z1494,Z4922,Z1494,Z1494⟩,⟨(R Z2505 u104 104),(R (R Z5615 u36 36) u100 100),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3265 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3551,(R (R (R Z7241 u18 18) u82 82) u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),Z4361,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z5098,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z5870,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z276,Z3729,(R Z7662 u92 92),Z276⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4704,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2171 106),(R (R Z5276 u36 36) u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2994 106),(R (R Z6218 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3986 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),Z4834,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2329,(R Z5417 u22 22),Z2329,Z2329⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4190 u22 22),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1534,(R Z4949 u22 22),Z1534,Z1534⟩,⟨(R u113 Z2532 113),Z5684,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7041 u18 18) u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R (R Z7259 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z789 79),Z4484,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5147,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2837 127),Z6016,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z7717 u104 104),(R u15 Z308 15)⟩,⟨Z1074,Z4747,Z1074,Z1074⟩,⟨(R u106 Z2187 106),(R Z5326 u22 22),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3025 63),Z6348,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4036,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1367,Z4857,Z1367,Z1367⟩,⟨(R u102 Z2376 102),Z5462,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3200,(R (R Z6754 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z669,Z4244,Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4988,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z5730,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R (R Z7180 u18 18) u82 82),(R u1 Z12 1)⟩,⟨Z714,(R Z4298 u22 22),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R (R Z5774 u36 36) u100 100),Z2658,Z2658⟩⟩,⟨⟨Z184,Z3647,(R (R Z7282 u18 18) u82 82),Z184⟩,⟨Z948,(R (R Z4560 u36 36) u100 100),Z948,Z948⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5198 u22 22) u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6152,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨Z1181,Z4780,Z1181,Z1181⟩,⟨Z2249,(R Z5368 u22 22),Z2249,Z2249⟩,⟨Z3082,(R Z6544 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z539 79),Z4080,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,Z4899,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5508,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6899 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3509,(R (R (R Z7227 u18 18) u82 82) u92 92),(R u65 Z32 65)⟩,⟨(R u79 Z744 79),Z4328,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5080 u22 22),Z1808,Z1808⟩,⟨(R Z2696 u100 100),Z5825,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R Z7437 u104 104),(R u65 Z232 65)⟩,⟨Z979,Z4636,Z979,Z979⟩,⟨Z2121,Z5254,Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),Z4800,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2293 u100 100),(R Z5396 u22 22),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3120 u92 92),Z6616,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z587,Z4140,Z587,Z587⟩,⟨Z1500,Z4933,Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z5648,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z6985 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3560,(R (R (R Z7246 u18 18) u82 82) u118 118),Z88⟩,⟨(R u15 Z761 15),Z4424,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),Z5116,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2774 u38 38),Z5930,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3739,(R (R Z7668 u92 92) u104 104),(R u102 Z283 102)⟩,⟨(R Z1048 u22 22),Z4720,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2175 106),Z5307,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z3003 106),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z460,Z4000,Z460,Z460⟩,⟨(R (R u90 Z1337 90) u92 92),Z4838,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2343,Z5440,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6688,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4196,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),Z4954,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2536 113),Z5704,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3316,(R (R Z7045 u18 18) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R (R Z7264 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R u79 Z793 79),Z4508,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1983,(R (R Z5153 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u127 Z2847 127),(R (R Z6036 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3793,Z7727,(R u15 Z320 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4752 u22 22),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2198,(R Z5344 u22 22),Z2198,Z2198⟩,⟨(R u63 Z3037 63),(R Z6424 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4044,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1390 u92 92),(R (R Z4863 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2381 106),(R (R Z5468 u36 36) u100 100),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3224 u118 118),(R (R Z6759 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z688,(R Z4261 u22 22),Z688,Z688⟩,⟨(R u24 Z1617 24),(R (R Z5002 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2594,Z5740,Z2594,Z2594⟩,⟨Z3376,Z7140,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R Z7185 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z719,(R Z4303 u22 22),Z719,Z719⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5057 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2669,(R (R Z5778 u36 36) u100 100),Z2669,Z2669⟩⟩,⟨⟨(R Z192 u100 100),Z3663,(R (R Z7286 u18 18) u82 82),(R Z192 u100 100)⟩,⟨Z952,(R (R Z4574 u36 36) u100 100),Z952,Z952⟩,⟨Z2083,(R Z5206 u22 22),Z2083,Z2083⟩,⟨(R u49 Z2914 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨(R u24 Z1190 24),(R Z4784 u22 22),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5372 u22 22),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3087,(R Z6564 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),Z4092,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,Z4903,Z1469,Z1469⟩,⟨Z2470,Z5604,Z2470,Z2470⟩,⟨(R u127 Z3256 127),(R (R Z6908 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R (R (R (R Z7231 u18 18) u82 82) u92 92) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R (R Z4332 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z5085 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z5855,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3704,(R Z7639 u92 92),(R u65 Z239 65)⟩,⟨(R u24 Z989 24),Z4648,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u106 Z2163 106),Z5265,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2961,(R (R Z6204 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),Z4807,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2303,(R Z5408 u22 22),Z2303,Z2303⟩,⟨Z3124,(R Z6640 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z600,Z4160,Z600,Z600⟩,⟨Z1516,(R Z4939 u22 22),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z5659,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R Z7017 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R (R (R Z7250 u18 18) u82 82) u104 104),(R u1 Z100 1)⟩,⟨(R u15 Z765 15),(R (R Z4432 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R Z5128 u36 36) u100 100),Z1923,Z1923⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z5963 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3758,(R (R Z7672 u92 92) u104 104),(R u102 Z288 102)⟩,⟨Z1057,Z4733,Z1057,Z1057⟩,⟨(R u106 Z2179 106),(R Z5314 u22 22),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z6231 u18 18) u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4008,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1341,Z4847,Z1341,Z1341⟩,⟨Z2348,Z5450,Z2348,Z2348⟩,⟨Z3177,(R (R Z6714 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4213 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1544 90),Z4960,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2540 113),(R (R Z5712 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R (R Z7049 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z158,Z3618,(R (R Z7268 u18 18) u82 82),Z158⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4515 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,Z5166,Z2002,Z2002⟩,⟨Z2855,Z6084,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R Z7781 u104 104),(R u79 Z335 79)⟩,⟨Z1129,(R (R Z4758 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2212,(R Z5349 u22 22),Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6448,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4054,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,(R (R Z4867 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u102 Z2388 102),(R (R Z5472 u36 36) u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3228 u118 118),(R (R Z6763 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z692,(R Z4266 u22 22),Z692,Z692⟩,⟨(R (R Z1653 u88 88) u92 92),Z5008,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2609 49),Z5747,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z7147,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R (R (R Z7195 u18 18) u82 82) u104 104),(R u65 Z24 65)⟩,⟨Z723,(R Z4307 u22 22),Z723,Z723⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5069,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2680,(R (R Z5782 u36 36) u100 100),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u1 Z201 1)⟩,⟨Z966,(R (R Z4579 u36 36) u100 100),Z966,Z966⟩,⟨(R Z2107 u42 42),Z5218,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2926 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3864,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1200 24),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u106 Z2272 106),(R (R (R Z5378 u22 22) u36 36) u100 100),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3096,Z6580,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),Z4110,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,Z4910,Z1479,Z1479⟩,⟨(R Z2501 u104 104),(R (R Z5609 u36 36) u100 100),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3260 127),(R (R Z6912 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R (R Z7235 u18 18) u82 82) u92 92),(R u1 Z44 1)⟩,⟨(R u79 Z752 79),Z4356,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,Z5091,Z1885,Z1885⟩,⟨(R u49 Z2717 49),Z5863,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3722,(R Z7652 u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4684,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2167 106),(R (R Z5271 u36 36) u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6210 u18 18) u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z3958,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1280,Z4812,Z1280,Z1280⟩,⟨Z2317,(R Z5413 u22 22),Z2317,Z2317⟩,⟨(R u63 Z3128 63),Z6656,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4180,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1530,(R Z4944 u22 22),Z1530,Z1530⟩,⟨(R u113 Z2528 113),(R (R Z5668 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7031,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3586,(R (R (R Z7255 u18 18) u82 82) u118 118),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z4460,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1968 102),Z5143,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2821 63),(R Z6004 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3762,(R Z7713 u104 104),(R u102 Z292 102)⟩,⟨Z1069,Z4738,Z1069,Z1069⟩,⟨(R u106 Z2183 106),(R Z5319 u22 22),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6276,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u90 Z488 90),Z4020,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1356,Z4853,Z1356,Z1356⟩,⟨Z2364,(R (R Z5454 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3195,(R Z6741 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),Z4240,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4965,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7107 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3633,(R (R (R Z7273 u18 18) u82 82) u104 104),(R Z166 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4543,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z5187,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2872 24),(R (R Z6104 u18 18) u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3816,(R (R Z7825 u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1155,Z4766,Z1155,Z1155⟩,⟨Z2224,(R (R (R Z5353 u22 22) u36 36) u100 100),Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R (R Z6468 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4060 u22 22),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,Z4890,Z1404,Z1404⟩,⟨(R u102 Z2394 102),Z5495,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),(R Z6864 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R (R (R Z4273 u22 22) u36 36) u100 100),Z702,Z702⟩,⟨Z1659,(R (R Z5013 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z5751,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R (R Z7156 u104 104) u118 118),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34290 ok34290)
