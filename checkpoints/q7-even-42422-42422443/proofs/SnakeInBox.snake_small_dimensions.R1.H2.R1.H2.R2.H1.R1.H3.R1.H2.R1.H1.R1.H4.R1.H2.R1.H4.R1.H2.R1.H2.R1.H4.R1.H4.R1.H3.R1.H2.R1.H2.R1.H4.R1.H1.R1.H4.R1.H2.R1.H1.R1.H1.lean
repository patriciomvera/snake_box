import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s41315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 990882084149461028) (lf 57349)) (node (lf 1826977) (lf 113262785265742) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 8043735262827291246616) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662957) (lf 12819005460) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9739988966106397196292) (lf 3293509) (lf 1062942977796014122) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 1116988376039227438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 783720904437121068) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 16376389748) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956875) (lf 3195253) (lf 9003001997752602951730) (lf 9731956875)) (node (lf 63225878470707) (lf 1080981571400237142) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 7822239236948668891180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164280) (lf 111059801817096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 1116982327450206224) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 8043618164838932889616) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 8855392018564662329398) (lf 15906676901) (lf 15906676901)) (node (lf 2105591) (lf 738671708118220820) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204359) (lf 3227943) (lf 1062939679261327396) (lf 1204359)) (node (lf 2214797329) (lf 783720904101576748) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 117659019165724) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 1004400584444756004) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268844169) (lf 3342673) (lf 14764703800) (lf 10268844169)) (node (lf 90068884532266470469812234) (lf 1135014320695902262) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443482325) (lf 1135002774884286510) (lf 16443482325) (lf 16443482325)) (node (lf 66528306159701) (lf 122609640030276) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035389081661512728584) (lf 3506557) (lf 990900775847247940) (lf 10035389081661512728584)) (node (lf 1466533) (lf 6715299469142098378768) (lf 1466533) (lf 1466533)) (node (lf 16980353237) (lf 9298023798844391161900) (lf 16980353237) (lf 16980353237)) (node (lf 8255332411) (lf 1098953083654275080) (lf 8255332411) (lf 8255332411))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 9150666003643397701648) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 8855392024062220468288) (lf 16577781959) (lf 16577781959)) (node (lf 8658067569) (lf 127553281785876) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 11140628518) (lf 4630618117)) (node (lf 1368227) (lf 981879287706239020) (lf 1368227) (lf 1368227)) (node (lf 5436465169) (lf 837765192095219740) (lf 5436465169) (lf 5436465169)) (node (lf 16175194347) (lf 1004411579695415334) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3375457) (lf 129755660517446) (lf 13624270987)) (node (lf 1351104630041640972) (lf 954868679756505152) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9076798001593970114710) (lf 981890283158061120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 1044956072647655516) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 105564055560256) (lf 1098999263142838340) (lf 5570453523)) (node (lf 30239992635415) (lf 774711504548495376) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 7600878309163263246382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732019293) (lf 7305649320498383061004) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959660571) (lf 94562496643100) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 927833892416241688) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 8855401042256591503444) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162371) (lf 8117513229723985657876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 8117459196424061763622) (lf 2617368583)) (node (lf 1368103) (lf 864786796906020910) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 1135012667535654940) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184976) (lf 1826872) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731940491) (lf 3309929) (lf 127558113624156) (lf 9731940491)) (node (lf 61026049777679) (lf 981897979403911246) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072694859) (lf 1080981569588297814) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130803) (lf 7305649318299359805448) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 819744752043212816) (lf 1098993765584617552) (lf 46731190542357)) (node (lf 66524816023577) (lf 7822194185559232315408) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 8855392014166615818286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050869) (lf 9395896332) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478164982626875818004) (lf 131954482479132) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14430036103) (lf 9297933715856727310360) (lf 14430036103) (lf 14430036103)) (node (lf 8255266891) (lf 1004400582565707784) (lf 8255266891) (lf 8255266891)) (node (lf 3244301) (lf 11006509092) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3408159) (lf 1044925280483311652) (lf 548869)) (node (lf 1826971) (lf 117660831776854) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 8855419023669752184856) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429734148749317144620) (lf 945860935041040404) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1188963496839159814) (lf 3260743) (lf 108863597101106) (lf 1188963496839159814)) (node (lf 128104447385737) (lf 878304194132918326) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132995510293) (lf 927836092513239084) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 1004418177570586674) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 3342709) (lf 120952453627960) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 1080983770423492698) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369947) (lf 9297978762848117375020) (lf 8389369947) (lf 8389369947)) (node (lf 16712130793) (lf 127552476479496) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659591) (lf 107212584484888) (lf 5838659591) (lf 5838659591)) (node (lf 16980123835) (lf 7822284257551779889168) (lf 16980123835) (lf 16980123835)) (node (lf 7449944167) (lf 9298140897932261146678) (lf 7449944167) (lf 7449944167)) (node (lf 2056439) (lf 91269397528596) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3244331) (lf 9002956954059747770404) (lf 1335435)) (node (lf 270353) (lf 837764092583575587) (lf 270353) (lf 270353)) (node (lf 44535523106831) (lf 138549740404764) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167084) (lf 1004413778584485924) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1138699) (lf 3342675) (lf 13288128580) (lf 1138699)) (node (lf 129205167055019) (lf 927848738104918074) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269653364884) (lf 954863187835650102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936103172250681444) (lf 134155384815684) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720655664502898824) (lf 3408255) (lf 945866977925742660) (lf 720655664502898824)) (node (lf 16443138213) (lf 8855121781696298680336) (lf 16443138213) (lf 16443138213)) (node (lf 1827023) (lf 9298086849239174463532) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 9002956938666584981512) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 963859940656201752) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 819738698689249304) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 9150548936441364922432) (lf 1908841) (lf 1908841)) (node (lf 1056889) (lf 945837291111645204) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 115459861659686) (lf 9463472261)) (node (lf 1315075282931302404) (lf 1080958476085649452) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1728595) (lf 1080959575597105180) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 1004423674323501094) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 127556905664586) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 981890282822516800) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761433) (lf 954876381975183438) (lf 1761433) (lf 1761433)) (node (lf 16980549861) (lf 76974940848136) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 734170311808974864) (lf 945864778902536262) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 864783497096069136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 8043618181331607306286) (lf 1876163) (lf 1876163)) (node (lf 14020102025499227619436) (lf 747674507715854348) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6107389979) (lf 107214597963804) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 1080956279747117080) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899561) (lf 9298239993616737894484) (lf 136904835899561) (lf 136904835899561)) (node (lf 3285391) (lf 91270471270436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 11409063978) (lf 10134560903)) (node (lf 100617059377319) (lf 927848737299611694) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953375891) (lf 1135020364117164060) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107241) (lf 14966931530) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11611021453) (lf 3244397) (lf 134155988795496) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 1117005970372755534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12765696388745191309338) (lf 1135026964140097626) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16577880279) (lf 8560027915313891016712) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981044251920580612) (lf 864780748316999696) (lf 9003074085033454960744) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 9150359758868735950864) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 9298239972726016966702) (lf 7047258181) (lf 7047258181)) (node (lf 16980549869) (lf 134149814779916) (lf 16980549869) (lf 16980549869))) (node (node (lf 270363) (lf 94569274638371) (lf 270363) (lf 270363)) (node (lf 15637995657) (lf 8043600154838469885976) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 1004411577682149384) (lf 15906726091) (lf 15906726091)) (node (lf 3457297) (lf 129753378816036) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 8707755005684329529380) (lf 155659)) (node (lf 1564815) (lf 131952670957680) (lf 1564815) (lf 1564815)) (node (lf 15906463885) (lf 9298239960631389061144) (lf 15906463885) (lf 15906463885)) (node (lf 132507057873069) (lf 1062972117538930708) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92919001325703) (lf 3244363) (lf 127555295051826) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 927848737836482614) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544200348022960848916) (lf 1080958479844114476) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 122608834625592) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 3449251) (lf 129749620490296) (lf 13892968591)) (node (lf 12550824083) (lf 1117024662070427760) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 8855274919476792344620) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018089) (lf 7748434226463977652232) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282175639) (lf 774708756306296856) (lf 12282175639) (lf 12282175639)) (node (lf 1581229) (lf 7822347307946563190800) (lf 1581229) (lf 1581229)) (node (lf 7449927751) (lf 8855392020763685584954) (lf 7449927751) (lf 7449927751)) (node (lf 2023663) (lf 97866467393556) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 9003056033251550101540) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 864785697394393132) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 864785690750451740) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 1062972118612672548) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885804043) (lf 3424599) (lf 14764703812) (lf 2885804043)) (node (lf 8633859947400709554314) (lf 1080966176089964602) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1540295949585891350) (lf 864793394311331898) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 13724936103172250566740) (lf 1004423676739420234) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 87970662170760) (lf 3539327) (lf 120952453726276) (lf 87970662170760)) (node (lf 2007189) (lf 774698303697944592) (lf 2007189) (lf 2007189)) (node (lf 1585337443753263136) (lf 9298113870836938735660) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 16846315707) (lf 666609714423037964) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345582600) (lf 1080971123154092056) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1441222253865320480) (lf 1080947480969052184) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621357445551800420) (lf 9298276011418640646208) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 1056833) (lf 945837291111743508) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 134151559610406) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1135001672419213347) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 63228026200147) (lf 954863182198259740) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 12819185706) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 3195235) (lf 14764703824) (lf 15944059559941)) (node (lf 130303739125901) (lf 1080969471201927232) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711852185) (lf 1117005968560816206) (lf 16711852185) (lf 16711852185)) (node (lf 8121147507) (lf 81372987424776) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 92369916657680) (lf 9003002008747719229510) (lf 14161240211)) (node (lf 855784546461073558) (lf 1080956279210246160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892547) (lf 8855301942174068244526) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 6567806579146423091212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 107215269134364) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 6715389545532692463640) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145129) (lf 9298276025712291807322) (lf 16175145129) (lf 16175145129)) (node (lf 3350935) (lf 93469494558756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 115460130095146) (lf 13355835527)) (node (lf 127005875314855) (lf 954870335063883822) (lf 127005875314855) (lf 127005875314855)) (node (lf 8043744303020015894674) (lf 1117009263874179100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990184) (lf 14765514844) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140973575) (lf 3211631) (lf 7453376416366379712562) (lf 1140973575)) (node (lf 131403384938639) (lf 981901280086278228) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 6862972516317008347180) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 7305658325498614562824) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408787) (lf 954852740864573456) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909018) (lf 7822203192758487072784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693605) (lf 7600923349557583544374) (lf 7315693605) (lf 7315693605)) (node (lf 1056891) (lf 945832893065134092) (lf 1056891) (lf 1056891))) (node (node (lf 221199) (lf 95668787241006) (lf 221199) (lf 221199)) (node (lf 58829979639883) (lf 7822284261949826400280) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 1004384090159480844) (lf 16846250187) (lf 16846250187)) (node (lf 3195157) (lf 7748434241857140441124) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 9002920925262728740900) (lf 1204357)) (node (lf 2214830105) (lf 136352529449080) (lf 2214830105) (lf 2214830105)) (node (lf 15839346828) (lf 102265856147484) (lf 15839346828) (lf 15839346828)) (node (lf 16175177957) (lf 1004396186398179364) (lf 16175177957) (lf 16175177957))) (node (node (lf 92919001325701) (lf 3490127) (lf 13288128568) (lf 92919001325701)) (node (lf 32438747504683) (lf 1080963977066709046) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916693) (lf 927837192024866862) (lf 14295916693) (lf 14295916693)) (node (lf 16309182643) (lf 134155384815672) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 3219847) (lf 1062977062656868408) (lf 44531361898505)) (node (lf 133603213631667) (lf 1135043458626453624) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 7822284272944942678060) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615723) (lf 74772159954952) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 878297595049787416) (lf 12282159239) (lf 12282159239)) (node (lf 138551351525548) (lf 8855391997673941401616) (lf 138551351525548) (lf 138551351525548)) (node (lf 16577798375) (lf 8855365002464456196160) (lf 16577798375) (lf 16577798375)) (node (lf 1958079) (lf 111060607123476) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 765703199876530214) (lf 2483101701)) (node (lf 319523) (lf 954857684640038947) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 981879282806915100) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449927759) (lf 14966636582) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 3391835) (lf 13288210502) (lf 10403029131)) (node (lf 24741897609229) (lf 1135014320964337722) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 1116994973444538426) (lf 14430134423) (lf 14430134423)) (node (lf 16980549875) (lf 990907379560972370) (lf 16980549875) (lf 16980549875))) (node (node (lf 1812111379) (lf 94568939282476) (lf 990907372917112900) (lf 1812111379)) (node (lf 31339772796967) (lf 954842291477118992) (lf 31339772796967) (lf 31339772796967)) (node (lf 827427) (lf 9298140892434703007788) (lf 827427) (lf 827427)) (node (lf 9298289549712696230074) (lf 90169349013516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876937) (lf 11275624476) (lf 10268876937) (lf 10268876937)) (node (lf 581699) (lf 783718704340123672) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 9298113889528636407886) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249018097) (lf 9002902902068126203924) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 8707664934791293583398) (lf 1006706695)) (node (lf 11611185285) (lf 819750800632234030) (lf 11611185285) (lf 11611185285)) (node (lf 63228026183699) (lf 954868679756480540) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129856913489) (lf 12819251250) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887580933094851559428) (lf 3178857) (lf 120960372670546) (lf 9887580933094851559428)) (node (lf 15906218125) (lf 1135012670153392192) (lf 15906218125) (lf 15906218125)) (node (lf 51133398278219) (lf 1080980470076670036) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986896983) (lf 9002677715489687502856) (lf 7986896983) (lf 7986896983))) (node (node (lf 15944596496403) (lf 774698305241579536) (lf 9002956974950468698186) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 6715389541134645952528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 9150512897748741242926) (lf 1925283) (lf 1925283)) (node (lf 16980599021) (lf 9395699724) (lf 16980599021) (lf 16980599021))) (node (node (lf 51129237069845) (lf 117660831105052) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027736550504384708614) (lf 7822194189957278826520) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1004392885984198664) (lf 7449976939) (lf 7449976939)) (node (lf 3293449) (lf 11006312484) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 134151828045866) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 1080959575597105187) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 1135026961187029020) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 15838576703) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 3482023) (lf 8560199075189475590194) (lf 5301723147)) (node (lf 1071961176664227982) (lf 1080980471888609364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 8855220876281263800364) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440295481) (lf 97865662087176) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 954846693886673028) (lf 981874338628845584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550758555) (lf 7084369458605781860368) (lf 12550758555) (lf 12550758555)) (node (lf 15906709733) (lf 9298023804341949300790) (lf 15906709733) (lf 15906709733)) (node (lf 1007727) (lf 891789696731480076) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 102265857007674) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 9298023787849274884120) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 14966423564) (lf 1941613) (lf 1941613)) (node (lf 3375385) (lf 891802890870915108) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 1062939679261130788) (lf 90117)) (node (lf 1269911) (lf 116559508168788) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 8855392002071987912728) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930605) (lf 14966489108) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9739988966106397196292) (lf 3342661) (lf 1098971775351849002) (lf 9739988966106397196292)) (node (lf 92919941079177) (lf 1116999921649516590) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734814781461) (lf 819749701456150572) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 122607492333618) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956871) (lf 3228021) (lf 8707908135768241799218) (lf 9731956871)) (node (lf 63225878437907) (lf 1117010368419266646) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956382669815962) (lf 7896026213243641315372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259417144) (lf 9127460872) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 1116999919636250640) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 8855274904083629555728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 9150539923744552026166) (lf 16443547813) (lf 16443547813)) (node (lf 2105583) (lf 7748371182666264117268) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335431) (lf 3309863) (lf 1098968476817162276) (lf 1335431)) (node (lf 4362346521) (lf 783720897659125804) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139655) (lf 119858042454044) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 122606552809508) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342585993) (lf 3162451) (lf 15570108472) (lf 11342585993)) (node (lf 96218878664843) (lf 864793393975787578) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832803989) (lf 837769597523804214) (lf 14832803989) (lf 14832803989)) (node (lf 68727597867109) (lf 122610311200836) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389081661512712200) (lf 3539325) (lf 1062958370958917700) (lf 10035389081661512712200)) (node (lf 1466517) (lf 7084234350616960499728) (lf 1466517) (lf 1466517)) (node (lf 138553297944788) (lf 7822347323339725979692) (lf 138553297944788) (lf 138553297944788)) (node (lf 8255266907) (lf 945830694042075144) (lf 8255266907) (lf 8255266907))) (node (node (lf 13745439023113) (lf 927848735823216664) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 9298239956233342550032) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 9150539929242110165056) (lf 16577781927) (lf 16577781927)) (node (lf 1056893) (lf 129752305074196) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2483200005) (lf 3522863) (lf 108862791794726) (lf 2483200005)) (node (lf 1400995) (lf 981891932693938220) (lf 1400995) (lf 1400995)) (node (lf 62127843434513) (lf 864786790262095900) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 1004413778718703654) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3408225) (lf 134153707094086) (lf 11476885643)) (node (lf 1351139264859291660) (lf 954870336271843392) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1761493) (lf 1080969474960392256) (lf 1761493) (lf 1761493)) (node (lf 16712114405) (lf 1062970471157170268) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 116561319460899) (lf 1062977062656868420) (lf 10134659219)) (node (lf 65424633258023) (lf 783718703803252752) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 7822239238048180518958) (lf 1892581) (lf 1892581)) (node (lf 70926889558125) (lf 8707601870102859120652) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 107213926793244) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 954855490180513816) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 8855419056655101018196) (lf 15638257833) (lf 15638257833)) (node (lf 3187075) (lf 9002956945263654748180) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 9002902911963730853926) (lf 4764852231)) (node (lf 56628540137479) (lf 864786790463569966) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410819158163) (lf 954876376337989660) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323242088) (lf 1564740) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11610988683) (lf 3342697) (lf 129757136912476) (lf 11610988683)) (node (lf 11142112669538808283150) (lf 1080977167783411747) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12765696388745191374922) (lf 1135024765116842070) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712130791) (lf 738665111048454152) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 878301992559493136) (lf 1098999263142838352) (lf 10182728842672787832836)) (node (lf 1405158271937331224) (lf 7895981161854204739600) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876069) (lf 9150539919346505515054) (lf 1876069) (lf 1876069)) (node (lf 17249050861) (lf 120955675049996) (lf 17249050861) (lf 17249050861))) (node (node (lf 10478164982626875817996) (lf 136352529055772) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489704943750) (lf 7822203197156533583896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 105012487716872) (lf 7181262891) (lf 7181262891)) (node (lf 3293453) (lf 115459727441956) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 90119) (lf 3440927) (lf 1062939679261229092) (lf 90119)) (node (lf 1237135) (lf 119858043052122) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 9150566928849641881624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 1004418175557320724) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1188963496839159812) (lf 3293511) (lf 11946033202) (lf 1188963496839159812)) (node (lf 92919873962120) (lf 864791194952532022) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045589) (lf 954857690277511212) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 1004423675128807474) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 3252619) (lf 127550328700984) (lf 13892706443)) (node (lf 12550856883) (lf 1117012567442522202) (lf 12550856883) (lf 12550856883)) (node (lf 6241869853) (lf 7822257251347178405932) (lf 6241869853) (lf 6241869853)) (node (lf 141303956283625) (lf 129751499767816) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 92369916723224) (lf 5838921751) (lf 5838921751)) (node (lf 1532077) (lf 8043645186436697161744) (lf 1532077) (lf 1532077)) (node (lf 7986815079) (lf 9150666024534118629430) (lf 7986815079) (lf 7986815079)) (node (lf 2056431) (lf 747678906567671828) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3309867) (lf 8560280132286187012132) (lf 1597579)) (node (lf 532513) (lf 837764099630121004) (lf 532513) (lf 532513)) (node (lf 61028197556295) (lf 783720896249823260) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 122606553006116) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3424597) (lf 13556596804) (lf 1006739467)) (node (lf 129205167022219) (lf 954870335869190202) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 1080963977402253366) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681428) (lf 1004418178912763974) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 720655664502898824) (lf 3441023) (lf 990902974870536260) (lf 720655664502898824)) (node (lf 16443138197) (lf 9150269686876188377104) (lf 16443138197) (lf 16443138197)) (node (lf 193522637176912) (lf 7896161321232462676012) (lf 193522637176912) (lf 193522637176912)) (node (lf 16980599003) (lf 9003001974662858768392) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330320810210796666888) (lf 963877532842246168) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581121) (lf 864774695634042904) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 9150566950839874437184) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034753) (lf 990873288056438804) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 120957419880486) (lf 10000343173)) (node (lf 1315106069726666786) (lf 1080971124496269356) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 50033618231379) (lf 1135002771930857500) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 1044957720237375526) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 3514795) (lf 129755928952906) (lf 1155085)) (node (lf 130303739125925) (lf 981891934036115520) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711868569) (lf 963883581229940814) (lf 16711868569) (lf 16711868569)) (node (lf 16980549845) (lf 630578718380752904) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013723795) (lf 878285499884830736) (lf 1098987168514834502) (lf 12013723795)) (node (lf 100617327796375) (lf 927833891879370768) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 8855274920576303972398) (lf 1876131) (lf 1876131)) (node (lf 14020102025499227619420) (lf 7305658327697637818380) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627475) (lf 102265520603164) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 1116985076766146584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241449) (lf 9298276022413756923988) (lf 15638241449) (lf 15638241449)) (node (lf 3293443) (lf 6567788577942053109796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 108863060230186) (lf 11208302727)) (node (lf 96218610196615) (lf 954858784151683107) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092909203) (lf 963886874261880860) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419347177) (lf 1826896) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11610988677) (lf 3260781) (lf 134156257230956) (lf 11610988677)) (node (lf 96218744414351) (lf 1135020366734786638) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 1117024660258488432) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 9002749773083725561864) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 878307490117713936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 9297933711458680799248) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 7600896327959819272246) (lf 7047258149) (lf 7047258149)) (node (lf 16980549853) (lf 801717703244398604) (lf 16980549853) (lf 16980549853))) (node (node (lf 270359) (lf 94569275613228) (lf 270359) (lf 270359)) (node (lf 1908873) (lf 8855256894083166552088) (lf 1908873) (lf 1908873)) (node (lf 15906726059) (lf 1004413776705437704) (lf 15906726059) (lf 15906726059)) (node (lf 3490065) (lf 134151425392676) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 9002902910864219226148) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 131952670539843) (lf 1826959) (lf 1826959)) (node (lf 15906611341) (lf 94569274638364) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 1098983322371915796) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342520455) (lf 3293515) (lf 129754318340146) (lf 11342520455)) (node (lf 127554691580040) (lf 954870335600754742) (lf 127554691580040) (lf 127554691580040)) (node (lf 12544308438262509879316) (lf 1116987276863143980) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 122609640030264) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 990907372917112888) (lf 7600842263877932630150)) (node (lf 16308986035) (lf 1135039058432458864) (lf 16308986035) (lf 16308986035)) (node (lf 8389369941) (lf 9150422824656682041388) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 74771354550280) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429659287) (lf 774702703288090648) (lf 14429659287) (lf 14429659287)) (node (lf 2072769) (lf 9150512881256066826256) (lf 2072769) (lf 2072769)) (node (lf 7986798631) (lf 9298113878533520130106) (lf 7986798631) (lf 7986798631)) (node (lf 2023647) (lf 9932570644) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3440941) (lf 9003074047650059616292) (lf 1089541)) (node (lf 105563922038928) (lf 878307491996762156) (lf 105563922038928) (lf 105563922038928)) (node (lf 113813078204559) (lf 927836086473162780) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1099000915631702052) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3473751) (lf 15570108484) (lf 2885902347)) (node (lf 8633913990596238000266) (lf 1080971125435793466) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1540295949585793046) (lf 927843789094633530) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 139104933028083) (lf 1099000918181838922) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662154376) (lf 89619861889040) (lf 127550328799300) (lf 87970662154376)) (node (lf 16443023509) (lf 783705503086903312) (lf 16443023509) (lf 16443023509)) (node (lf 193522637078560) (lf 8855401020266358947884) (lf 193522637078560) (lf 193522637078560)) (node (lf 16846250203) (lf 666609715228344332) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893333) (lf 1116999920173121560) (lf 10268893333) (lf 10268893333)) (node (lf 140750441922720) (lf 1116976278524887064) (lf 140750441922720) (lf 140750441922720)) (node (lf 1621361843598311524) (lf 8043735292514105196622) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 17249050873) (lf 990873288056537108) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 7453286337776762372134) (lf 11074183301)) (node (lf 11611218085) (lf 1135001675037114412) (lf 11611218085) (lf 11611218085)) (node (lf 63228026216531) (lf 963870381587218460) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 14966669354) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740152582149) (lf 3228003) (lf 15570108496) (lf 24740152582149)) (node (lf 11611185293) (lf 1080971125838446656) (lf 11611185293) (lf 11611185293)) (node (lf 2039961) (lf 1135020367070330958) (lf 2039961) (lf 2039961)) (node (lf 8121147495) (lf 666607515399782408) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 107213659176976) (lf 945866977925791818) (lf 14161436819)) (node (lf 1107989974220161190) (lf 1116985076229275664) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892515) (lf 9150449847353957941294) (lf 1892515) (lf 1892515)) (node (lf 139105067245789) (lf 765688906225369100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 113260637044764) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 6862963498122637312024) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016041) (lf 9298276037806919712880) (lf 16712016041) (lf 16712016041)) (node (lf 3178761) (lf 765702100364902436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 120957688315946) (lf 11208417415)) (node (lf 100617059360903) (lf 963877534318641198) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929188018558074372242) (lf 1135023662652096540) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541484) (lf 14967079004) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 3285391) (lf 891810588123512882) (lf 3154255887)) (node (lf 855780147877691534) (lf 1080980466318344227) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733373595) (lf 7084333445201925619756) (lf 121510733373595) (lf 121510733373595)) (node (lf 9150697582724241866934) (lf 7453232278088559411208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876933) (lf 954870333050617872) (lf 10268876933) (lf 10268876933)) (node (lf 11585104751532957843482) (lf 9150368766067990708240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564549) (lf 7822284278442500816950) (lf 7852564549) (lf 7852564549)) (node (lf 1056887) (lf 1044912086343680012) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 107214062026798) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 7896071238244798824472) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 1004392886252634124) (lf 16846250155) (lf 16846250155)) (node (lf 3277077) (lf 8117369123332002562084) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 945846087204864036) (lf 1335429)) (node (lf 2214830097) (lf 138549740724348) (lf 2214830097) (lf 2214830097)) (node (lf 129757137682572) (lf 105564391079964) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507057823917) (lf 11006369828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268778629) (lf 3539279) (lf 13556596792) (lf 10268778629)) (node (lf 32438747488267) (lf 1080971125167358006) (lf 32438747488267) (lf 32438747488267)) (node (lf 134705007206611) (lf 954858789789138990) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 122608834625604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 3375485) (lf 1099005860212703288) (lf 44531361882121)) (node (lf 133602945163411) (lf 684626310076760080) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832853205) (lf 7896071249239915102252) (lf 14832853205) (lf 14832853205)) (node (lf 8389615707) (lf 945830694041976840) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 9150539902853831098384) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 9150512907644345892928) (lf 15638257831) (lf 15638257831)) (node (lf 9445859000902036996286) (lf 9932767252) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 8707628905994274553894) (lf 4630585349)) (node (lf 352291) (lf 954857684640227372) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 1080958476085461020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927727) (lf 1004400584578973734) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 3490139) (lf 115462009143366) (lf 11476770955)) (node (lf 59926403964965) (lf 927847087293972544) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650887) (lf 1135009371954053178) (lf 16577650887) (lf 16577650887)) (node (lf 16443662549) (lf 1098993765584617535) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 107214597963811) (lf 1044950569250865220) (lf 3422724115)) (node (lf 31339772796951) (lf 981863889643995152) (lf 31339772796951) (lf 31339772796951)) (node (lf 876647) (lf 9150666019036560490540) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 6567779557548658819084) (lf 2072701) (lf 2072701))) (node (node (lf 10805780617) (lf 13087604764) (lf 10805780617) (lf 10805780617)) (node (lf 614467) (lf 819747501359153176) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 9298140911126400680014) (lf 16175145191) (lf 16175145191)) (node (lf 17249018049) (lf 9002920916466635718676) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1543577607) (lf 3326265) (lf 1044926379994841126) (lf 1543577607)) (node (lf 15369347237) (lf 878301994572759086) (lf 15369347237) (lf 15369347237)) (node (lf 102158438002440724053245970) (lf 981890277923356700) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 14966734898) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652990688889487364) (lf 3211625) (lf 127557442535506) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 1135014321366990912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 67626206978131) (lf 1117009267095699540) (lf 67626206978131) (lf 67626206978131)) (node (lf 7986896951) (lf 90169080578056) (lf 7986896951) (lf 7986896951))) (node (node (lf 46730922074131) (lf 878296495001272336) (lf 9003002010946742485066) (lf 46730922074131)) (node (lf 35737953558553) (lf 6862963493724590800912) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990851) (lf 9298086850338686091310) (lf 1990851) (lf 1990851)) (node (lf 16980599005) (lf 9395798028) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 119857706909724) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430101703) (lf 8043555118842196099096) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 1004393985495842824) (lf 7315742795) (lf 7315742795)) (node (lf 3326217) (lf 11006410788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3195205) (lf 801734195918815274) (lf 1122313)) (node (lf 8486322024707362447522) (lf 1080959579020197934) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 1117024657037197340) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 15839256684) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239495) (lf 3506545) (lf 945853783786258482) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 1117009268907638868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 9297942734051098345516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 9127264264) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1237015) (lf 1237015)) (node (lf 16845856939) (lf 7822239221555506102288) (lf 16845856939) (lf 16845856939)) (node (lf 16443580645) (lf 7822347328837284118582) (lf 16443580645) (lf 16443580645)) (node (lf 974959) (lf 1044912086343778316) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 107214867333178) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 7822347312344609701912) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930667) (lf 122604942295052) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424537) (lf 909817289648832548) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 945846087204765732) (lf 155653)) (node (lf 1269903) (lf 116561320149076) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 9150539907251877609496) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 122605479165972) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1188959098322862084) (lf 3162439) (lf 11945836594) (lf 1188959098322862084)) (node (lf 128104447402149) (lf 1135002774548742190) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135158293) (lf 837764099965665324) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 122607492431922) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745239183) (lf 3277173) (lf 5369266232) (lf 11745239183)) (node (lf 11289668611578869858322) (lf 1135024764781297750) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 8855256905078282829868) (lf 1810525) (lf 1810525)) (node (lf 13872528070710125199416) (lf 115457848393736) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3691175955) (lf 1134996725959720976) (lf 3691175955) (lf 3691175955)) (node (lf 1581243) (lf 9297996761853464100880) (lf 1581243) (lf 1581243)) (node (lf 1099008067021611172) (lf 9298113876334496874550) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 2105567) (lf 8117306064141126238228) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597575) (lf 3326247) (lf 8117513238520078680100) (lf 1597575)) (node (lf 270361) (lf 819749701120606252) (lf 270361) (lf 270361)) (node (lf 61028331806795) (lf 131952670539804) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906676909) (lf 122606552907812) (lf 15906676909) (lf 15906676909))) (node (node (lf 11342651529) (lf 3227987) (lf 15838576696) (lf 11342651529)) (node (lf 129204361732267) (lf 878307492936286266) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443416725) (lf 864791195288076342) (lf 16443416725) (lf 16443416725)) (node (lf 68727597867093) (lf 129757338239044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 3359103) (lf 1098987168514752580) (lf 79724190736521)) (node (lf 2007219) (lf 7600743184681767469072) (lf 2007219) (lf 2007219)) (node (lf 1827035) (lf 8855364991469339918380) (lf 1827035) (lf 1827035)) (node (lf 8255135803) (lf 1062924286098538504) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143619751945) (lf 954852741401444376) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 92369177509912) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 9298113881832055013440) (lf 15503777959) (lf 15503777959)) (node (lf 8658067521) (lf 134150351650836) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 111061815083046) (lf 4630683653)) (node (lf 1466531) (lf 1080958476085461027) (lf 1466531) (lf 1466531)) (node (lf 7583965201) (lf 927837185984806940) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 122606687223846) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3440993) (lf 13556645962) (lf 13624369291)) (node (lf 1351139264859242508) (lf 963875884313002048) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16711868629) (lf 1116998271979421760) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 1098999268176199772) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403094675) (lf 117660831105059) (lf 1099005860212703300) (lf 10403094675)) (node (lf 65424633159703) (lf 819747500822282256) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925349) (lf 7084387489496965791790) (lf 1925349) (lf 1925349)) (node (lf 68727329366109) (lf 6272640659568023879692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 95668450738204) (lf 3959644179) (lf 3959644179)) (node (lf 1459221260487139394) (lf 963862689435271192) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175145189) (lf 9298140914424935563348) (lf 16175145189) (lf 16175145189)) (node (lf 3219847) (lf 9003001981259928535060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 97867943788586) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 878307492130979886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133604958691475) (lf 981897974504865820) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161132323242064) (lf 1826884) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 95117487743109) (lf 3178861) (lf 134155183489116) (lf 95117487743109)) (node (lf 11142328850567594852366) (lf 1080977171206242382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12765561280206010400794) (lf 1080983768611553370) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130775) (lf 7748371176069194350600) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 837759150552727568) (lf 1099008059235991632) (lf 83418980732527781374738436)) (node (lf 1405189058262908952) (lf 8043555114444149587984) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7315726437) (lf 9298113871936450363438) (lf 7315726437) (lf 7315726437)) (node (lf 17249050845) (lf 127552744914956) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164980977407000588) (lf 138549404860444) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1908935) (lf 7600878297068635340824) (lf 1908935) (lf 1908935)) (node (lf 16040960235) (lf 122604673761288) (lf 16040960235) (lf 16040960235)) (node (lf 3326221) (lf 120957285662756) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 1098968476817063972) (lf 155655)) (node (lf 1564823) (lf 119859855032410) (lf 1564823) (lf 1564823)) (node (lf 15906611403) (lf 9298140881439586730008) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091627) (lf 1044940126843371540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 92918464454791) (lf 3162443) (lf 115460666966066) (lf 92918464454791)) (node (lf 127554691580068) (lf 878307492667850806) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135043605) (lf 963864889532268588) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1099000916571226162) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 3375481) (lf 129749620391992) (lf 11745222791)) (node (lf 12282388627) (lf 1135026963804553306) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 7896044227642150830124) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018101) (lf 134149546344456) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893331) (lf 107213659242520) (lf 10268893331) (lf 10268893331)) (node (lf 2072763) (lf 8855301925681393827856) (lf 2072763) (lf 2072763)) (node (lf 7047274567) (lf 9298239977124063477814) (lf 7047274567) (lf 7047274567)) (node (lf 2056415) (lf 7748380189865518874644) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3326251) (lf 9003001990056021557284) (lf 1335443)) (node (lf 10805780625) (lf 837764093187670060) (lf 10805780625) (lf 10805780625)) (node (lf 12322920481182758551566) (lf 819749693805658140) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211051) (lf 1004418176631062564) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 3359063) (lf 655428) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 963877535123947578) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1540295949585891398) (lf 1116992774421282870) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 13724918087124272316500) (lf 1099000917913403462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79724123619464) (lf 3473791) (lf 1098989367538040900) (lf 79724123619464)) (node (lf 1351829) (lf 9297843639466133225488) (lf 1351829) (lf 1351829)) (node (lf 193520221159456) (lf 8855392013067104190508) (lf 193520221159456) (lf 193520221159456)) (node (lf 16980598971) (lf 6051198665889813790732) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598996) (lf 981891931351760920) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1441187619047669792) (lf 954846689523630104) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642341) (lf 9298140903429819285568) (lf 66528037642341) (lf 66528037642341)) (node (lf 1056881) (lf 1098959680723943444) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 127554489745446) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 1116987276527599660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 63227757764691) (lf 864791188308672540) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911055) (lf 1062972118746890278) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 3539297) (lf 134153975529546) (lf 15944059559947)) (node (lf 11611234445) (lf 1080969471201902627) (lf 11611234445) (lf 11611234445)) (node (lf 2040021) (lf 981897979739455566) (lf 2040021) (lf 2040021)) (node (lf 9298276040563618513108) (lf 630578719186059272) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 89619861569552) (lf 8117513257211776352326) (lf 14161207443)) (node (lf 135801968418983) (lf 954855489643642896) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 9297996778346138517550) (lf 1925351) (lf 1925351)) (node (lf 14020102025499227553884) (lf 8707610877302113878028) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698111123) (lf 107214866432028) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 1134999475275661336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081641) (lf 9150666042126304673878) (lf 16712081641) (lf 16712081641)) (node (lf 3318163) (lf 747687701855387684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 111062083518506) (lf 13355786375)) (node (lf 127005338443943) (lf 954858789453594670) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605361344659) (lf 981901273039798300) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837160) (lf 14094426194) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774698310208405636) (lf 3309933) (lf 97861098733618) (lf 774698310208405636)) (node (lf 131403384971431) (lf 1135020368882270286) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 1135039058768003184) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 91268592222216) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187332) (lf 927831143100301328) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 67623924883483) (lf 6862972500923845558288) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852630117) (lf 7822257256844736544822) (lf 7852630117) (lf 7852630117)) (node (lf 16980484317) (lf 8707664920497642422284) (lf 16980484317) (lf 16980484317))) (node (node (lf 270351) (lf 94569274826796) (lf 270351) (lf 270351)) (node (lf 15570878600) (lf 7822257240352062128152) (lf 15570878600) (lf 15570878600)) (node (lf 16040943819) (lf 1004418174752014344) (lf 16040943819) (lf 16040943819)) (node (lf 3522833) (lf 801730897383931940) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 7748542328248197529636) (lf 1106053)) (node (lf 8191210140627507527822) (lf 131954482937968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15839494346) (lf 95668786282524) (lf 15839494346) (lf 15839494346)) (node (lf 15906726061) (lf 1099000914557960212) (lf 15906726061) (lf 15906726061))) (node (node (lf 92918464454789) (lf 3359055) (lf 134152364916786) (lf 92918464454789)) (node (lf 127554691563656) (lf 963877534855512118) (lf 127554691563656) (lf 127554691563656)) (node (lf 14832804051) (lf 1135001675372658732) (lf 14832804051) (lf 14832804051)) (node (lf 16846315731) (lf 120959097602104) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 3539321) (lf 1098993765584617528) (lf 1187857)) (node (lf 16308920467) (lf 1135039060579942512) (lf 16308920467) (lf 16308920467)) (node (lf 6241820701) (lf 9297996777246626889772) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 1044909887320424456) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 878296495538143256) (lf 12282159251) (lf 12282159251)) (node (lf 16980123821) (lf 9298086833846011674640) (lf 16980123821) (lf 16980123821)) (node (lf 6912794663) (lf 8855419042361449857082) (lf 6912794663) (lf 6912794663)) (node (lf 2023615) (lf 9932668948) (lf 2023615) (lf 2023615)))) (node (node (node (lf 872488965) (lf 3457325) (lf 93469628776486) (lf 872488965)) (node (lf 1335331) (lf 927836092177694764) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 954857684640038940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960527) (lf 1004396186532397094) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3490135) (lf 15838576708) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 1116999922454822970) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 981886984623177786) (lf 14430134471) (lf 14430134471)) (node (lf 16712114419) (lf 122609640030288) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 13086515228) (lf 129749620490308) (lf 1204243)) (node (lf 134152365310100) (lf 864770297587531792) (lf 134152365310100) (lf 134152365310100)) (node (lf 843877) (lf 9298122878036193493036) (lf 843877) (lf 843877)) (node (lf 16846250171) (lf 6125057699778824273932) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893321) (lf 1134996726496591896) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 1134990677302804504) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098150) (lf 8855392031758801862734) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 17249050865) (lf 1062930883168206868) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 738671712145571973) (lf 3522871) (lf 801731998506172454) (lf 738671712145571973)) (node (lf 11342749829) (lf 1135001672419401772) (lf 11342749829) (lf 11342749829)) (node (lf 50033618214931) (lf 1080963973643681820) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 93462716678186) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 3309923) (lf 15838576720) (lf 24740957921293)) (node (lf 15906218149) (lf 1116998271643877440) (lf 15906218149) (lf 15906218149)) (node (lf 136353804877976) (lf 963886879764824148) (lf 136353804877976) (lf 136353804877976)) (node (lf 8121147479) (lf 666607516205088776) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 774698303698001936) (lf 1098989367538090058) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 1134999474738790416) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990891) (lf 9298023799943902789678) (lf 1990891) (lf 1990891)) (node (lf 16980599029) (lf 8707628891700623392780) (lf 16980599029) (lf 16980599029))) (node (node (lf 981886983751221386) (lf 113262784528412) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736550504854511682) (lf 7084324427007554584600) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579048063144) (lf 1004384089891045384) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211529) (lf 8560054952304818077732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 127554758180906) (lf 13355901063)) (node (lf 127005875364007) (lf 981880387217866798) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206032956583854226) (lf 1080983764853276700) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140753663541480) (lf 15570821224) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301739535) (lf 3375473) (lf 8560181060790966075442) (lf 5301739535)) (node (lf 1071961176664260774) (lf 1080980469741125716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139035) (lf 7600842279266732589100) (lf 138003542139035) (lf 138003542139035)) (node (lf 2039929) (lf 93467615510536) (lf 2039929) (lf 2039929))) (node (node (lf 14295441557) (lf 963859940119330832) (lf 14295441557) (lf 14295441557)) (node (lf 12550824107) (lf 9297942718657935556624) (lf 12550824107) (lf 12550824107)) (node (lf 7852564517) (lf 8043645207327418089526) (lf 7852564517) (lf 7852564517)) (node (lf 1056879) (lf 1062926485121597452) (lf 1056879) (lf 1056879))) (node (node (lf 516111) (lf 100066833752118) (lf 516111) (lf 516111)) (node (lf 58829174300683) (lf 8043645190834743672856) (lf 58829174300683) (lf 58829174300683)) (node (lf 15772246187) (lf 1004393985764278284) (lf 15772246187) (lf 15772246187)) (node (lf 3293461) (lf 8560090981101837107236) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 990882084149657636) (lf 1597573)) (node (lf 4362346525) (lf 138551552704636) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682572) (lf 113260972589084) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980517101) (lf 12819136548) (lf 16980517101) (lf 16980517101))) (node (node (lf 11342520453) (lf 3211601) (lf 655416) (lf 11342520453)) (node (lf 58827831894059) (lf 1116999922186387510) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785941) (lf 1080959579355742254) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 122609103093828) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 1099008059235991608) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 756688309945827344) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766869) (lf 8855301941074556616748) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 990866690986770440) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 9298113855443775946768) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 7896161332227578953792) (lf 16040911047) (lf 16040911047)) (node (lf 2105473) (lf 115458653700116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3440943) (lf 97867675353126) (lf 1409392645)) (node (lf 417827) (lf 954870334929666092) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1116987273641295900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 122606687027238) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 3539291) (lf 120959567364166) (lf 13624254603)) (node (lf 59926403964941) (lf 927848738507571264) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430036119) (lf 927847087629516864) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028069) (lf 1098993770618060882) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 107214866432035) (lf 1062964968028782660) (lf 5570207763)) (node (lf 65424767508531) (lf 1080943082922541072) (lf 65424767508531) (lf 65424767508531)) (node (lf 942183) (lf 9298239971626505338924) (lf 942183) (lf 942183)) (node (lf 68727732084845) (lf 738667308461096972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 720660063086346376) (lf 94560953065500) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 680003) (lf 837761899868667928) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 9150666037728258162766) (lf 132506789404841) (lf 132506789404841)) (node (lf 17248952513) (lf 1062930883168305172) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 1062940778772758566) (lf 2617319431)) (node (lf 15369281669) (lf 837765199141748782) (lf 15369281669) (lf 15369281669)) (node (lf 102158438020455122562727954) (lf 1080969471201902620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 516152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887652997285959254020) (lf 3228009) (lf 129756465823826) (lf 9887652997285959254020)) (node (lf 1433647) (lf 954876383787122766) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 1135023665605214292) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986798647) (lf 6567779555349635563528) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509587) (lf 783715955024183312) (lf 990907372917112912) (lf 46731190509587)) (node (lf 66524816023607) (lf 7084324422609508073488) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990819) (lf 7896161322331974303790) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 108861046964236) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10477894764999764770828) (lf 119859854393372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15503843527) (lf 8855211858086892765208) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 9127321608) (lf 7315742763) (lf 7315742763)) (node (lf 3178765) (lf 108862657576996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 801734197529428010) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 1080959575597277230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045651) (lf 1135039055815114780) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 15839518828) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723143) (lf 3539313) (lf 8560235103986494619698) (lf 5301723143)) (node (lf 1466419) (lf 1135023667417153620) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 6863008545114027376684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 9127362568) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910035) (lf 1080953530431176720) (lf 1677910035) (lf 1677910035)) (node (lf 16845856923) (lf 9150404794865009737744) (lf 16845856923) (lf 16845856923)) (node (lf 15638241445) (lf 9150512902146787754038) (lf 15638241445) (lf 15638241445)) (node (lf 14093889000144529899582) (lf 90169885884436) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1319055) (lf 105564391891008) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 8855364980474223640600) (lf 14698537163) (lf 14698537163)) (node (lf 62129722712109) (lf 1004392886789505044) (lf 62129722712109) (lf 62129722712109)) (node (lf 3490073) (lf 90165322645540) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 990882084149559332) (lf 286725)) (node (lf 1564827) (lf 117659019796566) (lf 1564827) (lf 1564827)) (node (lf 15772246155) (lf 9298113859841822457880) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630956) (lf 1004411578487455764) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1188963496369373188) (lf 3211591) (lf 11945934898) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 1135014320159031342) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045637) (lf 864785697729937452) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 1004411580500721714) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 3309941) (lf 115454224400440) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 1135024766928781398) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241869909) (lf 9150404810258172526636) (lf 6241869909) (lf 6241869909)) (node (lf 16712130805) (lf 120955406614536) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838659603) (lf 1135014318145765392) (lf 5838659603) (lf 5838659603)) (node (lf 12953542829) (lf 7600923328666862616592) (lf 12953542829) (lf 12953542829)) (node (lf 1892455) (lf 9150566945342316298294) (lf 1892455) (lf 1892455)) (node (lf 2105535) (lf 8560027921910960783380) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1204363) (lf 3162411) (lf 8560235096289913225252) (lf 1204363)) (node (lf 4362346513) (lf 878301994438541356) (lf 4362346513) (lf 4362346513)) (node (lf 61028331806791) (lf 136350717116444) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484269) (lf 1004411579561197604) (lf 16980484269) (lf 16980484269))) (node (node (lf 6198790635083801870468) (lf 3277139) (lf 16375513144) (lf 6198790635083801870468)) (node (lf 102816082649227) (lf 927843788759089210) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206549) (lf 927841590071377974) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306045013) (lf 134153237332036) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88520417976457) (lf 3383707) (lf 111056043720772) (lf 88520417976457)) (node (lf 12013838485) (lf 7822104113566684741648) (lf 12013838485) (lf 12013838485)) (node (lf 1827031) (lf 9150512896649229615148) (lf 1827031) (lf 1827031)) (node (lf 16980599027) (lf 8117513223126915891208) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338296188949) (lf 954870333587488792) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564855) (lf 774702701744455704) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 8855401031261475225664) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034801) (lf 81368424316948) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 11140726822) (lf 4630814725)) (node (lf 1351717) (lf 1080958479508570156) (lf 1351717) (lf 1351717)) (node (lf 1513271052884099088) (lf 954858784151683100) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194287) (lf 1004418176765280294) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3473761) (lf 120959835799626) (lf 13624500363)) (node (lf 11611234469) (lf 963877535526600768) (lf 11611234469) (lf 11611234469)) (node (lf 2040023) (lf 1135012670488936512) (lf 2040023) (lf 2040023)) (node (lf 139104664461525) (lf 1099008066416705644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 136352529055779) (lf 1099008059235991620) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 837761899331797008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 7822257252446690033710) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419804) (lf 91268860657676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644171) (lf 107214061027356) (lf 3959644171) (lf 3959644171)) (node (lf 1459212463387459588) (lf 981877087944785944) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016101) (lf 9150666041026793046100) (lf 16712016101) (lf 16712016101)) (node (lf 3260675) (lf 6272640672762163413028) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 11408965674) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 927837191689322542) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361377491) (lf 1080977167783411740) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323209296) (lf 14966898758) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731940485) (lf 3195245) (lf 129757942218856) (lf 9731940485)) (node (lf 11142328850567594819598) (lf 1080977173353726030) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765696388745191374874) (lf 1117012565630582874) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16712130743) (lf 8117306057544056471560) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046451145187346) (lf 878304191582781456) (lf 9003002015344788996178) (lf 10182981046451145187346)) (node (lf 1531963) (lf 8855211853688846254096) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 9298140893534214635566) (lf 7852597349) (lf 7852597349)) (node (lf 139104664527069) (lf 129751768203276) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164982626875768844) (lf 138551552344092) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630345) (lf 7822239225953552613400) (lf 1630345) (lf 1630345)) (node (lf 16846266603) (lf 122604673859592) (lf 16846266603) (lf 16846266603)) (node (lf 3375377) (lf 127554355527716) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286727) (lf 3522847) (lf 8560181053094384680996) (lf 286727)) (node (lf 1826967) (lf 131952670539811) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 9150666008041444212760) (lf 14832722061) (lf 14832722061)) (node (lf 16175177963) (lf 1062954525352886292) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731907719) (lf 3195211) (lf 120958225186866) (lf 9731907719)) (node (lf 1044928033423917192) (lf 927841589735833654) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308438262509879364) (lf 981879288041783340) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 14965833784) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 3424633) (lf 134148203774008) (lf 13892706439)) (node (lf 16308953267) (lf 1135026965952036954) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 8043618180232095678508) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114409) (lf 801715504221143048) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893319) (lf 774702701744513048) (lf 10268893319) (lf 10268893319)) (node (lf 16980074669) (lf 9150449830861283524624) (lf 16980074669) (lf 16980074669)) (node (lf 7047274535) (lf 8043735281518988918842) (lf 7047274535) (lf 7047274535)) (node (lf 2056383) (lf 93468420816916) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3375405) (lf 8707908128071660404772) (lf 1597587)) (node (lf 12953329817) (lf 878304193461829676) (lf 12953329817) (lf 12953329817)) (node (lf 12322920481182758518798) (lf 837764092583575580) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211047) (lf 1004423674189283364) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3408215) (lf 14093533252) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 981891933633462330) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1540278906820018198) (lf 1135007172930797622) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 13724936101522781798484) (lf 1004418179181199434) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 87970662170764) (lf 3506559) (lf 115454224498756) (lf 87970662170764)) (node (lf 2007205) (lf 92368640638992) (lf 2007205) (lf 2007205)) (node (lf 193522637176864) (lf 9150539918246993887276) (lf 193522637176864) (lf 193522637176864)) (node (lf 16846315739) (lf 81373255860236) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598984) (lf 1080953530968047640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705568800) (lf 981868287690506264) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 9150666030031676768320) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8657969217) (lf 81369229721620) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 129753513033766) (lf 10000375941)) (node (lf 1315106069256880132) (lf 1116999921515298860) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 47834460741651) (lf 927841584031383580) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 1099000915765919782) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582155) (lf 3162467) (lf 14093533264) (lf 24740152582155)) (node (lf 15906218155) (lf 1080969474624847936) (lf 15906218155) (lf 15906218155)) (node (lf 1745049) (lf 1080977171541786702) (lf 1745049) (lf 1745049)) (node (lf 2023543) (lf 6051198663690790535176) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 107212047613968) (lf 9002956972751445442630) (lf 12013756563)) (node (lf 135801968320663) (lf 981877087407915024) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 7822284274044454305838) (lf 1990887) (lf 1990887)) (node (lf 14020102025498824900700) (lf 93467883945996) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550627467) (lf 105564055535644) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 6420241640352802766872) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 9298239996915272777818) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326211) (lf 7305658340891777351716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11409162282) (lf 11208351879)) (node (lf 100616656707719) (lf 954858784151855150) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056162730178) (lf 1080980466318344220) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837160) (lf 14966997074) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 3342701) (lf 1062947375842525234) (lf 1171471)) (node (lf 131403384971407) (lf 963886881576763476) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 1135043456814514296) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 747672309497905160) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 927848735286345744) (lf 10268876947) (lf 10268876947)) (node (lf 11584834533905444192282) (lf 7084333429808762830864) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315693637) (lf 8855274924974350483510) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131228) (lf 76970377805836) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 107213927809068) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 7600923333064909127704) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1099000913752653832) (lf 16040943787) (lf 16040943787)) (node (lf 3178773) (lf 7305712384087305895972) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 8560199067492894195748) (lf 1138821)) (node (lf 1318945) (lf 136350717468792) (lf 1318945) (lf 1318945)) (node (lf 14765605004) (lf 100066832859164) (lf 14765605004) (lf 14765605004)) (node (lf 139104396091621) (lf 1004393987374891044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731907717) (lf 3457359) (lf 557112) (lf 9731907717)) (node (lf 1400875) (lf 981891933365026870) (lf 1400875) (lf 1400875)) (node (lf 16443416787) (lf 819750800967778350) (lf 16443416787) (lf 16443416787)) (node (lf 16846315699) (lf 127556167467064) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 3187075) (lf 1098999263142838328) (lf 9346855575561)) (node (lf 102816619585683) (lf 1135043456478969976) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369885) (lf 7600923344060025405484) (lf 8389369885) (lf 8389369885)) (node (lf 8389615731) (lf 1062924286098341896) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 783715955561054232) (lf 14429642899) (lf 14429642899)) (node (lf 2072749) (lf 8043735258429244735504) (lf 2072749) (lf 2072749)) (node (lf 16040927463) (lf 7822347334334842257472) (lf 16040927463) (lf 16040927463)) (node (lf 1958111) (lf 108861583835156) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 6567806593440074252326) (lf 1409359877)) (node (lf 303139) (lf 927848737165393964) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 963864884028997660) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449960495) (lf 12819152934) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 3359067) (lf 16375513156) (lf 9597722763)) (node (lf 1417261) (lf 1135009371618508858) (lf 1417261) (lf 1417261)) (node (lf 16577650899) (lf 1080966176425508922) (lf 16577650899) (lf 16577650899)) (node (lf 139104664576213) (lf 134155384815696) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 11275624515) (lf 134148203872324) (lf 1543675923)) (node (lf 1499191) (lf 927820693310242832) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 8855419034664868462636) (lf 942181) (lf 942181)) (node (lf 16846119099) (lf 6272631652368769122316) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780629) (lf 1135014318682636312) (lf 10805780629) (lf 10805780629)) (node (lf 565315) (lf 774711505085366296) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 9150539936938691559502) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 17249050817) (lf 1098959680724041748) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3178809) (lf 8560090982201348735014) (lf 1105927)) (node (lf 15369314469) (lf 1135014320024813612) (lf 15369314469) (lf 15369314469)) (node (lf 63227757748243) (lf 1116992771199516700) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856946281) (lf 122606955561002) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957888517) (lf 3342691) (lf 16375513168) (lf 24740957888517)) (node (lf 130303739076749) (lf 1116999922857476160) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 981901278274338900) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 7748299118475156291592) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 774708755769425936) (lf 8117513259410799607882) (lf 1220629)) (node (lf 1107989974220062870) (lf 6420241635954756255760) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925315) (lf 7822347324439237607470) (lf 1925315) (lf 1925315)) (node (lf 139105067180253) (lf 97865930522636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 116561319460892) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 7600833261072361553944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 860277697908342792) (lf 1925227) (lf 1925227)) (node (lf 3260681) (lf 97867541135396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 129753781469226) (lf 13356032135)) (node (lf 127005875298439) (lf 981891932828155950) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929206034056095482002) (lf 1117012562409111580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663525096) (lf 15571083368) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154239499) (lf 3457393) (lf 8707755013380910923826) (lf 3154239499)) (node (lf 1071961176664260750) (lf 1080980466318344259) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 7822203208151649861676) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440393785) (lf 765686708007419912) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295408773) (lf 963877532305375248) (lf 14295408773) (lf 14295408773)) (node (lf 16845856947) (lf 6863008529720864587792) (lf 16845856947) (lf 16845856947)) (node (lf 6778560549) (lf 8855301946572114755638) (lf 6778560549) (lf 6778560549)) (node (lf 1007735) (lf 1098955282677432332) (lf 1007735) (lf 1007735))) (node (node (lf 10551816850932691550222) (lf 107214598897718) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12175328519692063694914) (lf 8855301930079440338968) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 12818939916) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326229) (lf 90164517339172) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1044925280483409956) (lf 1138823)) (node (lf 270365) (lf 783720896249823267) (lf 270365) (lf 270365)) (node (lf 15839494284) (lf 116559507521564) (lf 15839494284) (lf 15839494284)) (node (lf 139104396091565) (lf 14966620196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 92919001391241) (lf 3244369) (lf 14093533240) (lf 92919001391241)) (node (lf 90068884478223274941366282) (lf 1135007172595253302) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470319253) (lf 1116988376374771758) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867123) (lf 14965932100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389081661512728588) (lf 3416479) (lf 108857020432452) (lf 10035389081661512728588)) (node (lf 8929061901273685835922) (lf 6346364587667236257808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353243) (lf 9150449846254446313516) (lf 16980353243) (lf 16980353243)) (node (lf 8255332443) (lf 1062924286098440200) (lf 8255332443) (lf 8255332443))) (node (node (lf 7896026202252887867526) (lf 864780748853870616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 9298140877041540218896) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 8043735284817523802176) (lf 16040911015) (lf 16040911015)) (node (lf 8658067577) (lf 120956211920916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 11140530214) (lf 2483134469)) (node (lf 1351843) (lf 963877534184423468) (lf 1351843) (lf 1351843)) (node (lf 7583965263) (lf 1135001672419213340) (lf 7583965263) (lf 7583965263)) (node (lf 110620845065368920025317422) (lf 122606687125542) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476787339) (lf 3318163) (lf 127556637229126) (lf 11476787339)) (node (lf 59926403915789) (lf 954868679756480547) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577650839) (lf 954868685393788992) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028053) (lf 1099000918718709842) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570256915) (lf 107215269134371) (lf 1098993765584617540) (lf 5570256915)) (node (lf 31339772698647) (lf 1134986279256293392) (lf 31339772698647) (lf 31339772698647)) (node (lf 942187) (lf 9298276000423524368428) (lf 942187) (lf 942187)) (node (lf 68727732084829) (lf 738667309266403340) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 94568939094044) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 864783497632940056) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 9298239990318203011150) (lf 16712016103) (lf 16712016103)) (node (lf 1157563659344281792) (lf 1098959680724140052) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 945847186716393510) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 878304193596047406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211795902611) (lf 1116998268757737500) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186193) (lf 1564728) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 95117487743115) (lf 3260777) (lf 134154512400466) (lf 95117487743115)) (node (lf 61026049810447) (lf 963883583041880142) (lf 61026049810447) (lf 61026049810447)) (node (lf 51133398212635) (lf 981902377785966678) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 738665110243147784) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496389) (lf 878297594512916496) (lf 1062964968028782672) (lf 15944596496389)) (node (lf 66524279136281) (lf 7600833256674315042832) (lf 66524279136281) (lf 66524279136281)) (node (lf 1597603) (lf 8043735274921919152174) (lf 1597603) (lf 1597603)) (node (lf 141304224719069) (lf 111060070252556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127537679366701088780) (lf 131952334995484) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893165191) (lf 9150359763266782461976) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 14966390792) (lf 7449960523) (lf 7449960523)) (node (lf 3195149) (lf 111061680865316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 93463052222506) (lf 13745036271621)) (node (lf 8486322021408760414342) (lf 1080971124630487086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 1135043453861691420) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896979) (lf 16376127604) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301985295) (lf 3178869) (lf 8560280139982768406578) (lf 5301985295)) (node (lf 32439284424723) (lf 981902379597906006) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 7084369473998944649260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515448) (lf 108860778528776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910023) (lf 1080971122617221136) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 7822257235954015617040) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 9298086854736732602422) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 738671707312914452) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 107215269986368) (lf 1564833) (lf 1564833)) (node (lf 15772278987) (lf 9150512885654113337368) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 1004393986301149204) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391773) (lf 945846087204667428) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p41315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a967c10d021200c2966d21125390f2e1db83caa59700742a4825ea5931544012827ca58f0e9c373819106a94b163d8852ea0bf1ec428a8161253a484495d4f8da54e19b2239c3c308e53e2e7c58f8d091a417a7c5c48509023e2a961c515250d4b061d4810523694afe11f804d24d6150c12f52bd847e166c910801504fd4aee10e92b98382078295bc485227107ae3d492af089622dc45c8927123e2304457852f03d612c295ac7a90a2a4a74959c21f256323340f0880590ee2012943c22b250d4abe0e48725255b112c27352ab81424aa611681bc9f073e0c8028f7f08fe401a953c6430c821582952c3a703220d42951c21f0a2a4a863d4852f0dfa4a7e462890f9222243a94ec21f0a2a14ba94dd29b177e0d745dd529b86c20d7c65249ff931a0d844ff5299843a4a1a94bc59b0ba94a56035804b014d4a4e0998878a5233f148a0848322cd4a3e3c087890edd4a361db804502d23c9c1e544738d3211ca656ccad1795385670a8ebf09063aa2945d0b71f4a120c86f447382a611ca944c7b523e2499c2b052878f6214bc8fc8094a50b070c22584e4a5070f042fa8560a503014416b825ea4ff1544012827ea4fb07e410181bca4f7013403580a6905b17740568541053e235c434882c995b33141ad8caca4f3080410781bca4ef052423a5275803a00940535273a4ce49aa938c04b02f249be01080a6a4db149c26a526b80d609fa934c5250a4e11ba933c5a30b3e1e6a183c23d060d3e161e1814908e53e0e9338f8308f63e12933c489090640928f8c7b523e149961e18472a4c7163402f85b3010e498647087d9917e1f6292fd0c3219a108c86b5125a24a44b42119136a4bb09042cd827aa4b703cc17345938b261a041a1854104ce1f4446b52598bea031c15942f987520be292bc5690b65495617a92538c9e192c2b043c7876e0f1a928c23b015a0a82927c5690795493611f83550501492e77d811b1eb1491e3d0874aa3230eec2f19191248d492602083cca48f08ec05a82a0879b15bc1e64881917e22023fac8bf0fe93cae1db81db239247bc793c8830fef21a43fb4f1d9e4e3cac2408f1ca48b4914245847f1e51491679384851e55490e2a6854f0e7146062d29180a48318cc1d080f305c948fe082812e87631e8c1cd822b076148f631986030cc948ee3d283aea4731eb42228530a46f0edc2b783c8a46b02b48ef5233904e2042918c1330fdd48be90687b30f3548b61df85290a4e0f8a422c0b5053d04ce48b8844825b04cc0fe812ca457041c0955229a45215d42b89146a453402c2b6900ca2cb48a489a857322c948a62b6856f226d489e0a98476868f0e7c1a3522580760f2404192238faa21ea910c57d04bd45ae1cd916aa43f00ec1e4521d877e01c408883e2a0fb08ec11e907c863700c48c3831b06a9486e2be92198592485e028825ea42b21ac41cc9271071484e29881df2423230c907c91f0ffd467e8cf8894a41b1ca43938560a41708c4904c1050261097e11f825e84fb090413e5181848246021d9c3a30f760eca903c3a3076548161df8231026201c408383e2a407070c27444398a52044421c52018e5e118427f51ff820a04b28fec22b22d647ee29891f990e6232646588c8a3ef013c8d58030a3eb1c940e48370a3e70e9439a91f18c821e6a8ecc54123b2182a8f7c48d027605aa127c56b049d47b62ca806507b147ae126808523d3204c3eac9190fa9479e3238672a3cb1ed43b751e391d220528f0c237049d477e01a811b01b547763e18878a3b715048ecc8e5122e233a128c237007e09428ebc65d23ab176c30451d38bba0af430451d18792182c8e7c87d11d3242c47451cd824e03b23e4c7c9120a1aba128c2bf04a1472e378819d06a92236446891710f147262b98045091a0f328e3c66b0cd21e6a8e2c485027a05aa8e1c57504a1470610f81f70a5e201c49388c0a37f205c3f9c8f30fe546f606e888d122e1f728ddc7fd1196244a8dcc6450ce546de0fe81fb05f21e441ab51b58c8e0be28d9c39f03021b5c1a48703109f213c493890ca3631cac27f51af817603b233bc7090e221e6a338c6710f0619da8d6c5db0c15469629d85b0800f001c00291a4a35705140a18214a337211448b88fe903b466c40e44398ca210e28d4c3a905ed469e29486510879465603a8030801300240019194a34b19f418351a3832206f2412c52908711f463e88824a343208c445c8bf1115467e49388f4910b245c44647c38f8622128cec8852337245c46c4827922e209a443c887111d464e2ee919290b71f4442d48a78f92229a8ccc0090002465e2c683d691b716cc3e2c7c511b521263e48848910f1f1444351958bb60fe28c9c8e50c1546461fc87cd1055463e3058893911a245c472481f9232207a179c3a905e51f363e68892a31b245c40e4829921620a28c5c58f0b65462646387e991f21fa20cdc197033600c28c3c199032a00c20c7c18f031a00c28c2c0f30241460e33985790ce9460603b827ea2ff14941fe843883eb07d40f8871d06e61d348bec85d124e246a04ac39b0761023604680950061047606a811ca2f71e1c3c182a305ed45e67a782bf20ed45de79c8fe9057a3f428bac2bf1ed145ce3c28783077e0f0421e5171890e11ec88a424d846e09328b7d0930cba42428b6c06f00e608528b5c22b075d) (q (ReplayFast.packedGroup 6 0x4c218ec1cb063a0e0a9d5c63326c223f433253a983a614029d3d20f10114e9631093a38ba219c29d0c74d273f2014491539d814604b29cdc5d124b54e660838130a72f07243928372a72b07242745393852e0b6a9c8c19106ad4e3e05092dea71b0f742b0538b80d609f29c4c2bb20694e1e98e8530a70b166c13e5383a6ba02529c0c183035d4dfe318842ca6fb0814095537b838614449bcc71b09d14dde0638416a6eb0ff428053738ae20afc1289371a3c6182a9a9c21f26a54dbe1fe8438a66b23d441c885d266a0b920fac71d0e9a07d448d883905c94db647d8666a6d70ff49b4c1d30e6e14029b3c16103c14d96074812ea6c7087c2985361843a4d7e3d78094a6bb1fac439535b820a46a29acc095058a20d443853578f6202529aac6230d8e1dba9a9d23926a348440f1534f8c3a46e29a6c8c910814d2e082932aa3f71ec48fd8094a69303d4216534791ee199a9a2c1c103c54d0e96d86b0a6831eb40f192110a614cfe3958500a67b1dc404a48fd90ea23f299dc06526731f0443c5337a65e14ca3fec7fd10e54cd60f88372a667070c38d92aca66314c4997c8c911f54cb644a87e6a657191c8d453298ca246a2993c63d05cd4bfe09092ff0ccd20063f48800a64b229c43f53238e36139a990c8b109614c7e297931d8e9a4c6e48288c2a63348e498bd18902414c5633d8fe2a6270f24988c88110194c3e46988c0a61b1f3c460530b87c60fb2984c06700d20852983c7cb10194c162bc85d4a60708bc903530183ee235a97fc7ed11f94bf6322843aa5f7012407692f9803e029a97bc57325b94b562bc9296a5131914336527381ea048292dc6450ce949567ed85731fd5493e3d1923d8a2e14ba91dc4811f2948d60c191c0a44b18848f3521f91ee1992909c64705e947f643388cca3e31d2c2b6874c8fff087c3ff51ef84824a22178c3a905e1474602780ec905b08ec416431b874e0c6a8e6c3b723a10bde12082f683d71b540f545938472164a8e1c3a924a946de1209272a367087c9095197876e48928c8c24125a93cae3d4852e995b1e8491e4a19873647f24ffc35f2365047610d811c926300ec927492f8e5247c2496c0b5232124ae4ff8a1892530e8492d4927a53632b248fc39b24750f361db83cc923b0edc90f4919808a3caa422c5e31089245e15e923492231ef4339490b83fe46da47cc3b9232d232e02191c2849f08dc12748bf8092473245dc04523dd0c1611e8304849308dc12442e587420b92150c23b05410a7e11d829e90ef089c8c243d587720f521ecc3b907b10d261cf834884cf08e4133426584720992173c3a105cd0b8e1d082e287f30eec1fc42e987420ba2125c23704950c2611e8308875f0e6c1d743ad87360eb21e4c3b707910f161db83c488b70ef422d43d787720f5a405c877101521d643b887490cf21dc433485590ee2152421c87710851fb643b87ec83ef232c0fb48039196200a44cc8cb113121a646588ba8fd7232c3f547fd91961ff2009c8690025206e434881a8fcb21a43f247db90d21f6a426c86910991f2e45f87ca8fc722fc3f148f791f223da44bc8f9112d20fe47c883e906b23e441a48ab922222aa458c9111161241648f891c9173247c45c485f923e217a418c91f1061234e49388d28f9f249c3e748b7924e22da456c92711592256493889490bb249c42e48f391e6241244fc90b113d224648588908fc3242c3f0463f923218fa44ec9191139216648c8858919f245c46747c1922e1f02451c91711451df6496877c924b24c43be48f192521df246bc92f0ef92356495877c91a724943be463f91e218fa2a0c8d30a8123464688540919f233c2a0480f91ae1502406c8d50a8107de40681f69017203c0fb4807901607da3e7c80703ed004e3e780128f971f2c00947c78f8e004a3e0c7c100250dbe1ce836e86e30e741b84373873a0dca1fdc3bb07f50fde1dd83f688bb0ef422e52c584564b1295fc283257d4af614292bca36314948d8527b850649ea935c24124d54a0e1219282a4ef0f0c93b5239845248e297ac7b122d548fe118923ea44f1a6491351c9876e4722128c57104a147d61ce91f4a3db0ee48f652018a4a48028dac3a923690bd61d482f485f70ea417d443d8a5210f2156c24305590ac612182b0855f090c15744fb8a4a13ea205c3c1081510de2948436886b14a421a443b8a5210ea1a9c3a706a50d5e1d3835686b30e9c1ac446f878611ba1c1c3a5070509fe120827e84f7090413d428184820a02159c243056511de1e1847688e30f0c2384279848209e2260c52709810d461d3835086ab0e9c1aa517b821245ea18fc245063d0ad612182b487c70efc1f14475878611d2968c64522fd140e292850289ff149427f44fd8a4a13f2280c5250a014a061df92d0a4ff16049405269878649a292cc24324b1157e2af927ea3970e9c8e552f38c8e19d2918c13b060e48c40b552f182624bbe037827c8fff14bc461891f0ffe0e740e091c103c603bc0658128a5db06b4975c8c50ff724443fd42f784f209fc2cf82f6901320240fb52e98a264a1a973c04507954b960b592e39e4e0f2a45ac8cb116921464888850a5c301bc10a52df845a04c296ec6ad07964b6e4408906a5b304ec94652d78fea241a96ac06f259e09f2969c60d0c2e1582178c79b05e20852968c0770b4a) (ReplayFast.packedGroup 6 0x341aa94c3a507524faaa93c67d0276549c183884b02661fd447f816906c21ab2a93c35d06b654960b492d70d59548e05680dcaa431f8440a551faa364782a8ec24f2a372064a8cc8810791545e05d82acaa2b076c0b551bf82d246fc12755138b1a544602f83d8aa1f04f42ba950d808605a48df91e0aa17163492b55098d0e050422d5507849a1ab4a82c8f3102d540e33e86acaa030e9c1d494ff80d609e2a7ec6330cc953ee1ce871d11a553e63d7935d844e4d72a7bc047078a4f3412654f58486090417a54f38f7a4c0aa78c7b90b9e19ba349c6970d2553be38e874ca9db0c540aa868d0669515601892cf28a953ae3f78168a9d317e420c540581fe5012a73c7810f2219ba060c0c1016e1062a3bc22901ea51dc29954e5807215d4a71c08729c347a48f054df80ba00ec04394dda4460f1a8cac21502a24652a6dc3cf29b316a41f654d783a61cdc27f546f8f4651baa6ac101020600c2a69c1c129a31c741b854cf8dde0d62a66c7a30a1214c2a0dc2290882506aa65c6df03160d22a64c2310765529e14c93eca47f08c4082923f294d531e28b81e2a98b060c36a84b0a98710fc5eb54bf8a2e33729a9c577079548fe1188105247e02eca5f82ed04864d4ca4492070f020e141c882b30aae039ca60d18700620c341aa54bf870a0e449eb5353a6a648fc05d8105070a0e449eb82b30a9a49ac90551f78176090c8fb54bd843e070c2859351a6a214baa47c21f291d52a61af94a8a9770d7c0c086d7069152e67b282bf1fcd52de7ac82bf1fb134e6a5b8d390a1630faa5bc5090a2e30e2a5ac39d0e3a18c446954b3833a1302a58c509176952be38d9386a95b08940d751759fd645d487554ab8daa1bfa681c1810306340aa54c181295105460a8814d042952a63d493dd844a4f72a53d1a928631e0c9035427821e1914a1351838efe1cc439a91830ac14d5e3d686030e3614243a64dbd85621924a184ba1845621ac9ab4b9397262e842208dbc9727111421f8b92a94b1944088843aa93b527469d54a3857238729cbc299272d528611582990e4a07249ab837310be21b2a4fc0bb293152762228b68a87f50fc1e4549b814604c2a4cc5eb056107b63198299058620bc41a883910e20b940f6935ea92f4854172549584564d5a9cac7252729524e14c82c3105e20d441c887105ca1dd404a549183720a42a47c1c10e4a142c1b993a103c54e36290872b07fa4dd49aa84fb082a08142308613271a10daa46c0f504361104a45d3ef2313462408f5489821a09cc17c548784524f2c0905485809203b2986c183261a14caa41c05d04cd51963289464a9030bcca3fc20b06b151f62f982b2a8f71c6c3a654718a2651c2a3cc19506a151de2169475912e231aa39c18303ed51c6923931b247151be297946da6361d2a42ac855124951ae13593d683eb0a640fa53878f464e1aa34d2cf05f1519e1e183c109f9519608882f8a8c710e492c9328a8c310140e88500a8bf0ff4a2f532da65a0482a2fc77f0f06517628082051049516e90387810f06512aa2cd39f03c54e864018864a63b070438e93a103c5487e30184450f4648e498e88c70ef2487aa2bc5690791515615191a8a8a70e7442e87cf06e205ec17e8354a8a3070c273544f840a1402a26c7c511a1512613482f505e61e44a2453f7885e10b42c693f707f5512e13482f92893082c1ab5447838a0dc2994c1112651511606d87e51105510e3e5882aa883163ca1fc5b3287b1f1443d543b80f609842d48292a8734c240535437a63614baa1ac3fd082d50ce1028130a86317d441253758e564dd2a17c61f0ce550b61ef84368363087c0b081b1253950ae90781e2a3f708ac8fd53a985620ab42fa93a8a85322c4462542787be10eaa12d2590829508e0b081dea84322e446144e38896138aa0fc09503c650764018872a83703d408f5419a79a0f2aa0bc7b50c3e479aa0ac6730176190415854138ba219149f35411915a230429947c782fe05f418388490f8d503e1308292a81b072c10a540b830206ba0d8d2eb0361500631980f3113622543f6884311ea5002a04c63301e6230446388390fd223dca00d2412802047a477c7e511dd501e374879aa80b18f421646938d261e6aa01c63d05c9500615e8664a7ff16cc9fec7c510254fee43993f9919214ca9fbc7cd10194fd63d28094a7e7086c31d93eea7e303cc08f53ef8a2e1e8c29853ed83821c741b953eb8bd60aba9f4c7a527c94f9e3de8674a7cb02543a6890510d94f8e3da934ea7c30a641b947df8f8a1f7a9efd3370cc94f7629992eb035d4c763d6931d24714f6e2e89288a7b30fbc21653c981aa4f229ebc2f305f2192c15953d59fc24f4e2bb93d1808e4f3e1e291e1279b206c44153cba31214ca9e4c0f30532047c92093c790721f9a9e2c20b03794f0e1d787fd035d4f068c38356a77f03fc21753bd8a2e186a9ddc7370a054ee632385d10ce94d4e051920a8c37087c22280d524724d4c46381f10fd2047a072c61b0ac1037e07280df00614ede36f818b09654ed631086708c771c740e0839d0a2e1e8c10f88c111862174907890506e60dc40f081e30e9a1d2c8f880ad0bba19f409d860911ca209c09988cf053e0c1c36e863b11a54ece22291faa76306441aa53498c624d229d7c0f326bb02549ae811e863b1cc418e53ad8206))) (q (ReplayFast.packedGroup 6 0x590e29284a72c01590637d8b92ac7f17ac159563d893a579ab1dc58f0b1a385c9408e26ac7308ac3d883af23f24b1222cc7c108b2233a6ffc5270a52163c2c68dff2502381aa43c44101ea521ab1bc5270a52163c2c696359c7e4a0474d5633879e0fb2b18c5270a52393c9408eacac5f0cc4701562d8bd618a2b15c7ad27bd4cbe9978664ac5315acb13c03f049956ee26c95baac4b1f142d7562389b221e445195bb2c430cac71055e1878e5784441561f921e2352b0ec479078d586e032859507ad586623892690042153c9165617a53e1c0ab0ac67b25ed229e24c95e6914b19f43574891894649b2001c5db114a229c448887f07f6000c1e656138ade0f12b08c8790789583e02e87c0a37b46f41fd41658fee05923e4c7c910fd583609d8168ac1710fc6e155ffabfe05a2b04c0cb082d581e2928c730a1637128e6c56f2399581629285292c07031c2fa840aac031dac29155ff8fe621fc1e355fd803e03b207ec0f901fa1f02afdc5270a4a577a96bc16925ae1abaafcc35506ae0c3cafbc2710ac12ebe5d795f58a16145c60655f38ae64a32af8cec31105500e07f9402abdf57ac298549781fe18f4a4b5347a68e0ebaaf6c7ad088a48e4af5d32f0ccd45ae3d7916aa68f4d1c4385547aa8e022aaf4d51911c1579e29385252bc557963469268abc7052423855e18fee05aaaefc3c3244d57763b68522abb718a42f484168e9f1e8c3a755d998e631b62848c6ca7cb1e9438d93e4ab3b176c2b7959cabaf1a1438e8308abab090411f828ca963144c3528f2b253e1bfa5d7d4b1175d574e1e295d1a87a16c2ae7c151092e49929bec1f926f957360328264ab9714fc22e55c98d061a1c1b855c786ea4962ae2c72b09f5570e2b2958927fa0932abdc1a109a952ce16d838b05694d4e0579352a6e3163402f83d6a6a7176c1fc488988ba222447c53258bba0af4928518f8b1e520a762c58d0b653b0e3fb81689d831bc4a594eb9815e176c8c783f89d2b00fc01c8ecc9c274c941e54e0f808e4d4a182ce63060a3874706c577008e11e49e74e09ab661bfa182c3051cc5181e2ba867d23c20c1c0998810860b38747538df71cb24f4c2bb80472b860c143038489090e11ec7068e131c1215ec346870f0d9a1cec3b48e0f1a0f0aec2ee937123c1181e9e995c3060a375c1d283a707463804241848d0c0e3b147608eb90af61a3438786cd072e1da474a8ec306720aec67e8cff185a341c1b4821d0f56507a303c4831cea55ec73643059c0204ec244848d1bae15dc02391e1102a23a44088133074a0e9c1d1830507321cec73f876b0ed23a547618339057617743038cfd19fe30b432d8369194b0874a0f43058b521e643c382d90cde397c6eb8261074e0e8c19c828d060a329460b8cab06d208743d7941eab873944166952cab770504add55c18aee011c12655bf857656f62bb94f6ab771a1c22e55b9aa8a235aadbc577008e0f22adac5dd0c1556ce43a8914ab63495c4708881078923ae47988eaab5f0c24407c84d101d56b611183aeab57245443a83ae80c31eac1d74013847202c40308012ab531514ad3c5550d99569626c845c8fa31f44441559f87d60a32acdc53d060d3a9e75383211c3954763e087ee9d7b06a49464ea79d7a15dc2ba83251d4d3af673183232a3a380473a959f0dea54cc75e848d239221fc479959b0d593af602395331d7a4f3aad1c5dd0c11568602391e09d7b120c3878ebcab3f54cc9e88479090612242468ebd1d7215ec347876b0d9956761e591cf0c11566e33d8e6cab33011ca8f559780ba55e2acac05d03520202ac9ce7f090239b2ac8c4810d59563e37d86acaa3b398c023951cab1b02bc26c83faab17238c40d824aa3c7478c30455898b1a561632e85b0ab07021471bd2610b61375eac18e631c6e375c2b595850791561e05a85e308460fe2ac2c8831036560c71b824f1bad560e71b80471cc546662118009110e46628d6c58d0b6123be06e88ef2359560644383f8aad720ac3f19522aa87249c72f4dd79bae39d271bce372a8655ac70e55439c6e375caa183ecaaff1a34932557d86b62d626ebce632afa15dc1d38e370752497414282871bae547aabec3a71c6e0ea492e82851c39375e023803b1bad55ee19a95378af61daca9b557980760f2c9118084aaef222c40655758076220c43d87db0f8a021c1af9256aae71f6c043544d8cfa5132ab8c35f06c233faab7c01504bd55b61d283a7075254fe157953f055955ae1419500916721444034897912e22ca3b3c57f0ece1b32ab4c67d2acf23cc356556589d611baab1c48d25b15576023955d23c1558602f8086a9c7010c0d494e2aabf1a340a4849f24c95576409955b8f8a542aaacc05f0352021aaabc0ad01b5555640c88811239554e2fa80c70569554601c824eaa9f4ff42d8554d8bba233a9fcc5e307f1214e9fc88529113229c44453ff8ad64ffc127554b8aea4782aa4d1e9010d551e8f4824caa8b03fc0fb4b2196420d7459151bf827646faaa1c3a7075255062d28077050154fe2a6801f050154ee2bb80472a7554f605a85e307f554eea8d824c8d53205c47986a8aa730e5c61855378e1e54d634686cc93ff1e7c4ff5533874a0e9ca98c1530d320c7a9c9c0cb272554be1249521aa42036a6bbcdaf06be35daa96c3a50752545aa95cd1f06b6) (q (ReplayFast.packedGroup 6 0x38aa1fbce3908f2082423d8e0307ee149401d80471bb238bc6dd889087ef11ec2b483b90d8a0fdc2af87c3089a233c11b823d2c41113623d85690d8a113434383d900be0cac6f08e211d16224437a955c8abf21e41e443f78ad2175c2ed96551c523ac4aae91e10dea55544488dea801f38e41dc86c50b52003c2538dcf1c0637d470b88a7046e15ac72383f70abe0cac71d86871c7e1d9c24f91e11c9a2044b1188ce8abf393c2408e3e87ef003c6e78e170ad638fc3b393ce801f157c727800f041238fc2b488450a4a4a340d083f724da36ec72443f78abe0fdc727455f801e082471f87670ad20f2c43f88f31196391c422867b251a1ab40d09634801f003c72682091c7238fc3b38569079621e470a8e491196391c2508e4f0cf63a8c721888502661e5c10984131bea3914057842307f2175c2f18e35059e157c17c82ae8abf21141b38375061238ea007c8cb1c8e082471c8e3f0ece15a41e588791c2a39242508e4f0cf63a8c72187c307721b142ed88cf001e157c47c4ea39c720ee43629605081a38d4aa68e4c9c2b232c0ab850509520fde1048e391c7e1d9c2b483cb10f2228c44288cb1c8e211470a8e4309b2117429f855f07ed385610488cb1c8e38fc3b38e390ad20f2c43c88830fee38541dc86c52c0a104471a8e4d2a9a1a1c1928e3a9c2b2114a8a8df49bdb1364ae5958c919738fc2938845041215a43b388cb2bca49a4727867925ba4a3437a957a91970f2c43f88f311061fdc29385250786489c71d8495092e3924727867d2cb121162938525027a04ec72395df1c751d9e02280471b9e385a2afc4231c890fd611b88cb24662112104ce3929b60824021856b2a3e11e41fa95e50412010c2b586c5041e1e4c71f8ea108fe3a8c8f088130f8a37b437a876706aa16c474f868f0cba157a6f6c8130f8a15ac36285b28ecf01ac362852709aa02942d88e9f04fe19742a7855f8ece3a921face650412010c2b5847902ae38e436285270a4a14a42468e151c9e0f0c913847124d23a3409a80270042153c33c855508163acc2af8307066e09fcaae86f509aa0fd40528dee87eb15ac11b83b900be478440887c30f82233c1fa93708abf546442542098b52597c104855f1c4a1234719455f88f2055c10785270f2614946f68e3f0abe3a826f6c47902ae083c29387930a4a123470a8e4f0abf0f0c91392692cb60d542a7963a8413597c23c81571c721e5c10782090f2657947508e2d1c8e15a4022823f0b06157c74981571bda49e4b30565f82ae38e424184851c4a38fc754965f29b5598693681a90dea498ab2fc583047e11243cb820f04121e4c2afc04d00d60a0c194825f06aa05542af945504f159764458818aab300dcaac565b8f0a149c3c992790e261352b2cc8bb2c6f145c35756198a4e1494b0c56358dea49b2b11c5d70bb659547214e678a4e14a4b1a4e399cce14a429392811c71506643c83caa45b46a41404e9d808a0f2c43c813302760c1ca5d928c9c8354148f04e3d8faa1fc26ffc04302d1376e43e88e90c0936ee36085228d8b163c2c68ccd0a6a36ecafd86c52c4638f46ed9637027a120c75e4ddb8a4e14a472392811d551b166dd95fb0b1e163466685350a7a0f9c7558e9d1bfe376c72086c52c621bec96e96368d8b36ecafd858d07ce3aac74e8dff1c82376c29a96372832376c29a832923c21b12720c4832c6d376e02296369b77163c2c68ccd0b0e083c3c983551d3a37fc6ed8e411b76010c01b86c52c7637a26ddc58f0b1a333474e8dff1bb63904107879306aa161c6dd86c5245a58ee141926aa45b3a746ff858d0b1e33346ed8e870276588c916853508f23af4b1b522d9d3a36ec362963b0f0a1e4c2d4926d065e1c4a6edc58f0a6a161c29385250a524a0491683e71c76376c010813b035258dc946848308f211c4723563b841e1e4c1aa858d0b1e161c93c83e71c82029493556238a4e14a46f492811bb53a760ab8e3d9b9e1b146dd80472c6d36ee29a91e110322204b1b85350791333629385291d224a0471e46c58a4e14a4b1d449f9c06373c2538e77093e1b147168df30822104c7148e251c5e15a423d96230789212605d82b08d8b380c2538e771092595c6fc86f5093e10442098e9d1d423a8c26c86c508223a74b1b856b1d3e108c74d85b311c6206c8f0803907ce379a362c5250a521b143608db30a2636ea424d657199a380c73b856b093e58dc7508e3f1d1e0cac742868702820ce418388471092207c40b826700024782666ce03093e595c75085290a4e4a04b2b8e03094e37e4292852908223a7474d84131d463a7c26c8423199a0fb405284a524d9595e73b856b2b31127e24f95e6acab149429480bd081522460dc8890aa9b08ec2b2954c9b9f0cb47014c7d9b9e31f2b24c4972bc9591e0a086872b5d129e253964e9a531104694543d89365792983d43d24ad39a646c85b29ca7114c9834dcf8a16373a253c4a72c0a39a415c8e529cd300fc73b856b1cd2220c1e48e649cd339dc40d9628894f5824701964f2caa00fc73b856b046e39a473e82bf04a2176cb1e964708f2129cb24565589461494aee56538846586ab28c3331d8d593e701964d865a387ab12d62510f5592e2518e02ac930eec408881911020f2c7508ea92c6e19ec46756478a4a2054474860b0e76148ab22c56b0499) (ReplayFast.packedGroup 6 0x5b440d65743a9f61c7448d874aae83165c2ea573f81460a52934c64d24d13b8e77181a91f014bae3cf86a50dfd06ae28a81610a5a4bac0d54d0986b63422b9ec1d307315ce61349738ae77013c0bc5739861e0d4aab8c7830f221ad4389552baae254aab77c24507861a642b0545ba8b65a1e134890aa8775bbca54943b2d0d26464c889950ac129365268a4f0ac15cde1878354ae6b0d74b435733861e4ec2976c22502c24bb494e470584860904b4047018e0a1dcc3805731843e2cd2b97c07707d95cb6050812cae0b5c14296548f8532523ab95c0bf05614e7e9cf81e0ae53060c9e15727a94e070442f8808ae4b0d8448f563380f658caa1bd43729dd5a8e1b096a2ae471714b8c57218b8a19c2978d38b25e15c7e2259160ae3b05840f2571b8f5214cab8cc6190ce15c5e18591caae2b06741ac5713a7165ae41f6571184321e7c28b874fa86e1d3ab87c18b09615c3603d828ea5674acc298570b888a10fc5af5709a42214bab83c7a919d55c169088e42ae070c7c19a57018f061e4438955cd9116573242ac39f0dbe2154a6556ff8f46144c29756fd836231726c5c36106b6362ab7dc5172c715be621f82250cc15bde134828c868f06041a356f5843e4d12b79c50109f6073493256f18daa12cab77c22510a55bb63d68532add71eb429556e9a5020fb2429c85329755b9e2c693feadcb017cb4b91acadc70cd41888398adc346ac0cf56df81ce461a1bfc37f04295b7636b835f0e0519863d686610a65551e01c9546adb70f6c32956d9829e0852b6bc7d9010946ee0d791bb0dfd5b560ce83569def00e40238ef6ab9b1654ae6545983865164a3d56d380720174a70d4e10109079e1ba833483cb07940f481e6ada307bc0f056cf90a20d1ab66c48d2b795b2e940921d05e55b266e38da106ba3602b63cb51087e2d2ab62c07304fd5b0e5e48cc306b632aa9e1c22327855b0605c80ecad7f147c3b756bd8e761abab5dc1d307055ae603b827ca447488c04556b780ba5a12b4fc1092d3d5ad62208d98ad67088cb58c3af2b661c0ab57c7d301094e661169398ad5b1b5c0c09300ad571ea41128532abfb0054afe47d18fa25982415c7d91055222e411888b23d95aa601d91cca7f708ac9fd4bd186ba2f42b53c7830f221b0c2e487129dbf00dc76f56a586f20acab51c22327f55a8608392dead3f02ec179569da5da14cab4dcc8319260d7c5db5699841604a29fdc7b127f64bd2b4bd26101095a561189206ad27163ca1f569180be5a12b47c725261d4e669cc8652ad1b009c076568b8a421dbab0bd6170a655a26134939090431f8441056878dae1c0ab42c03b2d0934962208d24ad0b0214b41d2231239587eb0f8702ad0304141794661918e23dc330567f85da194aa8ed51d02d559f6022848d0cfa4bdab3dc18327b959e633e813b061159de0209675aba20f22b39c58f0b6159c634f88ceacdf176c8e6566d82d6004406e566b827638bab24c90d0dfd591e1de9646a87f15a4a1f4ebd8ad23af2ae7d6492b9d5156a7a9454a3071e2c8c1530d844a4c32416c2bd10590c6e2ad831aab1f159cac74e478a0e391a24fc03f093d59a62b493d0ab0b1594ac2566780820f22a58c79f296152be28494aea37f010c8df5477888251daaaec5692ab95996a5c90e6a98f087ca6353ab8f5e4eaa9d7c227275d46dea8091b6a9b7165ca6d49ab843e26aa8c4c229231139262858e48acc7010c8f04e1588fe3852b30c56925cd56262b29588a3af15948eb5539872654e2aa2c3a12a89597e11781bca6ab14849aa53b384524eca999c50f26654a162879284853f0af414f565b8f7a481aa0fc199283d3a560238e94a7eb08749fa53ef843e4fba9bac51f26e949261db924892630edc498551f809a547aa4fc2d1293d59660ab8dceacab041c97e4e4b801e392ab1dc1f9040a04bab1ac23f1fb1588e2b4891ca9ef15dc24494f6853f02b42ee829eac4315cc1e555cba7ae0ab2ae1c401021610daad2c5692b4156362cb85990f350d1e36b8346aaab0a2c2be8292aa9b02ec05b91a8a8eb14c4a3a842eaa3f0a2491055198f221e2c34d92a6aa2b17b420554db8bca15e42b0407180e20852a0fc26f06ad50462c78264a6cb14a40838214a5bb088c0d649ab8a1614ba4d4c9a913561582934c6490ac146260798445231248e2919c21f0f62507a50cc7b11431489e30187a10cc93ac607a84430c6210ba751c68f0d993a2e05d82b29d131e0c3c5876e9cfb1eec9814e4f84624d92726c6312bd939260e18e429c8f4abca10852c9c8b087c0f04e43843e078a71fc21d268938ee07a80fd0fba036a71ac7a9295538be33e83069c571ea411294112989385609e95a49beb02ec16691d09bd704f409d8e889b77003494648cb8a4e149434684768ecf128429142098412399224fc2bf2b850fde664843f19b108261fb85a9093e0cbc3b383f70ad20824022813d0796220c3fb881b23c2232a24fce03093e590c20f48cb82d6149446584a12c01232e6f981db1c5d229ea558845915a24321fbc3f70ecf592473743f7ac5e0cbc1fb8569041201141e588791106228c40d8e7d0822104c8f08e291c5e56ec1928e208abf1ea4a5e444d9b6a11045cc43f79c7215a41fb8dcf041201141e5887b0f8a562473543f79c720fdc2b493d10ad20f1443d87c52b12)))) (q (q (ReplayFast.packedGroup 6 0x39c07084311dee1c1408292e10ba610c407080e71dee1c1408292e107ca60dc3c894332eb24b7c26a85cb09820f0c9cc52e18c9660cc18a4ef7af66039c0708431306e1e2c3c18791052a0a2c12097c51dee173c360876f071a103cbab94332f9e5f04bb197a325c2008411681792e053bde12080e101ce10c414a97c52f6660dc3c587830f2217442e5975728665d64be097a325c20084116817909aa130477b876f082a1ae4bfd4ef78a3e60fc34c8474902b2054c20824b05763bda40ac819102a220447495b70c160aec834572fae5e5e8ab58c6992d61543e242950eaa5f02b415c952eb087010c76a58418ae24782c1fc76b066960f60d4833908462f92c1dc56f245160e683f82bb1fed60de3c587832d171b2cb4558359fc20afc7b043f585760fd2c19c2570b0b1b242c258319fce41d415d90e6b05f41a415d8fdaaf3b3f7415d906aaa571e2c3c1979c97ab54ac5ea582da15a3c0c8b296b7208d60ae3d695eab05320e4a0158278382329262bc23f04aa00c25e8c35f1ae12ea6a958bd117bd218e5d48c56907f218c41f9402ab671eacad983ae97530d845d458258532500a54ec38d27ad266e4cd8a9c9f673f042408fb2b00f070c2858e44886310c408287050ca2188c313861d0f065a542f285f90f1618ac05192df025a04c4a1997590822104c07080e7042e140418a85a92732601cc125399a4a61ae41c693d704d60a149cc43158ca2193c3c5879107da0efc92986b9062a0e3434d8e8b096a5b2ac12cabd13425be45695807b00e278458497998a164a1a9ccc78b0f22494c01883150d360524a7644318c3a1794218809f2f324e62218c6230c3a17940519757025a104c07398252ec65f6432994db2f66603421896dab04b028c09684110f22179430e97570c465d64afc8107086e0f7cbd183e50525608e3c587912eed5dd67b286fb1ed1266e4cd83612ee960863d78664a47748ec7ce581f828e05e2c0ec241047e0a42c0dc59f0ac14ac6958852e886308fcbab86cb07da0cb42ce84a90ca61584232843107be00c40708416b03300fc9ff5817845660563d88533302747e4a4a581191ee198ac07c7af0cc560363c1879130171b04389580987fa10dac03c7af0cc623f49af5805afae1a6ab6dc3ed2db61352b6fc0e12dbd57e6ba495f8abef5d240ce96d52e6e57dac01c6d5095960060748418afff1c740e0939fa73e1d3262bcc5706b62eca8fed3ef23fa4fb254eca9d13655b6e2ce96daaffb029414957fb8bda1582bfcc51d0edd5fde4018e42afeb1a94289946eab6756cc38057f38c425ee2bf8c1c326195fbe0328266afdb142c5cf53678a324d9a91ec79f24795e26bc493ecafd71fdc47157e98bf24c72bf3c22304322cd262dc50918b55f961158532afbb0294bdb57c7afba00c2970c7990f2e5f1c9708280ac2f1ea436a9616ad63054c23a4b8f8a4610525bec15706692de61c5970296571b5c1ae96b096432cac590836106be2de2595cb8f16560d6c5be57e3a40e07ec1ab57e1861e1a6a5d4cbab06ba2ea24cdd77506ba266a54ecad706b62a72befc253051950de28b9436afbb1e643cb814b2db15f6e3d783aeafb3154c2ac8652aeaf0efcbab57d7829205e2bead6fb18215f4e25a83ecafa316741f1575787825d5cbe7c107086d5f362bb9684ad631eacb5857cb820601e28f5c56f2d6d362e01c91ea97d72fac1ae8bf69aef362c6bb56b38f565acabe4c56f2d215f1e03997a2af8b0efc3c8828b2f8201dcbd157c38456087c1128baaaf83507ca6057bf805e1582b4cc1fb2d315ef6081819900f15ec62a197b09b5b008c00f801504de461c03c4c6198c2142c6d657bba83e0c6abacc1fb2eb15ee6121823f05b5551e2b89546af6f094c14a57b581d204b2bd9c5970b3e0a3abd8c5450ca51b1e3638e88af5f15bcb4257578aa25d5abd1c7990f161e5c3c197a2af5b1e643cb80b9817202dc10a57ab802a005c08957a98bde0ac2bd3c3ed09920f8abd2c0c304295e8e9338280af431454b1c576d831e5db4018579f918a1124990579d865e1dbabcdc32107055e662cb97978b3e0a4abcac18b2f055e4e027812caf23009c0bc543383f250cabc7c20507055e36121824515925aec551570d8b525c32a1dc1fb28755e2e1f58670aecb5d943fc5789a2fa53bab47d68f13555e1e083949aaf0b103c096577b83a65deabc1c50b03864702bc0c07b035d5dfe1e194d7161d5c2628b9709298d5df62f782ae821b007c08693d6aef7146c900546b80a246ba18ac55d0ab60c54189946b00615de61908294aeef1ae434d52b582c24ad294fc35f253d5dd64d0835f151952061218241048a5202bb9c791033a5dcc76083bf24a609041228358aee7192c327879107865bbc929824106b15dc62e786450146131cb748292aedf535496f576d82de06f2bb5c241047e0a2abb4c229088214cabb3c4130ce15d960e187ceaec7153c2aa8652ada308641d7886f10e61fec40196d0aec30704aa2575fa42e097c026812cad9f0d541a9819904f9201eb678806aebb0f0c260543b841604ba94fc2252e364a7c3d4943aaeb718743385759841604c2babc5570ca55d5611294b0aea70214ba8c7d910955d3e2f28628ae9b16741f6574b81460a4aba4c241048a0d4aba3c5ef10915d1610c852f118a230c3fd920f2da3) (q (ReplayFast.packedGroup 6 0x1e0c94591b6b05b5b7ca1d58239fc256f4856581b98b2142c6cf57c5a4b2105abdfc1af0ffa0eb2bd8c06b2c295dde2838c38ab3315dcacc5757a6863242945d7572c293ea62b98045091a3ea291dd83d24764a2abb9c58104bd5dbebb78fa5090e3e52bb7c48b091242dababc6c90d721b2cbb984d4adb75b6c7ba56eb86ba32a265ac1c3038232d2997c7ad265e5baa094c10502515d362cf827aa6631eb49988664ae430d5cb9b981aae273b0426a567f8b3e59fab6dcfd3057a3cf2b68c1612da156fe6438c9306ba320a9b9cc87176e0d846495081a0ce3f647ac85dd26e53dd68018f7505724202aced177057645e29fccc83176e52a46495343887e322292ad25526bd4a66115821f1835495647e9820a48b02d49fc4f29890e11ec79451ef9e723df40ed8fe4a22b3e84848891921c1008e011812c9f534d0c1e44d239a5a10fc6914ed98b9a5d6a6ddc5732061008e0748022953b3e9c7d684811f51008e0118a9d0ce2173418a9721242e5d641c981150f223b64be28357124e068495583e5066247346dd95991db65cbc8cb4dbb9b763bf276cc31500462a74b9097590ce2191c3c891ef2e6e497254ec61d004703a40114815827a120c94643f58f161e442cf827f2c2a5f849294023a48a1dac922840f01ce038454e98371db20c5490b873b022a0e341fa80230b2e0f94be791152e8e194c8e685d724aa3c2c40a8edaa4ab5cbcb428dba80471e0c3c8871307da0efc76c8315242e2a74c1b80e101ce491420783f50726141408a87912b7e5d1c011982d24aa0c8c1a997c5124e05bcbb75255a39a495494c8f0d1e163b6c77e8ef51da23c0432e959cab7f0e3488ac10527ad0fd61c98505062a1cec08a87910b3e4cec88a85d507ca134c26397cf239a5d64b6d983f07ea11cc16e961500ae5c4c76a8f0b2b7e3b6ab89d2231fb63df47ec81a9232d5b6e191817906aa008413f51158b3e0fb488a9712a48b2a7476c83150f161e0c3c8876f07260c9419886c12e825ec2011c55900464914b6d502f8ade15a481756a18ad615c42bb9142ac2b167c13e54db808e4ffa94cd1cd1b764e6494c865d26cb43ac2468fa2a48b0fb42ce96a12f4d36ee7ed96d320812a7654e879928665d640989365020a5d5c9224a9d9b763b64209841101ce179418a9217022a07ec118822d153a5d5c922864d2f9e0f94a6d86cb0d825b6aa6dd4db2dde0cd4acbc4992fad536e8e687830f22536c191871306ae608c49385612c6a3becb69903ea9b7473492a84a92b2e1bd4b6d52559e123f9cb69904ca48b1794bb186532fb2536cba64a9d83fa038454e4dbb9db2104c07085e5062a485c3c587970f061e442cf933b1b7650ccbac82f125e136ee2cf80e71db20c5408a822d1b765ae488ac651222936ee2cf83ed0baa1bd436084cd1b763c16b7797d7066936ee2cf82411b760c8c0bc98232f7d36ee8e68dbb1db63bf47868ed11e0a49140239614a39b49542ba8577216d36ee8e68f7d1fb63e0c6dd8fd8a39b00e4c2251158b3e09043c58791077e5b2c8c09253096a0c3cbbb4ed9872e473276bced7091a120c88a4ed7a21e12148834ed5b0963b5476b84811db1612ec25848d09063ca2c25cf21090a3c6a94ccc1f253232fac24c65d1e1547363c887830d9247342be86230e260c841968393062a5ec6bd883ec9b7700ec1e588830fb606a46dd57b1822a5d6495583552302249cbd4d03f1df642948f59096a39b1e0c3c586c90c461dbc2c29849239a171c3c884a32eb25ea4116849d279f130426a51cdb092188c3c1878b0d921dbc8e697b1081e5f3a8e6c545071a3a2c3c1878b0d921dbc28283930ac61cec16e8651081e60dc1fac3f51fc23f747be8fdb1fbe3fac211848d250e365a1fac3f5008e612c8e6848d279d47360238fa31f323e3c2ed91ccb097011c87590790bba473615d91ccb093188c1f28584ab7f56fc77e584785763e3a6ddcdbb01050fd685a90ab216e41a41fa8f94893b013c24e97d6b08b4784911881900be22048548f97217a12241e5583da516121424690aeab2f60f476d8fc91fb63e0cacb583db07a011c01c8efcb07b47849ff88110a7a163c45190451f12412c70a9048b06719ec35757fb911a0fe2be3cf0b1db60aec77a57c5a14a40fc77d92e11fb1567602182bb091a5672adfd5bf1de95ece86a82bb20dd5c1610f9704af535d64a19879902624d9408297b0aebb1b24bae51ef8f321e2c3cb8791259247babaec6b9254d5c0e50189fd258626e2a70d287190d4e669438cc297cb0d745f252e180ba4b8218ac39706294cee17697a8a0db176c83652e18ae2488e01c94e09def247401d922288630914be34315814604b405180e11dee4b840828315301a0a1454e4315a5c204143258ef708620cb4bac92a92866095c11f80e701c260dc3c884d5062a4e641f2975ca5c33bdc11f92e10ba64ceaa95c045091a4bda99dc79108623bdca959759047e4b8414283572e8e103c19680e1306e04542e883e525565d5cbe597cf09aa315c260813502a61dacc16970326765cbcbd997af0ada42da99dcf0d1df23b4477a8f011dfa3bfc776823d239201141dd80b526755eceb979685215642a47ca9087212e60f4820572f80be01748215703a16a430478590eb0ae65a42970c0e701c210c43c882930ce25d5cbe0972e9def) (ReplayFast.packedGroup 6 0x642c2208b26b22f6174982591587b65f3ac85d90b32270e4c603590bb21664461c88bd8b21f028cbda590d8a2e2eb2c85d9071806180c5d687a1247e2f8c31983850a2e07d45f6590980ba15a4abc59078f7a5a52841c2bd21055e9615680bf2f49641631995eb8f5a61e422295eaa7931eb4c3c844528113b5e10d93c8953b3b5c54e5903ad623b02c80c44b2989627e0a0989eb1ff15ac12558fd8282181ac7dc79131f35ec41ab587f844661fac7bc5cf0ce163d62e085c90ac15b86b70821497ab105cc3a841e97532ea45ea51698ade15a42b991689b7715a46dd58f38a9a15142ea58f188465feac77c5530a961752c36c24330d95b661d381952db263b63738354b1d70c341a858e98ae2478c1284ba987562ea2c44c86f121e22c43fd8361045663643d496f10306620471a94ad0ace017cc4458e7878a4b6cac758e58b1e0ce42d988d9231a04cc133800d060d638e0299220b1c308ec05687c0b1bf21f447495a2a88b511448e57fbaff656da720c5751c8260ca3a7c7a30e9d637633d845cb1b7145c10f946eb1b361e48fc97daa8a3143ca2858d783f6481a3b9c7730ee2112c25884e7117322e44575765aeca06b2327c3a90c9e1e6ac6ad2a70ce9526e118949aa6a3087c9a858d38a3e5182c64c1d13191629e02498a69aeb21d404a4bf58f721ed43664be997ea0d841ae8be897eb2fd41af8d74b18b0ff421a98c5104963461fe83db289d51761fe945cb19f0ff420a58cd8af61b32c61c3c1318562b61e0857f3159632e2e68674b193073401858c78806147c3098414b18b08142198502b1870ffc2b058c1886a10dc3c8820b098162fe3958502a89f10d421b878b289d4eee0e993bab17b147c27d484fadba213c1a358bb8e5e1ccc2b058b98c8a2092c5bc411025962d6083843ab167006c0168178af23005cbc858b180a203b2c57c0a901d962b62f48560b15722341e458a9804205e2c53c0bd0061626e08d989ab14b02dc05e8824914302143ed88a0b147052401858a18f86544a0e2c82701660a840e287c0b13f1a1c183589d8bb60feac4dc035010955d62c7805d10f255d48c69482b1335bb4a1484b2b12f145c9d958958f5a14c2403c139026e04ec4035893aefa554c412578784625e1ac48c3a70dce1e6a072c61101c9623e32398368dcb1b94389516da2da0a02a3ec37b28f9541e2ba9506b11b007c084827f2369622e34a86910f351ba6374879b0d2a1302802c47d200940962409024a64f166c13f517da2fa0dca44fc89f10f9222634586890f351a0e10d80d503c5196607f932689b71ec411583af10de243c36a870310e62324299987f03061ff41b086d50f6208ac1cd843f0cb258e41d7886f10d61fec45888d325ba5bc4a62868309b604f402f88888ffb0d843fe588990de21cc45888c92de25da48d6919d11f11b8637186e10ac1621e2e893e6b10b174cbdb52d38f724b4c37086b30e25620e31884430cc94bfe11380f50f5e18c422192feb1031b5438157ebafd605aa3fed4ad0ffa4bd2c3fc1830daa1eac1d7886f0ff622c448792dd298a121437f56f183065bc2c3ec5bf30f961e63d69878b0fb171c906587b87b65292c3cc229088a14cac3bc36125e9022e23685028113022c0008088b0eb17a420558738b421e6ac38c11b1ed161bea7a8031259e01ac17c586d84820beac35c22724a961a61e0841cb0cf089c04a54ed8ab61574a768030ab4f15fcad38628b0cb0f042ab85490c521052c31c68d08dd4e0e85690d109123e6a091d38302456186bb790b121ca12347cf585f891242bac2ec5430a9a18a2c2dc44329f1616686d90b309063e82c2bd0b121b2120c7cf585584360354a2c58538bce18a2c28c78b0efe19bac27c5bb0b8a4832c26c78b0efe19cac1dc157257508261048e76b06f173c0b6c7b90ce9059e2bb8483027a5432002c16d000a059aaf7c7ad043e57bac16c2ed2f6160ae28a850718e9603615c9074afcf15a4b335595806e5652b9cc56f2ccd07ae28381eaacff17bcb3f502f8aee40bab9bc5f930755cce11097e6ae431bacb9b56d58dd65ce21a3c35f068d4efe31e93bead731bacb9955af8de25b529e6c5a52d7111661de8458a32b0efc8ca4e3b815638ea945c23d2b5d1f1e0c087c6a10360acb764f058ed20cd2325d43b06ad0fd685290971eb23f642b783f5279a09422c2c2bf1fa50fd61e495b700823cf218ad1cf0789008e011980d01420e4c18a879107ea192c2c286c90046025c18a839704be612a2c2c3f500465c84c0680a107260c543c885850c97249c4959749305a0d5a2c2c73b214a425c853856f30960c8419690851f2619f48e4848d0f910fd6011808f01420c5494583150046023c3c587830f2e46dc120972107d60f9cc06809701420e4c3c8839707ea0c84965982d06a90fd63c587830ede585432582ed0b3e090439d8585210224ac1fa84951e0942068529081081e60dab90c62700466034b90583d924e612ac06c3eb30195c86011983d062a45e42f280a107261e44a1d876d082e188c1e0984b124e5d24b90584ba12e6116acc8fd8b07b008c18a91790bca025c04780a107261e441f3841101c20e341599837124e24acba494c0b06f425c84c8fd920ce427484d95b70bc602d421197faa2f30134bb95177a2ee56748bc82b91ecd4a2e360878b0f2e))) (q (ReplayFast.packedGroup 6 0x25ec9ab99beb3871eb410f850503820784ce089870a3e14844bd897302c24abc4a584cb12ed670630194eeb23b258c760897692a764744b3839d0f5a14144a7821f331a25bc21f85311186241490788c9118218c416e83b512a6516c4b186dd0dae261c46b851f0e4a25eac8ec7ad0a0a253c10f998d12de10fc29888c90c6267044a9945b323a258ace0c3c307824eec4bd871b337f0e244c359bd8f5214aacddc515129d66e63d487ad162166de26186f2b36b180c7ba59b382b600ac00e997f072203b2912c7bd244966c6220844515cd66be4e48ec113b166b606a948cb3570f041e1946709f608143c591a8b353142c58759a7856646a2cd2c3c107865712cd1c6312c5566868328f5705723f5accfc5170a122772ccec5170a26275accdc7c133331f4c0435855a9d251ea429c3bf07861b5c36a8a8d1d822b1a0adc15b12d6663455e83c10882214c20a85f90c4218745198adb13a2145cc2a4853b31a2af44b5815b0882141442985f90c4218745198adb13a2615611487a30a62230c90783c107861a0cc2a9387037e2b2cccac7150a055736065841890a7663455e896b02b60f044e888530832505c065948d15b54f7e2908ac290a700ac00e83c1089f03b420c415b95a6663455e896b05ba66543d682290c62110c49f83b50782214c37a84c709a6133429993df28ee2b1c4d08ac3118a230446385f900fa01fc45588950fd223dc758941b0cce0f4406580af0aca16cc983841d11b214143e0815b089e1242429c7ad045218c4221893f076a2b5c42981a109922b1c36a853328ee231446088c7116222543f48eb12836017c0578035010e133c3e98ac31ca71f040c3844f0961214e56b87ad045218c422183bf07820f0c4d096ab00fa01fc46088c727be51dc44a87e911ee17e42ed8eb12836199c06580af0b1a159420e8e5309563b04ae688531519394e4d08ad7127e0ed456384d51c56146c56584551ca56656cca896ab32f62f4565599595a6663455e844301ea664e114812133231fa44639878b17b0f041e1872b31796636328998cb31f2a9438d93bb159566361df83c1022210f2cc5c5cd07d9662614c9984b30f191421a5985a8364f1ca015983877e0f0c0c0818332f9469e08891a6b3030c2cc76597f8782105acbeca931d822bbacbdc6e706aa07ec1d945b98a86153c2dc8f8cb2f34dccca65977a30251929bcc1c926f165d600c801703a965ce29084a8b2db1e6c27b996cb2e31034412596f8afe656244fc89f088d65b6c458474b2d714549a859698a3e102a9c3c517043e4e1acb3c4ed0e71659627b84a8b2c717942f3879ab2c306041af94acb2bf111459d595d8c4a18542b0595b8a462f52a06c2eb281a58facacd2530ac217ac8d4474f8d4a1d3a1bfc34b06fd655e2bf868d17e965566378da12df63722ca9c77f0d3565462758522b29f17942f5935ab29b321c60996fb192934966928b66a05f1104667500b8d1a11d2204c10b08111af6b50902f2016159480446b38d661af42b0594b83fa46a2ca4c523083d57461e2858f2ba1651e3738358b28b1ee4c6a42af8bd60abaca1c5732ac5650602283c8b27f013412980a6b27b0a0c12f511b8ae615a488d593b8cfa0c22c9cc041326f15a42c79674b26b1ed433a593396920d745a25931859221225f8c9a517e164be3c087910ce90abeb1f82af017e0be2204c409104964b62f582d10c5164ae022848925c92ff62208bfcb2531ef49795927820a0be2c92c71f28a1648e10f850b0a6164862f582d11d15647e3dc85cd25e55c6e114971ab23b0e7c36b88d6ad8b0644b62591b8cfa6392971d2e300095c563789714a60f4c1cb11591989d65ac2ab5d56b264944761ed98b4a10743ac7b482bd20f13dde88e90831eed644e39a8382aa27017c1de87c30f82115ca8958838936620ac88c58304bd624e13f925d00de46a2c41c68d09d611d2091c22701aa048a459c18111660d1aa2cc51128b1546e156810b3125502e1ad940a9c5f01042b7951b04a1098e09982390cfa04ec46787c104c638ba9ecc8731132110c31880f527b203d4221887310e21fac47b811f3106642e06585f90835501e2939406b18b1ed430e91e6b0b71ed430e985aa98f032ca6358a38d260c7a36ec85d0a2e1c740e093ed29f653bc8f894c70db61b74416585b8ba219babcac5810529549633d813d2a4938fe0658e3ea69f35dc607532d8096628a98ec39f0302202a3a3c6a30bfe1d1a92dc7a5038614446524c0181ea616a5f6c22701ea4cb47584bad8dd60c3c1ac44e98a62508427449a587262692296c7e9118e14b24d2cc0132162c9c1c88bd9175a03545f68c03134a30143dd8c07291a496c5fd4c0197da300c4d285cd18092fb6c88990b17da2c9a4d2d90b164e2694601839117b22fb65d693bd322526964d2990b164e2eb41c88bd901aa086c5f68bfb01ea047c4d28bad32162c9c10d87e9118e5c6a5f6c7bd134a642c5938bad07222f6406a821b0f525c6c46387e927e22f8c9b791b9180217e430e850b30aa301a4d3c7a92f292696c858b27175a0e445ec80d504360e8c4d289a7269e301c3cf991918061ef428b844117f614a432291b92e4619d42fc860f0b764c74c2a856117da3004398988b31896466c858445164d4d3ec858b27269e1114601534f8f6e64649a78bfab233) (q (ReplayFast.packedGroup 6 0xf041e1822b258a51bc46188cd0e2a1c6c482887509f626b4b929475161566ce38d874ab353636ca3782251311663e0ad8998b24b261c4b58aecb17f173c14858a19fb254ec84b58958e3a1c6c557586983161f3ac2ac7af0ccd5fbe3d6843f0c62235c4649922ad0714844f355bbb31a29c2ad0c6c1136d56760778436ab23254c58a547b8c662b9aa3ac71b0f4a1d2aa04c0d51949384e02385771c2656ea495d2a526a624aa9efc5772b4124262b9867d313e21344849590a6ff0bf4130833913ee4d4e3738352903f0ce440f989ea46b46344e8484782b629c240fc847103e2742446c4232cce22349a94e3f8bb602d40228e3e9e471e8cbc14e3f82820f1c43c888511461f041fc83d32a1100262b785db0c1223944768885110200241e44adb8f465c2256bc02326b52b4e142827e9597628443c4ac79c7e0622561c6330c622ba455ed98d150529961e083c30efe1edc27d8b0e94675a0c04349d18b2a5fba4d0c5a90cdd25ee5508ec1160d048e22787b1077e17441f6807b274a00ac00e83c101da106430e89e70246295a227c02b003a0f04220895315da4e9430e844e927f145c4a7485392a61ef4b4a8393130e110457647738bf25672296c2bd0c7506262968a3315b6056c53283a1078225ac55e80ff10a62b2c4e8821f3366062420a8419158e148406584c9127e2b0c4bd89a083132b2c0c488c10ee52b2e5198adb317a4dfc565477395a626840c1852d12d6214c5198adb317a2b2c55e83c1336614bc20a877327bd2b4e5198adb317a2b2c26784d315862b5c2838f2a831314b44b5885302b6299455e80ff074206243e781831341214e5198adb317a2b2c0e189d0831322dc4568a3315b60094296896b317a2b2c0ad8a65157a03fc08a83a10aa2068405097a70b52133c2698ac315ae214c3d4844b0a0e600ccd992a113a25e0c1e181ef03121394211915f0ada2a367919197225d25ae1df83c12f9d24fe1df83c31d821324546452d94662b6c91a99a5159624fc065815b0a5a2b4c532896b23124dfe28589d0a46b24fc065852d15a625ac0ad8a650a0a462249fc52d15a625ac0ad8a6528ea14148c48a3315b624fc28f8aca927f25ac0ad852d15a648d41148a650c661414998937f0f5a48e4a048a332bda159475c88c1107224a42c792410bba22dc49f83b523b2274438f9202a8eb25ac91a822902b629942968ad30c6661a42fc962aa6ff25ac91a82290a5a2b4c3d6815b14ca18cc0798a3315b624fc1da8505266248e4af694751182231ca0485650b1a20e444a88b70fd249049bf8121015a178c01a91d90c16147c29088e513a22b2c5619513324914b65198adb0782187420c896b28f648d44e8821b0a0a056c53280f3019614b408f547b94662b6c552c61d1549508630e83c124494cce1e083c3317d48d6222844115a6254c55e4a33946627427c5c2252dfd38ee114844526612a961e08414951b2a340c089a094672a945198ad70f3e214c0ad8a6507420f041e1821f0a2e14bc46088c911ae53eccc74aa582b629941df83c10c5618f421a8abc946738ec3d18a33154a2b2c2628ac702b629941d09783030613444d04e3b82b629941df83c101e603fc4b597cf15792a9651984c5158e145c3d1815b14ca0e841df83c107864eec28d8aa509f6519c0e0878b040a10f455e80ff09a248d44d04a338a2e087c3d1815b004a15441e083c3158628cc9dd8aa503821c74297946f1182230c42e920f29a64d9c72282fd1342055c242848d258e441c1408a8d06723e2a519cac3159628cc2638ac69467145c10f87a3266650842974953877e0f04cc3415b92a6056c91f8adb14662a9438e89d10382615456987a1331a2af4318893f05ba0ed4a3d82b7043e145c21f989525662304461885d29f6483c48294d30d9e4d1436e813b007a2a3471d9452a8f7254c0ad923f073228ce4a9815b247e2b6cc2a8ad30f4227442a4855707820f0c9dd8acb038614441c58a330c52180ca3d8921100610640658e42ab9b17e4ae6585582b6254c91f89d1043e4d2c14b8adb07820f0cc8f8ad7247a230442e985527da2b2c9dd8aa4b0ab087c91e88c3120a145c3d183c10abe032cc2a5997b33e66a44f3495382b6254c3db969492a7665c4e8850b043e254ccc68abd336717e430e8ad30c6210fc998542381460fb24a9c3c112a62b0c912c5210829254ea1180cb13a2145410f998d157a0f0420a851f1596392490788c31e562b5cc8f8ad3087e62520adc15b336648944a957e981da45da4a9d7e90726254c28289e713c20e4490f89c2b34f180cb1557e98056155c32383912cb60e140fe99a6a5970e444e1522582b666cc912839112a6086ccc683bf07864b2c51b8a5701ea5fa4a2d8a27073e11049f788c1119a66fc98e87cf132a05ec0c59303147e1e0426059bf87820f0c0e181c114864eec51757e993de4b2e4a9998d337e4b2c06a802b003a03b410d85050aae671457687a3070a0acc55497e922ed671606a84411ec166fecdf87bd2771670e4d693bb133966fe015801d01da15242ab862928470f0420c52258726056a400c8011c9125ee9d3942292a7254c4bf922512a625fc3de802b0aae0e14159932b03fa481a4a9c94f043e66344b785050f5a10fc29888c1118622dc907890512a6260c1c8895b3386259c1e183c12776) (ReplayFast.packedGroup 6 0xf041e18655087a4eecc5e8ab516321e8c4f1821f253a070446094372e12217429693ec887b05ac57d83c11616141c21e851d16321e8c38d84150bf2266c49088c9253a278a4cdc7a30e991476552843d961610f4a08816b15f6141c943443d82d6148a0efc3c3225e12348b0416b82d6077ca1099b883bf077c8d98983087a5da4c3c8aff15d110f60ef855b0a92155c2a8899b15d210f428e8a4c887b077c21e815b150646cc4c1907715fd266e46387e903be10f40ad8a83099e26cc8d989830442110428e8a4f27e203544f1451d82d610f41ca8188887b46cc0ef899b087a2ba44c1851d088a2bfa4cdc1df2366260c07a84410a3b0e6c1d581df099e26cc0b5851d16160efc1e187b127f6266c7608b032fe2278aa17c023324d4b763da942ea3674b740ef84cf136608948d9981503114b760ef816b077e0f04be78ae9087e508458851b3872605aa0efc4cf03bd26b63db930293530894b4e41df8986077c0b5855b0a92155c2a889a9044a26b458083c10a4210542fc8627147e46cc56f91f9887e668a8d9c3bf07826634be78a7320ee25da4d6d42102d5077e267816b0a3a4b744d689890d96070c3d4850b03be47e40b583c10786148425481572c1246ca8fcc3bf07825f3c4d19421087e26c20efc51d135a2624a6c88c3241e087c28581c30d960f0c4a591f92c1e077a8fcc55b0a92155c2a883c1019603544c8852123f153663d489aaa5bb05ac96e87fb10de5364ad587ab2b594b760b586cb03060f0ca6c95ab25ba583e0ab9972ab5750440b554e9873a0e8452f54d986c25042a33c8c1129e519ca6c87cf01ea03cc4ea998d138d53660e4838d1399519e1cd83a102b6271aa08c3930311147628e99a4a793252c4b589a2a64718cc3188999331a268a8fcc627083947161df83c30daa66fa8b9d0671fb20aec852507784524f2257fc95316212af60c192dc952b419c7ec82b91eb1290e28b928692f71e8cc3391f92ed1214e1e083c311a653ec38d8a5f277629da31bc391031105ae267816a887b260c57480f315790ad61e083c3338505ae31b885302d610f415a897b02b6062428b87a3043e14bc460885d152a29dc1c28aaf294e0e445214a958a2e1e8c10f852f1186483c1e1851b0952519c0ab81bf03c125ee28b87a3043e14bc461920f07820f0cb7d836116164eec28d8ab5307612a249ac3bf07862a447608ade8cff0efc1e1991c8c6f214c0b585170f46087c29788c3241e10f431b82b5135918de1e083c32776146c4ce84a90382055c0f042b58e36071c06585170f46087c29788c3120a0f04a74874c838f1e8ca5e416b9312278c11288530f460efc1e083c302d61fe43fd88ad118a5aac29785051c12667c9dd946709f6513c4e682030f122754a7d84c1084e5bc44ec416b90a610f41df83c302d63b040e382250f460efc1e18e0913b2060ca5681ad00f6055c25485050a5e23144878265a9b21c0a0e3c22510a610f42a4802b0aae0d840ad8189138e071c4a796950f7a27841c28391139a0ad44e186290532180c83b41c7938e26ec0158557070a0e444e682b513860a649e489e120f21bec2e8907482d705ac1af89c882d708943d183c3038e12a4282852f118a243c0b599611391071e0ab81ad030227220b5c2250f460ed41e1885102d6071c4e481810dae0d1cb6e94bb035a1bfc11e813b0ace163c02e8157006e471425487ef0a0a463409988cf0a5e504449a88c10c6e53ea0e3c67f0d3e1bfa0b5c85111620894a62816b035a060454a416b844a1e8c23c83c302ae00dc25485050a5e23044668265027205ac3f78133038e25ec0e48a95126b1b5c1a3993b0dfd071e1da83c107864eec4e689351392071cb0794ba84cb22dc282803708f20f041e1932312f64eec4e68e09139253ec3818347263a52ec170858902760164132816b0fea208a4bdc4c315fd214e429968307820f0c4bd81c303822c3c532d3bb157125ee4db822516321ea442985050a5e233443a88c1136e25ec58c822514ca2a1cc3b815a94cb0e843e780f301fe6492429c9b7163210f41e184a902ae279c42988c3241e2994cbf497b877e0f0c0c1818112f529964f39173044a032c53281dea2e706fc0e19467161d299606589e7332e519c0df81dc90a71ea411283bf07820f0c4d596ab161e5dfca3384fb1572513c0df82030f121c541ce8aed082a105c2609769087e64845838987162a060c36a934b2b722a1a21ec43d163226dc34e89e709421ea411283bf078656ac0ad8189150e0e84ce38913338a0d7c5508ec1160e060c42988c114ca5e0c07780f301fe261c57691732d2929961d08b0f14ca519cb4a81bf130e03cc3e74853ad56214c1c89864b38f1ea411283bf07820f0c46489ab161e519c27d944f037e080c3c48aed2a8a13040c18b06b38b1ea41df83c3338956ae3d48225077e0f0c1b095ab338b1bfc71a99bf8dae25ea21ec4a1087966be0748416b353247ca3a836113592a562618a94ae4b0efc1e18a5b1d8229caa37c3bf0786282476089f69c130efc1e186d50dae66ba21ec69d28de1e8c1df83c10786145cccf898913c64eeca3384fb044a27340df8203040a1e2438a878b073a10f426089d513b2060c36a95b9138e056cb9283611c1156e631e95b8a8df51bc0c483c1078666a438a871d0e3613ec1c28aaea8df))))) (q (q (q (ReplayFast.packedGroup 6 0x5e40dc84c907da2ab42d486d52545279e532855b0a9205ac36689e694cb10f435283c30782078c55c93bb02d6148c4ecc50d14ae156c2a4816b0d9a078c21e802b077e0f041e18a83084629944ec86a50902123455c8aed1f82105cbe7838b23a127662ad854902d61b3453283c313b2459a532c1e302d60f041e19997333a29924ecc50d0ab615240b586cd08f62762541c3bf07862a0c243848122992a0e1df83c3229e11ec8a849e78786437a286ca570ab615240b586cd087a0efc1e083c315062b0c2868ac70d4a279cbbf850f227244842258423160e63045764ac78786450489f84d913ba1464bbf450d8ab615240b586cd03c610f455c8aaf0d4a14348a04ac38ab615240b586cd03c610f41df83c107864eeca278ab915521a948924a838ab615240b586cd03c60efc1e083c31506449429193bb15522ad64b5895312ce11145594a8382d6078c21e83c107861a945528ab894af156c2a4816b0d9a078c21e83c107862a0c894912d0d4a11f455c8a57154b4eec29149a18dae2682541c55b0a9205ac3668a83156a121c5524ab59506156c2a4816b0d9a0f041e1915908f62a962918a569507156c2a4816b0d9a078c21e802f003a0efc1e083c327762ae44e686a50a3245642418fbb043e05e40dc84c907da2ab42d486d52541295e1e083c32256455c240915a949f0f041e191270902454a4f1c6d706ba1bfa4ecc3c321ca436424090b093070efc1e18aad1d822a22228c0230ce507a6a77931b2589078e0f1843d08a205ac4eb86a5333a1e7c38e89832fea1d2c0f4917c9307078c21e845102d6275c4c1815b138e062414c92ca93430d7cbaa451d8a3a51ec53449838e3a08acbfa4867b31a25ac4a98a7112e62be4c3c8633261d11460f1845113cd078e4d0886708a210f40b58afd0a2a087c3d4852f1186483c1e188c1119a21d44c1871507821c945878503040607040f181e1256a055c4db92ab130e18dc06a8a56934310f42288867043e1ea40b58afd0a2a14bc46088cd10ea260c38a83c107861c9458785031186483c82f92bb136e055c93e80a51439260e42e87a9238a07041ce88d313062a1c0ad92f506ba0dcc5508297289228724c1c63d0c665644576486782d6667410f8867130605ac56e8661087a1e7c4d08a7102b635d421e879f1367233429749a18e3a07041ce83c10c7a24944788805120a078cae694ee90cf26844c18661087a1e7c38e81c1073a05ac1da998d12d6254c538897315f2086c079863323822494ba188051086219c35181e32572490417394d3015a00f409b829d04c653aa4d0c9830cc210f43cf871d03820e740b582193306268453895b915ba47044b580f312e5268621e815b06c258e24cdc71d31b5260e38e843d0d4a636a228d8bd08a125161b082232fb524d63d583612da1198621e816b077e0f0c4c14451887a114433087a90782187420c84150196277428281c126a11986228861d087a05ac1e087a90cc2275c20c867f819652f2330c507087a07ac3d489530c3a1c943da839d077e0f0c3308e0913aa276476089c90cfe056c4e3863d11a6230479582250992262233fc7a9258a2314460890f11a65cd431589a08cc3141c21e94d91186483c30e83c11289114621e816b077e0f041e199b908a22be458481eb0a0e2c047608a9b0cc219fc0ad8a7f0c7a63045734661877e0f0c0f58b011d822a6c36b839d2d1e2782228c16b08a22bc44ee92c3282113a6225970e88a366e421e816b08a213a44b586610c6218cc56e8a6903d6141c0ad89350cff0d74b1c4661b37210f40b583bf0786198433f89838daa1b5ccbe467f873a5a3c4eb4661b3721144274867f087e1c941ce843d03d6141c29588c111a61b5c70486610b5251bc4a3c3bf2845198610f852b1186483c1e086610bf225161c98ac7083119fe4b5839d087a05ac56e81eb126a1b5cb4789d489d31c941ce843d02d60efc1e083c312e607ac28389770cfe1b5c27488d3118266f421f98c112dd13a6318863312de66344af445183921c941ce843d02d608a422298791182114436a8e4709d11146c3c88c1087a05ac1df83c308a22bbc7608a930dae13a646986310c6656ec56e4451b0f2230445b844504521cec28384e909ce11444a3894513061b5c46986310c662b7ccc68a72930761e446388f71182111411483b51336234c33295ed0da6176c2d686f923b2636483b815b2e49251ec3c88cd118208a41df83c3128e266c46986cf098205ec40580f301ea260a4cdc6310c66260e49a998d2e49251ec3c88c104521b5c46986310c66251c0ad835d31b1251e1df83c107866304534451d8c6218f453f443d82d62bec1e0843d162266e428e8b0b0a0e266c46388f7128e293c54189b313064624ae694fc9367293c54189471336231c47b88c110721474585843d16222b0ccdc896b15d21994a0185f913660af4a5e89e2949f10f4588899b119a21d40ad936113c526ce2ad85490aae15441e098011499116611585072fb66084a0d80f51d6251dcaf681210b1a0fc41f98565006a017c2d99263260e23640d484590921251e21e8b11088a251a4cdc16b15f614745858507087a66e458898790a56251e4c1843f12d62ba2296c4450cc914764f198bd16320f0c1e093bb156a10f4cdc821f038250dcae69708887b05ac57d8947076a) (q (ReplayFast.packedGroup 6 0xf0c0f193530ab6082c1948327086e48ec56e844112e519860b583c3144e28f49a983290c730c9c91d432b82d60efc19586358ba60fb22adc22330290cae0b584cd087a00ac2ab82b313de2814195815b258626ea195c9fb02d60f0c96489f3053240d4838906926fe1204241906520f20cac7c7454990ee4f1c494450d84a60a2a22cc16b331a2a4422c988f153511664b1893b02d61bd43d7863108865da446288c1118e233445588950fd223dc43a8459099a2a4a270c43f2dda124e466848f90ea4d7a215c42b02d510f64ec838d0f62088c1e183c12776604cccb852e8857174c4a343b5adf217e4301980113dd0ad62e7894684cb142494341e38dce0d5a0efc7a30a5d06c607993a70d0505ae21e81df03c605ac1b083b482d70f0c1e081e3277606c40ef8225087a1ea40d082b502d60efc4eb8e0913ba10ac79588c5121e1c0c2d484d51d8227240c09467128e26ea0f1c1b103c627320d8c43d0f52077c15a81e302d606c4555929d317a231455788b104ca4bb41af9901130509960ef81e30302060c4c141b187860f049dd843d03be0ed41b081b1087a077c1b0816b15e2142cb1c41b1887a1ea40ef81a102d60efc1e1929d118a243c97681b102f601ec26a84c10d9e09921dac2b5071206220efc2b5071a077c15a896b022a62f40f1843d02d60efc1e18aab139a2abc4ce83b515521ea494e84c9014223144608aad07da22c445b86d50b5212b494292a307a6108c3538a8c83bf0ad4c5e816b03be10ac578850b13ad10ae283851513b9077e15a98bd087a077c21587a91e564a74114894e885710f40b58af129b2275a0efc1df08560ed615a98bd03c605ac5558aaf133a112c2648aac83bf230c90788c1116e231445882b5317a078c21e816b08562aac49e89cd155e26743d481c328a2132427287770e3e1c8c55684ad076a077c2469806876b243c455843d076a1bf4249848f0b1a15a40229312892300ec51941df8d3a10f445886d5096205ec25684ab11560ad439d816b077e0f041e1849109aa055c0ef842309c244ec1f581bd03fa08bc21b818912de66c40918a0089c31a741e186fb153910ae1c682b485d30584bb242b58cc21a84174815b077e0f0c21e850d0c6a19fc28999bd118a243c27087a90ab615240b586cd03c61bf497585a906c210ac38d82b5226e45841f6848303723efa215c43d0cfe143431a8513337a1ea4270946c85d310f43d4850d0c6a19fc28999bd118a243c270855b0a9205ac36688c3120a198438c86a10dfa0ba41b0839b0756233443a88c11072232431c81e307820f0c423885304c2215c9dd830b0a460efc1e083c3228245448b3915b220215a42c6842b047a591c2f088d690af196452f4853887a1ea437e85a904560e6c0f183c10786214c52f899d0c7a4e4495288d70f126254052850324fa0c9c148485387820f0c9dd830b254a66a2423d2c913f60c2c495471985d218d433f85132c710ba6330843d0a1a18d433f8513337a231448782e90d424baa174c16b0cc21a840c483bf07863b0417494f309a91a861df83c31d82078c21e816b0d9e1b54556830b06c74ec426a42e9877e0f0c3308ec1066e05ac174957b06c50ba621e87a90a1a18d433f8513337a231448784e10dfa18e4210851d0cc20cdc4608895107223242ad854902d61b341e083c310ae21648c688850d424eec38c885311ae03fca0293bf0e3654f44e882e88e330f0c1d08ebb14ee112cb9246a183c610f41da893d29d22acc46b85ad0b561c6438b88d08cc310f428686350cfe144ccde88c711ee231448781e30cc22a2436b89a125d626741ae815b0312297ca798ab3195a0e445174661887a143431a867f0a2666f4462890f0d421b5c33092ea8d430f0c1e093bb087a143431a867f0a2666f4461890509c21ea4cd98a968cff138421e850d0c6a0f0c1e081e315724eec5878507337a231448799c50ab615240b586cd077e19845508ec12e3e2c1a330c35d13b1138621e87a90c7218d428681e3077e0f041e186a50d4e1a8455c91c527762c3c28399bd118a23244588a4f07e21984550839f0cfe1204270911f0856235a33fc3c30782078c55c93bb0a1a05ac291915c8cc30f0c1e08ab927762c3c1da83bf1d820c2c583844b229212c487d83d1030e4a2a31cc6350a1a156c2a4816b0d9a078c1e083c30c7244dc8b0847b22c619845528aa88cc305ac1df83c1078610dc21a82050f16140c29146398c6a14340f1843d077e0f041e186a50d4e293c55c8aed277666344b58953086a2c3c5438987162a18ac2839077231208a475c93308c6b078c21e816b07820f0c3308aab15fa4eec3cf8af10e3619fc31a886715b918d61e0850d108e449c423850d087a05ac57e83c30782078c55593bb15e21424cde88c10e361e7c330867f11a618e431a8943076a279c0b5850d0ab6152436683c122a9211e0b5843d0a1a2bf41e183c103c62aac9dd8af10a1266f43cf88c10e36198433f88d30c7218d42ad85490d9a0efc2158847229610f40b58943076a279e351869f119e5842423c3bf223d19fe1cd83a1108d14360f1843d02d60f041e1850d15562bf49dd879f15e2275c291867f082d27661c281888a1b14344f3848314ca276452b855b0a9205ac36681e3087a00bc00e83bf07820f0c29193bb139a2ad455484231f72) (ReplayFast.packedGroup 6 0x288428b92b91006248433f8a7b005627c237ec69d048a08fc19a46bf9cfa198233fc7a13381198634e8245047e2a043528a6d0cc2265c0ba83348cc3145c10c8a81070a2974122823f066a055c95c920f0ab7230c91e45518a2e1e8c4918245047e4fd443988030aa2055c19a869d28ea1d2c53a871d14ba05ae0e9816a8aa3145c10f92b9300e391452e8a75037e05aa2a4c2990c664cd433144e98432534c28b88651192077a270c317070511662bb96d28857166c143926a805f08ac21f8631005d0f0ec4088452de10f06383870d0f350efe29d8dda876b15a403295e90b6210fc47c82e9a3ba0f2215ac5770ad23f9a0d5c6e30b4d06263dc98ca82d7091412187370705056e10e821b12d1048e60f8cbf2df63372017c7af268d00760d5815b0312007411598d9005e048c4ad896b05d228da091c15b031208ac0b584cd056a048a174c43f08b10ad60ad818903560f04b1c8505335d056e017816b099a056c1c88a3c82b700bc0b584d302b60e444ca415b803a1eb40d5815b02c21454ba2415ba59600be00e81ab02d600bc0ad87ad0a9213345048a0503064bb44dd415b82d6134c00e932302d613340ad93c9087e11640c48393131226dc10f99a682b7007408a822920ee048ccc7402f82d6134c15a816b099a1524215801d035600bc4bb89730f5a060c976894e805f05ac2668549005e056c00e81ab0f5a41dc5398a7103064bb44e342b5805e056c215801d129641dc4cc402f885605ac26982b5005e116215ac16b099a10ac1118123803a06acb1c98d909d100be00e8445129500ae2e7828c804b0ccc853401d82d60ed426984cd0ba6152417480250aa20074091815b05020f0a00ec2e903562a6c5808af91362062c00e84e1031100764d88af902d606ac017802b003a1eecb4a839112fe292c07689e102f2058406a8f3082470ad40b585d303560efcb1c83ed00f6048c274d9bb12e50f0e1469837065e5c021dac16b09a60094174855104fe0f0c50a89f7076a49d42ad43b5873e06ac0b583bf2caa4b0450089f301fe15241da8a09131a060c36f84cd295a089450287f90ff622b43e788c509d206fcb7f8a0d266628721e1c16b09a60f0a22cc1ab27f50f0e03d845902d6133457c81ab005e00741df83c307da1c3c0bc8a9c8ab705ac1df998b14290ba61df83c31d820ba458083b51362060c2ad81ab02d6133457c84e18f624bb44f042e989c20ed40b583bf05d249d4cc542e982d61ee4270855b07360ed40d583bf07820f0cb2a991f0b9a1334964867503c61e2c0bd82030a06263450089f3140a283411180ff05d226ea31bc2cd28f913862ad863709c20ad615a816a89c305ac37381e909c206ac0b59639127e66ec4c386bf12e51386270816b00f61334091c953044e06ac3d88123089e58e42898adc8c6f156c1da83bf07863b040d589b11602088c0c184e100f65efa31ac32f0529156e0b581890f76056c2ad92c931ae078a2adc16b031218d42ad997a8c6b174c0b5455b831205ac2ad87bb0dce1c4c19482948ab705ac0c487bb0dce0fac389832532f510f6373851c835706ac215843c835710f40b584d302d6174c1df81ab07d913860b583bf0c6906ae0b585d300f606ac4a584e1136208a40b589531346113c3d8855b03125c049f3455b835605ac3d195a089c308a41df83c10f5a61e422288c7089e1fa44d1959d024110f60d5898d076b134c0b5432b845613820f4c7b90b9e1c4a0d5c16b099a10f42ad85d303560e4c1958188835707a42ad816b0ba616a40d5845912d60f045008a15143a18c41da455b83d20efc1f6445982d60efccc541e9835610f40b594c9031225ac0518a0108b227ec37387b10ab628542e684cd0a3a19c45028a1d0bf2144c0f4455b8f62088c318843f0a66231c47b855b0b52199a2adc16b099a147450292e91439155e21190168a93131c0b5451d8f66602a22cc35b13ed085e2e982928357085c0d5843d072206240b584cd310a0cae4fd8a0520be26ea10bc1ab0c6e085c0d0927503560fac0b583bf07820cac37397df04c2116421b843504161e0cc7683250e2511660b584cd08b225cc961894e88b3068493a807b02d6133411187b1089e2b742ad8a690a3a66c42a4444f81ea110498b9768865749d40128551050264fc1464217834249d40d583eb00f605ac37a8025331a056cc47835b042e2a6c5488963327e110497f8bed1fc25574856421784d25f7a0d5c43d034200ac2ab82b3065649d40d5815b28920d6c22c8a970d4266aa0d5c16b065610f4015844f03121eec903821703fa22fc03d802b0aae0acc0d0816b005e00741df83c1098e13340bc8437035619fc3308a7112e62aac353c0d505323d3a33fc9c7139a253c4ea8299088241ba330c3bf078205847cb8f991e5e3e6c21180d512dd06ae4ad8a3f147a270c51b8183088206aa227c16b03420cac93a85d3087a00ac2ab82b306b6113c33f84cd0cc228f496189c28d4314149434661834249d40b584cd0cc229c414c8aaa8cc3088c350866112cd1a86111829912be198633098148cff05ac37a83bf20d641a47e8955d20e919861df83c1078611142ad99b114fe2acc21b8435294208143c585031611156e9748122889f088c0b581a124ea49ec26686610ab6258c52d8a9320ee605454d92e9089d156e0b583bf0782))) (q (ReplayFast.packedGroup 6 0x4f7a541d57707ad117609e845c9503535c20793ba94ff1c6c28488d3111723040ef45b781c204aa2dac88b13a114d62db85350b6916762ce9872803b0074ca24a7b803a656253bc01d32dd1ace00e86b294eb0074cae45b9803a16e2539c01d28d129c600e932c94db0074c7a4a69803a629a533c01d3175299600e8f8c94c30074c644a5f803a635252ec01d30dd296e00e987c94b3007496946e1803a1b8252bc01d2781293e00e984e81cb00740724431803a10c2525c01d2eb928fe00e96de947b0074afc4a37803a57da519c01d18ad28be00e8dac944f0074be04a21803a5db250ec01d24d1286600e9518942b0074a2a4a0d803a5352504c01d2981281600e91f69403007492949fb803a460a4fbc01d2719037e00e80de93e700748c849f1803a4a9a4f7c01d2385279e00e922e93c3007490649dd803a461a0c7c01d031d066e00e819a811b00740464031803a00c22b0c01d0ac12766b1d80c893af0e3c4e549d5872225a24e6c39314a526d601583a1048a09041cb8391153e2adc4f289852e662b64b8a81c101e60eb4582947310e526464c88397153e271c4da455b8f72156a4c8c55d0a9615642a98a25138e26424e4c3b72cce010499c49c7848a090495249c58ade465a4ddc02b05ba09141208553048626ea4e1c23f04865b6a4ddc3512d9e080c3c48382936f227422349b1924e2a524d1c4ff17a926863c58674933f0914120994692bb087c4ae499d843e2b6a4ccc227075d265e23d8e12932b18ccc2a488d8ade22324c6c10732e1262602083c6930f1cacbfc4983845663624a5c55d12950c6e2ae831a89c3072c270497f8f625f924bbc5771b7525ce3de91e692df15acb31496b832a63aa045c1cd011518de05d8636881319242044967803a0b7401592ce92c70e7cb56495f843e4aca4aec7a3286d1f1e11e87c692b700fca9748638756218a4a9c21926cd253e1b096b292971bacbdd49478d1a573a18dc6eb0635250e10c923c927f4ca4b65493daf663f8237ec6fd20dd24ee11f82431fa124ae0838824924709141208181030627d4b8a8a069243525490a82e6923f2a8c0e089ce91fb145c4e748d192d2110455d48ab8a2e14244ed48678e2a1c6c38e978c908b1e94c3393f512990a761b8829d06e5164e122824126a50a7614e859286d7262c95289f484cb0adc11f80290486006cbf4402b80560994382884511a21104433897c84cb00ac13282450482090c38294f524260bcc3c8862b0f061e2c4be80ef040a07f4a408383240e08fc121896904560dac4ab906f1fc20aec92a436b92d225944b08397130a253438e822b073e07049f785171182286442e87cf06760dc2132c265022a00ac120824324260dac4fe823f0a9600a42ac824300360e441c980ed13d618a48bb436b80560994a7a87912902090c12082f303fa1e0c1b5920715150dae015826506d6090411f828b2baa029403d899f2952174c56a436ba9ea090c12082f306d307f4a1842658452045401582650482090c3d888ab11fa1fe4a4a836b29ea0bcc3c8862b01de52041b48a8e91fb219c508823f048253d43c8948115324fec1ad828b014a26ba455c02b11560914120824329ea484c179878b2f1e2ac2468c2650482090c9098ae491571ec4114826523f652541b58aa702d62b8428589d286d714149ec4369873e091412082430f5e089c845906f208e0da41a1c36b06820d0c98048678482090c90948598052156420c9969083d215e367835890a71e94c33484792fa1104572484580560994391c4450e45201622289568ff34ecc8fd8723887e25b238cc51723f51afec0788fd22d5198606a925a84cb0444328986c8057271413286bf0cc200ac5309287302a14142858a75082e107c1fe861d14ce10fc53d46fd9ec20ae47f045518bf2107a132c5510056099235fc55100561afc132c26502d60e6235fc02b14c21afc907886d29291afe4e280cb0cc2091411f8e4914ea05ac52e81c12dea077428a815714da1b2c19a4661805608ac5304265950a29d4015826514c115462a88397150915462a88621138a00ac530838b14ba070428b97b901961afc721455b8b9a4a222a8c397150a27142ad802b14c2087448f88750aa1156e4e28a850ab600ac5308245047e090419a86fd132e0d841ad866115011bf61c58a5d0382055c0158a61043a05d4536851903c21afe40285508ab7156c4e24661a6a629622adc397150a1a740158a610d7e29d4330855a8d7f00ac5308a7b072e2a1434e87af02d6297438e85170e961986491887527e9156e2889474845f032cbdc402b80560e44510402b845e265c0158a8107262a144e282190ab600ac5408393150a1e7c1c28a5d0e3a271435f8a59045e265c1af8661047e217c48293ed0e920aec7ec402b93e253244ae823f048200ac53d82b70d7e2964122854b0052156400d86fd07262a1431489c501da180c06a8f4d06723db237ec23f048227c40158a7b29920adc2a580290ab2090c00d8393150a18a407699b48d7f0914120867f86a60d443c098d6845f0914120822f254a2962117ce7d07222a04117965b14f61e9c330838514ba0e4c542871d1442180c3a4891b10ba152c2ac8629214a0e1452e8241138a534c19c904e8cc327143308393150919861c28a5d047e090433086bf132e086437e81570722) (q (ReplayFast.packedGroup 6 0xac07983a101aa13741c2972713f1137639d89fd0732496c0b58a0a82b700ac4a880f307420e5c1c8838b1372286c4fe89f902b64fd40e0886b09ba262c49187ce89bb00ac1d089c7099227d4c348a06889f504c117438f8e565afa1b5c24504820daa1c3c62904c90d16114811e853b03cc543422f845e0e1c423829c845f0d14015822f01e600a400d844f071a0e5c076838f13a62aec5538a3504360354a4985f910b1113e1a2822f089e0e2c1c789d3154e2bac55d8853038221cc4018621298e5ee2227c22f053a11041cc816b146a274c5758abb0cc22b821a2c22f0052006c1c8838501da0d141c7c22f08820a721a2cab5154d08be015896d045e26141a283ab129a27541c28957107e25921a2c969045e26144b6802b129a056c1a28957073205ac422897910d6144492d8a9b27c90d16117896d071625344c289690f4a00ac31e834512c908be1c3897d005215643da822f12e21874290841508161b2c4c3422f87260a744b6838712fa1874468822f071e2592117c22b0f6218742278957129a14540e0822f1949113e0158299292e02521c7c23f0052090c00d838f2fd2255a1c3c723053b00ac1d083870c661eb436d861f01e608a41f9829d30d653e4a4a892110e621ac43887eb107223dc43b9241132a00d402e85dd057a15942c7860b11ca23b44738827231a1f643f187c5264a463c04395230b6607041a188b287e708a407987ad0c66226c44a940110861fb447a924105ce048408f94fd0cce017401a85dd0aca182c47288ed104e46343ec87e3264a463c043952303824c7214ec3870db6187c4438229005618cc9a48eb11076223cb15802b11260fc41f983bb01e608d414e9239150e462472688c1006a017c2b2858d116e182c8ec88e50e3e0714a8984e6853b00ac44982290a16137426f829d28361fa446396ec853b0eec114802b01e61eb431983a1320a5bb42278565118200d402f883910ba234cab5829d05cd224e1f9822901e61eb43199241330a210441c88c90fd623d4c91812129fa199c01a856511dd223e30f838720ee00aa41dc61f070e1b6c443934900561eb4319883b108223ec92094fd0cce159483b95b5112654f2443c02b15d62aec1ca8389146a274c76b8aa68ff3221c8f6461f8db6261430f839312d1187e36d896d00560e1c31987f9292a08ac92a887310d621c444c883911ee5014a0189950aca253430f850b12ca54f414c888523251b6e1c386db302e00ac4a693ef118e23dc65689d512ad1b6e1c3802b0c6608a4b1586db0c0617e401585172312032c0798a8700f618ccaf685a9047e0904bdc8aa08db700ac31980f30f5a274c4a0936d005603cc31982291282210417392410bf617fc30187ad047e09042d486db11361fb4090811f00f601744eb828f126d1b6e01580f30c66250442082e7248217ec2ff86030f5a0e8411a93491d620eec05a8065111e275ca0d91890fce14243a088d327ee1b6c36c85b4911f00ac4209241269202d41dd80f30c660b9c2c785fb0bfe1eb41d08235150e14243a0953d27ee235c44786d111b5275e432802b074208d401a956b2a461c743ee88d7038a0a724a0c5fb0c0608a446487eb11325334090811f006a4d2405791bc927321cc41dc8c930f10d160e0802b01fe0914120815b12d20254439886b2a8a20e4a7d817b05ce1b3c1a2835912c11dce0c081830b69187e015823f0052090c00d8985071e0e24076895712d21dcc9d54387954a20ec49c8941070e187c1c8838b1545187e01587b123f652549d785050a2e142c43980cb1132275c5538ab7280a187c55649d782d60e3c58643879396275c0b5838713ca273c45591fa928324e441d8aa91282273c4e591fb02d622ac1c689e4928308a40158941155e03549f887e9118e21c49f7949515b22a8c396978c9283142c4a091fb14611a0e9078682955300a400d80ed127220ec11f824304522aa44df89cb02d60e244ed89e50ee652ba554c22900562aa455780d527e21fa446393ef15660e4c55b4ab382d60e245864aaf945605ac5204aa992820e145154941845200ac06a880127e124e641d894d12ca05ac4bc850b070a47ec4b4483b9076250449c8aae928320ec1c8883b056e2a9455989410c422aa24a0c235139e25049f98ad895670e5c41d4aa980561ec411793ae92730eac4ea483b8052006c076883b155224e455a483f853220fca534939805608d45598299137e24e49f94ab38056500c5598840907700ac4a6896d12ae087c0e082992806210441d88c910be4f843b88532955300ac0798029003603b45548ab913a62aec51a87b115252ae655c981714612ae60158299330a500c06a88391742273a554c02b07262ad44f28aa914a52ad6015824313a61a9c51a4ab38f462324bb44aafb02e25a2555c02b0742091412097150b262b1456a86d5261e5c6a552c9df005625f40798ae5154a2c4c5558acf0f6252548fd8a93275e21cc2828a47019622643139405155b0fbc20e4aab80560e541c48a4715622aa606a9988954b523428b80d523f6291c1c88ace95430a3c4f54a9b90720af4a0140758af218a2038c07500e12a662e385bf0ac12a5e3d69362952703549ae4a91818e17d41584a8f821e00c2546d45f13ed2a261c1821505d64bba543c44504524c62000c001001a05a2542c0472a92) (ReplayFast.packedGroup 6 0x1e3428287230ede187430f83ef0822142c2fc8213040214a46318c6f0a5a04bc59c47238e46212cb0347238a0e1494332c5150a2631e230fc61f0cca1c8c42c88570a1e21da391ceb308fa1c8a43bc5250a52145463248598846216423e886788f63aa2391ceaf2bce1c8a42cc859090e1c8caf38ea090b33afcb0c8eac90af1494294850718c919963328eb52bce3adc391c48b1c05199623e8eb68c3f17e429285291096581c30e866518c631bc21f86310c3e0e4cc0d46659096581c30e85f90a4a142c10f87231b861eb499b85250a5236cc31887ad0cc9212e292851718d914b6318843f0f5a4d248cf852c908f2e242208d96908b2214a9e483b80b6666a402c04327fd200610782010e1e49b41f581bc8fdb121c7504775918e1fa41a24771972e144c5cf47238a4a14a4b058db28e3f017471c46db830626a230fc22b24a9137602e805f1c71116e2b3856b1c650ec6afd8e84870f13c4cb2436fadee09a4b6a825504ae25ac5008a7286871b7cb8743418c1e18642b0433f8a4a008c36087b30e561dbc3cd833b8c26188c3704265809250e211ac6c30d6a1582117d8370b9e55c44f8416b87461ef4c45415bb20e249a08ec1a92a49035e09e848308b500a62b984870e8a1f241e6401b8056099408e898507260e341cb896912ca25344ab821d0382006c4328873267a4f8200dc11d04ca26141c68965048a090440188b50052006c17f814112c25c544e3859312ea2524a628980805304741328985072e255c015838d12ca0a64122824320c9006e11a811d04ca26141cb8957129a090c11f8245126600a400d80ed072625a410e802b071a259414c81c102b603ec07b816b01ae1f2c42588230f822044120822f0676552c8f08537060e0cfc7ba833920750cfe08e8265130a0e5c4ab802b071a259414c82430ed241e219dc11d04ca26141cb895700560e344b28299127508be11f8241048617e415f8fc713860ce4acd826682d73cdc7a881dd02ae010c09d8f050f823d54408984082b704741328985129a0e344b281c107260e5c4ab84dd00560a644b4821d07420914120824302b625840b5833f206d05ae01583a10482090c19d81f682b704741328985129a0e344b281c107260e5c4ab84dd12d2087401583a1048a09041a8817b03ed04761a18265005603cc1178029003605ac1c9838d01da0d0408e89bf13960a643d8986710d620e442e82e5272e1de44ed93e1037e4dd208ec15b04ca0d0c0b58393071a00a400d80ed06820dbc01580f30aba152c2ac8553023a28ac0e08387108221944399867075a1dc43ba87ab06e20b9c52683390b2628921c3c39306de08bc3f58387148e1ebc9b0887111ee2014015863301e608fc12086672e1a04821c3c64530b504760ad8265068605ac1c9838d0052006c0768341292a21cc01580f30fd6047403d976a86830dbc01580f30742091412082430762247c4e78aa301aa0a6426e8f511e8a07dc1a0817b06a22a2a1b7c2270436273a0b5c26502d6086c4f2416b86860994529815b0a9615641b78ab702d60e141c38b0d13ca294c06a8ad9005603cc30f811d00f61b6c43988031c911b6e11f824130ce1eacc5f8b168c3f2c344f28a5301aa20021b7c34304ca294c1b781c113c90dbe015829901e6137401583a1048a09040fb817b06de0d4454f436f8482090c1b7833b86760d0481c44dd80560a644208865089f0b943bc93e086df00ac1d082450482090c1b7903710ca0cfe0fb833f20f50d0e132802b01e6056c11783a1048a0e2c1cb844f156e279411381c106862c4c3229837162e1eacc33887303ee137430f835d2109187e120833b068240fa26ec44f07160adc4c8836113690d0e0e08227005603cc1d08245048218cc3d7936110e621ac41c885d1252490426e8b0d23ea1c940fb834311a605ec42b8a9e89bb1ebc015863307fa11149d993af30d61414c85444f87220e5c56c43b1939a28c2132c15b048a08fc13283b112fa113c4ea838b129a21144b2821d10e621b438e81c11006241428b924703c21a745be444f87621cec2a58559070e255a1d8c44f12d20ec443988c9045613744c096ff12e2133c4a489431299137626692e912e109960ad8265274a187c26e8acf13be089c353c7a5012a21cc330c8c90a2e4b1226ec2650c3e1e84015863304521984420886510e64904494935f088a1372330c8c90c1623f491c461f872209960ad8265089e187c1c2802b0cc2487c4ef8ab101aa529c9d096f48cc300ac079823f0482291c31995ed2e1a2a1a0fac6330c0607d230fc029003603b439d822f0a96156428288ab07fa517c20d939b0c51099639d8265073205ac455426582b60994117861f250e273a30fc73b073205ac12282430c3e1dc438a88670e360e0c52081bf2811187e39d839902d6187c06a8661038e2b22330c229048a090c3d293e9281217e40df83830efe4f6a30fd2871461099639d854b0ab218a41328a471462182e113893926bd137e06a948a89bb00ac07983a107220e2c4e788671546247c55594d306862a2a0adc15b0c16137c50d415b9372271c4fa860b1436056c4f589510056091401482410486006c06a80ed09ba0e144fc82991ea23d1419c8f528c17056c4f58951005600a4121801b071a27e407686a71371137e4c589b912a20884491815b13d6)))) (q (q (ReplayFast.packedGroup 6 0x3aa42ba91e110321f8c3ec800f1ce6149426e87d71cee0f9474d805f2ac2556491181a11c0a148cbc88115072e474226ecea51bf6215c20c43b184021374a72417582ea003cb218e7282eb0804acc82011cc238140ba81a90761223e08d919690af581472b89171d3d2006007840f1ce508061008e1e8faf1b140078e731bce554440987c52b0a104c75247d18a8e17523c9c00f1ce638b4b1e8dfc876339dc10483b12aa108061008e6088b7110465e42019bbe08040078e732c96116c1008479001e39cc24a8e6f1cca04f449d445b88b63a023c6c8db1201083e33e83392cd6466cac74201841e08043c69659037a49b23c6c32d001e39cc292852308b61bd439d8e651d023ea4701445b88b6003c73985252c011c7e30786728c3f1f444e843b1a3d20ec2296c57f111d116e00784a11ce50ec601c805d010d05d60078e7309422002007c175001e12942964175801e23bcb2c8e770a5a11e422d84991cc205d47128e2d1c6619ecc7341759cc2003c296849911de596473b845b0d8a11e49e88ea91d421bec33d85b311de003cb2c8e7708b614b423c88e111be220447983c52b1e3aa2007c00f02ea23bc1d8861f10ae57ec7018e61035239dc29684790ad25984022871f0f1a0f9c3eb400f82ea23bc1d888570c3e57ec7018e61035239dc7548de71d0a159c37d991b001d187e1d888572bf60cd21d8c17511de380c73081a91cee1b141d8835f065e187c1f38793100a38923c9c8ef1cee14b423c85692cc24f4443d955b1c4d187e4778e770a5a11e46f396691bb10ec673088ef1cee08240ba8e0303520cbc1d88e251bce15acb3183e7102248d474d43b1865e39844778e77041205d470181a90a5a11e42b4966127a221e46ec918d07ce274471341758c3e380c1d8852d0a4a1b2c0ba8bae8c3f23bc1d88e770c3e15ac29684792cc6543440c81350fea232c49b43b191de39dc30f856b0a5a11e4282879302ae46fc25493d107611e4e70188ef1cee187c73087930f0a1c4c2b5852d08f214949e88ea90df605d45d9850b1815187e732861f008a593a30fc8ef1cee15a429684790796187c70f96591b9e1c7c472852d0a4a133c3658bae91cb23bc73b85690c3e14b428284a92bf61e341f387d71d32558c74147d790f61f1443c918d0d8a16cc37d8e8d1d5a0ce44e8478d91de39dc6f28def1bc21becc8d471f91de373cb2c852d0a0a082425484cf001e24e46f2400f841e1e4c29688ef2cb2141410484a92bf60d542678e77001e4afc93d806b050603a4472461f8c3e373c3c68e2500761c7a3c6c8ef0a5a187c70180390e3e1e3402e94e5094a3aa23c6ce670412017ca728ea88e3f23bc73b871f0d8a14b423c878d12624c1ca6f88830df61f5a38fc52d11de39dc23c8e8f126200eca6f88830e3e33323ebd6310e3f1f6cab0461f82ae248449995fb11de39dc29684790c3e3a3c741856925b1187e2968157124224ccafd803700f623bc73b84790e3e1f5c3ed87f31106583430f471f806e021caac871e926723bc42b8e930f1a3a82490c8ef02ae112442b82090a5a11e449094df1d1d248647781570892215c3c68e6491df0fac29688ef094a248475484991d4219ec74784790a4a379c4a489331c4a00e42ba894d23c21cec40b8baf11e60c8c3568e8506be63f24a6c0391c812526296817511dd2486490964d11dd2506099989e92670cb4477c3eb11dd247e8e48879026604ec49948ef9cca083c296850511de12a410081bd123e380cafd852d08f224e474c8e830ae6472433e813b112621fc4799636927357ec29684790a4e149449c8135027611dc6f08e8d0cf206a42b991c910fe23ccb5e8bae9273250449c852d08f21fbc43c8169239206a46f749418a5a11e46f08e8d127706a4af94939826614b423c8939126719f4499966a927314b423c8def035257fa499c573239257cc43f835f2acd23be47783eb123f247c022803b1ba9247e70280371bcd23be49988ef065e3892477c9331c0a14b424b8ea1027a3a3c48f847907d6379c0d488ee926714b423c832f27a624ca49bcdff064a37aa499c52d092e38b46fe813d1c4614b423c83eb078e376444181a91d85247e1f2852d08f23a4474d8933094a125c7038eab008a04f448f95f107ca381c022961d0a59247e1f281a9123d24ce1f289331c4e3a6c748852d08f214147568573065a12a470395fb23923a1c43c887f027619f409988f32be659ac1af86ac92670f9474d89219c1a14b248fc3eb1bd123f619c989e91df37fc71e955891db166c56948e783b664aa472c50504260804292852917aa005c09780a691a31424611489b808a4b8a449c0452bc1223e2f58769059e18a2443c03f2a0d21de08d944490cf15d4452485982e200c242bc52d0a0a12a23f6c67d00511c8e59f85091675187e6f096231d0914b629687ed0412098430f872310ae5964a4848578e46187c05292788e4714b439185270d821352425c5c30ac11fb629683311001187e30f8525183e142c66b461f8a5a187c23f962e8c3f14b4af28ea10912187a3c6ce77041255d4b11461f8662382a296c7230a0a1e343c285270a4a14a43b7861f30ea009c238852d0fda219c75f47ed88fa1fb2296c7850f1a1414391876f0c3e14a420883ef0bf2187410982010a4a212c6d98dc30a5a04bc5cb484b8f0a) (q (ReplayFast.packedGroup 6 0x3eaa583d94b240d2c166e5851718e12c0e37786eb0ac12c062c78f4a95ff299c57eca610a0112ee25d928095f717c42534af985ba00ac1ba82a9046a0cd2578c3ed26b650ccbac8155096a4a0426a892b08ca4a0a577c2af05e92bb62f5856095d705c419a420184020cd2574c58d15152b9e25383830d261bca572c379018658fa571c37904292b861c6925895bf1d643b184a695bb64c42a2921695b70ea40c78724909b07f4105884d037908460ff8211026102fe05f811295b31e1c3cc866e95ab1ee411a8ad38dc21c4a567c1b3036e08524b0c6fb12c126760e0899c95932cf45c1895d17452b1eb8094f0958b35e41af8bf895871604b164abb954a18a255cc2611bae1a4c1a689170ac12ade02880a301c210441f69541144e1e44378892b25012ad60708a269567008452e4ab18ade2abe44f891c955b1e243bf8712955702ec8e84aa9817617d492c8a8108152a9e0cf8214936f21ec21189b6954b1b843364aa38eba2222550c58d153f15a4b3a4a9baa820fb2545c5692ced2a26118812e950f01742c7958294ef12249e84a53836a06ec10a4a4d8ba65cfa520c2352e01051e0a380308eef5d7c2be9718895b231446088b1116e12b4257877703de139a51acf2b2852600a518ca6713010aae18b82ab006128ae31e9476944b2d745ac835d16d1282ec1a90d493af275c40c4a0594c213fa4ffc02108ed279e011866c93cb07fc108812e93bf299c27d49db8f021e4433949d7807a1fd43f1966c93ab052c0cf49d39aee2fac9a749cf9b360d6c6be478f8f1e14024e6d79d2181272e7f290730576438a4e1c5752cc526d6a5b90a4932b03840184407880e00c21dec3b9077a42ea38fc6410e3d2646900840a930b555cc7087dc930317c4205497d94ce14024bcc5db077615b433d91db23a925d633d8e1492e3101427e496d825e58ec0aa8a0c92d3073c0e58030915306540aa486783fa4f12426c16f02e6259a392c22d020a0852009c725043e3cac46088b724060eec0e184e71186483c42e88c510a20e743d48e491c8a0dcc1b895c9015e057c0ac87c72a1247044548013109a52ecc4f474d80e601bc10a4307891a010cb10887f11e621e4099813b0cfa254443389ff060d018e2b980410cfa0ee409d848d2392650c49b887910fe086497b81d7026623ccb3583090d5e060438e879f0e9a5e2448298e100c6202206bc67b01ad21de01d887692cb159c8c549618ace646a4abc08f23a125462bb92d8929b12349e94949809a644249cc57325cd24de24688bb1e4e5882499c933126e3f0c2438fb0926f11ec23e8fb692673ecc7e249318d7629da088c11125f924be2b8824a801f003c544416b801e05aa038c00f00e1099600782648b3b003c2ce43c1801e0f02490c00f2819245e00799629203003ccb6437f801e0dfa47ec00f2dc119de007867691df003cbd248e5801e628a327c00f0c9d232e00796d88dd3003c37440b9801e02e2450c00f3115222600788889123003c8b64857801e6242400c00f2b191a4e00786928faf003c8ca479b801e28120a8c00f02a11e5e007930885e3003c1784793801e24ba3c6c00f24cd1b1600791b68cdb003c4f345b1801e471a29fc00f23e5149e00791aa894f003c3cd4215801e08521d8c42300be22842234213801e09043a8875d0c26499c2b042098ace1e34356420186ea0c2c91641758a760fe2007c527001e0804253400f8a4e39940ba800f1ce608241098df11122080437a8e771b9e1b14a6d8df28427080440084790a4e39ac73283b702ea003c7398e771c06373c2b4841304265cec0a3853f1c521e4c7188e210d0e0f9c1d88e268a7f595c73242138a4e380c0dc8174841337e41008e770cda149c7328175041215a42b785731cee084c6fe87d71c21084e0ba8213051249fcb284213801e39cc2098e30841320042938e6b1cca05d40078e730426380c6e78e29078a21e443f87c3110a23cc2d88e390412108c719853f0d5a1bd444845b19cca39ac2938dcf078a21e43e188011c5205d4b2985b0842705d41f488010092149c7358e650f2e215c2158525066e084c7138e291bfa1e4c1e2842310f204cc442989f248a388470c814701762972109c1750a4a0a1c3cb8213243646a242bc17507d2239442b88cb1c4d23964658e1690af20040ba88571cd6399471483c511bf4774b2948cb82ea215e169951e8a7f14fc29e83f900160f5a3e6c65d23a516c61f38e268a530b548bc45279cca0114293820128ae39da293c2011196215c43d87c510f204cc3e68e651cee1b142b485b11c3e39dc0ba800f1ce6149c1418e811cc2392ca1e83291cde23f472d452782ea0134735865d0a4e45e412f85831d8d149e2948e6b02ea084c2938445087e332c5a580a11c9e2f0465e84db86c2136a465c87b0f8a39941008e770d8a495a42bc20110f61f147328e770d8a495c37d8e608faf0a2493f47cdab3239923c2c04125ed114e22986d9096119b6b348e648a4b01ac143938489bb5484b1443b18bb6108c0ba87970f0a14a41f58e770cda1b1432e8ae3101a2a0c3e6800b07f108061f581759bbe05d47308201001e39ccacc84dd0946381475481a90761137610095991d3e0804acc81751d5215d4292800f1ce6046c26e84131bf5149691196d300be399a26ece610402566474f803902ea) (ReplayFast.packedGroup 6 0x2bc473d8c231fd215dc08a8525270a3c2c02b96848763003c86a81150caa0adc5788e7b18463fa4adb887b113a111c21190cb11061f6c02392c1209e2a4403280851d35003e1f283b107d2003c9a5852515e216ec754925d056e39ec61186551fa2276cbe38fdb0bba15bc48e887d11d2181439d839906165b3a1f4c2b71cf659542e285bb07d20adc73d800f15e2308c7f08655022a26dc1f58eda801f003c2134429a526627a213c3b115e24d2c9c280570a4a0adc73d8c23022a39dcbd797c6801f0adc73d96550b8a16ec00783e995222aa4b01925925060414bbd8467271e1352007ce7b01ce045432a800f07620fac1f482b71cf602ec99d86730f6a50ccbac89db1222109c1cc837506a9109e1208af10caa045492e8adb02b6425c84c8e9121350fa67808eff1d3e3bf2007c3b10ae2045400790ad1e065a4485c400f856e39ec05d933b12222bc402481270a4a10acc268673001e1ed41cc43b19d4a0adc5788e7b184638241d883e90caa04547e88e771f92386c2ee856f00762ac448e805d10f221f48cb88e90c0a1e8c11283e50f8639dc1db823b139a1654214842723da233c0c186d90e2e4c0446a80b311621f0422b84b09d4b0ec474dce7b056e2bc461183eb2f8d38261d882b715e239ec61181151d360ec415d83eb1de9237e20789ca87630ec41f48e7b07d6237c1f282b725822a445788c230caa04544dbcfdb1fba3a447ef48df856e2bc475243b187d2237c1f292c1056e2a4432a8115007226dc8f590a9076242aa4dbd04120863a4482248df87d20fac1f292c1056e2a4432a8115136e3bf47808eff008e237c91b49b79dde3bc47798047136e48da1f4c2b715e239ec611893d1cf60adc5788c232582545c42485d707d20454781904700ba5ebc85643e98176090c0658049024e04941f4808f1fc242b482390b9006208dcadb8571076e16541ba8e0910f2233c8458687219d3aa611892f09d4b308c76d4ea18bc602d421195812ca53a7e211889f2b6d3a6e15d903523d639da2f8c5f10e713a668868f6f057a41fa749c3a70ac22c0c34996ce9d23108c5584e8f8be6129a746cbbf25862e9273dc3eb025937de6fb8e7b057e3872743c5432add3a166578cc706ba33ba2c2cf751d0a0af42c24e859e7a0aec7a94e8386420d52740c015270939dec1790b49ce70c2c1ac4e6f8b321bca735c22d14424aa240ec81d13a139462e88294900b163c4024de5856e54a472849e18c1a185c4f08dd895e32bc4bb8983695e3028c578934b056e17446f24e678bc663c2228c7b508a139963da861714bd394672894a31bed39868348f5b057a42d271bce370111396e2b485652169395e83390a5057a3d62578d3a3273a527c051810525be4e749d1949f2582028cc90837504d609b432380bb0486174414a832d00a2160457880309c9f01147be4e4d9fc24f44856408d824e0232725c0b923a1391ebc891d09c8b17a44124e3d86be2d1271cc3852c7d38ce58183549c632c0c9d84e2daf360e62327c5990b36193c31b921284cb012497c82648187030cb524e2984164caa45fd47f2369099645f82649c4f119ca8a4e2585520dd458183589c471234af94b4b91122d2a106c5f70ac107fe0ff820d03793886708828a9c3f15e46fd4e19811e4eb270bc9f9143625744dc4e15a5be040c0808a2110cd308e2be9216962718741cc85790b763814611808f1625384e3498334811b0494293808c8e6b15cc2bb973720651cc61c187310e6938462cd8890944305cc51041678352059a706c3551c170c2c1cc4c7d85da0a2a63acc7d0a2e142463a4e0994e20c140a84e078de2289a5fcc3a5094e14fe29f8bf89c0b039c61185589c071cc41c14df98f1237e2571cae311dd37fea4c8ae52a52040410a4dfda3a20c1227ad1050df644da1bec37d09ea65d262dc51718b537ee48b862898ab1bec1af8d8d18aa266c6b74df98bee2c0a6f9c7372d7537c620c841f0806148a337c7b50cdd099602496c104c9073e1908383039e072c5194def8b4e158262bc6230c262c0a2acc0e100620e640e58c568a9715642a586289bd722849324de987060e626f3c40110493796338812d2866527c30e89a11bca5de41c14de5b20e0e624d0c77f134137863df84a69bbf1e241bb835889c337542704b13a8660e0a3adc75b1625376eab681fd2e5615344484dd99606129a6eac78906ee0d526e7c2350e2536ee037827e86f3008c1cc400f84ea0b7401583a906ea0a9c1bc89dd001d2ace00f8ab29b671ecc42b4dad85ba00ac1d484a705f22c0c2d1827e9afb12a426a4d798c8e0b7401583a90f721b84253445b88b62d226bbc35b195d35d63c6827e94ef15dc53b4ccd894e1e34581827e999729c40b893ce995b0b7401582752d720d0263cc489126531b6499848d252131960aa803098af0c441c14c238bce2fe639885609567005455946eda80e1bb42b04bed831e53b25f5c33130092b165628db097372ce45c496fb17392dee5c48b9b06ba2dea5d9c69b1743119423584d4970712e410a47718ee2141c2848b9c969722842544b3b8d665c0239ac7350ac12c6621f8b90962f13acb0146e58f661b9258ac15124c92c4e3b284a696235f4c26a4b0fb2a2106220dd25908352c366d08c0306b63602585cb0b0912122c8874b0ba212123488b4b09890e))) (q (ReplayFast.packedGroup 6 0xae47974847a50e211a76cd5991c3522ae49388aa9463103451889a29daf1884bc54eb59fba3f2475a8fde9ccf3f647ac909721324274833909b015a399a763c01725f13b0e7ed90b5057e3d6a75fcf7d1f460afc7974dfd8092029c00f80cb1bfa099275dc5dd062937c6587869b1be2158275cc0452bfd20b633e882c911b3d6484e909721324294446909a9d6f3f747ef8fc91fc23ad67508fd0841b027c00d820c9d670e2caa98418884f109c20c4e338832102c70ac51b083d36c63d487a31b6135de1aa974913b932c6719824106a131e60188a0d13b131b63e09418983711fc63c913e97670d8460d4b058cd219ac2cd8e9294af5d2452b41af99b65bac65f414f829e085204fc09f035d15662ac8bc2813f0fac04f4ad99962328c1ae8cb8958f35dc5e64ab7a1d23fac8288969216d0796a0e81e48dc715542f98e6f094d08364f8820c8d674a4463692b71265003e00780e92fe506bebda800e813f4ed4007c00f035e027c228d76b045a3852007c00f13d606bc11680a11c2906be37185d1001e1acc64189eb0dc611440d746b3801e2edc3598c93320e321c11186e30b522caa371d75b035d16e62e795d50dc657543da8ad90b711ace76c81ae8b73539c2dc8ac70f261aca0d7d907001e06bc9608ab7160a09a4cbc4b05956e641c0078ba9329a174400781af156e641c5d4994d0ce24b0413681050e0a5c6453d992f134209ac323934b01464e7414a954d32420cbc519831317652adec8f81ae93c3252c2b041af835e17444f041af8ce206bc12089e101460a5455b812c93c3003c4f08c93320e321c5db836132992966aa094232a8253fc1f641afae9606ba009c50b002506be4f09907001e321c5db8c95192629640079907190e0d84111992f0caa045481f83af214621bc3fd890f160a0d5c0d78c82960b05ecbc09758835f0d84111818113c606bc0d686a31609278600785cd0f7219d43c795d513d51bb637684a688a30e9c01187b50b7627842284359874e19ac307834116061a4c1ac4e8784f63a1c13c4eaf8c8e5d32756c335071a0c7a755c2410f122c0c3624ea98e9a09f26ffc5c50ac1377e24a84a3115126464c8856095e31284cab971294b31eac3d28d3e948305cc0b780308bef103c2fb43158ade0c543044901990e2edc1ad8c828dc72964371851c8f1f19043218a408f1b535c2398df28eef098413d85f19bae1e321c3c4a7120222841c385f0801f0adc5788777001d13f653084fc840f081c3c746658a0e199256ad4bf183d2a9e10180c913b9286e39b8dde80e31b9c48b8dce801f01c43dc9695001d26ee82590d120e6431c75090bc860f1e8c98f400f80e22bc400783070c3a183c26687b90c3219d43218ad5143627f49748a028ab332fc1ad8ca884ef149c0bc415b8f2e2a9a038c27729e6003c30c860f0c3a09dc15b807102b6271c581415b87320c2c9d84071801e187413b822d02b60c1c57882b70ab203841f6918125825d646ff943300e1193e28a8513185101c61cc83a5045a01c44d0839907060914735455982b604b21bbc3ed0b3a5e9a13bc15b0c9e003c30c860f0c3a2bc415b990713762c0c51f8ea91c660d5c13b889d06ee04b4073855886ef0ddc1cc49bb93760e62754c5612e4228fe51f96989d4b0d84c3f4e9f91121b32704c4a31c113a6e7b8989f1ed52a2e54f8a8b1cf7011c79e4e0d808a3cb2704c4a10669377e2808503092a4992589c1cb0731056e0508b1301c204940938049060e2bc46ef824100d65404018852702a2056c9f38e058c8e5ec20adc0e10062003c2098411060e268430e8af1056e0e642ac8375039622a40ad8997a12e426c8509085213e265c7ec4ddfb20e003c58992c1293e0124183992f1342187457882b70caa0e640478559048a0e0c101835702b61162589d72d162536b6653835d19792c4ea1d8307325e2bc43278b130c8e63e2589c64f28760c1cc9793e7001e187415b8e0c91573d64392d0a3212e64e481f464f95e2056cc254459a07e428c7ec8969212d0c1e2e6800f060e19acb4a4307801e0adc5788e7b1c120c1c050943304225d6439292df02064e14a4f84110af204541cc841326d216ec70284591156286a22cd0b11e0e3f9422c904a860f382473d800f056e0e641f594332eb20c1c9a585bb0c9e0c2c58983830482377a327caf1022a09ec0ad8efb1fb2425c22c903e860f003c73d866b0c1e104470483eb056e0e641d286690af22bc432a81150486527c31b81052582193c53d8dad07ca222413991cd02b63bec84e909b212e0c1c84c4e91a0ce427481f909b1d42426270dcf5b1fb60ae48344e098c3a003e0078670977f2e945e68bbf24b62f1a6f4cc27182e0d7460d4b05806e2a1a56dc56b2da52abe1cc830b070526de9c48fc892d3011cc9b4911acce1634b1248d58ad600e4b72489f864637a244ec37507311b665e08cd10a4b0d8465e445792d20e62223c5430a9e1b32213c40b09e6107a1f4c0c514c2102a007c5cd001d047601b811c8763227c91b400f87ca003a183c423155d003e00790c12caa003c15b8af11cf6308c7f489db21aa61342e285bb0b52195408a90b52b6e21ec44e84470846432c1d8826107d24d2c8f3810525062aa4b0187b5271e103c34c80e70d1a1184871909317d643acc308b05060e3e8a1f4c00f056e) (q (ReplayFast.packedGroup 6 0x10479c4ccb872238e263cd3431a492e0e37e93f88c9750ec29489e531f65c846588b0306160c3450484a718f2101439c4529ad024d6c17b97211401093e294824e89ef13dc276841684eb0d84675424f849e0adc13a8387924e62821b5d489142909d61278397071609d42fc86250c2a0dac3258e1716050dae30a8625072e0e2c167801d048201ac75583e7012e50ec50497211962009c4ec8a75064a0c8c206859f070d093e13a8115003a0dac4938f591fb2093c011838d0eb21d8c36282af12b6419a127cfd9007e645c851824f10322204adb909686d709d400e8337074e2e0c31186130bbe2c0c378836b13fa285c50384db14212e0e13a801d0a9661741cc8af12e2e135404b963b287638246ea8351082e0e0cc16938b1e4e031c0b88a5c956f332c01849d793ae3bba26ed2430be10f569ad878b2c762aba1becf5b1f2a3f6c01e84dc84eb14a45c182b73142249c00d801d0c2a189458183d507d63bbc31383e7059e09d47968353081a0c945789861239a169c3268e4d2d8e2e4c22286fb156d09d65c182b73142249c00d801d0c2a189458183d507160e9c1f5862707ce264403580a7006638141a5832515e2167c13a837d082e0e1e1d387bf070e3b046be437d881a08cc21a97ab042a0df46f04e05874e3bbc8e58335196207ec10589471ed638144ebcf312a7615ac7ad8f952162076c4eb4f319e723df47ed8fe503b63cc27b5c4a109a92e0e00e8ec707ce006cc1e8f6b30964dcc7b6804b17053db619b8f6d06160c94b1f91cd0572386c76c804507923f747e4923510f13db6782835306a20cd43c482030a5a2aba7b5d83d003a006c94a8f2706160c3c7b584170bd20e6431187590ec617c42b04f6b8eda0e62793cf05066a61742bf852d2b4e4e2cc298f2712613cb675b953b215242ac82090ad1d4241a2778c47324753bbe8598e73aa763f9a702cf8330ae54ec7ca847f215d37be1b08bc085ef540403594ff020a0bda6b8c2750ac12eb65818a5697070c8c4ee835095e30c2c1878a7507312a0e85f904d21a641d475090c893230064937493fa79a169449f45e198ae177e0118ade87ab4a542f0401d813e3b1c32a978b1dae0fac30c860f134264bc1ea85df07d60074455c7b90cea027c00d878e88cf26c485490b31eb61634c0c401d87aa5e2c00e83eb1342027c7638655132222ac3de93e70c86191423381f9240d119e2068467134526461f583d5325e215476b83eb07aa5e2cc9789a10c3a0d5c1018aae803b0f541f5992f13425e2c76b860f0c32027c7638655003a177ea4c963f0c8e35e48da93e7041639cc455401d8bbe027c00d83eb2f16186400e86791dae0f548bc89908bbf0f54bc58ed722f218641f5809f003619542ef88ab0f7a297c33c899187ce3adc4c889b19db254ea4c8c237216642a4855904120d242b42b583b90b1a108c03285e31505177e1ea83eb325e177c42ac7bd2fc5177e1ea83eb325e5e2c04f85e10bbe191421a882507ba082c5d683408bc33b1c0258a568bbf0f5404f8ed7082e5e2c8bc861d0c323b1c00d85df13e22eb40cc89dd033a5f4401984d509423bba2efc3d507d664bcbc5860f0c32027c763801b0bbe029c4ee806d175a37ba2efc3eb13420e9cc9784a71dae105cbc591790c3a00cc1f38ef087ab5e2c76b809f1d8e26c4a4c82eb07aa0f9c97e43d5af160f54206809f00d6029c00c83eb13425404c978e05094e1ee47638ed713625264175963f27ce61d40e994d708ce09d41198b8302b5119ec3a840d0c1e186404f801b0682264479643d5813e01ac1f589a12a0264bc70284a70f721e747638ed72f1626c4a4c82eb2c7e4f9c1309179082e209428283e708ce09fc49385871fb242747ac909721364264adb80af084621e4bfd87c30bbe17841ea88552c7235c2233c7b90c3a2bc413a834106321a6c24a84d508ce148a155c2430555255e00f89568427188c10947cd8aca1f3208ec48502393d561b0972893b304044ec4a7b8e0a29ea755c7811d553d4e16691ae9bb70bac6ed4937808a24da1f9c44507e5278e3d589e28b6f04042db4a73a9ea29ca51bc6f1146d27be38289ee95bb0b24a354ac3843e493a4b8c2c915b90b2e1658ac283a307444b84f518f524a721a0c00f06812b9622193488e5f0b3c572408b8e5e022a007c00f00351c16382801a9e9f027404980a3003600c230bc6170c1a027c00d85608be309842f841b1843606c27a5c57331cd22ce1cf88b2838b08ec0e24807873e201a1bfc3a706fd3d1615e956a8e8f1e9c3a349a7873e269a733c2bf31d12826ba48a0893630fac70293e72f1618744d08ed713624ca49e694ff1e4e4bf24d8d78b1cce103404f806b07d6381433a87b927ce4a5430e8ed722f23b1cc3a9723134226c47a28f4b265608144d18f4d892e54d27a5c27d0a9e1b3424b94d707313d169b98f3d9f26425c7ec96cd214d275e7988fdb1eb6275c1264f31ab7a224c09d8fd69e5b119c26a49b1934226c4b9e8aae9e4f08145574ef388724f32733c09f00d6029c20b83e700660fac70286750f724f9c94a978b0c3a3b5c8bc8e6729fe3bc65788eefb2f2473470d82b9079221e409988851dde0cdc1cc830b2cd66682733c7b91de24dcc7334ef1a65608143dc861d13422abc4d842b985723df2777d0cd24be491483c42b99f1e) (ReplayFast.packedGroup 6 0x322c66c907719351b16190867e812f0f9c1f583d507260e8c038801d072222341fa86c50df63d9c3b386fd012e023cb4a923f04622a24a1d878111de0404504917718aa2f723b3c38507a91bf620f841924b21bf47b883fd0ecd2b1e5638cc69d67380472c8e79891a247a6b8c2a51ae124469949259234d14a63738a0887ab0f9c1f583d5099a1bd4038888d047e01344888e791d66023ca1d841f0a521062759c07107aa1bd41f583e7111a3e3473cc07107aa1bd41f583e7111a2524b808f6d2876106475983d5098e133403883eb07ce1bd4446804d1222097c7b689492e0210642a3841f2aca50ec2a1935b271639e27b6c07107aa1bd41f583e7111a013412f85471292244426384cd1322029c93d926500d2078c2ac8179247514a62948f6c9f1b244420f804d099a029c93d806903c63db62ac8397065e0cb4587923a9d672a4492c992733024afa73cc1e30ab235f6196923a922342947ac9097213a428c84c856f0cba2442446c6c50d7a3d9c4468c791eb600fc7ed4c79808e35f2454c06900d6078cb61488d9cf20f24441887b10361f14ad285af0b1a3f72294c25b0a52031c2fa8b03141114a612d852906423a0c1a887cd8dde4e2a1eac071003a01ec1f583e71eda04543e6892704ea107c20c8f6707aa101e26a91cb32323b021eac23f00e2106420f8927011e50ecb1d8097094612541ea825b064232c4454840687ab01c420f85211c2a1064493943b012e097c2a183d527163aca1eac3e7294a580c1ea47cda14a3d6484b909d2146223484c8041246e15bc32e858d10f621f41d887c511d210842d787cd0f52419c2fa9603018e107c719851f0a0a655463c96392df93db61f58071003a006c7638eb5124e09d47b3804d24f627747594f678d8a2be432e8ed99fd2566485a4eb587ce0fac8528f59212e4274851888d21320fd402092370b1a013493d887910fa029c81f87c311d2015c8f683d70f9a12ac21090672c06385426a4275979209d46614eb386420d4273ccfdb2dce42a2706c38524b1018e73c8f67216a43048758fa300c6424a705d0a5213a382632e90a2997b382c19a4c7997625f545fb4beb808238325c1c03f00863cca58bcf9b0916435a402d0e71f463fa4402904e95f3282c7024af1888a34b255bcec7014e019cae549e58f221e2c34d8a1c93b3107c7198b0e93af1974481cfe92a7642d2443ceb305b51f8654891768fa3106458b841e8dfb45dc63c86fc8d8b5994777464b8a9e1f42230c46113bd119e5e08ca706b632f2202c69b14e90ed6a8180db0fc2240a1bed0a71f26123484b424faa061ab433d908c825f607c5f5407187ce0fac09784cd00e20e4437a824f022a0df435a8405056e0b5416783311c0a3bbc3628f2d08ce5c0c70498ad1fba3f242c383b4880b04bc1be86c1049e2794383870d122e15fc04b808f00e20b3c120864b05ed0df603882d5049e0f9c1f5812f2e0262d408a84cd00e20adc37a801d1c0a0df41fb82cf1ee21b147968467090e3e321bec24f00e20adc1f58eef025e50ec04b808f022a131c26686f5059e3dc417b86e7141263b444380a92f221014aef837d1c1248eca9d931525ed093e03882d5049d26c62b4868731c9211e7c49041090641223c2d0971f26120c84f424f80e20b3c03882b7025e133426389910f0a1ad4932870d0e0e0f9c1f583910dea093c1988e09064a3bbc00d86f52a02245c11a85870b3e211c9ff8fdb12b73f8c2418f7c908f382470289d70a0a103421a88468f0b26441f383eb025e131c2668071056e1bd4b8089b124ca256c0d5927b252a48ec16787851ee219ec7f1953b215d26c603882d50cf204bc2668071056e1bd43c29271066a1a6491d495b803629d4038488785ee27645044785910e3ce47f587851fb5221ea9d8f5b110e42da473d639171101c61f580708f2f1474c2e46c59eb63f6c4ad90688573151c3144071a2f204bc37a80710d8210f43d98393155a1b143cb82430bd6188c5694071a2f204bc00e854b30ba01c4a1d84cd29920ae447385eb046a5c04c9382af29325e440f348e783c645e437a87979ed63db44808e1b1db20ad479c8fc92882599a15cd4c924d666041cc4071803a61742a59179025e3b1c4c88071057217aca4c963f046a079cb80804b14b90ae68bc86f5049f007437e8f6d1e4e10841f384671fba3f247ed961b233a542a038cec7003a61742a59179025e4a54a80806b24d609f403887830f76093c57c963e849f46a41058af131d904be4d8824f046204bc1c9801d0722152c04b8a0d026a01ecc8b9179247e0e149f5985d27165a543c0943b06ae2e0c08083a32c761e5c2fc83e7156e332c7b68e1b1db20ae42b48f391d6a239c7c6c40d1fc9332e7d58c129363093c1c8824f19960e4c00e8f8d2b4e645c8bc89b099973b1c66549b1803a3dac37e8f6d1ee21bec5c9949d2652386c1c289b119723f4414c8c9e9f5732544ae8c849f1b0074127839330ba645c8bc8ec71996006c7b586fd1eda3c9c9948f751ee21bec6498c9f19d641dc5a94f7589421aecc5684169ee33fac4d890b69edb3d947f3980d1ddd1bf637e8e049ed72a54c504c6798ce110459e4f31984a33b44ae8cb69e4f5b1c81784452d8d3aae50e843a9c73280417c4e099c12385e7ad803d1f293826a9d8d7c9c0b3f84a9d90ac9afb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148420f40c3818610fc2228b94915318cc3188c44911b1b1412648058d7615823fec1c309c91e6e1ee98c28dfb110468b46ef88724a02093c6ef2145029e5308502811f23bc2228bfc803b0fac00e4063936e413a00ec0a700c6023c00e812707650bde2ac8e90811f029c00e80e9011d099632e90e2811f00740538125024e018c37a8049099a023c0bc981f2fae149c7368dd71cc639d472c89b11cbd023e03184cd014e00740928127011e0bdc37a8049098e099411f894904be3d542a38b152476038429480310ab2052c84b8f93213e429c84286872a55099600e809f0dea0124065830504ca1c3438386c30d8237ec40280e1309614a448096c30c062b1a132c01d01960c1409281270092099419a814b1329119eb61843f08cd09962ae8a03162a48ea053c2650722029a1dec65d1f45029e00e826505a6099476b82b7003a01240538063314238144998eef13ae22a2132c063003a0ef44a48f5504c90ef66fe801c85ef0074024806b014e03a4031801d009201ac0538125024e027ca8084cd098e0f9c1de94ff05ee49aca5280bb305a150c2a6854f0b460acc58a8a81155216bc20a875b0a4516be56f992c877b0074024806b014e049409382411196265206bc3a7029651e2061cba3088236fa033d5bd1fb1018e03380630722035a031c3bd003a019c0478063024a049c04f80c307460e4c3cd8527065a16bc2a588ba8b5f16bc00e40c3924e007409281271cbe425c3cd86fd047e030c45d46fd803a049c0928e5f0a4e16ba1dec01d00ce023c02486fd00f60ef44fe8a171316248c3fe43bd803a019c0938125077a018a2d7c04913290ef60478049074e149c4ca43b1808a4b92031c067003a038403180670722007491f83852a2e0e8c1c996950f021e0c2d783bd065e012404786fd11761af40928127013e0ec40188151029e0f9c26a98b5309611e47269757111a255c73b48bb93d6285c4c589f506be45ca37ed6950f021bf21dec01d00ce018c1d1923f07260e44b4a87810f060e14a8b85af024a049c04780490dfa53fc45d823f06420384b4a8781074600740928127011e01240188151029e135491d801d013e12a41f3840f1d220ef454188f9111a3e6c85690b9218a41bc84590cf20fa38fa47cd0b51f46424c48f90ea91770cd40708245029600c237ec0e1141116be0928127011e027c024927f0a96617420880e100624e2c49581510296053c19a83e32b4e3adc54184790ad64f4c7269041215641a475090a8829f066c1f384c08297052c0a743b1b0623bba06bc01d056e027c16c88f880c7019c00e80e91bf2019c047801d024a049c08a804900c6249c7c990a3212e42740228569076e030c852865d076248dc43c888310f604cc45187f70f8a038437e903f0472163c4b485af2c6a3f640188949064204d40a890a72476421407e909f01ae637445d89a72cd51bf6210909d024a049c024824123020bdc018909902a2108c554909a818749fcc2240639bf2019c047801d013e012403d80c301c2282437886fd12d6018c01846fd8de21e243c08067003a03840928127011e0124120834f00620854589968b09a91bbe32e90a4818737e400e8125024e027c024927f01c2282437880c312d6612c0188275142e262c50384db13f9030e3778791069e1bf49c5821501864d6a508c3e71d81255eacc8fe880c7285c508898b140e018c4fe406da186414483c8ea12199019e033839100d924ce209893280db019c1d182650039019e033801d0092029c4ab927105a600744ab82b71dae128c0368933882224ca6fcc3a72a852ace9e98fd892070f2432e98de91f30b4c036d8a11c0a3bbc481865d04e9019e119806680d30d0432185a680cf007402480a700d6019c0348927003a0124053806b00da40fc7c990a32132425c0228569079221e43e191ed09561352034d5af09a9019e23c801d0092029c035806d00ae019c493909d207e3e4c8519099212e59842b4887910fa1f0c47488f92ca6108484d84112f1642947b0865d00d20adc1648991ab46419a034cec73161019e23c801d0092029c033806b00d201b44c88ec700360e9c1a88357042a0c2c3c8992f08762acc7b0927f12e203b40ea825b175a100c6fc4f619e4e306e9ea90ac92670adc035806d082a0b4479646b38d6624cc2458c1a9eab1e543c387129d6b15fc48b87510c51385e7ca847b1f39376688a90e898ab0dd48bb4b838ad2542c02095e8964b5d8c4444afb8bda2bea578cc6f088a2ce2275c4eb30c12ade66c844516991f8615b87e089d713ac91d4a8989d611c252ece17008a01047974369886e0da421a496da15a3f8486b96cd1f3523be594843f16491d9e5788b608dfb1534ca7938a8d8b011c5c143d58f662b4a18fc3a71bb1025eb2e91ec80e365dca5240638f5e3d5200ec3d50722025c02683eb07aa00744a4825f0a8e018ca6484cd098e5c04763899102f2499452e86fc80c7025c026825f0a8a08fc1ea839300e2018c1188a8928760c84196896d0202041c4ec406387aa0e141ea8097009a3b1c93d86c5014e019c0388eb51322097c2a3854512920f9c1f58393003a01ec55b831f27ae107c2828419065a018c3b383fd0a4611e4477888d1ec24fe415e906e91df42cc8748fa1123e4242446c65d19d631545e447679c66276437ed23b169a) (q (ReplayFast.packedGroup 6 0x6c65988441186505ae2e680e58362188433881b102d6027c00d855f0ba2249c1ab85bb0b8a19a4335861101ca3a4c581831f0d2e22fa1abc55f03620adc0b5809f124e0f944ed835706a6082c97e832306420c9422d896c8abf0e440d8436997be2e9c2af8bda855f3e6c845891f21ad06c60d8816b06d20abc04f8293124e006cc978353061e0c2c732839886d30abc2fc81b10526332c0d882af0f7a481c0fe91b50bf20a4c0b5809f325e0fb49f397e3079e19143f342af8ce206c62e881b085533cbc08d8f9a8363215433585790cd217e40b585bb055e332c0b588550cd215e433585bb05520abc1f281b106d10abe04f801b124e0abc50541b1aee6005c12389d90bf205ac04f801b240e0e1419081f903f607f4577867f25fa0d0445086e91462135420b85050a3606c21b4c2a907ca16ec42a866b0af219a40b5809f00360da449395af09aa11e415792131c363a4c9e985e91d6d0abe04f801b0bd62fe415743698b7619ac2bc8669013e006c90381fb03fa4bf41b48e1b0c3a0d645dc897b1e9203545a2d5991e710da61c282ae855321542fc816b0552332c9b942a987ca16ec33585790cd2027c00d8369124e0aa4505d21314150aa6a4f82a93241282e3078e9286d3032c3358579013e006c208920708260da40fc81fd12fa46d4a4f89bb11a232ea4e4cfa31f1e0af479748df9dfa06a47ca485582d6027c00d85d10b7617144ed83e511be215412f801706420cbc1a989270f7a0e4c4e449d9874637e242ac9db10aa282c04f8419083e1f84282897328ca3db24e4c6732372286432089d891bf05ac4ed921710aa272446f4855a6e62154b4d49c9a42e2724595d0ad13f756647f048df93b605ac4e68e772f8e00ec46f83372b5e0d4c26a832308f20f1c43c8883231a1f6c4e895591f11237e90980cb013e249c1c287bd2b3246e47e88eb7197638f446f49c993b6027c00d89c9124e0d4c187845b250623e24e4c7bd12e650524dbcb2f16aa25745a3416b968a19540b582930e4a49fc84b8efb207e428c7ec8039326d1c9632a87251d8d05ae5a286190c1e027c00d85a90cd219ac2e885bb07ca27ec9098e93189a2ef45958c4d068219a433583a30d2605ac84b8efb207e3d64833972f136e421484f8239015a15cc0a089c8989b104474849fb968a19a433585d10b760d0431085a90c32183c04f801b055e54a44fd88a111120c7c37684d5189a2ef41c28b2a989b104c05d91d109512d16626867096572d241158b4916a62cac5a24c4d8ba2313404f8c5f177a107c28296391691317e1f289db0b8a317c15b809f0036195416982cd01c603ac7488ebb08f213540cd8ecb09821ed496e91b91c4d3b2e261819b09825f5ca9a8f3c9617147c8dc951496132c2c7d38b091f59389e04f801b1c4e27c262fcc5f177a5ea2747d52d1d1e3a2a62fc5d11846612a626c67107221ef490381fd236a425c77d903f007608e4852856f076e027c00d85c507ca19cc84e909913e248dc2ca867910f21f0c46796530bba426c548906697570354431c863189a2eac1af8c5e9d8f3b2c7b94cb5871e580a553d1cf079120de1a983511606082c2f48aa6836306c44bd8f4901aa20da0d8cbc51776062c0d848379d8e0b147a48837196a5fda3f3c39317720e141c9897b1e92035465d87e712ba32ca7fdc20b154d3d26613835f182d30765ae8b6906c22c7a3f3c44128361f9c3f48895118e30749df8ac319413b2e7658f6f00763fec7a45001888232227fdc58f1ee62a7c7b74e3d8a2e305414c8c1899770e4c1c28cba9457324c6408b41145632220e7c1cf073125ee71e8b528703337465f8b4d12f63322154c2a9063e2c0c1c08352877f0f241df8a9e9ff308a410f8b1a9fa74414acc8ffc94571ea45154fcd9ff23f4c7fe8fcd1d423fea7e4d1092b324002468c51711a132ee6508cbb16aa66246694c1d983a4efc60a406780ce425a7e3c57123c609327e2c8a108dd3f0e44498cc9d77429484b8ebb20cd3f06323836a95b353cc4ed93911bd23a1410f85171586230c90792b907162b627dfc0eb00a937be3238a728a4f0ff4291445b963a116c2208def19a1044e08985269f77014cbb94fb9804238fa754c5f11d513ede4f8867283cb309c5a98cc519de035428b81e529293ece28a93b29f63324c6438c13190632541ae96fa9f57191404f98a523a13e36c998b529edb4a1c22d4f678c762b0a665c393070a332a7b0d4c317b93d5621d810f2709265609680e713293bce32e85349daf20042b04ed396060d5a5fccb0317f12c7658e8b5306c22d22763cbcb174a157c5e34e4da7a63b6a5ded24b21392ee658e8ba5179a66b45e04ab38b36624a0e4cab3212d06c65dd8b1d17722ef45d28bc7073e07240d84e49894e16743794e3f803e07543a64dfd96060d4a6dfc00d1d713116b67925c97fb3c2c76d82bf1d91020e01d808297ab160c90b4b95807601147694b138af61752541c0e700a91ac6293973a8d571ac429b86aa93fb3bcc94049f591060034ab949d780a6097a42cc17710b126de33483410cd6397c44490a69363180c11287a90a2e250cb888307118e1bec3bc9810934f287449549818c6658aa4abc0d51c9124ce082972a9247128c0bc48f9943a10d2477c44516a513c620f841909e22602465d4a517a90ae62aa82b89177) (ReplayFast.packedGroup 6 0x562c2d94113af22044c0bc49cf97a2273a453d1a7114d248e0a289228d2b1c1471c436f8e0a0dba087c10f2859179e2f386949bcb37946fb4ddb840a376a81dce132f690bbe2f782ee828f09140a34aed84862bb24d7c01b013e26ba57ac01b013e2bd2523c01b013e291a36ec7a30db92b9e1d28ae69243009c4904e258486389255cc245157124c63828930867f147c19f46658cca5762316c62d0c5e233a58cc50b19cd11362268445163140b62bc884a9adf35bc6f34c7f9b2e668c6d04c77a05a31fc2848c769e3b2c0c78e50398b860fb42d2828ea04742c47cf8937211d2f461b08bd09adf0f7c75d4d25ae16349267ac981334633d25bbcd6f088a2dda80ed1372b32408a7a4d1312b3240725dcc4991771319e7a48ba492d3319c222896918cd40dec1585150a0e657a81acfdd2b3242a253dd85d057229ea819cb21088a274a812c3e7204940beacf828a91273e9484a813b1f4a224c85b502d8a2e142c6e850298bd201d2157d09d055e42b2812c3e5052940668b8910e8f2b425c7ac90671df6429c3ca909ca02b30c461d89831661403637d8fa8a013054c91d4ff9844a3fe2177c2ef2e55401e13495ae92cb1bec4b250058a9e1bacb674fc392ce28048d44f1d9ff628f2304c7810c11169e5818561143a170c13883dd0b4d3a56114973089eb13d48994c7198a231c41ae8c588f0f1c9474a824910321f6404387871e393ec60c88fad960628f27d3c1db15e13dce1ee864d08693db61769384962f2c5c8684bed88724f345f64f47943a2092453c435086e01bcbd144b38daa060c45384b284130824796c67b0cfa4232794cf0702363d8a790cf0d1e3761c486b4e0393de0bcc1028e028fc31f844bb900d0ace4022767c2b71c093b2e2b495b09d8f1634a1f4ebb941610ea75bd53b1d27120c7f14e859efa56647ca4e65890642b223fd82321a211fc7cd4e3d8dae06048dd4de78062282c6f34e27a1663e84874994321212b6656c8b8c9c27028c6fcc0a1003934be7be95bd1f290c764f7831d1a5d37c61f288ca9bdf126ca9a4dad9726030c3528c4c9b070e9c349947f10492b563278ad49a5f259c179477599de145c613452b8eea14aa690c7252a76342685790b708fa42c2377c6ef07d9332e328831e9983615c23fc47f30bd32ee01d80451d9d317e23c9822989b3fac5fcd53b216d2fb621b8435021e58525dcc4b508e52d1e25a9280966f3ce4ade8f5a90432084a914b0b92ce46a2571cfe52a7642c256cc43f088a2e1a553c4c32501235e31988d6951f111463a47958ae61e52518c4452fd928ae5e68509178d286e3d487a30f5a374a329c653094d282e0858a8e93b301bc21d49d78f06169a4b4c43f166d1d5e31986311931194e2f886528d2b1d5c34a9966911f40542409018910f200498247e192ee15d42b591448f2b02b443b44dd89ba09f2392c7950e4a40148064795a05a409480347879e523c6c23e8f208eb70054c544725890e11ec81446e9a3422742304c7890f221e5437641ff954e1822072ca670a0501e603c84d301c905ae00f963e80f305ac03c975a82d701e49da807901ca027c00d86710c32183c0f2807905260394a79816b13421c943748fbb2ee6219c00b91b5293207fa374c07905260394a79816b013e19543748f471eb63d944b48f388dd356fc7c680d51bd11b8ea1493b689bf36b466843778452137a0ffc32d24fa38b20b5c75b0c421d6c03c829324fe0394a7986e30196027cafe89a1325e10449c8878724fa219c0ff8501317205ac26783770f3a1ba23c3c09f23a206dc0d997ad1c961e1c33a475b80f219c2374cde9035e52f49618cc08dc75d9c03cc5d100f10d66251841e80f31b8c31080e506b21b8c03c857d065e0c841cb984d13b6107c2dd809f0036133c6f846e38dc60d6403c857d01ca53cc12f89d7002e00640ff86e90cd219ac1978321254a133c26481af1bd648ea3a7c5bb06811ba607294f310ce46d40ff927d309a106420f8a911c5a276c3da8b0b0eb51b8e03c835901ca068484e90971df640fc7ac805d111e15cc34bc32f214d0d6603c82d318450796581939080f3039403c828b03ca18840ab8397056e2b64c50407983ca18840728867236a221c04f801b03ca03ac07280e3031e219c93e862113b64e44145984d072e0adca7985bb0b8a132426783e500f22fb4c668335059a11cc106840f0d6606bc34b41e585160394a79809f003616ec2e284cf0dc6055c0db81b302de05cc6f7984b123e392c37485f90cd218741ac8fb11d0a06bc0f2851325321d3a374d4f313b610649c887e12b7d1b8e14583e501ca133c2dd809f10ce07fc8da92fd0dd21b8c20c83ef0fc228aa371c5bb0516039426781ff0dd20f9443392fd236a49f437146e98cd219ac1a086e91c251b8e1f2984b099e1324a7989db272206bc04f8de90a2a1b8c4ec83ef081e272c51549d99d6e3cb4acc8e768dc7027c45f974715221b8c4249517082a1ed42aa8a1b0a4525ee6808d2f06ba3462371c0bb0dc60ac248fce632b32387245fc0192d19149e20f852708312156b958ae28fcf06cc725411d8df6159c08e46e98cd2222430b8fc28d2f195475d467f9b060d6c6d1445986be0d846b9416b8caa1162072c0e502d622aa308cbe11a1234822afcba706b630b222dcb1f2afa2d721abd3fb190d))) (q (ReplayFast.packedGroup 6 0x30ac3288c33290e51dc758941b00fe02bc76287df01b906162b28445044a0e84079892924820d14090805d0b1e177401a80ad0b6623648c687c1038a520c0c2880a83d31e440f44a21813e2cc43d4971b290e230403d8839182619642e8940e895b28841fe8c39037a30ec3d6844516620284c5a911d174e0f3c61b82250a5e231425688b108965bc461a84cd1879288649585299662138e2228c3b037b027c0d88645137e14a45d384cf186a06f428285070a2630e430e8a4f28b906f62698c3d099230dc2678c35284e191404f8b31045226fc79588c1116e0444c9a8c3f09c62094cc381fd0416042c1f38a210379138e1f783fd18721c6c2714111a84e17442dd83e507d6044413e80788a5314a46095121870a30ba569c88915a514a604f81b10a520f6c8908c368a5319142e893e7186264d40d094272b8610d41f683fd013a34e4b1c855f06c214a461e5121813e06c432285d127ce30c45989837187a447ec449876a22b18cc61550e581424e74872510f81420074098510581421352880c7ad2e0d43ee05090e5803a04b2150c5dd0541436625189a297d71b145f5500f81d2403a865c5750aee443a47ec23311f943261f78ae493b355044ec8280a18f56648594b81840a2e0285ed639198541fe9b290b4a0df02149308ec4a0db1e04ca950618be60ac2807c10728ca36f605d8dbc8aaf155c80746ed8ec61d64376504b804e0c44b1f5039871a008cc90935aa047605c6184fa78f1618dc9ad4c6587da135458883e118c93d86050809f1ec13bbe8588eef1e0d2c5625c8b149f0700dc9314f718ada159487449ff93fe0f8a78ec58f04cd3bbeabc805f00ba4182767c5dd20d93adeb4b85b29d6b615c23f47cd86a21f349d84eb3ae2a533c1f14b199632309a116ce5f1d6639fa050c0a104593a7e23983349cd7640c8e5422d89a608b2710ce210529114691d8c8a845b1144116809f02625d640808103020e3a7c73597a69d3f040c0808e9e9cd763bc7354e9f8aa639aa289c5150a2630fa726c4ef08291cd639a92289c7f090403b80309b1b145c6284d7f9afe10fc6c64e05a58630926d6d5712d4e2872694cd97087e3682690c3250e61182630484c098d345a463491450ada450a634c5650ace451a630d17300cd020e01d94dd0105317e285923298b74fec6184c4d86a20d542d192f08f9315cc3e447338f121dfc75a44fba9ae4964159873309f52fbe3fd88b1270258ccb784be5a16a4f4c7f44b81841605545054a4f949e614259bc7a30a652b6662d8c6094eb3dc42468e1a856b0ad47ed856b2165025e04b93de92db34a45b548af9fce4f4c85948a7a16e4f4c7f547719eba3d945508f5a8e7309a4a3246ed8c261bb2312d72f2af118565a28f5a8bcf2b6422296b489ef22bc41882c288ff11fc85844d99c9a3bf223fd3d31fc9101686690e509b2437a17ac48708f6437a167d32b1b760bd2136cefd02363d6a104cc6908822cfa0bbd02321c904be38e83068227228472440e58afe3a7a045c62720fe03942e982d9059e0b5400d86150c4a0a54049809d02264ca41368561011610341f486b526522b4c556970122f6268c585846d0815022e30a8625003641fc16a811304da158407285d3052a027426686b505b2105c16797011616022c2914113822641fc16a80e50ba60a5404e80a5099a188420682d5051a185437a82d9056e006c1c5812f0e1a0cc435a82350be2161c39c84f707fa11fc777844d17a23e0a097c38b05aa1884146801b0c4a185437086f505b20adc5568177064604bcbeb8a750b0e31347778d21041105de19a904b0d6634bc59b896d1f4e2b8a089c2d9082e41fc16a80e50ba6188414a809d014a024c3128615099a409416a828d04c2375c37a82d9059e0adc00d83910716229c78e82330a465e8c140811314c2161c0bb83c10bce29747028eef27fe11347428eb71fb505de55683352096140a072c2b705aa41fc3108177080a381400d80a5052a170c53a868d0d1615fc19884cf24fa039427f8ae3151e1dc23c3cbe517dd101615b82d520fe62847028177072215fc310902f18be0e4483f82d900363dd4138903283b7030c352844c82ef05dc16a907f205e09846eb90250c420b6416782b700360e2c2029329170236b40d080a509925edc81c85790c2a29d445396b9081a0ff41408057004211c471f8787036e2b8c59b8af103b634ba6d6cb81072205dc16a907f0c420adcc50862518bd229e45384371b2b082c7d64c5f89aa40cc30a8a3697030b54767440582ee0b5431082b71c0a36b4226417785aa41fc81784cf20fe0b54812801b18be128c24c8177064605c45c08ebb0f221e2c326840497030c8c0ab83912f860e2c23c862120fe0b5415b85f900361854312906f04de09c4581885914ea1a6c0e88715304625a45c980c30f52145c9cf97ff038636542228b80a0df11e4837982298bf0b5419a839120fe188415b801b0c2a189462f834b1f59317e2678c5f20663cf285dc9170ca53bc67788334a0ff189c1c582d50c420adc2fc89b71e621114702507d8b5659c2839c5f1050109b62e1826d051941be81998a093af1e044eb506b8276575a825d53104e25bba824d1cb1c621352794cf2921a1411686c848121c902fe17580be81cb103407285229c730f747554df787da4f3403c4bd18ad6) (q (ReplayFast.packedGroup 6 0x19a45518ed6830b19740ff4121898639aa086c1c3255903762c0812115de03743828a01021a5194051818505e604240d8832d05e6219c2c0870506421db41c98a010d7261840de82f3021216043828a010f221e2c34d85e51bfa072c10b84cd0ab1072e2c087051402249c519829308da37c20ded0a11f263d6484b90851232429a0d8c7910f161ae4190869b0eda45e4519846d30ea105a0c2c58102422bbc06e80a324b21db420b41218b0204840268321071a01e41658e0282431604090838d01b904862c0831d054e51940518a7305f2072c825820b071a0b2c196815502420d04236846532b504862c0831d2ee60e3416585bd052619d41f389d681470484051838d324104862c080dd2a9a048404f98b08243160406e954d0c52653cc5840dd8c8e5d3a051cad70826187493f93290822160438280a314021ae4196832130c262c4157969f05060a1422684c30ddd028eaa698b080ff01fc5d380a11662138c811807f174e028ca798c3a8147408c051807f135a2e9a051c121185a30fc03f8ba701422cc411496ed119a21d446088390f5a037461b86f12b5e028c1308c13030a5a243bd8eb081bb037461e86d5182604846168c3f00fe2e9c0508b3104525bb446087ad204606161c2945b030a30ba090cc3f01ba30f403f8ba701422cc411496ed118a243c26781211869061688a94fa824301fc5d380a1166208a435297f513c61c748908c3081bb01fc5d380a1166208a4b7688cd10ea1eb406e9867186103761c9807f174e028459882292dda230445b88cd10ea037461688c5116230fc1c28c2f0e3a01fc5d38c3f073e22dc3d68c2f099630dc36f93b711a60f3c3198631185630cc8d383ef07fa30e469c937881bb01fc5d380dd1cfa028a06ec07f174e03746d984d10e5a1cac61a8c2f1872141c95784cb186d028e618807f174e02845988853187d01fe06e8c1300fe30f405186e728960612051c1b11876028c5988445034230b40908c310abe4fea090c181182601fc61e81b11876028c5988445024230fc3d18225034203742638c370dbe5bb4c4c88c511820f3c4288185076607f417c826129960e140de8c2f296a30ca0c2c225036230ec0518b31088a5bb446388f70fd2230441c88cd00fe048461f87a3138226f46158633030a641203fc1b11876028c5988445182601fc94f8c2c80ff304c0d88c3b01462cc422296ab119a21d44a28c31118e1fa44608839044a0cdca2d8c2b03d218cc920892901e6641403f918f1042047a051cc13137e028c13384ad187a08d41189695253e1e04616939d0b6e039c513423584ce12b411a8c3c895b53246188121187e13349748c34885f08c417fc105221d099e0d88c3b0242037421f8c33095a041c8bf8d38836303740d88189187906f639c89110abe0e1461841b1837a027c5988655024230fc3d1822501ba06c461b86d50a66231446088b12de20f3c609826706c20d7c6188c2d2cb6516c1c281fd185630bca7d863d087630ca133c7a3044a14cc46288b12de2243c71586d52cf6585c36d8e35296201fc2b391ad027a5faa0d8c1bd03621bc4616929f182506c60d881bd046b5a8c61841b181ba0e8c3de84a70e2a130c0908c3f044a5fd461a4121982604841c98c30824308d461e8121036214a404f8c3b0986136c61b41b183624fea11ac4cd024106c60d080dd137e0d840d84121834203744df81210a520e4c618897f119a21d46098235187640544a281b18abe30f40d88db2846b08d42dc8c3c846b04842948393186225fc46688750f622cc41b0899883d3461461541c5875654e20d8c7270e5229b421e4121813e30ec3d68c35044a048429988cd10ea0e4c61881b130ee30f20d8cc31182606842e98c5b087a157a090c09f1876037421f8c33095a041c283917f1871037606e812109a630f2090c0dd024202840d88c33166203d41148dcf085e047a06ec0dd174d06160c294fc81bb03740f48c3c81bb037461d86450c8e08d46198a21185503763268b3130f2111446380dd0fd210bca0d41218842191461d8121088a0712090c12101ba071659880a10c9a2e9a090cc3d02422cc405081e9174d048661e8c3b0fbe134c5d340dd900e08846198651185603cc3228c3b0c5627044de96ab2c56641446088c70b5620e43f4924112520d1409080ad0bba00d402e80dd1e8a1f748c687c1038a099c17f88b2900f30cc3288c2b01e6201c6e78344900f2e9c6198651185603cc3228c3b0c561e4411484c9186e5c6cc8288c51182231c2d588b110721fa4494812104c2017401a808727221f4c61687c307ae4eda217c2291b9e49cc01a80f50f5218ac4e089bd2e3651dc46080af10722254217805f1ca62e9cb518c3101ba1f748c687c102fa3b141af880713513b16609862b185a2744a2d8eb1925230aa729d71b118a22c40578035138226f426484cf186e30d436a80dd1ca61f726e7c7e9118e5c6a11ac09f0c8a06c20f4c9bf1b9e30ec3208643182608d40f44dcf8dea1f7c598864d98263ac404f8c3b087e30cc08397871862193461e836109b658e461b83db09866024bbb8c348c9b027c61d843f1866192432685d30f061e444df8dce9d633ac461e94c920453ac63c196a32d2a30c23efc2250f5a18ac4e089bd088a61e4b1588c1118e233441c88950fd223dc3338565030a) (ReplayFast.packedGroup 6 0x300c5fd802f17e11f263e4962094e715a4ae84a65a1d219f48484a3380be41ba518c56d0d5e4b6c924425d87da150c12e83e309863192510c43f2d55225e9df88972de1281e112908085cf18cc17349ff9df6425c84c90a31596588a4fcc54f2d7209fa057c05f015d271e09d867d25ad0236400808c8c130bfc97845938b2618222dcc8010b71143e4e38fb0821b143c08646eb8dd65f8216bd0612751028e16b80a2817f01bc05f45b79c2616da168c09f05a108ae11597c301423a524f2c73b159127061208b04877f15941df49218dd6360a45cc2d3242d212e3d18a7e87530ea449047b98e0a3f0a3c7c8011c951df61638a908ef719143dc8ad28e5b2edc0508b408dd31ba4b0d462787fa24aa273c4e711725312106c56108060832304c6e7144d173e2e7878e8b5f0e7c3cf86d70ef914b6c28809f00361ed43b786b714c911ae2e5884a85a30b444e0852d014217ac121862721ca02ec0518e132eb2044c2d7902f204a0a5413585790ba640b407384d5006211ac30445af93820ea416890e53242384c396877b082210e44f282ed13f20fb425d85ae93f319dc96a49e5938250bc168477b8c460b464e0877b05a2384c8ff477b859617ac03a877b13ca27ae20990e493cb43848588fe52b6e220c40d8e132aa23c1a3bdc5050ef62786c9097c48ef71414c2e82b90bd601d416589c10a5a045470983ed025a0a54208843926d2278417a89e50ef60f8a4f2c4c315a9278625a89fe93af128cbc849c1a93e43924dfc3e5215107d63d081f4937b3c2408d90d28a2701fc28985171a6126a611493cb0689267e2bf808b0c51265e19a81e72a6124e6005968491fb384c04540af815e00d408d81752d5d0c2618490948ad715ac32e91a51ccd194e08d96b68a1338042418e6c860f1c6c284830682eb22143e1805f084605d41eb44f58d1a2c5226ec20b06aa36ea0e8c4a323a202f420a84f50c3218747d5849903a202dcafe804f235e5b0400d84c311fa265c03c86530ba219a42dd866b0e62137247ec4a323a202f420a84c309ea1864307861d016e20042dc95fd009e46bcb6084a50932006c97d83eb064628649f3839911fa1cc41388dfc8ca7265c03c85d10cd216ec3358ab904fd13d626184a323a202f420a84f50c46184c05b804f100216e4afe96c1094a126400d832307261d8c3ac893911fa315c6fe831f0d36280432944f58946474405e8415009e22fc23c832d003613d42f08d6f165625a406187238a2e11fa27ac4cd0946474424c81d1094a11e419684f508fe31d454787230a2e28c227acfd31e92407463b86fb09ea4f4c80f4999833618224cbc3ed00f216941f1497fa70a01e226ed1a909ba007c8e84945a5020d4a49cc9e53149247e84b8749214d1f7e3ef8c0c923706641a8447d88fa406488b447d88fa444c240910888fb45c423e9106923336141ad8da491eb15bc24848b3a52e63cc6fe48219766309a403cbcd195e0d7c677480190020cb470e4801ab32398a3f3c3eb00f11f7e6e8835f1b111c867f28f63057e438a181c7210606511a3ccd03b01151d26a8f8efb007615f42b983b7065a3e4c246893910f221fc09988f30e921e64142903f04720174abc8115177a01441909085027662bc3e047998baa0c8437a950321091d26a8f8079257a0c8419b966b210917863cc87830f2219a470f4553803635bc79344f7886a0bbc21b44618e221c2470f43a7a27a451c2428fb485b335946e49077173908468728113871a044a103c29513f9044e3b187590422384c309862301c2039c20883ed0986044c12087490be21bbc4f095408227084470983ed079e130c20880e701c2188c30984cd0ec61d6416c80cb0a4211e42fc80a1074e2eb4103859d0ac24814149846106f21d4c93f81130d26265a103c1150746375c73182070ea63a5cc848de2874f00acc0e89eb13f2281c50b898b053213dcb7842118c4e1d8c2f085211c26184c1d3855321ca038420883e5099a08443ac85791002158423080cb08f204540118393071a2d2cc908859065a015c3a98fcd21964f4c9118f128ea7028404f89d310c61eb4a5e8be91b0e36ac1ad8c0a8423384c1084553813e154c3a984cd273a4c123a9c7590bc20e9c208802b05ba157411f809f07ca1d4cbe797d9123e129a1d3c3a70c2615e4709809f2eb21f7c3f38b03099a5d0456f47e7933e63ba3efd76b1da5178612082611bae178495e8e130b3611e408a812d20720a043bdc057239a136491196851fb51d4e26184cd1cdd1d2655393cd19964602331c5210571152630187a70c661c7433186f90a911aa610c97608cc71c743d394fb11ea246c33186fb0e9119b618790048c9b145c183416ba64e05ac559463d80ba0454bd7462d89323e12306c575007247822dec04b0372565a2dcc1b701421f9a2afc7e323bd0a8e11f825b04b20a8c18d8d70810736fc04141ff8ade07fa294c71d270d141e9a6924089c7300c593918917c5134685690d51f364314022966e895b1d7c3a986c110021752236ccb104fe01e2232c253124d10b63b782670e521c9c53643f1962a085217acd0905ea411218ec28d00390be615982ad0a9a17bc1d4866c84cf2ab43b742358aea1aa48f041e9827a00dc2c687c3114618b4467937108ba0fc407e842c839718c43198d5883631ed42bd87510c1a)))) (q (q (ReplayFast.packedGroup 6 0x427403f80a1013e087c0e581c104ba2f745f085172681097603f94bd2e0a040c28941cb97a633f41af8d12820701fc22f84631a0634e43ff8d0e8203082c19082d300b2308c1428351000e049414280a1022a5ea410b8ba880b30c8419782d3065a01440038103024a041c0828101041608140508c6900b2072c149897104be0974480909d1f263bec85290672146425c01b890284bb08fc05094c904b9072e02c8125020a2a6a02cc321047e01445068103024a041c0828101041607f44b58c4d04e2381c9854007822a04140838125056e0a3c11f8051141a072c1578101000e4a0470393cc800f0a3c196820b022a041409282b7051e08fc0288a0d03960abc155830d31da0cdc197800706ba0164784858d1dfd0d76869858d2171016608a805921d23e8485f9091006e59ac02f975280b3028404f858d218242648618f970cba06a437d8c0e800f0aac02c85d706ba08f429c90892122422c0038ef886bb11641ae8f0b1e063bfc7868ef91ee256241dc944c86bb109486a90b9213a435c7cd8f7106b9116687390e914ca3e8485f90911ee259ac1dc880e884b10947b8856721d5109600390c121323e5c32e81a91c6d001e00390a521d63e8c1aec1a90df63e0a003c65d2b0a5b9446c803702663e940038f9080b3212402c42ef90620b0202cc13500b10abe04c832f055604d40fe82051bb62244aa08587065a0c8402cc0591e163c247818eff1e1a3be477a8f710bba0ee4ac4823d28990166634805905de0abc7ca8fa32f923e5a177d0eb21865f2485b42af806e0abc24682ad12764212157d09721521bec51942ad891a02c449d90a480b343a47d090752122016485942ab850a308a0e5c28f065e0adc1478051040a082c0808107024a040c15582ad04be0a4c2e1891f056e0a3c028820504160404083812502060aac11f8a0d12d60ab412f82930b52085c08280a1013e10940aa81cb055e44148b28463092a0bbc1c9838506ba42c42b790e2884b0cb414742af824a0aac15b828f047e0144506896b040a082c080810702060ab412f8293042e0f942d481050142027c08a81550396441423c8463092a0bbc1c98385055e3bbc1aecbaf18ea31dc21f835f1afe35042a48d6a85df032c3a942e385c611645f3835d17e10b8e33f8c04839708141058155020e0414050809f098611a4171986105de36dc6e381cb180a10fc50342ef85c6618408280cb0ea6028404f8393134a0e141af8d6d1b02350c2a48d8485c7032c29183930ea50ab611f80a10a8615f41f683e3098e0cb412e42ab86420a3e04f828f056e14244998105024a0bbc080906105c60a2c08282b70a12082c6ed82ab239663b41028a910486039c50691051bbe1052155c105056e142449981011bb60ab408182aa85c702642a2854d0cee1752155c0e705550a3e284812501960b8c7f08fe91fce197408282b7052e041c04f878705820a3c4178c9d3052333a171d6a1046e04040828125056e142449985d715220ab414b8107013e0b8c6ee8f0b1e123c0c780865d07760dd43c38ef9051e3bb464e8ccf0b1e59cca01842511b2237442188cf11d21a1434086050f462492171c2b70a1224cc2a6812503fa1cf4171857700ba1d0c82742e3856e049408a82e30f0e5b4c82342e38072045432e8a8711aa04040828103056e24cc2a682ad052e041c10580ef0142027c1ba8787051e410c7598bc9193a0f8c65582e3107a2144a5d84c719d51e1e499854d03fa1d0e14a86088e7b04040828103056e1424499854d055a041c1ba857700be017485f904d07c6472c6ed4577822a488a284c1250aee041439e93cd0a120fb239ec1252f8e1424c18811500c6017439e8fe92f5e39da39ec11515b515de09282950a130494be381151cee142402f83e513991426bd796850aee3fa21d2c0f306890e8e4b7881711e61bec24587450d550c1637d8fa4845b273c3c38bfe8133375c731822d1cbe026475387431cb22004700873d065e39fa04cc0991cbe08b46eb83a31cfe0c144b083271cb10e8e1978098860b380404c8e5f045a398c6eb8e7f091a083c1908e588133398c02080cb045a38746f2964510322204bf3409181220264018422d9002380473a8305019608b473183a5074654cc1928e6d2b2639fc2b991c910fe23ccc19873b07320adc19096cd1c3908b67008e63045a38746f296cd2b7a53dc73f84790a1254dc738422d845a398a182ce631d4e0c14116c32f04591d0e40083048e7b1234107465780ba00ec2b4858f1d6d18fe09d81628bb3166c6224373848227c432390051d5d098e25a957e83ef282c21b41d7873e1b5cb0f41a5876e017c6364059891a0edc33e8037027608f449b9943239254ac3e481a510f21e7c09980592cd659e40e08914816315b433e80370f924724a9587430e7a21e4058887a8157123402283b70cfa04ec51892491c460ec43a1873d10f221fc10c81d7026623ccb3596792a0606049f686d710c2219442f885103ee23c41a480ab0bb2098a170c045091a1f22058c937328608640999679038259ac33e813b047a123402283b705c20dcc2ee88cf00b224542c4896280b3016405887c085c31b5c1cf8181027608f402283b710c2219442f8851121e07dc4788e9d2dba03f42c486570bb20b8431f4a8f807a00dc0228ecc922b4c7448a96dc94ff) (q (ReplayFast.packedGroup 6 0x2dc46b085ad0c16353a017c02f01f2326c04f8cd901422f0c111935f10e623243d7829707ee14ca14bcc1f26de26ac66b4265800e04c210bce13150504160188469140900be07c802b005e041410b832f0785085e709821704d209ac31a88ed0391085e709812d04ca0eac05082e30d6a1b0c36082b10a910416872802b01f200bcc878e13020a09a413083ab01425f0c04f9817042e013cb9d981f026a0b0421c946326de103c14b838d05df199485042c1858242141d690a71df621bc1968851052a3f642d480390aea47843038a7f102e52ecab4421781420414134981704d60eac04f821705de0b048538f931df6039c07080370062054c84f831107320c8439d8e411fb10bbe994837528c5085e050810504d2605c13594332eb2085c994946305a20a5c156d085214e3e4c77d909702760ab214bc38d067e4a1a10bc0cb07560284be1809f1a46039c070803102aa0b041d6829710da0e644188335042e2b5a160c3ab161a10fc5fd835b1af50a5e06583ad10da3e9c4188383132e085e14b82470581041690480cb07560284be18105013e519417983c312160a5c123821705c60eb484e886d05de348a229cd0106b62f621e9cb3b10850f0e08299270a120bca19fc3ab067e0d6c6c68918867f6434603402f878600bc0508be301f200ac709833f06b6350c373843d147e0d546b2998105fa351c2748c46867f03e404f8d610f5e02845f1822300560ebc43988c9188e5bec4d58d65067e357a1e1c0f9013e35843d780a117c6088c6b18361075e21cc46484db144235746ab810707b6602462394d91abd00be07c802f1aca0f0c1e8d6fb188d0f0e07c80a117c60d842e98d6283d317e4231402f81422f8c07c802b005e0d841ad8d631a8617042e486e7114100be01185a901f2027c6b080a117c600bc6ab85d30786358a07cc02b03d226940508bf12992353c04f8da1044a1b6c44a8d971a5218c48fc96ed2102180c46288c30b523694458920f087a35cc0508bf103020e7c04f8da1044a47e43018da5067e367c2fe86010f5a2b0455f84c71b3a3164c0d93b70686114c0e1978307a60f4422a880d03c203e40af87ca912b225432898b5079e24ac1ff833f1b3e027c6d087ad30f60f746ce8c59108626ac2e388c5087a22c49db8d72912b194404f8da11b4a180c0508bf1044a0c1c3138d9e8db707a44d294c913cd1a56301933083d31a540f443c3820e027c6b087a7087644741e783c31ab91a5604f923f0b5b35841c88cf70726311c6b283850c0625746a341e983d2353a132c10504d25b541b7992705e61a54709857d18f907a64e78d9d197e384c04f8da10f4e04145608abf0dea02845f881150b5a07a4694812d0ca2529421c83cf082245fc20783c3303609920f4c22503061b543d396ed31324f7446288c100be243c44a81e88b5b0b8c13496d52aaa1a520f4c1830daa0894c4c8e2b0f4e52acb0b86db27ba19ec2d6803703d25aba4e7c9cf197d279e81d8d18939f61ec0508bf1013e401c694929f1ae526966d1923f1ac525c659c844118c5258e11592a08dfb1bf45ae494797522eac59049339f4a1bec7d0477b9992336465f8c011699026604c877a89eb026427a44618132118213bc09904ed06c604c81b0895b026425646ed81321bb2358c0990d61249604c90ba923f026458a491781323882072c09901c9221e04c8886922b02647e2490381323aa2478c0991c91239604c8dea91af02647dc414b8132052a46ac0991bf51cce04c8732914302644f3489181322bea444c0991649219604c8ade8bbf02642ef415b8132056a430c0991c21217e04c8ace90ab02645294849813235d2421c099154920f604c8aba8e9b02643a6433f81320cfa2cec0990b390f0604c83c0905f026448b480f81322392400c099280d02e604c80b88fff026445047d7813222223e0c09911211e4e04c89468d270264349478781321f5a0a8c09902a11d4e04c87928e87026492645b1813216c2253c099094d085604c82148e7b384c94a46858386317a33fc09919990fc604c83f0856318d433f85d3013219fc2e898cd0d121a2cad480bb059a0cbc74582b118fa0e146f046819b8637246d0925b18dd19fe04c857b01760b3438784472b5263342ea95351d160ac434586890b620f94a528aa915022e3a33bc2cd014202ec8e880bb09a656a41588e8b088e028456e95fd290a19dc36683850cfe0a544fc94652f4d19fe33f89f900f2192a33fc09918fa22242e887be8ccb199428585150a2e371233bc0a10176521456e84d32b520ac42bd82950af60284afe88bf088e132456a957f1d6a103c21c97a68c0b145c10f93ef24224d122bbc0992ec62282109c0990425037614180dc8ad7088ca05454994024d6a29fcf0b03523e8a29cc0990ced144e3c4853e811b02346fc45099c2631f2231c8c3241e230442e8463268913de35c86c90ac10c5e00c83171aed118e9c993ec88bf04ecc9544598e8a271a212c79b1e8d0ee6264847286bb34841cc42afa94a2a4427b428f8c8a52947aa425d8ad64ff412841cb850a4a5a092d0e50115040e04c885482030e8446b4059847e0144506832d040a082c190815505a6001c092810703fa028408a80cb00b2308c142835102020e4c1d99695070a1e7403f825d2f523d840e594bd0382040c289935084bb) (ReplayFast.packedGroup 6 0x5340ce819711da10ac43080df07ea038c7df819a829b01cc0d2818d033e05344768286834b15ec03982030b3609040ca834b034a08dc1438285270a0dcc01586b5039508de346957f093611dc2b085ed12f906960ca857b0406166c12081a50d1a55fc24d84770ac2100c4be41a5834a08dc143c033025108de2bd870b032a064c0c6807304160a140e593850cd63f0499584d5002e014415282971c6506961a784a70b36090417985f3112206540c98073034a00c40718ffa834b0d3c253859b04820bcc2f981930066069411b82871f7d08de120859b069e129c17985f300e6082c31a41a580e6082c14286348327166c0c990970e921a5a0c9c59b00e6064c2e8827f0696067419b8033041607ec7ec9085212e0cd43c995b70852427a0c9c1a50af2064c38781cb3095064e0d28579006601cc0c988ed0556072c1a584610eda06f20d2c3eb309615f414292210556072c00b870f034a395c3ca41a580e63db4a3e8538832700cc2d3414186960cd2019c0730416166c0c9938504fe00cc995984b0546638a019c193028201cc2cd827f069606740d2804f00a615e44da85470c5a158c0198337046e3fdc7ff8fed08520f2211bc24d2a7620448768941220d06960c98141009e014c03981430b3609fc1a5819d066e090445986f50e1e13347ec9085212e429c484953b213e2a547b6894c828301cc0c681430326166c13f834b033a1cf410581fb0406090401883e5028222cc2668276828302a42b185470af615f43168efb1fb2421484c9097214e427c01c8237028212040d24193850a612a0c6c1b3031a166cb62828503423e4c0c98fd9213e543c85341938b365b140c682850326133c74f418d8b365b14142818d0326133cabf81b302533f6484b878527a5037e06f812887eb022c1fa494d8c5a2394388864a928b011c65d4043808a010c76f491b97ba2c7cc828bce8f4b1eac3d28dd292330afc7ef490ba13a434c78190d7023a433a481c0590261236e6698cb303ea32622afc2bf0abd235e50d853280cf2a5403348958af25e52436c4431b71210e3e98831a31a04ccacd9482903f0174ccd481d91ae09fa100c2010731205e3ae84a6901f5bbc658480d852e19d22afc11b0ae2589c6c588190016157a404cd2717ae0d8468b4797891a42ca3b0d0eb0df6439a2d0d1cb07c616844a24755888208b2370cbcd06c2331a363c1a91455113e137891a8533070414c844e8cdf1de4172452d8ba2187433786c70a591b6ea1588088daf188c30983d284ef217c13b46c985a24d6a361d8171a39193626e932a8c6b46a49c24607813e006c6f3418196d206045ac45fda1d60aec83c45c98072610a2e0d0af27a63f8a2d6c1a902d1169e84b8fd9214e25347c944f989f239322d1c1d11c8d15d684390af2082207c854456b817652122b3c34d0515156e40e958887ff0ffc47c4167a2be40848888fbd226a059c7924509869a168c13f8021101d13a604f801b13e100ae16e802b1401136ea31951a83631d443ae81b1110d084e109828c89730a3414a806b20e5122e3b08755094d11a67d1848921c5118e35c86c91439115622a8e4f1fb5115602380431f2910b684b90a705c23e4a1f8c1471aed0f463d9842c8787197401d83be85e30bc448143ad8e9a09fa1cdccc11c2e615a1a4c41d24b245da1a3d23b097211c20d6c647200a5d3403c4181963e06b40c088c5068e0e4c5b54347958601fa0c0c6d706be06043d487fb10a2243ca5683492dba01ec13085a905262d020d6c6d706be06043d4822516ba0e6c1d683c30ff62144487856b035a0d1c1a489e32dba017401b867d0916159c35796d7120d0f0e5ae886f30ed0eb61af963887370d7cb7d807e82db05b438788aa867f125cabf416d8b9a5c040b6431189ba46a42ec42f38af61f5c2b04263892e098a161c7332e9e0f04ad342c189de0fc2110c5732c424bdc43d853d11b5076619d851c8273168c3cb41198af61c3c2ea40f9879e4eda059c0b31936174c07c40b381f20b045f180b305e6353c1ad8d43087a35940178b7110a621cc464811904422cda08cc2c117c603e40178b71005604646a7835b1a86326c2e9844508820cfc6b08d570c1e186404c85a6823300bc5b882c117c6088407c802b0f760462059c02f16e20b045f1822101f200ac0598d4f0f76427408cc445088235846ab833f0c8a17e430786190c3a1b846b284a70e2a193462340b3805e2dc41608be304420eb4436883110de1fec435839b14d629bc3d883c31aba060c55e8311278658e49fd803719ee01f408c811b067e1f3c2fc81d902720b0c059951c8787131c07c433f81f200bc5b88445088235842ad8d56862300bc5b8808b01f2182c64d98f71ac10b0626980f8852f0f9414787e681f303e414b8d4f0f7a0b040178b7119364e6c6ab844121390a5e64d829701f21744160802f16e211046ab8645326a0f446b242c181f200bc5b882c105e6353c64d85d1188e11046ab8645326a290c6b242f381f219545358a6f005e2dc41c983851aca311c6a38ac305e6035431d42f387260e146b2899d1a8d0b0617982c117c50bce07c8d6300560d841af8d4f1936350c3de965b0e3e5c8c0fd8fac858303e414b94f31a9d0a5e6b187a901f200bc5b88c9b274a33dc6238a9301aa1a1407780f51abe4b446ab40f9805e))) (q (ReplayFast.packedGroup 6 0xddc206809f0036183c2bf824103ca06e430e84d3099e03947a687bd073606bc0914377837218844a4861d07d6027c32a82410afe0f9c26984cf330e03947a68ea30f7a11541c08129069b616442399370ae9090647e894900d615fc00e8241005606e426984cf06ee1d743a8814d1e0a0d3442442418482153c1c4827e8863553c4b743898aaa1a3c718437793f21b32195d7751eb10bfe17f838883e30ddc9f781f10d06230a17fc32b19de309c29982ff19d6027c5a98c9301aa523424e42ff865633bc613853319261e8c3ba821f0a8e180c477843f046233442db82ff1c26041c9158dbd193e032c07381f528b232e4673862707fa37cc08784308a670e441c4ccc50be60cae1958617220233ac613821f0c6a141458c936b19a210fc2998389119918d61958617220233ac613821f13660e2643a936107123312195c617220233ac613821f197207041958cdb0a2a18d4649861b16a602845e58161256118d6613832b19b6145430b8ceb0c6a2d4c91c88cd10ea0e54a4a8cc48c6b0cac66d8cb9184e02841ca8bcb20be3312195ccb90c2e33ac50b85210c6a3314a4a887310d21a5434b832b19a11a5e2908a8c8d2b309c6738b190d0a4e5406583ef082d18d665c83971926185c6758c27142e1edc04b88ef087e08c466882ff1c2627dc64f922b19ce032ca47461f888a025a30bc397013e2d4c6138c9301aa4f8c668941b0fd221c4a4a83931989127666887bd093917ce3ba92868a8f087c28b86030d2a1de49c3426584ca04b2015c02b2c29134650e98b4893b19149cd880c8937008c2454095812a4d7c3d2446f98f60d845d8442b8b7637fa214c4172bba10621fac7b306760e3a1b9c6c51e7e00f47bf42999072217414c40c58e0e1c3446a40c18182031410a434f898e0f8a158c3e705250a963738a5685471c3cc66422d845a10fc4e94287a136491483340df81be233a12cc573057a3954055907a846f1eac3d38d1c83d3257428b81e9158506969e6974d0875065e47c84370d1a1a3c5c0416992d2058404741498b1a197454f41258e1a1d7c7a64097a15a08dc4fd4053833605a402983e5215a069409290d1090e435c199870f2abe065c7f084ab012e411a092c053034a05240928b2a829308dc0d28053215a0524781819b07ca42e402f8fe115f212740d08a84846f0cb40d2c053215a05a423c819b1f364e0c246953721ad025e85c80972159014e59590d30292014a0b4c1691f360cb460d4125b1c649fc092416982923c0c0b481a92139065e2cd8241092e1a34c668b130af62fd430b8fb682d3306c11b87f302923c0c01b8197065205a409d908a832f0524781803721ae069444187db00a6065c8694237846e21fc7f08e0f215908de43f81491e0600dc19790d7034b5884856419b834a066c86790d7215a120460d41a5834a0cb47cd41a5833609640cd81491215066e867819b16560ccc7328f9a8337066c7cd90ad27a60ccc7f0419ba19e04f40a48f03006e42740d481690fe21f540cd90d31d7a42b20cdc149032f0f9411b8f02829342740a48f9b215a0fac86981a52116065c86b86fb2cf9065e0a48f9b034a422c09d83eb215a27ec02690d30b06065c00e99110342066c23c84832706433c34682b70142134c264808b1e9a559439d84d0833742b486985692519065e8568045032e066a0d2d0ad13f6069419490d6834b42b40a48f9b07d6434c022848d03350526856814921ae0ccc4fd414983720fac8698b2b0326411c84e8961064e422a029c2870b520fb411f90ad08f206947cd80530666435c243848121a2433c25a814908e213bc5448bb92116435c2d4909d12c2411c5a38a0b10be2094b8084d4834b16a41f68f03215a123424190d7219e098c84e815303490a1e8568f030076066e85682871f3615a49e98fe1213a0a2486b8329211604ec9468ebd03423c0c00e81930336411a144c6fb04410a1e856856907964f4c43f8fe111e60c9c199908b21ae19f4ac7909c84b30fac86b90ad219e120c09e8f031276427211bd5612171069684590ad0352650c19790d68337422c09d833903363c0c01b81a900ba20c4ccc419ba116066c7f08339215a4f7c0d2881083370a24869908b0336258486b419b8b520984149828d032e422c19c90ad0c3e066a0cbc583032e0a0c823909d21160ce41448479215a120c867868d046e1bd46f7851f08de12ac25a85b5217108de85690d30ad2422c19c858f1cd206968c689d103370f9c85c4197a13a0a248698283208e422c197815721ae2c5c10741939c2649ea0c6c47930c249dc17a414d8ea2205a0a5c3ed0dde55020a0c04d3279037e36887170d3e1e7c469964880e71dac158403380e605040fd88ed01be00cc105814d02960cd20a6c073028223b40c980df00660cd45bc86990251050606f803306960504142833482830d2c0c68141029a065c06f80330b3617542be8334832f01cc2cd85d104fe067426a414d8282037c0c9803300e6166c12085d30b8e4e1413f819d032a0d3c1a5833504b20a8c16982d5142a1ee47fd878b0d362a2420f414181be064c01980730b36050413f81950696166c13f9385066a15f412c8fc1099a17520a0c0df006606340398285028209a419a84c313a9050614280df006607ec101859b02821f0206fc193006601cc0fd82030482) (q (ReplayFast.packedGroup 6 0x584461920f25720bda1d9c07f076610dc21d84c51a5910eebd0905f06b63444b8b8d04876734ec03f83b31ea2233443a9877086f0e4c68e43b3898634b2185c2fd0616534c688439f949229147b382f7870a34420a9c4d31a75042e08585e9011601d41f6804b0116042c2f4807507da014c20683fd0c521604c2e82f7087607f410595c31e9e529481789d902425b8c052920707661e0426a835502a612a217bc08b021617a403a83ed2b86014c04e80930c521604a5287910f061e2c50484b88217022c21b843503fa042c3c887830c920bdc03a83412e020fb41cf8f4f0096481cb7142f7886a10dc085820b03fa08147b994a501160bdc2618485099a1db4045848f0f1e105a247c76d267e1e4425495df073e0d543e0902e890b1db4c588416873f1e2c3c18053110e0fb217bcf73011610d421b81fd0f06481c3b68205267e042c10594a5055e006c311842911f21e3cc58948530c2219cb9087c1122e0bda1a0c58111a90796c2e82b90b021bcc46a41df80f237dc740922082570e4422283970255062e28d98ce825704ac1f78b49165e087432a8f2707fa2d3c5a48b2f16aa4dec24788bc82572d240458b2f0832105406585210a362d5492d8b4e823f0ff4c8a40f98a0a03e408f851b0a3e04ac065818b21f62d020c5c12b0196325403f821f088a400464883fd03ca3dcccc38645079e0f6c64681df118a23344588875276e4fd46418c870f7a24841a085268257325403f821f03be230c466920f10ea4d149fa8c85070a321a08fc505023e47ec643411f81f2147c07c811f0a36322a08fc07f192a4fbc461920f1182217446288b103162d0410f89e913da04ac5db811f070a321438e863b29a65fd4a3882fd05fe121496384cb19060d0c646411f843e141408f412b80fe32549f788c3241e087c282812a831703e403f821f0a0a045404f872d19222a5c461920f0a36322c095c161023f4ae409540f98a0a53841c98c8f00fe087c2828c950a4603e49bd88b7111503e603f8c9501f20fbc08f8445200232445f6998707ce01e208fc3ef01f21e8c10f85050a62231c3f4818b023e52340798c89087232020c5c3ef0196141410f87a30a62233443a93f5190e10642fc852902570e1464240f98986323410f8505168203e464181df119a21d49fa812b190d03e60c586df073e1c6c10f809f19225fbc0ef884b1e463224462862b01de22c407c843a8257027c64881150e5a10bc64083a10c66164c17f87bb0e36070c11887a30dce1314646818331b64d44791869d019603bc38983eb0255164e112884b0daa130c64645758a2e3d9c06a93448aa73cbc7b4848d1eb5152687487971f41085605081f904061e3c93e41f783ee282c05e89dd042914ce1a9830f00d114b6aca813b0672210a289c13b067220c2280c7b11b6105de0bb851300a2027c33893e7134219d405187b5293e5b04716420fa1663e5485b9041041e421a0bbc6472e8e190432286430f161e0c31587910a26014404f832d0196091c00d832f2d8214b42fc841302da49fc2c084110a02297c30e8321012e1a6c22495fd1c5a53cc90381fb147a1d0c149817707ce082674889bb0a16145c3ef4177b0c201fc4b88209112605dc16284c30e7e2ebc63b8833106a22c42d794c518a514b633885138ba2308a284c03b008e3b6a27ac5fd1fd5127601d83ca8933191430344318f0214221d2c44507490a3e2e8828e87831dfc28943a98e0a15220a1c54302850dce5f5837287131ebc3d24383808e172218bc027062d072e2be81ca8273125c09c40a78416029a1bbc32d065e3e921a6c01b014226ba106cd2918fd003e007820c85f3270492e42cf8ad2574a133d8ef116508463b482108487090c17c41858ad206120c8c7b304cd05e631186ec829f06443e641458c8e0b3a0a1c54f1c7104e610584f4814f07ec48f40678eaa2c82025c1b900ce23f4198832d0036012c02985bd0eb605e4723979107ce0fac81781450286164c4558aad02720a04a52814f1346148c20680a6829f006c36b4143809606e40338179028a0cb4029902f07ce5e4447e8e470eb616f400d814f02861db43ac8763236217c4465828118ae289a0a7c3eb065a012c0dc8053070a1354b1f814f14221e043c48791160e12e20a1c04b0372019c0bc814502860cb4029902f2f2223f41a6949904660ea21a6c3991c8e0c8c19683831baa18544a38f6a80cf23f4266834d03a21264251847906460cc4196801b0096014c1f3809307d640bc1bb87910f061e2c2f2859f0d3628142b088af114e11fc03386fb26aa31da1bbc17108f20c8c198832d00363aec1c4852d06ed0e26196801b06ee621c4d0839908ae0e0a1bbc097115e229cb208066869b07440b884a300a64ddc7a740e586160d42029c053069a23f4072917907d60074c9781b909a6133c26481a105fe0ddc9d88473247604a41c0c8af0df6229a1bbce9f06ed014e70988fd22f2039400e80530372133c2648ef1156d0dde3f0923b035e3e4c84b8815213d0d3647e917901ca00740dc93030f060284a79809b099e014c2a98ab720120cd2120c58d086107961fe8bec81cb15fc072876911fa5d3c39982b907821b34267801c81cb007431089490c3a0fac04f8655048215fc0dc80e50f061914274930308aa1a3c34683e7099e0e041a6878481cb) (ReplayFast.packedGroup 6 0x23c5c9971112d106be094809709b23a140d4808e832b30940f98cb7035e33640ca8b511426283c1048ced07260792104c21b158648442ba41f3870a06bc66c81e58a2a4e620d7c1e519da309456188c3241e07cc0ca8b510452284c5078575035d07ce61281e519da290c66141f18a2e07c20f2c4cd03ca133c5e441e585fe06545a884c319c2447c1c98cc2835f0e1465b4195832a330c1c8809b032a330c11880a1003a00b41324195984a06545218cec832b5254943886b107230942858ce5032a0e5c011809b0c4e00b46678415071a496465b982515ae32720cace0519b20eac0508505217a133413a418db0923c220c1c2e3035e02940d781832d9239440c6897b05c602845bd819501aa31c20cac18d03065b240bb81951b4606bc2e8832f2ee906563d881af031a25ec0c196c90ba20b8c0508b7b045231c406a81e5048e4d642fc8670831b07cc0d78195031907ce17180a5035d079617181af014a060cb648e51035d06562e897b6831b5b240c1c2e30142187c5bd41798a8a15542f488f882cb12842bd84ad021d054e2e893cd051d053e3a984f6829b220c06a81648247053ca7f41138b1e163483140e58cba025a062c4cf077100b681d81531c260b4401684c307da0314872841101ce0384089839901ca38fc0a5819509c1039606281130732027c2a58e13024628fc072412382a6439470980c50226104c208839926d200b4266809f0f7e028406584c303ca0a444938fc911a22b64614868519d1044e872802d0ed2044a062c1531c2600b41f684c3013e0e4c0f9402d82a6384c016809f21ca0fb407080e7082203142a582b9052a1604ba789a70d920a4c52c8e0725010316016809f0bf205343c580c5081a104c4c684290e6e048c21783988247141407c8f3111b61d5c21f932e818b027c0168e13018a569c15c85f90246054c709809f005a0fb406280a109aa0f84588854b316e105c07384fc829b384c062809f005a152c15c815307da27ac0a681790822039cb7983e115f905e60a98e1301424df458884fe829b27ac709802d013e0314ad382b90bf2048ec5b80a1013e105c065818d03060bfa062c02d013e03144f594c91c2604b4016814d1c26131c16883990f1a027c15c815307da028420880e701c206344fe82a50ab2048a0a6ce13112a384c0a983ed013e00b42a582b90c5217a44d38e1302a6131c9408292818b15fc062402d82a6384c311861302f200b4c0e833b07aa0f4cbcb814c805b05e426389eb01420824016855d3166280c93287690d6508263d986130c46054c709809f07aa0f4c399859d07d905e605084d504121d643b18769004605e4400823f005a62cc75642098de2177a0f9d85d2409060e66c8c1f19ba2f0c66b87a7043251620a9c1530046060c29c878910c9060e0a981830422384c04f80230f021e2444380a12ed605e426a41838bbe054e2bc8e13013e40ecc2e85e10a96614c87280e701c214e498286c902a60cbc0c182312d2a50cc3c08a27122d060e04f903b1c2615e40a9985d0a960b44a19835c82a740ec2f0809f30ba384c2bc98530a724c1436490e501c2039c209902912560ae42a585a90bf20f940c1839926d208240f981530986081422b8a2f0de507ce05097c30196027c26a9717096e06340f986810f5e0832104c09f207640a487284130af2178449580e701c2614c29c985d260a1b241f281830f7e23520f9c0cb0142027c0f9818d005e1a04171863304121afc10c8bf0841311f401786330d7e3694a2c8d9e83e7028404f886308fa1a0462c88a90d7d060e04f854b30ba0b4405082312d2a38643c08aff144e0a044dd80971d22082463a8baf18ee0d7c21f8c4e82a7027cc29985d05a20e6455787bf09862b9a087c70f088e0462086cb390a162e5a04dc09b17ba0c2c699810d02a634f40878d2d1d4a1a9468e83851a22266c03f410f82a634f408687a9061634cc36a809b17ba0894522810f1a3a060c282851b1e5601fc69b88c511821c6c0e184e7116222dcb78937b070a34444cd895d29f616444bc4183830601fc0a98d3d0a2e42820c1c10f1a3a054c69e810d0f520c2c69986d501362f740c1835f1a0a32441c2945b1a2233e41ce807f1286145c0e088c123822174a7d82df27d907ae0fd8a3c82a710dc087c10d0f52026c5ee8225061634cc1b0987710de243c5f785a9310104360878d3d1a760e4c086410f9a7601fc086809b17ba08943d18ac30a2e2304461885d241e241417b81c10e3a534c4cd895d268a4fb44a991f10cfa1ab447591d2821b01fc0868515099a34b2086d2871a39026e2678d2d01422d9c114809b1a7a5bfc466887510a6109468e409b81420e7c6928a4700fe043469b851f07fa4dd40878a610136085420b410d899e34b4050839f1a4a2d9c220822902a6070c1858d33089614547a886d503d628d446288c1079e22c441c88b7294a12c4272810d19f207cc496866e873f01fc1cf8d3d07261b0a1cfd3ef119a21d49fa839f1a3910961cf807e87671094755430b861613245ee435b86be38f2185c07f076634f41858d1d087634141ad96fa88770ecc185971707310c2e1d98d3d00fe10ec69684c51a76250c460885d118a243c42887fb0f460c2c68294bb2dba658413085a900f60a4c648430b8616472a21dc07f076634f428b82191f16))))) (q (q (q (ReplayFast.packedGroup 6 0x295c20581051e9a111c55494d7094a05540bd8203041613fc17d87150142027c17f819522021d5c0d2870103ae244c6538ca31776325c3548c16834b201cc6d8c6682ab5f2c1f48031064a0552082c0a10d96069439584d52f96041209ac1352739069605086cb09aa12fc24d41358662027c387857b1c260f94074808b0b8606140e594332ed6038407380a1034a077425086bb082a4a0c1d4835d28665d6409a949a83bb3d3426a95a913310696bb580a109ee1b2c35c98c709aa39ac1928023316a0e4c050809f307e105494181f322e608b449e4185865e40ba074c0e9321e058e04f8165005a107a0a9cf1903523eba09ac231240e0c9402c878106aa245a08fc3312b323b8a07fc5d1270a054c00f84f0812300cc1aa406180c20e446458061183e0244009861b00c20e4c56a40618122004c22283ab1cfa2fc47fc839101fe131c08f80b328b60e4c1c28061277a186c6c28d930cca61e40e0936f119a4c7407a8db8823f0e4422287ad07562fc41d080f320ee34ac98681c1070a342a030cd0b00c234c207fc4c7072201fc2228c6b30f241dc46288c7016622c447b945b07260e146288c73276e489c1e786311222318a048c09107222d82048cb3907262e740098603070a25745bf40618e3a07049f78547270e18148fe88c1118628e451d8d010bf617fc14f885d241e241436e882929a218bc1808540802706540488dc918de004c5cc81350136035407f8da10d0a370c0308af50d82174c1fa851c812331bc39d818503490186637801317322bcc57b80610a2e08249438d91070a3682030cdc718de004c5cc81350136035410d8af51b9201841c98da10f56619c43988c910061fac0b1941b1b8636d4395811f0a0a4dd4a3081bf039a02440ee815724f9047e0098b9918de086c08f853080c337241c980611b4104d609a83911b4104d609a873b030a31ba0b1cc6f0a16058a0d2cda101ff0e4c6e48c6f00262e645798af704120e146c840619b8e300c1b08c0300262e641138dc700c221cc46496ab223e58e42268dc10a0a03fcc688dc2830b37243d1801317321984439986682c72324962411f80262e6406a96f51b22113410d8e4312ae07bc0df8dc30e6e13241fe8dc10a061b54bcf8f2a81ff53646374013834a004c0508c031b42088c63780ff1b9206541c5825303d2364207fc397002702846018da1044631bc00986a71b91004e6d0809b023e00bc395851f28c25254435883902c636d4c128d91002603fa0b1c0230c4d047e6d08dc32f3231ba07fc02f05ba03fc16b878c81ff1a846d0401381fe384c0b19785002503fe0c281a51b421a840d28da1005e047c6da80ff26d231bc6c89495053221aa0d2c231005a384c1328185a07634b2009c1a51b4231bc0508c03258a004c4608dc932aa21740c241a598de63446da802f072637241c88385013620fc6c84163805a384c63781630a2e08c46e4839504ca026a0b1cc6f0a2e3724009cda10142300c2638dc706c2058c6d087b1043a12ac00993fb075e58e46e1886b0a0a20e4c688db5089a00bcc1283971a5906160d08b0d23965c5c17e94d31b21058e1c68d90826b0e5c6e44125b10e4ee4bd14123965e145c5aa40d98c0614fa053c7290e4e29b4556406f80e209e403781a480d729a420a402b80ee1ef433a939b25e61684bd14005842a1fdc002848d008a18fc06c90950422058c09a8011090611e4106881b005642341f58053008a55fc80582630956135c847988300d6252415b80a70246414c82c90550bb60612091c569056e014cca0887910fa1f0c47491ed21e643dc8eb90f0814f43e482b90f522061fe4c4e406b808a4f7c35e8fcb1fde0ba48f6402b87d604d4015868d2afe402c05384b700d6048c7f995a521fd048e27684ef003a06ec42a82f109ba150c092406b8992064a015c06b07d643f4ad28ff11292160c0c9804d13f2048c0158a14842b1fdc00280450c7e0364241908d0fb6206c02287f70c7e083400284790906058c0068135042203642469095211e1a34abf8275096e08540b282a30caa1d4c1a6842a84eb402cabf84c70b06147c7a64215a7be0a4206cc3250fee001406c848d1fd6206c9ef40d98fee00140ab923b042a084402287f702c6004400284790fca1f6c23996b1096a036493f827505920b7c2b784d7091a01140ab84eb20f24334c55953c85bf055c9b2427588f211cc255848d18463c34861955913fd03660ab8553091a011479080d8842b08443fb8005042a11e423984c9003908560ab923a842301143fb8163001a0014246863f1036055c9ef821104ea425491d848d08f211cc25584b5064225dc8188215202509d6197881b27be09d43fb8e93000909d6108881b27be01143fb8163026a003400284790c7e55fc13184ab064a3fd413a8fee852301140438ee91dca15a4abf82630956085477042758ad208562c683d90f8621e4ca0421190364f7c02287f702c604d400680050906123423c820d0c7e1f6c04383eb04223c3410a83291e21085614285d30b9655fca9a84c92b5e0e4c19488631e1d08462e185d30b963bac7738ee51dba37bc80598c72ddd0836244800483e72ea4c5041af9a4a030c5c9879f26b2179a045c5d1005a022c00d85d30af60cc43b4832f133e0ae4ad384cf1e9a0f941f583ff08f217440d741e58186) (q (ReplayFast.packedGroup 6 0x4920d5c01b00ce28dc65e8271100a1352015ce51065e0c8430e802b0c420e6404f823304aa05dc2e88293134264bc307861900360fb42d28077033615840e784570d361df417582a70f0d00ae72885d105260c8401583ec826b10cc200840d013e006ca1a83db0c1e186403c85a50ac201dc30e81ab03f60d2c0eb8df72cb624c442c81bd026a3ca456c8baf06c231da0ebc60f0c32027c00d80790b4a158403b831b04aa0a520d5c60f0c32027c00d80790b4a1584310880f19621a3c18c84a913c20c9c14a893e81330f9404f801b0ac202641a7419b882e14141f2860f0c32027c00d80790b4a01dc01284c307c627f40a58d95317100963078619013e006c03c85a50ac201dc26a84bd03ae13541ed83e5162201e43078619013e40940d582693252066c0338bbd212e427c4738481004a1e120d5c079146e55020c4c3e50c4210440bb81890356135425e82950c1e186404f801b00f216942b0807703af11b4187827e835705dc1f280790986081a0c4c3e500f201dc2d297a70b72219cc5c417f82fe1f0c43c88d9246e4304a8590e682ff05fc91b887b0f8a0624826950b20850626b0d9693217d05fe860961b209d0236269808d212e0cb40c4408d915642cc854858d012e1bd415a8fdb0b66236447087c30fb2023477e829500be4dc401c819508860212046c6f5216642a42c6817f1f2a3f6c04b808d009642d424f8f5b17a20adc5558e76811b0074aea90b30dea0ad4854858d0b66238c40d817f1f2a3f6c0468f5b04a2589c85a82d11c350236070808c83133e541f684d303ae384c00d801d098e13340ab81ab056e062485490b304c20c7400e809703ba076485a41dd8cba156c0098339210e11cc194923a83b3095c854801b012e0764165862920d217a475090aa835742cc1f684d303ae098418e8e130036007404b818904ae5f7c692809b1b5a197421a81ab216a17a441e41d789a60fb437a90b3215241042c6819302fd06262e7818882ff055c22a93ff1fb505f60be817f0f9507563c084b711c906c67d18ed12f5e3e520d6c6b7057106968fd8cbe831f439c785904f0cae42d2031c0632f8e39dc32b9830830b1ebc9ac41678f5e08dc68f4165852a0bfa0a9c5990b2e2194c2e414f8b72168a08fc0ad28860a7a08cd4332412245a087ce13051502460488352820b0f9415740eb8e56634a074cb4d08823322039d8471ef9015e19880568017002c06d40578af603a400d805707ca01cc07586bb0d72022c293832f0e1e15ec074801b00ae0f9403980eb0d761a2434794a50b860414087801502320a04760836282330cbc1f5828b00ad043e35d95c30036252c0cb80ed081e0adc1c898a10736060a075c3ff08d501ce08783eb00ae01cc045850d04a60b6c07580e3072e0cc408c85d107ca03a400d870f0af616a43df814f0942133c35d841508d6100c44886cf023e2e4c2f3894f011d047e1988f491fa62ebc08f8152829f1b340ee888924fa063c13594ec82330e44087c07300ae022c2e880e900361c3c34e810f0232128426786bb083e10542358403017a053c7a4893d1a71053e69280c303ca272c3018c748233015c03981050ba2022c07480971a4a1134198832f1cee56644ad410f8726043a05ec0bd3161043e2d4869d0e1e03a402b85d1012e2e4c2f38969043a56cc1b0808f099e4b0c2264073821e015c1f5808b0232106425080728233043c02b85c30ba21c3c2bd92832c06147c0c2967f0fae1efc1c88e0c821f041402b83e501160462082c57b0e1e3d341cb81048087010c7bf41058d1a125c387857b1e9a015c074801b020a22fc80598c708d5041624b857b0e1e3d343468057011603a400d810530c612dc20c841f0ebe2244235410580ae022c28f841e80af03a400d870f0af604141f280571e9a125c0d8810f055e1f440a784150a3e22fc805414f820a1c3c2bd80571e9a2b84087c0570e1e15ec1cb8f4c80af0f94082805702ca043c08cc415083e0b341578aa8821f1c3cc7980e9003606c43cc807480af03a400d870f0b76015c0d887990bc219ac30782f280af0cbc08786bb0b7603a400d855507d61a3c0d682f30f6a1a2403c85d912e60a5c1f281050e1e015c84b8135012e09b433b84d51d82019a02bd599021e1aec2dd80e9003615541f5868f035a0bcc3da868900f217644b984dd052e0f94082870f0af61a742d4814f066e09fcc46801500ae07740d08677083e109c282885f0232059c09a8fd7250e110419e89631b35059e77d9003177a27120a7c3eb0d1e3f5c7f18fe90a12627c9499236826b2c74b5c8f8c82333ff40b38f81203615bc08f8814821f16ec082857b09d24a0c20a84a117ea19ca082c119020a0fac387857b0d9a3a8c087868b0d1216c409a411981d2006c38781b1029e16644ed8118829f03a400d81a50b76053a0d2c70f0af65d04245416390be05bc0ea41058d76041209ac54f00f206b409a410581d2006c387810503621e643a79916820b128423c80e900361c3c2bd86cb099e0c9419781630856099c630880718ce041428b89cb2d35058e3878325094210541f5854d31e617b409a807882ab03d422089a8826b276c1884105832a319c09585171e9103a6074809f07ca384c387857b0d3a16a409a98ef02ca0464ba0864b252e63cc0b1802d09a210542cc80e701c2) (ReplayFast.packedGroup 6 0x384c04b80a107da0f6c1ef806309aa0bfc0c58127124e04949b98a090f021e24b458bbf13621b82031ce13020e0fb41ef83dd005a04c437a80e101ce027c0ca903b012e384c08a81e3031e018c70441e384fa09fc71f94630dce0c5a031c1fb0dea40ec70980a1022a078c80789010046018a108d2cd2e3907d66148c1503ea30620fcc02d012e384c08a81f90cba3c5482d96b72215083670981150419081e09f8398834b2b540d240658672019478e4203819206520eec09f0036005c527413f872e04fa0a5c1c31b1d04fe04f95fd027e17440a598c512fd052e1f5813faece005c3da809f0036293c8f28a4b0ce502c611980b8814f0e8441c88ad0cb216d44e88773298a208c3e7813f0f9502268598961208101c67c48fa112c23e4202cd097214642941e18efa80470164197873b065a0c840118f93210a429c33e82e1212d008e01680711c2604b419782d300b20e4c19683210162029c05081150046249c94d8191081e052c0ee818e804700b40388e13025a0cbc169805907260cb4190802301620e3404b80a1013e08fc12b82930112518c11b822c8163384c058812c814f00b4709812d00b20b4c1978071065a0c841c680a701630aac058821103ba3e8c849853f328642d20eec2111c2615b40ee8f951f12086c76841dd9c2604540ee8efd208214b484341dd842215b4709821d0436089a053ce13025a029c90b823f05260ab401183931c2604b404b80a1013e0224a3184c70459022604b80a1013e5504a9f98b5011208b2053ce13025a0e4c04b80a10a8a15f412b8e8b15ae3a1c05386e5124d029e1be81dc8113029c1e885f707a901c602c802d1c2604b4bac832f05a60c840118e8323960d4494782ab081e24acb7440599c2604b40168203040e0cbc16980591c265d641cc8367065a0c8410a81312866045411f822f00e2095c04482412d0e113c7d699131b7a16841f640899f463c2c84990eb0a7e04ecc9d97510111090604b8e130142027c7b8823710c62ea44e9818d22de19743018fa121d22b1401b92c32a4d08de70983ed099a131caa0814b05ba103cc30802e80e3384cbac80a1013e065403898ed26e60bfc3b086030dc101c604b80a1013e3a1c0388466845f384cbac80a1013e04541498351158e2404b61929b0c06063a10ace130556084410a8573043a086c76882279cf23be210ecf891cf240f210dc11500ba18f483f9578842b384c08a90871dfa41047ca813b32765d44aca42119c2643ac78690510c7a42da103c321040d0836886911920ba642478b4207805a0cbc19680b19f2642941be8e13214e421477d80b1212d080e0168e130462240c87241f9a21a384c08a8f172d6e41720f9c57d2ebd07be7098a3f06a107ae9b98c95087a240206fc5fb01bd07a632e993683cb1bd422a808d2b323f9c7638fdc83bb425c851903f214a197453941d98352388a0ebc017221a3a640bb98388357424c7ab82bd20c9066e3da838e8313005c9d14183802e4e8c00e416b891a02c20a9c01b2bfa2bf20a0ccb5083104d600b91e6824b20845d240dd87d6032600b8670809700b40254099802e160416a95da80d31e6400b846b0af2054c2ea4055906e17ac6fe403fab820924c7f803f1ef500ae12a8a26804f04ec91885370761009602983ec802f18843078619013e006c01285d10cd219ac3f385bb0856015c17c8693004e005c7188dbb15660cd4397885e802f18643078621004a19a433587e70b76027c00d842b0ba20be401387ff0d26015c0888335002e19fc18f801f1566474439790d90eb5005e30c860f0c4200942e8866907d619ac3f385bb05f2027c00d842b0d26015c0138017066a1e241e084dd02d646a4a4483f113ae278200bc09f0036005400b867f08da51f471440278d26174404f801b24424af400b8b03063e51f432640258c42183c30c809f003626840128177004e45e40ef825f00f20fb46bc801523021694656856103360c3c09a40278c4200940bb861d013e006c01384cf09a61324a7997fd014a0fb494080770056052c206840107fa19947948a41065e0154c30818280ab2c245cd402b8c1e18642874027804a64bc310861900560f9c0a08533004d00ae307861900f20fb42d28077013200aa013c621004a05dcc978619013e006c32a83e701ba012c0a08069045e009c3de93e7240e0e140fc81fd065e0c84bbe8a5d1432075c5d08f4f01921034c30820f00aa3d945508f5c80ab376455099372085009e04f865514ba075c4a38770804b04948128055024a64bc310805300f237dc2d280772302009426497a7036e4ec490e893f06fe518a012c60f0c32027c00d812500a601e42d28561134237dc6bc8647230201dc0c48055325e18840cd8027002e00941598319026b412409a85a0804b014c0c480790c3a4ca45538ad50049009e1f88027018e2c2a02ac1251342183c30c809f003606ac0ec805300f237dc02a85a500ee46043238d790ac20c6c013849916165e9c063819a83b306ac092818982da014c0c441aba04a049604f865507da012c04b8125081a10441b981ab1f2a3e5c5508fa083af42648518aa1212d06ae81a81ab1542438453b8fe683570ad485982411fb50496cc383ed00a60a340528093013e012cc9786210c1e187430c801b045e0494c25809f035504963de920703d6))) (q (ReplayFast.packedGroup 6 0x1c81b40bd800e02f2074c00701d105e600d817880c3001c03043d1800e3fe20d7c007035d01ae00d806a8247001c0914067800e019a0a7c007029d0436003810c83ef006c0fb43c3803613da085c007021504ae003812a832f006c0cb43c1803610aa1dcc01b07fd0ece00d86968763001c48d43af800e1bf21d5c0070ad50ea60038e46873f001c6fa439b800e1dea1bfc01b08c50de600d83b286eb006c2354055803601520e8c00703a10b6600382d886c7001c4cf435d803629021aac00709c5076e00381da86a3001c5bb434f800e179a1a6c01b1add0d2e00d8dfc867b001c3b340bf800e02fa19dc00720650c9e00389b6811f001c047431f8036216218ec007117d0c6e00d879a8633001c7c64317800e3072189c01b0e610c460038a248617001c22d4301800e57f217dc0071639030e00380c285f3001c57842f7800e2ada179c00712d10bc600389e485d3001c22642e380363dd2170c01b08ad0b7e00d8ffa85af006c62b42d5800e3d4a168c00731610b260038adc856b001c79342b38036277a156c0072d810a9600d8a988547001c692429f803629c214cc01b14cd0a4600d98ac8517006c52d42818036289a13ac007293909c6003948484df001c8e84269800e2e4a076c00701d908ce003823284cf001c5944265800e2db2128c00712b109260038954848b001c5a04241800e2d0a11fc007169108de0038b608463001c5b5422f800e2c7a116c00716b9089e0038b68844b001c5ad421d800e2e1210dc01b0ac1085e0038b328423001c5ab420d800e2dd20fcc00716dd07ce0038b5e83df001c5c341e3800e2cb20c7c007172105460038b4c8287001c5ce4131800e2e5a096c007171104660038b7e822b001c5c6410f800e2d92083c00716e504060038b6281cf001c5aa40e1800e2cd206bc007167902860038b1a813f001c5d14031800e2c8a017c007167d00b60038b9e8047001c5c5401b800e006a008cf8f1efa3e8c15d8d2e800f001c709976b1c2604b408080a1022a00440188097013e08b40118007005e00b481294a4805b004404f8097022a04040508031045a40ec00385cb005a041c0a18e131b7a03841bc831301ad0386008809f012e045408080a1006208b400381070286008c70989d9051500c608090e501c2039c08c86f10046001c70980a1052a043c2b3826f0062015c57584d48233001c709941f147e0d541868994822b008c0038e1304625a54096976b02321e040738ab48203001c0118a4c81af50cc398402d820e0eca008c02d002100beb9f80068023001c008984b050a425c709903f214a18f477d40119c26001c0118294800f40ec00381f32076001c1f28011055e035c02b802d0e6a00bc080401181ae001c02b802d0e6a0f9401780110203384c0968097022a39dc4e697c7139614241e4805f081e21e4be688851fa20366ac38fde8023001c01680d71c2609941188011031e171c81d87110e125d6409680970142027c31b853900c65d1cb3f8e2508cd004681d8e13000e015c09680d7005a1cd41f2802f012e027c08a90a1212e42947ec8efb214e45cc84c850907924b8431b8879207e04ccb3f853931e6103c745909b06ce0dd42ed84232ff64214008993a81af628481d800700ae028406b937312021c2426685c70b7e5d24450903b1c26028465e875b2f225e4c1f840d78462001c06b859b0c11035e118903b1c26001c1f280570142035c19a824529925a6c4b597bd0b6e085c01840d7a076001c050809f06465324c7781ef2d35018e74585ef1d1d00be017903b012e018c04f975680c7001c1f2802d0a0a015cc5a8e89020e40ecc048d38805f00b48728505005e384c1328231014240ec0038057184650cc04f8195022a0f9439a98b5055e1e2c7448e772f8e45cc5578ac7113e036477b402f9c26099411880a12076001c02b8c230a0a025c04f80e7082a00bcacb976f30960fdc266818e805f141417a85c115522f94453867b1cee142401440079c2604b407080e70196027c0ca8e130142001c905806307da0f3c1ed93cd005e11e426a82a501ae1eb411281011842305c9db88ad11820e4c56a852e82031eb428a821081af2e945e28bbb0f5a1b8c94e402f9c26001c9058063020e0fb49e683df07b60f3c118802d01c2039c04f8195014200bc4c58bc3174a2f14018818b0f5a035c5e38bbb0dc626aa017ce13000e482c031810707da4f341ef83db079e08c401680e101ce027c0ca80a10f5a00bc60f89b91842133401882ff01ae319c0fc820d0ada12ca017c0631c2640ec1f683db079e00b404f81950f5a00bc266818b02620bfc6468c8f2de250a44d5402f813e06543d68e13000e482c031810707da4f341ef83db079e08c407080e70196028401784d514063354152803119520544a5e93b70dbe335c45a810107fa2984cca41319c26001c03183ed07b60f3c016809f032a13340c582ff07261eb409888c5118622c448296f119c64d5c66f4131928626ac6744063805a001c1188e132076025c04f82652ead001e016809f2076384c04b80632eae001c0f18130842b11e40b086b11f25078e04b809f00c600b407381951c2602840fd818d024e119c0c784cd31da0fdcc0f8e8d0a7e06a432e8fa0831f027c0ca809701420bfc21f85251781018e01680e101ce032c04f81952076) (q (ReplayFast.packedGroup 6 0x34c067929f118201f405340bf815e005c05f834f012d02fe0578019099e026400b80bf012e03b61348361011d02fe04c8017071202bc00c84cf2f861efc3cc84790bf2425cbed83b72b3221bc7ec890f0b020b2c1a0862920ce1b3c2eb8097047609a406181af13121bfc38188790d4641f205ac0af00ce006426797c30f32005c2fc809b054633d2057c0190036005c04c87bf0f320ae4c2e810b07b602bc05a858104aa0d04314837906360d343798409040a0c346ef80ed082d02d600b810b204a006a057c017021602643df801b0f321e441a0902480cf005c04c87bf00361e640338651015d019e00b80990032006c2678799057202d4a2480bf0af2022c4f78a7b04d60a14084831f0b4e019c04b40bf80361e6400c8099016a512400b87bf0572617405f99b7068102fe00d87990032026405a9449002e1efc15c985d017e66dc41740bf80360a54049809d0f32006405a9449099e005c1b182e1046602fc4b384c302b502fe0b896e2816b005cc2e85eb2c5a0b2c1b180752f2a0a3404982ed017e0e6410082a7063d02be00b82b902160f6c99494630e720dec4784099899a0062012cf391fce3f6c5c18fdc80371e6400d8017003206b42bf8479004a61741488099015e104c25284cf092e014c0948eb5056613643638e84815f005cc2e82e2813349fc171402580361b2c00c401b8032009400b84cd0c9663cc00d40258f3202bc00c84cd002e133c190927f0b0217e40ca82ff0656025c01282b507ba0264331876d081a2bb41bc8439040a0c4c28280f9064e03540fa4099a4fe0bfc19583211f7602640de873b072607ac1c9812501aa0bea057c01908f2133417f806d8702072200cc0970f32040408c8017003215e41f283eb08c240a403a962d021609a42eb81db216e497c8618f0d219a41e405780b51d423da4bfd905105563faa00cc0ef0f32040408c8017057217e40368025021e0f6c00c862d05ea10340ca85232776111419340198f3204040368025021e0f6c0778119002e0ae491d847324ca0064bb98334821f01b400b82b480db03bc080801700da1604bca90250096029408581691d0901b607787990202046400b86292c5a043c2f4829307ce012c0858e912476030c03686a504d2131c0468473091a01c2087c0ef0f32040408c80172c5a043c151813107da012c1419861082629d4742413181de1e640808119204a2d1c6be410f8f32005c080974f2c5a18a4077811930ba042c1ed83df0366102499483e7204a07f410589d9021e1354c7684730c7103be00b809701de0bda087c35d234503be080810f012e005c009844502860ba43cc81312c5a4ca405981b301de0f941f3829304c20b9c42088c915860be2098c10f012e0f941f380172f2a0bda087c101021e025a08cc0170afe0b0a087c01705d2042e085817906c504063b68799002e04041c9810f012e0bcc08c844501c204c41e9928682630ff49ba98d12b8a073419f81d282331db400b8c5d0ed2005c06b986103a6053c02584c7099211bc925410f8202005c17c809682030e4c3cc818f012e053c20880cb0eda040408780170bf2004c1748445036e10e434280b3026207b49b58118831f0e4c2fc821f002e04040f7801323f21db430f812d031e4a1c20b83fd021907be10f876d002e17e428a92c31ec603541c981150f5a47e494e81ef11821da445b841705ea0fbc1fe84490ffa008a080c799052e08dc00b809b0f5a01fc94e88c1116e17e410f91f903e61db40808417029e043e3b49860820314541f783fd021e4a143fe81010892131c26483db1d82001a14bc799002e187c04d41d385ea6184af1814f286906de222812c8367005c314974f1c89067652e8e1b078e4f4c43c8fdf108a3f42060c0c1314a0b4414a409f802e17e4178809e83331944bd1417380ae0a520b7c3e72949058e1c18fa08243529415a4111860a3e4a019c3a101e6202a007c3eb00f217442dd84c90222003c00b827b12e600cc26183e513b6130411983ad09f2148c177400f87d601e426183e5002e17142dd804f2396048476096ef0d320a6432086730f7a100c0078415017e08cc160411187d601e402b83e5002e008426485c50b761744263804f0222472c09086f11d820674b7782990d32190433987bd001e058c16687d082c73a0c65e4111812e005c13d897300cd0306c528270809f04440644021818200842e883eb02de01e2010c163018217441f580790b761734027814f02e61e043c1802104fa09fcaa683f080430adc19685d100420e1c0278fc106465b3a0b9c5d107d601e42dd91e704f64e140cc97210e3e0f020b1c5cd018217441f5807902c60e440e885d107d601e4060816f8b9a0d640b1c4d50646472c3ad93268183133c2e881bf07d601e42cd816f02e627cc42f81d310be06dc0d98419083e0304279816283a7074c1c69948837f174414b85d1036e0fac03c859b029e171426783bd0f061e043ce94f3056e038c196804f0196134c04b816f06ba0f643a6836b037e6284074996b1bd10f662e883eb00f20c8c2ec43bda3ce09ec336871f0435011e02080471e850d2615b834887070ef404b4043928a0e0c021418188aa3f6c6839068800f001c0c040b1800e02c2034c007315d006e00d80688057006c0154153800e054a1eac00712d905a6003816887a7) (ReplayFast.packedGroup 6 0x10642dd85c5009e024409a932b0fa24a0c836806f061e007a037c017002a013c007802107d6219c048932b0fa2015c037809703122a740744091817e015c01087e700de003c04b804f03121764062923b01d101e6a79800e80df133c007401f8b9a025c02781890632110426f400f802a005c0078419009e3854b018189003e025c2e6811f083e22ec03c805708f20fac25187e7092a3e4c0488a8f0b0a3ddc0eb8321257a0e641e3833706ce21e40998e9b2cf20964877400f803e062402b85cd0b76005400b87e707ca106420f8233001e101c1c6806f1039007e1c985cd001e005c00a818900f2107c05a87bd00ae17141f584a30fce12540ef8335003e03fc3758385019e13a425340798722005c00a8419009e037403c8e152c06107c15b818309421e5203cc5cd0312003c3da81dd282e007400b8015083e10640c480790eee4f3420340dd8b9a025c0278189023d01be00b819a803f00540c4801704f609e4037854d003e38ca057d37306ad005606e816d0029024603f83d52df60eba00ac015099e02ba00ac0af00f2032400a8091009e062404b8391023f0bec22086d88123166c09f818902ee07441808057270a09fc05a8cbc802b005c85290970ade3bec06480af08f2062432a85c5093a21f4474801502ee486415b8990802b01e40c480c90b36425c77d80af08f2005c852856f093a220c40d8125012209f400a8fd9002e570416a9172812304fc00b86472a9a09cc05f80b50122047cc5082b7113a45ca092c0790b36062492e9327028a005416a411f80a22822057c13f015e0324007c00f09a902be09f8189023e049493e8079279a032402b8097015e02fc14785d90252103c29180c50a0504a60c4986101d1049608f81890646032403c80bf0bb1047ea79813f109a4cac33b811f059a05dc0f38206823f005c0df80c882330974891411590be08cc13b410fa006043c545853b03fd043e0208e7a821b1974085c2950405042698e87cf231e05f4411410180ba03c62ee80ad006a021cccd87d3104e233c18182a081c3145c91c88c3120a483c460885d119a11143d1839d29de534c0e093450e3a47f4066874b0cfa1f1c01987cf01e2047a02ace61139212348414023812e0e4c2698397099a00640b6805501360cf40808505088a008a02ac39309a6133400c8055021204042828023250e0452011d7c300321b043d987ad250e14bc0708031071e230c0b08023241e601a084c0190d821ecc0969287071e043202ac4cd00aa111400940558726006408085050212111402a410980321334263810109a61b0406a81090e12171c2e9810b2476154c23988b9307d042e1cb838d065a5e44137824322ed042606a86c100321334263839709a60424196979104de1852084d23b0d825c043d9838f1229040636087b30ede0a2c0c840f58caa059a077c0172b4d008600b802081a71e440ea40998a8a0262067c7910861030e0fd8138817f005c4ed40b5802e25ca057c017309902ae00c8526814f15b405540a380322c3a04fc05f29c502662aa83b88117123444d407d888a66441a240678472207a030c50b0c3501569438c5c8097018468c402b9d961634580401b888a664a00cc02b00ce1cec00d801908f21e64311861300aa40bc3b187590be2086c33c804b07d6473403e8509078e21fc47993d30d5e3faa03ed1cd1fb642dc77e86af2a0a1832025c2950096115403688a70f9208d47ed4055802e022c0d682128057025c19687990032006c03386cb048e1cec00b84cf0ec61db43ac84c30952112401580cb0822028c18e82d1060201440a982ad07260c8405884772f8608cc0bd819f0cf21a442bb835303ee0a140c983cf013210b400c847900fa015204cc0990f32005c2fc8275058a20cc45884af1b5206146e6407d8032133cbe1806701321db4254844909861e642fc87a9126606a41b48e27058a4d6437c883326422fca02acefd1e1a3d2c784402b8032006c04c80670d96005c267876d0eb21d8c2c0841700fa0e4c12a8321037a0cec1b782d700aa00ac200892480fb019c30980990032006c3658017099e1db4254837503961a643488353037a0e4c19d4067803600643cc80170572130c033807d0b02095431498530bd2105c0e8831d02a611dc19784a880fb019c00c801b002e025c3cc807d05e6030c23c872280eb3a140d484d880cf025c04c80170f32006400d807d04d211e425080670bd60b2c03a806c80cf006400d84cf002e1e6420684130946025c03e83d10546030c23c85f900ce0c1c0ce406780ce026400c801b099e005c3cc8385081a104c282809700fa023c1e880c304d217e4053809f07ca4af4748835f025e0d4204fc01b00321e642678067012e01f42098099002e12842c086290bae0e14179808f018609a415184790656035404f89b1212e428c83390a7076e262488d85ab04761a7c98840a7864209542c082df1d06015425d828503260fb203ec0170572617408583e5204a0ac42c082cb04aa5d3c1bc831b26520d3406089d9040a0c346ef841680cf006426180af0032006c267801701321efc3cc82b930ba019c04b80ed212e56647ec858105960d0419098530de6113c0e74067817e02d405780670032006c26797c30132005c6cc8daf1aa20d3c08a8bf7159a2b446d3850111ae03d4a438155112e)))) (q (q (ReplayFast.packedGroup 6 0xb4405e80eb08e203b4c3090df1f4a101485b90cd212a1a1c001845c81db004415b831d016e006403183a901a60b440758471017a0c8400f98610026180439d8f2d0d5e23fc48388a311020f1485890ab1f2a25d485740d3803e1154c1789cb09ea00a433c867b24ca030205bc063056e00441d49861063a006400f84ab01a603b422a982f139613d41e6802910f214f433c867b0f86030405b847501d609c2076c06300320adc07640d380c6006415b80d301db02f420a40d380c60adc00883a90032007c22a982f139613d4014867b096a03067f182bb20e102debe39511139902c61c683488023130c15b8019071a004492c92248023006491280630d960adc0588301029e12a418e801900d611e405e80112f8e45cc19a80970352577c047945f130d02c600c88ba80c7141415b80970a42147c06080cb063a0ea420780b7011e3dcc21c806302da0b44204839307860d1c05840b781820adc29083a9063a032c28f80970a0a006400f806305a202dc1c9838d0162034cc52837f068e056c00981b70cbe0472069c233028a054c0b38215004603b2031c0c1056e14841d4831d012e006400f8109028a05a47be82bb0ed61d941c68f8f2476034c03141098182032c28f8521012e141400c801f0212056c009865f07260e340db811db04e052c652410981820adc29083a90032042400f873b056e1dac1c6973709b6060424684f48213007c15b8f7d05760e3426d8f8e820303b40b340c1818200643b58765065a0adc1c6832101e2136c0a040f19cae272484181ab1cf23982060c521012e141400c82b722ee0304047838d09b5030600c9177012e0adc1c9838d09b605140a98167126a008c09640bfa9a64ae417e8b7c80ef0404173406f888a1eb4c9188c711ee1fa4460885d107223340e1850b04520e8431980f300660b9c92083a5053a53f4af6805b0b1e02b40688565021203c2012c0cb1c5e009202cc0bf0025012e00b80010529005e00c801f012e00040c2865d00de3f9a000c019003e0cb4169804b012e005c0c283ed00ee062400090971dfa3e540d4832f216e1bec08e8ef3215e238c5a3885b06ca0cdc0cc80c08003007c00b818907da0cb404b80011df639747c98b9500b2588c54f887910f6162c2c481330f8a14d43cf8191214e1bfc194890d210a41ac4694191865a3e4c0b58321210900062b2832d065e0644b11803b10f2220c43d8a9f077e04cc3fb87c50a7a162c2c485350f3e1bec08881a9092220540028001001a437c28c974308f212d4239830883233b4478680450df612341104189865a3c2485990a31f4215bc0d48491001a388c19790e8802f007c19682d3012e049c0c681630cba06a4859856f0922003402f8e23217e43a440a801721b5012e04b8293030a012c0c4927f17aa0cb400f8127031a058c32e81a9216641342a494de83130a4c0c280970032007c32e90b30ade0622025c293030a025c169804b0cba1e6400f404b856e061485987990095063e29d8a9e83133c247b286532099012e00f856f012e19740c68f65137a24e443b400f801e012a076c00f01d90486007812082d3003c0b44013801e004a0c2c00f0329026e007809a812b003c04a4183801e0ec20bec00f073505e600781ca82ef003c63a4171801e0b620b6c00f06a9059e007834e82c3003c19e408f801e023a0adc00f05f1055600782f682a7003c1794147801e192a0a2c00f05d104fe00782b48273003c4e94135801e0a8a098c00f31e504be0078274825b003c1344129801e099a092c00f1aa1035e00780d6823f003c5d84115801e352a07fc00f189103a60078c0881bb003c53e40d9801e29e2067c00f182103260078d68817f21b40a140b58cba007a048c0c7028d01e625182db12460e44a5982eb022900e61968079029e01e400c801f012e0f9402b82b7059a00e476d8feb1fb63f747e8803b246e177443c96a9110a1d147f2840f01b101e600c801f012e0f940278edb1fb63ce47ee811b2f9100e615b8bf9003e15c415b80390496204c3e283e7012e54ec854958907d642ca037c097048e042c32e90c6809f00e4027806f17f2003c1238057052a065400f80970abe0632037c00f003e091c7b480571eca0a540728194809f013c1238057007245d2027c097048e007c08694b88073007cacc804f21621d1477e80390ada341c834839f083d013e00f95991dfa013c7ad8efd0abe025a027c039003e15b42078097029e42ac15b85db049a3f1c408865d110a42cc1cf9069248a108c4df4021855e580a00ac32d0029007e00a832d1db1005e18e8262802b007c7d180171e1642940d48037216a005444187db010e00340ec832f21d5007e8528fe9003e439c7d1896f0042206200fc0171e163e8c0d4805721d6539402f83e52181005e00b8fa3014a0fac26990a521ce0bfc3b08015003e220c7f4881b12dd007e85a800f1f4602941949093027601342c181a11d7211e4234848321ba0f9c264868d012e55940cb82b4802f007476c90b51f460fac8738e5b002e43ac14190a5209e0f9c860801f104600864408014803f01941949092802f4724441887b10361f1400b801d13863fa414190a512ca413a00bc1a13286424c40a80c521b9005685a8fa3008a4724875805721ce396c1e4400f8192003c01083eb10ce015c03c8017002a) (q (ReplayFast.packedGroup 6 0xac16a8049009500ae0158057056e00640008e770022007c014803709060304061804b04e206ec05c4037899e000400c802b00ae60c401b801e8057133c0008019005660c4008801f005239dc27a848d006f0394009402b8032000427a80110032007c01480011cee472444187db00320044000845503420fac1f297c72ac22732014c00100e5004615b85b9003206e401c8001037226d4012801f2972059437d833122e90006196832f00020adc72e8f93214e0df484b8573076e01148e4887910fe04cc44288f30022032c02880690642421411e99430cfa04ec49b9679114a1f1c10c81c1017a0b2484d9067050e178c1fd80fd0a221b6a008c001212e3d641978001214e3e4c72e8321210a006400f82bd014d00160098603138d000600c82b7003e004419780012a3e025c00281bb036a02e4168400580f60c840c98005005601c42468029008a047a015c377008a035a014ce7900e1001685b8089210d000600088df000200441978321003e0adc00681a90076001420782d1012e3e64054923710f2012c0ba83e51f2d00360b68ed0800b06a401d8fa51f221fb47cf400180220c841978029003e001485b90871dfa15b401b800130c21164858400180220c8401480051dfa00dc843813b056e103c16890ab01520eec033904105560002002c01106420cbc014801f00020adc022856f0792220c00282d101520edc155800d091a0574786806720a100a61978051003e0adc7688f951f4a3e4401d83b70ade08f433e80291f3e103c16a830105a2025c7678f99015248dc43c888502ea233c1fc8f970b0e10841f297a7011d00362b7928d001a04ec2488ef88023015402b8011005629740408321009902060128179003e020c1908080810705e41f2972f035223d2040c1a91eb6421c820851300ba1f4c3f7808101aa18fa02ac0110056009400f82b7065e054c7b8808314ba11e42a4923b0aa60154190804d010a0a4c07690b70df6498c8548b4709b60e3405540ed81da0f22042c2ff0df603c485b404d82da3bf2008c01100560adca8f804d0296029412f401180560adc2a2857d010a052c05281bb036a0f9c04b80110242040a042c02b0afa054c2c18563004a020c2a48553010a42dc78680f1b28203b644180ed1ded021637d825705fd00ae0788085056e01eca8f802a81e30c84042801f01e23e84197811102b6059c7d240f19da200940bc812c810b009404280f102f20cb4768812d9f12017476882a9036103c6197832d003e03ac0d08f71010a3e5476882a91ded0216012801f056e547c19783e701d6025c0dc89c9126604b2015c01f030200ac0788f94805700ac19689c88057025c1f382b7065e0abc0a284cf0056133c19680848303007c7688f0906660c840ad8f0d0df6059a041c15b01060c840b6408382ae054c0ad801f151e020c7b282891ed1020e9248883000a0354041416d9df239e4786415b803e3dc47618efd21663d6c85b803506421bec8439503120e0cb43fa8f95035258320a9c1a10352052c77e83211df239e41978f0c8297297400f832f003a0a0c07580970642083c06b8e79023f0a2484840d7a1d207a48284085856e0c840428ed12a3e0cbc0388fa4810b007c7ca8a5d004a5ce444187db010a035c7d0408582f20f94154972f0109035e2d4832f06ee03ac0888220805f035c301802e822702dc06a80d2804b044c19781130d82015c00f8025052a061430184cd01ce3374614864f0c350096089801f1d86015c37a83e7004a04a2089c11309a6000a089c14b0642134c0a586f5003e0adc08f90b7214e3da4020837702a63c34a8f83e7032643a4089943e82a706a478d80b6823f052c37a801f023e425c843832d1f2a297409d815b01d6054c107890703261fd42d68efc82b70cb47ca9097056e547c77e81a9016e09b404b411f8dea007c15b815b2a3e059c2438481091a047c23c82b72a3e00e40518f9c823f047cc3041678ada054c483888124920f2c01d8ec882a715b40a9415b8ada1bd4075961310fe23cc0a9d5030d56093c301874500261254847414ba2ea052c191801f1d7e1bd476181091f52180c2668012829745d400f80b1066a19f4269810b1d8631e401487210946050407580130c0628c20a0c3eb007104b6157812c82530cbc30a411d82163cbc7ad8f69023a0c847ac8e791ead047608585531eb64f4c79c410b9eb60cb45a2402b9eca064c1f3832b005503c62fc810a81d717e407580f102170cb476140f1821617e407580f1023a0cb45fe89b507ce185437d8024821717e4075811d00f6025c32e832d0215047e2fc832d0e410476196966481d703c42fc82b724760154075811d091a3b442fc87d1012e058c1548421156104762fc923b00aa0adc07585491f2a3bf404b826d212e19740d4812880e33b440c980711f25042675f848d1d8503c68538f69216e17e484191751ee2000c15b832d06ee48ec0758f0d0352247405b888301db035400240eb87ce0abc3e840d3976a180c08f40b783c6180c09440b19fae0afc7ab406b92323d7a031cc070c06004a001c0630032000c058832d0032018c00182b700220e3420d4011865e0c84078400380060cbc15b831d0602018c00c806b000605cc0018057002d000e00c82b700c60e34a12806300320adc00883a9063a007c05b80d30642) (ReplayFast.packedGroup 6 0xe40a08295030a011600680968073000c196801902823f9c025804e801f114c007401d803a000404d8019015e04d40938039020a015c3ca8c231e7901062218096807f045c3e781a3026e20ea013c1c10f42111428b80268077061430f823e806f141cc3c403181360064705402f80060a52002c2470e6a5664002910c805b666c02d805f313100ae0158391072e078c0508a430061008628f80190766517c010402b800208ba013c02702b2257a014c633108223ec494866704c216a40018292804f48e4461920f045203840af92b8804b16ac31795ee80430ff49ba838f0a3e57140e698d12afd004e360838e8013000c77d4005a2463ed404f8f1e80070f9c1f5800500060024141800101360064009832d02c6011401086f5012e04d4210817e8043025c00180050012000404d8019002a197c01083e707d642fc141904d1c16029409a812f084205bc37481830672213a009c0970002004c04d4021800202d404d400980320fac004800300220004a9d80178026025a004c00300120046000809a8013025c004800d803202d2004c3eb1fcd000e1f582b70f32003416980112a76025c76c80030cba3f9a001c3eb07ce001404982b70f32003407182d3002254ec04b8ed90006005c815840f0aae002480b4017856e54ec1698017062a17741668fd4802f122423d8f87053e409a001c2b70f32003416980112a763b6400180451efa0adc008800d2a760f9c1698fdd001a038c0028093053e0adc008879905a654ec04b8ed9000616348cc82cf002e103c198888e802f001400680e301260a7c15b80112a760b4c198872480231e641f5809700260fac84b8097000a00341698799056e027405283e7011a004420a8391072e04041fe817715c5004684b8011072204e2008c40f212e038c1c882810f2210d4080400d800a094c1f5800d012e1e641f38011002702d48594011856e42cc7ed86bd007e204c3e291ad02323de2006c7990832107c15b80050126027405283e707d654ec00686bd00223f9c15b953b021e004c00b82db018e17d403c83731542000c80840179f9e2ba479a4013aa7664dcb398373008e010446c88dd1e82463447480652b463cec0488f3680231e6404b80b507d60adc739800d84a6001604b801d099e05540dc805307d60614000801f0cba42cc2a4953b065e3f9a001c18f03fd000600c8005056e004400184790752000474282b70022025c0028003000200340098e76801b0adc0088097000a000c23c83a90002115400f9237091a21ec3e2800d09ea004e1d5804b020a05a2006c2b70022025c00f800100ae012c1d583e7139a5624c18400380220adc0a7800108aa000c15b8011002e00041f583ab004260c427a82891ced000e008800d012e005c000804b0026146c00185a7000201d2001c0110196007c00280030049003600882b7029e005c000801f001a11fc2d38455115e01b445382211fb60e8c7ca400d87d6005c00084150026009c0068f7d27a63e52006c001002e072400082b703523bf4be395c70019004e04b801f000a000c00082b700c6004c3018059020a00a48b981a92f8d009e04b8001239a007c0028003056e023c0c58105005213d473b89cb2bea022a012c0d3004e009406740278c06071c07440258cbe111401794bd0059005e00b80218002612a00bc01100ae007c002800300020adc00b83a90026180c66e8037052a0f9c0f2401780ae000425284a1092e115400b80010022007c15b829507ce025c01098311cee05244e64021817613ec010401780ae0014008801d002d008614a83e700421052008c001136a012443f88f3007600044da801f000a0094008801d005600dc01391751d8645dc15b87450e42128c75f8e790162571c20c4049805600047618c79079a007a01dc02b0002009c8ba86ab0002009c8ba80110df60facb324037800a000c03180130c06372c1af83611b0a3694a2d81708057009c0088005003e0fac0754027802200040028ec3003e000c1988ebf136a009c23c848309121c8409482bf01463f8a013c00100ae59940028003004a0cc475f869d00f63b0c63c801f0056018c00981a70c06196c19281290286372c1ad80b101aa009a015c00106623afc7618c79003e15bc8bb82b70942125c39083cd27a621e479c91ef1fc62214451845f027a37b405895c700d50046000801f000a0044001802b22ea04a41988ebf17fa26d40d4811280570004002801f0d3a042401c80ea8023007c0008ec30ade004475f8331021645d4924887f11e600ac2518323002602c430188a48057154400f401180022ff400f8011035252da008c001000a3b0c00f800300c600440588c5506921284089811c8023001400180b7000231e409d801112a23ce2008c14d2491001626784d3005600440008005003200dc0849174806f00040158019003e015cb328097006e19740528184806f043404b400580260adc0008011006e00ec00f800500560394b32403b9e0a03bc19a40378026001419280370032007a01bc02b002200042fc8603297252dc75f9175201a3b0a002c02b00020adc00c9177000a571c0158418800b004c00c801f0c0200ac02b800122ea004475f81a101621154002402b806e133c0158145012d00ae01582b7020a012c1f382ae806f004400080372476031419a403780ae))) (q (q (ReplayFast.packedGroup 6 0x1401c8f9300ae000404d984b214e425c1be8003050a0f9477d8573207e4264b9786252392165443c87c300820f5a006c00d001216a4002800117520c5c04d80f5003657ac0128631101100360238009800a0024000803080130014000809b001203d418b8ba9003600f2004c003052a0cbc00297c3098e1334000809b001a00f41858009088a5bb446288b1000a000404d8445000a00e4000923b0892605c67f83431a35003600280230002026c006830b0c221e8400d400d800a000404d8aad2e02133442b879d001a0114013400d800a000404d801b046d002e01a81348013003c002c391000600e400580570012094c021984b003200140068e85035207644fa91c88013002c02b800b008e04c400b8799003a096c00a8179058e0c841a5801f002611940048f93210a425c0b590a680270684009401d803a0e5c26784c91de200b2005c391001600bc00e8003310900be269800b801600bc129801c805f00bc00e400bafba133c115803b072e025443988c90015004e16e801280230b7400840258e72009201ec36f004900dea2d8024806b5294012401f93de0092002c0051fb500660028eda801b00147f5400b85fe08ac56a8f2a800b006401c80050006091c19a80570096000c01a8247000a0cd402b8185003e000449788190fb21f8c0218001012e00340c68f650236002cc4d40358072091c001800502e60cd2019c0f301ee036a016c155034900161918004802f011c0a34005864a00640008017005a54ec002402d803a000426780c508a1001600b801d0342061400080050196000c16683910076133c0628013265205f43058ed52a8e0e9a00bc0012a76091c00180430e6a000412688190fb240940008003048e3cf47ca8efd2ab242a2002d5990032005c1f280970002091c39a888d10321f64001802d0066001200bc003048e0a5400b40338abe3dbc79995591ef100b60018efc802f005c0c2401d803a00b41c88001048900b630f8184803b00b400e803b0446061401a836105fe00dc2498032806f00ec0c293b3099a2b5201ac03b04460614bed88731192260c019c03b030a088c3d7800101ce048c1228f8b0a6204ac0a8401d804600cc1c98023072e0072019c02d05fe0d841c9803a805b061430f802a8053111404d4013802600a401d81850c16048c9434029872e004600080110052187c122402989a6133c0098011000203d403f8025003608b49618236804f00e42a44021845a0c44bd0823680371114c3c88c90051004e01283910026061400089e913da09141148393005a3252009c01b135a006c1c880250002004401587b70032263c4c9802117be0714009806f17b5008601580110e760fcc4c9898f0032009c03f806f0a2a2f6c5ec802117ae2b941f7922480370e44012801b005600440008be1131e264c1e8802d805a01fa013c6331c76009c8c4402d888a1eb407983a10a2e4fbc016829d0a5623040e080d1019a00fc4af401b9cfa0e440088385003500b631980f31c760a748c492390bf600d4460883905ce0b9402e92511056021a00dc0250c6613241c883a10f5a00cc01e80011a6a294469f8a5504621b540798229088a61e403e80370036230414d803511a600b41b681870f9d00f668a9077043900ce01283910f5a18cc26483a1006600045148d0d145a0894689987901e608a4222807d0daa23044c088d30e82009a019c025000201fc3d680a50382145c10f83a115864d4446088c3119a217490794d327da07840ab813b007a597c0bd87cf006603ec1288984804f03cc31992392bda0a7446085650b5620e442e80772481009601380510092014c1c580248093009c028805a804b00040124027804e182c000821100920e5c10640498002084439d838b0049009e008804f072e0322012c025004e355462580c9041a4ecc28a850b0166359c064820d003201340c58d5a804f009c0128049024a013e52180fe80930094115804f0e3a012402a84450c16310c28b93ef1182230c129885d241e241405f869d248d015601281f91486085a013c025002208443058052804b009c00080551cfa009202ac391179d009e0128023004e00041c88cfa804f0004013839100fd009e02780550722288c50f8027042101561c88010809f016402a804f00b3353402f811504ca0e446a298971881013e00c87b300263104132804f00b20e54678404f9a8a0454027826480bf0004678405b872e014a02ac05b0c3e015202dc397002100961c88393004a000467d4059822a01846a44055804a083400083970421009601280550002084202ac025020e0e440fc805500560d84b7d821680ab009410b8025072207e426792c30165014e0008cf2804b009430f80fe804b014c0128a43024900960298059312e354c2228a630a2e009491c88c110ba230c48280550716351202cc0010136625c67940558a2e1e8c38e860523fa14a4a69874b0e8e20b2029c3850c3e036406e8209022901461c880010136187c108404f899a3ecc059404da92a4ecc60088730a0a032c44c90c9083901260248ca1072e00046404049848206142228c150e3200ec0f883911901011e2e98097027e13341f280470ba60e4401d839709a6000404c94a501560a9433682d331422b1c9748558808f050400085d300ae133404b816101f2618201cc32d0006) (ReplayFast.packedGroup 3 0x230446188d326a217fc90786cf0da61bdc95c945301be057c3ee80328037000c00080190dea00241c283930016003c38e98db12ba15b4003800100120f4438e8517038200ac3d68ac326a2636c46088c310ba483c1b893ed2572254c056815f076900260008008800f000400d40038006000400d803b0c16004a002c005000d006e002809a8033001403f4017800a094200ac0050491004e00282448023001411b400f800a08c2006c005044d002e0028224800700140068001000606841f280110016025a004c009012d003600280030342004401e84d3099e0014000809b00fe187c0104009800a00a2001c009001a)) (q (ReplayFast.packedGroup 1 0x133c0084005800200240098003000e0004004801b000a00dc31983a1005600341e887ad002a005c1c983850032003c00589430a2e1c740e0895d1336) (ReplayFast.packedGroup 0 0x3000200240028e7d001a0e4c00783850032002c10f871d2fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41315 : (runProg 6 (evenMask 217) (s41315,get4 s41315 0) p41315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h48 h78 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s41315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R Z7234 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4224 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),Z5037,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2766,(R (R Z6114 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R Z162 u20 20),Z3639,(R Z7432 u92 92),(R Z162 u20 20)⟩,⟨Z969,Z4362,Z969,Z969⟩,⟨Z2144,(R Z5193 u20 20),Z2144,Z2144⟩,⟨(R u49 Z2927 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3843,Z7629,(R u79 Z328 79)⟩,⟨Z1248,Z4684,Z1248,Z1248⟩,⟨Z2345,Z5345,Z2345,Z2345⟩,⟨(R Z3095 u44 44),(R (R Z6798 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4042,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z4844,Z1491,Z1491⟩,⟨(R u113 Z2574 113),Z5635,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3249 127),(R Z7046 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7276 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4254,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R (R Z5067 u20 20) u78 78),Z1977,Z1977⟩,⟨(R u102 Z2795 102),Z6184,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u100 Z185 100),Z3696,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u100 Z185 100)⟩,⟨Z1048,Z4468,Z1048,Z1048⟩,⟨(R u108 Z2174 108),(R Z5221 u20 20),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2968,(R Z6548 u98 98),Z2968,Z2968⟩⟩,⟨⟨(R Z378 u24 24),Z3878,(R Z7737 u98 98),(R Z378 u24 24)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4738,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u102 Z2391 102),Z5372,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3137 63),(R Z6847 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4901,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z5735,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3266 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R (R (R Z7310 u24 24) u88 88) u98 98),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4294,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u48 Z2039 48),(R Z5090 u78 78),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z2834 127),Z6260,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R (R Z7537 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4527,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2241,(R Z5263 u20 20),Z2241,Z2241⟩,⟨(R u90 Z3004 90),Z6690,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z426 1),Z3931,(R Z7765 u98 98),(R u1 Z426 1)⟩,⟨Z1355,(R Z4768 u20 20),Z1355,Z1355⟩,⟨(R u49 Z2524 49),Z5435,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3185,Z6908,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z621 15),(R Z4127 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4929 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,Z5840,Z2682,Z2682⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,Z7366,(R u1 Z100 1)⟩,⟨Z917,Z4326,Z917,Z917⟩,⟨Z2115,(R Z5147 u78 78),Z2115,Z2115⟩,⟨Z2880,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u102 Z277 102),Z3799,(R (R Z7561 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1148,Z4630,Z1148,Z1148⟩,⟨Z2312,(R Z5300 u20 20),Z2312,Z2312⟩,⟨(R u127 Z3045 127),Z6755,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,Z3998,(R Z7822 u104 104),Z472⟩,⟨Z1413,Z4792,Z1413,Z1413⟩,⟨(R u113 Z2540 113),Z5491,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u94 Z3216 94),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4180 u78 78),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1800 100),Z4951,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2717 49),Z5980,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3375,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R Z7254 u98 98),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R Z4232 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,Z5048,Z1913,Z1913⟩,⟨(R Z2776 u38 38),Z6146,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3647,(R (R Z7492 u24 24) u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1012,Z4424,Z1012,Z1012⟩,⟨Z2154,(R Z5200 u20 20),Z2154,Z2154⟩,⟨(R u113 Z2940 113),Z6428,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,(R (R Z7648 u92 92) u98 98),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z4700,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 Z2351 48),Z5351,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u108 Z3105 108),(R (R Z6803 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4052 u78 78),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1530 94),Z4852,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2595 49),Z5646,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3253 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z7282,(R u65 Z29 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4265,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1984,(R (R Z5072 u20 20) u78 78),Z1984,Z1984⟩,⟨Z2801,Z6204,Z2801,Z2801⟩⟩,⟨⟨Z194,Z3706,(R (R (R Z7522 u24 24) u88 88) u98 98),Z194⟩,⟨Z1064,Z4484,Z1064,Z1064⟩,⟨(R Z2187 u98 98),(R Z5240 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2987 u26 26),(R Z6568 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z3882,(R Z7742 u98 98),(R Z400 u88 88)⟩,⟨(R u90 Z1323 90),Z4748,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5396,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3152 127),Z6873,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,Z4098,Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4908 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z5741,Z2647,Z2647⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7112 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R (R Z7314 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4303,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2083,(R Z5099 u78 78),Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6280,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z3762,(R (R Z7543 u24 24) u88 88),Z244⟩,⟨Z1108,Z4534,Z1108,Z1108⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5285 u20 20),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u90 Z3009 90),(R (R Z6717 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z441 65),Z3974,(R Z7776 u104 104),(R u65 Z441 65)⟩,⟨Z1366,(R Z4773 u20 20),Z1366,Z1366⟩,⟨(R u113 Z2528 113),Z5449,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3199 u30 30),(R Z6920 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4140 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4934 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2688,Z5851,Z2688,Z2688⟩,⟨Z3324,(R (R Z7174 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R (R (R Z7401 u24 24) u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z948,Z4340,Z948,Z948⟩,⟨Z2122,(R Z5171 u78 78),Z2122,Z2122⟩,⟨Z2886,(R (R Z6372 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z289 102),Z3813,(R (R Z7565 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1155,Z4644,Z1155,Z1155⟩,⟨(R Z2319 u47 47),(R Z5306 u20 20),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3056 127),Z6761,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4006,Z7852,(R Z483 u26 26)⟩,⟨Z1464,Z4797,Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z5507,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u94 Z3221 94),(R (R Z6958 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4189 u20 20),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1854 100),Z4986,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2732 113),Z5996,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3395,(R (R Z7213 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7263,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4242 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1960 102),Z5055,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2783,Z6164,Z2783,Z2783⟩⟩,⟨⟨Z175,Z3665,(R (R Z7498 u24 24) u88 88),Z175⟩,⟨(R Z1020 u92 92),Z4440,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2158 u44 44),(R Z5205 u20 20),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2952 113),(R Z6460 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R (R Z7671 u92 92) u104 104),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),Z4724,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,Z5360,Z2358,Z2358⟩,⟨(R u108 Z3114 108),Z6812,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4058,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4876,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2606 49),Z5690,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3257 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7291,(R u65 Z34 65)⟩,⟨(R u79 Z792 79),Z4270,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,(R Z5077 u78 78),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6228,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R (R (R Z7527 u24 24) u88 88) u98 98),(R u1 Z206 1)⟩,⟨Z1072,Z4502,Z1072,Z1072⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5247 u20 20),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z2991 u26 26),Z6616,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3886,(R (R Z7750 u98 98) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4752 u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z5402,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3163 127),(R Z6889 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4112,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z4918 u78 78),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5752,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7131 u98 98),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7319 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R Z889 u26 26),Z4309,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2089,(R Z5120 u78 78),Z2089,Z2089⟩,⟨(R u127 Z2852 127),(R (R Z6294 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,Z3767,(R (R (R Z7548 u24 24) u88 88) u104 104),Z258⟩,⟨Z1112,Z4543,Z1112,Z1112⟩,⟨(R u108 Z2284 108),(R Z5290 u20 20),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3019 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3982 u20 20),Z7793,(R u65 Z450 65)⟩,⟨(R Z1388 u92 92),(R Z4781 u20 20),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2532 113),Z5461,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3208,Z6933,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),(R Z4148 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,Z4939,Z1782,Z1782⟩,⟨(R u100 Z2692 100),Z5868,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3328,(R (R Z7188 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R Z7405 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z952,Z4344,Z952,Z952⟩,⟨Z2131,(R Z5176 u78 78),Z2131,Z2131⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6386 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3820,Z7597,(R u15 Z305 15)⟩,⟨Z1174,Z4656,Z1174,Z1174⟩,⟨Z2329,Z5315,Z2329,Z2329⟩,⟨(R u127 Z3063 127),Z6770,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4022,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1470 u30 30),Z4806,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2548 49),Z5600,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3232 63),(R Z6976 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4194 u20 20),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1885,Z5005,Z1885,Z1885⟩,⟨(R u113 Z2743 113),Z6032,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3413,Z7221,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7271,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4248 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z5061 u20 20) u78 78),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6176,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z181,Z3686,(R (R (R Z7503 u24 24) u88 88) u92 92),Z181⟩,⟨Z1025,Z4458,Z1025,Z1025⟩,⟨(R u108 Z2166 108),(R Z5214 u20 20),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2958 113),(R Z6492 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z360,Z3868,(R Z7685 u92 92),Z360⟩,⟨Z1274,Z4732,Z1274,Z1274⟩,⟨Z2367,Z5366,Z2367,Z2367⟩,⟨(R u63 Z3126 63),(R (R Z6841 u98 98) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4064,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R Z1550 u78 78) 94),Z4886,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,⟨(R u113 Z2622 113),Z5729,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3261 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R Z7295 u92 92),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4285,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),(R Z5083 u78 78),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2823 63),(R (R Z6240 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z225 65)⟩,⟨Z1082,Z4512,Z1082,Z1082⟩,⟨(R u108 Z2219 108),(R Z5256 u20 20),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z2998 90),Z6658,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z411 1),Z3911,(R Z7755 u98 98),(R u1 Z411 1)⟩,⟨Z1343,(R Z4761 u78 78),Z1343,Z1343⟩,⟨(R u49 Z2513 49),Z5411,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3175,(R (R Z6903 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4122 u20 20) u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4922 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z5822,Z2678,Z2678⟩,⟨(R u127 Z3295 127),Z7144,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,Z7330,(R u1 Z89 1)⟩,⟨(R u90 Z907 90),Z4318,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2102,(R Z5141 u78 78),Z2102,Z2102⟩,⟨Z2865,(R (R Z6350 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R Z269 u38 38),Z3793,(R (R Z7553 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R u94 Z1122 94),Z4550,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2300,(R Z5295 u20 20),Z2300,Z2300⟩,⟨(R u63 Z3030 63),Z6747,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z460,Z3987,Z7807,Z460⟩,⟨Z1393,Z4786,Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z5486,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u94 Z3212 94),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z678,(R Z4168 u78 78),Z678,Z678⟩,⟨(R Z1789 u36 36),Z4945,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),Z5964,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3357,(R (R (R Z7203 u24 24) u88 88) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R (R Z7410 u24 24) u88 88),Z139⟩,⟨Z964,Z4357,Z964,Z964⟩,⟨Z2136,(R Z5186 u78 78),Z2136,Z2136⟩,⟨Z2912,(R (R Z6393 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z3830,Z7609,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z4664,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,Z5324,Z2339,Z2339⟩,⟨Z3080,(R (R Z6793 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z507 u78 78),Z4030,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1481 94),Z4827,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2568 113),Z5607,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3238 63),(R Z6992 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4206 u20 20),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z5011,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,(R (R Z6048 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3432,(R Z7229 u92 92),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R Z7236 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4226 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),Z5039,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2768,(R (R Z6116 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z163 u36 36),Z3641,(R Z7433 u92 92),(R Z163 u36 36)⟩,⟨Z999,Z4364,Z999,Z999⟩,⟨Z2145,(R Z5195 u20 20),Z2145,Z2145⟩,⟨(R u49 Z2929 49),(R Z6404 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3845,Z7630,(R u79 Z331 79)⟩,⟨Z1254,Z4688,Z1254,Z1254⟩,⟨Z2347,Z5346,Z2347,Z2347⟩,⟨(R Z3096 u44 44),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4044,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z4846,Z1499,Z1499⟩,⟨(R u113 Z2576 113),Z5636,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3250 127),Z7047,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7277 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4255,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1978,(R (R Z5068 u20 20) u78 78),Z1978,Z1978⟩,⟨(R u102 Z2796 102),(R Z6188 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u100 Z186 100),Z3697,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u100 Z186 100)⟩,⟨Z1052,Z4470,Z1052,Z1052⟩,⟨(R u108 Z2175 108),(R Z5235 u20 20),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2976,(R Z6556 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z379 u24 24),Z3879,(R Z7739 u98 98),(R Z379 u24 24)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4740,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2397 u78 78) u112 112),Z5390,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨(R u63 Z3138 63),(R Z6863 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z567,Z4092,Z567,Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4902,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z5736,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7093 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,(R (R Z7311 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4296,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2040,(R Z5091 u78 78),Z2040,Z2040⟩,⟨(R u127 Z2837 127),Z6264,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R (R Z7538 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4528,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5265 u20 20),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u90 Z3006 90),Z6694,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z434 65),Z3946,(R Z7766 u98 98),(R u65 Z434 65)⟩,⟨Z1356,(R Z4769 u20 20),Z1356,Z1356⟩,⟨(R u113 Z2525 113),Z5436,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3188,Z6915,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),(R Z4128 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4930 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2683 100),Z5844,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,Z7369,(R u1 Z101 1)⟩,⟨Z937,Z4327,Z937,Z937⟩,⟨Z2116,(R Z5165 u78 78),Z2116,Z2116⟩,⟨(R Z2881 u24 24),(R (R (R Z6362 u24 24) u88 88) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z283 102),Z3800,(R (R Z7562 u24 24) u88 88),(R u102 Z283 102)⟩,⟨(R Z1150 u24 24),Z4637,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2316 u47 47),(R Z5302 u20 20),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3049 127),(R Z6757 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4000,(R Z7829 u104 104),(R Z480 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4793,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2541,Z5492,Z2541,Z2541⟩,⟨(R u94 Z3218 94),(R (R Z6955 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4184 u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1817,Z4959,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z5982 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3378,(R (R Z7209 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z7255 u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4234 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z5049,Z1923,Z1923⟩,⟨(R Z2778 u38 38),Z6148,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3649,(R (R (R Z7494 u24 24) u88 88) u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4426,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2155,(R Z5201 u20 20),Z2155,Z2155⟩,⟨(R u113 Z2943 113),Z6436,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R (R Z7649 u92 92) u98 98),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),Z4704,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 Z2352 48),Z5356,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3108,(R (R Z6804 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),(R Z4054 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z4854,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2596 49),Z5650,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3254 127),(R Z7058 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,Z7287,(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4266,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1989,(R Z5073 u78 78),Z1989,Z1989⟩,⟨Z2806,(R Z6208 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u1 Z195 1)⟩,⟨Z1069,Z4488,Z1069,Z1069⟩,⟨Z2189,(R Z5244 u20 20),Z2189,Z2189⟩,⟨(R Z2988 u26 26),Z6580,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),Z3883,(R Z7744 u98 98),(R Z401 u104 104)⟩,⟨(R u90 Z1324 90),Z4749,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z5397,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u127 Z3153 127),Z6880,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4100,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1606,(R Z4910 u78 78),Z1606,Z1606⟩,⟨Z2652,Z5745,Z2652,Z2652⟩,⟨(R u63 Z3271 63),(R Z7114 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,(R (R Z7316 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4304,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2084,(R Z5101 u78 78),Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6284,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7544 u24 24) u88 88),Z247⟩,⟨Z1109,Z4536,Z1109,Z1109⟩,⟨(R u108 Z2278 108),(R Z5286 u20 20),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u90 Z3010 90),(R Z6719 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z446 65),Z3976,(R Z7781 u104 104),(R u65 Z446 65)⟩,⟨Z1381,(R Z4776 u20 20),Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z5451,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3200 u30 30),Z6923,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4142 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R Z4935 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2689 100),Z5852,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3325,Z7175,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R (R Z7402 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z949,Z4341,Z949,Z949⟩,⟨Z2125,(R Z5172 u78 78),Z2125,Z2125⟩,⟨Z2896,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z292 102),Z3814,(R (R Z7566 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1167,Z4646,Z1167,Z1167⟩,⟨Z2326,(R Z5310 u20 20),Z2326,Z2326⟩,⟨(R u127 Z3057 127),Z6763,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4008,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1465,Z4798,Z1465,Z1465⟩,⟨(R u49 Z2545 49),Z5590,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u94 Z3222 94),(R Z6959 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4190 u20 20),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z4988,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2733 113),Z6000,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3397,(R (R Z7214 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7264,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R Z4243 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1970 102),(R (R Z5057 u20 20) u78 78),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),Z6166,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u100 Z177 100),Z3668,(R (R Z7499 u24 24) u88 88),(R u100 Z177 100)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4444,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2159 u44 44),(R Z5206 u20 20),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2953 113),(R Z6472 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z3863,(R Z7674 u92 92),Z349⟩,⟨(R u90 Z1268 90),Z4726,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 Z2360 48),Z5361,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3119 u92 92),(R (R Z6819 u92 92) u98 98),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z545 79),Z4059,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4881,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2609 49),Z5692,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3530,Z7292,Z35⟩,⟨(R (R Z810 u78 78) u112 112),Z4272,(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z2016,(R Z5080 u78 78),Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6232,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3721,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u1 Z211 1)⟩,⟨Z1074,Z4504,Z1074,Z1074⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5250 u20 20),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z2992,Z6628,Z2992,Z2992⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3895,(R (R Z7751 u98 98) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1334 90),(R Z4753 u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z5405,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u127 Z3164 127),(R Z6891 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4116,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z4919 u78 78),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5818,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨(R u127 Z3291 127),(R Z7133 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,Z7324,(R u65 Z69 65)⟩,⟨(R u90 Z901 90),Z4310,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2095,(R Z5121 u78 78),Z2095,Z2095⟩,⟨Z2855,(R (R Z6296 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z259,Z3769,(R (R (R Z7549 u24 24) u88 88) u104 104),Z259⟩,⟨(R u94 Z1119 94),Z4544,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5291 u20 20),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3023 63),(R Z6736 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3984 u20 20),(R Z7797 u104 104),(R u65 Z452 65)⟩,⟨(R Z1389 u92 92),(R Z4782 u20 20),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2533 113),Z5462,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3209,(R Z6934 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),(R Z4158 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,Z4940,Z1783,Z1783⟩,⟨(R u100 Z2693 100),Z5872,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3351,(R Z7190 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R Z7407 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z960,Z4348,Z960,Z960⟩,⟨Z2133,(R Z5177 u78 78),Z2133,Z2133⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6388 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R Z7598 u104 104),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4661,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2330,Z5316,Z2330,Z2330⟩,⟨Z3068,Z6771,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z499 90),Z4024,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1471 u30 30),Z4811,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2549 49),Z5601,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3233 63),(R Z6979 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4196 u20 20),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,Z5006,Z1886,Z1886⟩,⟨(R u113 Z2744 113),Z6036,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3417,Z7223,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7272 u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R Z4250 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5062 u20 20) u78 78),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2792,(R (R Z6177 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u100 Z182 100),Z3688,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u100 Z182 100)⟩,⟨Z1037,Z4460,Z1037,Z1037⟩,⟨Z2168,(R Z5215 u20 20),Z2168,Z2168⟩,⟨Z2961,(R Z6536 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z366,Z3873,(R Z7686 u92 92),Z366⟩,⟨Z1277,(R Z4733 u78 78),Z1277,Z1277⟩,⟨(R u102 Z2379 102),Z5367,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3127 63),(R Z6842 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4887,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z5730,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,Z7305,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4287,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5085 u78 78),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2824 63),Z6244,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R (R Z7533 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1083,Z4522,Z1083,Z1083⟩,⟨(R u108 Z2223 108),(R Z5257 u20 20),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u90 Z3001 90),Z6669,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z414 1),Z3922,(R Z7756 u98 98),(R u1 Z414 1)⟩,⟨Z1344,(R Z4763 u78 78),Z1344,Z1344⟩,⟨(R u49 Z2514 49),Z5415,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3177,Z6904,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4124 u20 20) u78 78),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4924 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2679 100),Z5831,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨(R u127 Z3297 127),Z7151,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3587,(R Z7340 u92 92),(R u1 Z90 1)⟩,⟨(R u90 Z908 90),Z4320,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2107,(R Z5143 u78 78),Z2107,Z2107⟩,⟨Z2870,(R (R Z6352 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z270 u38 38),Z3794,(R (R Z7554 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1125 u88 88),Z4552,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2301,(R Z5296 u20 20),Z2301,Z2301⟩,⟨(R u63 Z3031 63),(R (R Z6750 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z463,Z3988,Z7814,Z463⟩,⟨Z1400,Z4787,Z1400,Z1400⟩,⟨(R u113 Z2537 113),Z5487,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u94 Z3213 94),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z689,(R Z4170 u78 78),Z689,Z689⟩,⟨(R u100 Z1796 100),Z4947,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z5968,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3359,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7411 u92 92),Z141⟩,⟨Z965,Z4358,Z965,Z965⟩,⟨Z2141,(R Z5190 u78 78),Z2141,Z2141⟩,⟨(R u49 Z2920 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3831,(R Z7612 u104 104),(R u15 Z317 15)⟩,⟨Z1181,Z4668,Z1181,Z1181⟩,⟨Z2342,Z5326,Z2342,Z2342⟩,⟨Z3086,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3086,Z3086⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨(R u94 Z1482 94),Z4831,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2569 113),Z5625,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3241 63),(R Z6998 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4208 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z5029,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2755,(R Z6064 u98 98),Z2755,Z2755⟩,⟨Z3434,(R Z7230 u92 92),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z7251 u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4228 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),Z5040,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),(R Z6132 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3642,(R (R (R Z7489 u24 24) u88 88) u92 92),(R (R Z164 u20 20) u36 36)⟩,⟨Z1000,Z4366,Z1000,Z1000⟩,⟨Z2146,(R Z5196 u20 20),Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R Z6412 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R (R (R Z7645 u92 92) u98 98) u104 104),(R u79 Z334 79)⟩,⟨(R Z1256 u26 26),Z4690,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,Z5349,Z2348,Z2348⟩,⟨(R Z3097 u44 44),(R (R Z6800 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4046,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4848,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R Z2593 u98 98),Z5637,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3251 127),Z7049,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,Z7279,(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4262,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1980,(R (R Z5070 u20 20) u78 78),Z1980,Z1980⟩,⟨(R u102 Z2798 102),(R Z6196 u98 98),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u100 Z187 100),Z3701,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u100 Z187 100)⟩,⟨Z1053,Z4472,Z1053,Z1053⟩,⟨(R u108 Z2178 108),(R Z5236 u20 20),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2977,(R Z6564 u98 98),Z2977,Z2977⟩⟩,⟨⟨Z380,Z3880,(R Z7740 u98 98),Z380⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4743,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5394,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3140 63),(R Z6867 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z576,Z4094,Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4904 u20 20) u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z5737,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3268 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R (R Z7312 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4301,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u48 Z2050 48),(R Z5094 u78 78),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2840 127),(R Z6268 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z238 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4530,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u108 Z2271 108),(R Z5266 u20 20),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u90 Z3007 90),Z6698,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z437 65),Z3950,(R Z7767 u98 98),(R u65 Z437 65)⟩,⟨Z1361,(R Z4771 u20 20),Z1361,Z1361⟩,⟨(R u113 Z2526 113),Z5443,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3194,Z6917,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),(R Z4130 u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4931 u20 20),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2685 100),Z5846,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3320,Z7169,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R (R Z7398 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z940 u20 20),Z4328,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2119,(R Z5167 u78 78),Z2119,Z2119⟩,⟨(R Z2883 u24 24),(R (R (R Z6364 u24 24) u88 88) u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z285,Z3810,(R (R Z7563 u24 24) u88 88),Z285⟩,⟨(R Z1153 u24 24),Z4638,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2317 u47 47),(R Z5304 u20 20),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3050 127),Z6758,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z481,Z4002,(R Z7832 u104 104),Z481⟩,⟨(R (R Z1418 u20 20) u26 26),Z4794,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2542 49),Z5493,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u94 Z3219 94),(R (R Z6956 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4186 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z4983,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2727 113),(R Z5984 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3380,(R (R Z7211 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z7256 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z4236 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1958 102),Z5050,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2781,Z6158,Z2781,Z2781⟩⟩,⟨⟨Z173,Z3661,(R (R Z7495 u24 24) u88 88),Z173⟩,⟨(R (R Z1018 u88 88) u92 92),Z4428,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2156,(R Z5202 u20 20),Z2156,Z2156⟩,⟨(R u113 Z2946 113),Z6448,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R (R Z7650 u92 92) u98 98),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),Z4706,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,Z5357,Z2354,Z2354⟩,⟨(R u108 Z3109 108),(R (R Z6805 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4056 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4856,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2597 49),Z5651,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3255 127),Z7062,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,Z7289,(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z4267,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2001 u47 47),(R Z5075 u78 78),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 Z2808 63),Z6212,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u1 Z200 1)⟩,⟨Z1070,Z4492,Z1070,Z1070⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5245 u20 20),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z2989 u26 26),Z6600,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3884,(R Z7747 u98 98),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4750,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z5400,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u127 Z3154 127),Z6884,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4104,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z4914 u78 78),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2658,Z5746,Z2658,Z2658⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7117 u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,(R (R Z7317 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4306,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2086,(R Z5116 u78 78),Z2086,Z2086⟩,⟨(R u127 Z2849 127),Z6288,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z3764,(R (R Z7545 u24 24) u88 88),Z249⟩,⟨(R u94 Z1110 94),Z4541,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5287 u20 20),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3012,(R Z6721 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),(R Z3978 u78 78),Z7783,(R u65 Z447 65)⟩,⟨Z1382,(R Z4777 u20 20),Z1382,Z1382⟩,⟨(R u113 Z2530 113),Z5453,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3201 u30 30),Z6930,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4144 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),(R Z4936 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2690 100),Z5860,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3326,(R Z7176 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R (R Z7403 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z950,Z4342,Z950,Z950⟩,⟨Z2128,(R Z5173 u78 78),Z2128,Z2128⟩,⟨(R Z2906 u104 104),(R (R Z6378 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z294 u78 78),Z3816,(R (R Z7568 u92 92) u98 98),(R Z294 u78 78)⟩,⟨Z1168,Z4648,Z1168,Z1168⟩,⟨Z2327,(R Z5311 u20 20),Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4018,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1467,Z4801,Z1467,Z1467⟩,⟨(R u49 Z2546 49),Z5591,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u94 Z3223 94),Z6969,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4191 u20 20),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z4995,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u113 Z2738 113),Z6008,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3399,(R Z7215 u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7266,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4244 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z5058 u20 20) u78 78),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u102 Z2789 102),Z6168,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z179,Z3680,(R (R Z7500 u24 24) u88 88),Z179⟩,⟨(R (R Z1022 u88 88) u92 92),Z4448,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u108 Z2163 108),(R Z5207 u20 20),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2955 113),(R Z6478 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z3864,(R Z7677 u92 92),Z353⟩,⟨(R u90 Z1271 90),Z4728,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u48 Z2361 48),Z5362,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3124,(R Z6826 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4060,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1541 94),Z4882,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2610 49),Z5699,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R (R Z7293 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z811,Z4282,Z811,Z811⟩,⟨(R Z2024 u104 104),(R Z5081 u78 78),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2820 63),Z6236,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3722,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u1 Z213 1)⟩,⟨Z1075,Z4508,Z1075,Z1075⟩,⟨(R u108 Z2217 108),(R Z5253 u20 20),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z2995 90),(R Z6632 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z406,(R Z3902 u78 78),(R (R Z7752 u98 98) u104 104),Z406⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z4757 u78 78),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u49 Z2509 49),Z5407,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3165 127),Z6901,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4118,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1659,(R Z4920 u78 78),Z1659,Z1659⟩,⟨(R (R Z2672 u20 20) u36 36),Z5820,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨(R u127 Z3292 127),(R Z7135 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3579,(R Z7325 u104 104),(R Z87 u98 98)⟩,⟨(R u90 Z904 90),Z4311,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2096,(R Z5124 u78 78),Z2096,Z2096⟩,⟨Z2859,(R Z6301 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z261,Z3773,(R (R (R Z7550 u24 24) u88 88) u104 104),Z261⟩,⟨(R u94 Z1120 94),Z4546,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z5292 u20 20),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3024 63),(R Z6738 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z3985,(R Z7802 u104 104),Z455⟩,⟨(R Z1390 u92 92),(R Z4783 u20 20),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2534 113),Z5463,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u94 Z3210 94),Z6944,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4160 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1786 u36 36),Z4941,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2695,Z5960,Z2695,Z2695⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R Z7408 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z961,Z4350,Z961,Z961⟩,⟨Z2134,(R Z5184 u78 78),Z2134,Z2134⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6390 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,Z7602,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z4662,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2331,Z5319,Z2331,Z2331⟩,⟨Z3071,(R (R Z6779 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z501 90),Z4026,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u94 Z1478 94),Z4812,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2550 49),Z5603,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3234 63),(R Z6980 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4202 u20 20),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1887,Z5007,Z1887,Z1887⟩,⟨(R u113 Z2745 113),Z6040,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3418,Z7224,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7274 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z4252 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z5065 u20 20) u78 78),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u102 Z2793 102),(R (R Z6178 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u100 Z183 100),Z3690,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u100 Z183 100)⟩,⟨Z1038,Z4464,Z1038,Z1038⟩,⟨Z2169,(R Z5219 u20 20),Z2169,Z2169⟩,⟨Z2965,(R Z6540 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),Z3874,(R Z7687 u92 92),(R Z374 u24 24)⟩,⟨Z1280,(R Z4734 u20 20),Z1280,Z1280⟩,⟨Z2380,Z5370,Z2380,Z2380⟩,⟨(R u63 Z3128 63),(R Z6844 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4888,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z5732,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3264,(R (R Z7089 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3539,(R (R Z7307 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4288,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z5086 u78 78),Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R Z6248 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R (R Z7535 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1086,Z4524,Z1086,Z1086⟩,⟨(R u108 Z2224 108),(R Z5260 u20 20),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3002,Z6670,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z3926,(R Z7757 u98 98),(R u1 Z415 1)⟩,⟨Z1345,(R Z4765 u78 78),Z1345,Z1345⟩,⟨(R u49 Z2515 49),Z5416,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3182,(R Z6905 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R Z612 u92 92),(R Z4125 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4925 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,Z5835,Z2680,Z2680⟩,⟨(R u127 Z3299 127),(R Z7156 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R Z7341 u92 92),(R u1 Z91 1)⟩,⟨(R u90 Z910 90),Z4322,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2108,(R Z5145 u78 78),Z2108,Z2108⟩,⟨Z2871,(R (R (R Z6353 u24 24) u88 88) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R Z272 u38 38),Z3795,(R (R Z7555 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1129,Z4624,Z1129,Z1129⟩,⟨Z2303,(R Z5297 u20 20),Z2303,Z2303⟩,⟨(R u63 Z3036 63),Z6751,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z466,Z3990,(R Z7819 u104 104),Z466⟩,⟨Z1401,Z4788,Z1401,Z1401⟩,⟨(R u113 Z2538 113),Z5488,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3214,(R (R Z6950 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z692 u30 30),(R Z4172 u78 78),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z1797 100),Z4949,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),(R (R Z5973 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3372,(R (R Z7206 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R Z7416 u104 104),Z146⟩,⟨Z966,Z4359,Z966,Z966⟩,⟨Z2142,(R Z5191 u78 78),Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,Z7620,(R u15 Z318 15)⟩,⟨Z1235,Z4672,Z1235,Z1235⟩,⟨Z2343,Z5340,Z2343,Z2343⟩,⟨(R Z3092 u44 44),(R (R (R Z6796 u24 24) u88 88) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4038,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1483 94),Z4836,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2571 113),Z5630,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7039 u24 24) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4210 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z5033,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2757,Z6104,Z2757,Z2757⟩,⟨Z3437,(R (R Z7231 u92 92) u104 104),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R Z7253 u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R Z4230 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1907 102),Z5041,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2775,Z6136,Z2775,Z2775⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3644,(R (R (R Z7491 u24 24) u88 88) u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨Z1006,Z4368,Z1006,Z1006⟩,⟨Z2153,(R Z5197 u20 20),Z2153,Z2153⟩,⟨(R u49 Z2932 49),Z6416,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R (R Z7646 u92 92) u98 98),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),Z4692,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 Z2349 48),Z5350,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u108 Z3100 108),(R (R Z6802 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4048,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1528 94),Z4851,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2594,Z5645,Z2594,Z2594⟩,⟨(R u127 Z3252 127),Z7050,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z7280,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4264,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1983,(R (R Z5071 u20 20) u78 78),Z1983,Z1983⟩,⟨(R u102 Z2799 102),Z6200,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z188,Z3703,(R (R (R Z7511 u24 24) u88 88) u92 92),Z188⟩,⟨Z1063,Z4482,Z1063,Z1063⟩,⟨Z2181,(R Z5239 u20 20),Z2181,Z2181⟩,⟨Z2979,(R Z6566 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z390,Z3881,(R (R Z7741 u98 98) u104 104),Z390⟩,⟨(R u90 Z1322 90),Z4744,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5395,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3151 127),Z6870,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z577,Z4096,Z577,Z577⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4905 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,Z5740,Z2645,Z2645⟩,⟨(R u63 Z3269 63),(R (R Z7108 u92 92) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z864,Z4302,Z864,Z864⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5095 u78 78),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z6272,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R (R Z7542 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R u94 Z1107 94),Z4532,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5267 u20 20),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3008,Z6712,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z440 65),Z3966,(R Z7768 u98 98),(R u65 Z440 65)⟩,⟨Z1364,(R Z4772 u20 20),Z1364,Z1364⟩,⟨(R u113 Z2527 113),Z5447,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3198,(R (R Z6918 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z632 15),(R Z4132 u78 78),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4932 u20 20),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2687 100),Z5850,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u65 Z115 65)⟩,⟨(R Z941 u20 20),Z4338,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2121,(R Z5169 u78 78),Z2121,Z2121⟩,⟨(R Z2884 u24 24),(R (R Z6368 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u102 Z286 102),Z3811,(R (R Z7564 u24 24) u88 88),(R u102 Z286 102)⟩,⟨(R Z1154 u24 24),Z4640,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2318 u47 47),(R Z5305 u20 20),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3051 127),Z6760,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4004,Z7839,(R Z482 u26 26)⟩,⟨Z1447,Z4796,Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z5502,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3220,(R (R Z6957 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z697 u30 30),(R Z4188 u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z4984,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2731 113),(R Z5992 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3392,(R (R Z7212 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3467,Z7262,(R u1 Z10 1)⟩,⟨(R u79 Z753 79),(R Z4241 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),Z5054,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2782 102),Z6162,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u100 Z174 100),Z3663,(R (R Z7497 u24 24) u88 88),(R u100 Z174 100)⟩,⟨(R Z1019 u88 88),Z4438,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2157 u44 44),(R Z5203 u20 20),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2947 113),(R (R Z6456 u92 92) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R (R Z7651 u92 92) u98 98),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),Z4708,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,Z5358,Z2355,Z2355⟩,⟨(R u108 Z3111 108),(R Z6806 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4057,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1535 94),Z4857,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2598 49),Z5688,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3256 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z7290,(R u65 Z32 65)⟩,⟨(R u79 Z790 79),Z4268,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2002 u47 47),(R Z5076 u78 78),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z2811 63),Z6220,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u1 Z201 1)⟩,⟨Z1071,Z4496,Z1071,Z1071⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5246 u20 20),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z2990 u26 26),Z6608,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3885,(R (R Z7748 u98 98) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z4751 u20 20) u78 78),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z5401,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3162 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4110,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1629 u30 30),(R Z4916 u78 78),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2668 u36 36),Z5750,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u63 Z3273 63),(R (R Z7130 u98 98) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R (R Z7318 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4308,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2087,(R Z5119 u78 78),Z2087,Z2087⟩,⟨(R u127 Z2850 127),Z6292,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z250,Z3765,(R (R (R Z7546 u24 24) u88 88) u104 104),Z250⟩,⟨(R u94 Z1111 94),Z4542,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5289 u20 20),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3018,Z6731,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z3980 u78 78),Z7786,(R u65 Z449 65)⟩,⟨Z1387,(R Z4779 u20 20),Z1387,Z1387⟩,⟨(R u113 Z2531 113),Z5457,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3203 u30 30),(R (R Z6932 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4146 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z4937,Z1765,Z1765⟩,⟨Z2691,Z5867,Z2691,Z2691⟩,⟨Z3327,Z7179,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z951,Z4343,Z951,Z951⟩,⟨Z2130,(R Z5175 u78 78),Z2130,Z2130⟩,⟨(R Z2907 u88 88),(R (R Z6380 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z300,Z3817,(R Z7576 u92 92),Z300⟩,⟨Z1171,Z4652,Z1171,Z1171⟩,⟨Z2328,(R Z5312 u20 20),Z2328,Z2328⟩,⟨(R u127 Z3062 127),(R Z6769 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4020,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1468 u30 30),Z4802,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2547 49),Z5595,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3224,(R (R Z6972 u92 92) u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),(R Z4192 u20 20),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z5004,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6028,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3412,Z7218,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7269,(R u65 Z20 65)⟩,⟨Z758,(R Z4246 u20 20),Z758,Z758⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R Z5060 u20 20) u78 78),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2790,Z6172,Z2790,Z2790⟩⟩,⟨⟨(R u100 Z180 100),Z3684,(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u100 Z180 100)⟩,⟨Z1023,Z4452,Z1023,Z1023⟩,⟨(R u108 Z2165 108),(R Z5209 u20 20),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2956 113),(R Z6482 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z3866,(R Z7684 u92 92),Z354⟩,⟨Z1273,Z4730,Z1273,Z1273⟩,⟨(R u48 Z2364 48),Z5365,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3125 63),(R Z6827 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4062,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z4884,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2621 113),Z5725,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3260 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,Z7294,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4284,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5082 u78 78),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2821 63),(R (R Z6238 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u65 Z221 65)⟩,⟨Z1076,Z4510,Z1076,Z1076⟩,⟨(R u108 Z2218 108),(R Z5255 u20 20),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2997,(R Z6652 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),(R Z3907 u20 20),(R (R Z7753 u98 98) u104 104),(R u1 Z408 1)⟩,⟨Z1341,(R Z4760 u78 78),Z1341,Z1341⟩,⟨(R u49 Z2511 49),Z5409,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3166 127),Z6902,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4120,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4921 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5821,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨(R u127 Z3294 127),(R Z7136 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z7329,Z88⟩,⟨(R u90 Z905 90),Z4312,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2099,(R Z5125 u78 78),Z2099,Z2099⟩,⟨Z2860,(R Z6312 u98 98),Z2860,Z2860⟩⟩,⟨⟨Z264,Z3774,(R (R (R Z7551 u24 24) u88 88) u104 104),Z264⟩,⟨Z1121,Z4548,Z1121,Z1121⟩,⟨Z2295,(R Z5293 u20 20),Z2295,Z2295⟩,⟨(R u63 Z3025 63),Z6742,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,Z3986,Z7804,Z459⟩,⟨(R Z1392 u92 92),Z4784,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2535 113),Z5481,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3211,(R (R Z6946 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z676,(R Z4164 u78 78),Z676,Z676⟩,⟨(R Z1788 u36 36),Z4944,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z5962,Z2700,Z2700⟩,⟨Z3355,(R (R Z7202 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7409 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z963,Z4352,Z963,Z963⟩,⟨Z2135,(R Z5185 u78 78),Z2135,Z2135⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6392 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z314 15),Z3829,Z7603,(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),Z4663,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z5320,Z2338,Z2338⟩,⟨Z3075,(R Z6783 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u90 Z505 90),Z4028,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 Z1480 94),Z4826,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2551 49),Z5605,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3237 63),(R Z6981 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4204 u20 20),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1892 u38 38),Z5009,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,(R (R Z6046 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3420,(R (R Z7228 u92 92) u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7275 u104 104),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4253,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R Z5066 u20 20) u78 78),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2794,(R (R Z6180 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z184,Z3691,(R (R (R Z7506 u24 24) u88 88) u92 92),Z184⟩,⟨Z1046,Z4466,Z1046,Z1046⟩,⟨Z2172,(R Z5220 u20 20),Z2172,Z2172⟩,⟨Z2966,(R (R Z6544 u98 98) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R Z377 u24 24),Z3875,(R (R Z7734 u98 98) u104 104),(R Z377 u24 24)⟩,⟨Z1287,Z4735,Z1287,Z1287⟩,⟨(R u102 Z2382 102),Z5371,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3136 63),(R Z6846 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z562,Z4078,Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4897,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z5733,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3265 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4292,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u48 Z2038 48),(R Z5087 u78 78),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2829,(R Z6256 u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R (R Z7536 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1095,Z4525,Z1095,Z1095⟩,⟨(R u108 Z2225 108),(R Z5261 u20 20),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3003,Z6672,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z424 1),Z3930,(R Z7758 u98 98),(R u1 Z424 1)⟩,⟨Z1349,(R Z4767 u78 78),Z1349,Z1349⟩,⟨(R u49 Z2518 49),Z5417,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3183,(R Z6907 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z618,(R Z4126 u78 78),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4926 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2681 100),Z5836,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨(R Z3316 u112 112),(R Z7157 u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R Z7356 u98 98),(R u1 Z92 1)⟩,⟨Z913,Z4324,Z913,Z913⟩,⟨Z2113,(R Z5146 u78 78),Z2113,Z2113⟩,⟨Z2873,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2873,Z2873⟩⟩,⟨⟨Z276,Z3797,(R (R Z7556 u24 24) u88 88),Z276⟩,⟨Z1145,Z4628,Z1145,Z1145⟩,⟨Z2304,(R Z5298 u20 20),Z2304,Z2304⟩,⟨(R u63 Z3037 63),(R Z6754 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z470,Z3992,(R Z7821 u104 104),Z470⟩,⟨Z1404,Z4791,Z1404,Z1404⟩,⟨(R u113 Z2539 113),Z5489,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3215,(R (R Z6951 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z693,(R Z4178 u78 78),Z693,Z693⟩,⟨(R u100 Z1798 100),Z4950,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2712 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3373,(R (R Z7207 u24 24) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z152,Z3637,(R (R Z7424 u92 92) u98 98),Z152⟩,⟨Z967,Z4360,Z967,Z967⟩,⟨Z2143,(R Z5192 u78 78),Z2143,Z2143⟩,⟨(R u49 Z2926 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7627,(R u15 Z320 15)⟩,⟨Z1247,Z4676,Z1247,Z1247⟩,⟨Z2344,Z5341,Z2344,Z2344⟩,⟨(R Z3094 u44 44),(R (R Z6797 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4040,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,Z4842,Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z5631,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),(R Z7043 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4212 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1900 102),Z5034,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,Z6108,Z2764,Z2764⟩,⟨Z3452,(R Z7232 u92 92),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41315 ok41315)
