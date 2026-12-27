import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 8560090981101837107236) (lf 57349)) (node (lf 10477894764999764770828) (lf 79169937834000) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 14362001484) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 990896933730746424) (lf 15638241445) (lf 15638241445))) (node (node (lf 9739988966106397196292) (lf 3457359) (lf 12348981304) (lf 9739988966106397196292)) (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 1004411577682149384) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 6124949611188743929864) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301723143) (lf 3359103) (lf 909828287583830072) (lf 5301723143)) (node (lf 32438747504683) (lf 105564391079976) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241820741) (lf 891794096455729172) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172250566740) (lf 8707908112678497615880) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876933) (lf 360483) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 828755796300333098) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 8707854071681992327180) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3391789) (lf 8560235096289913225252) (lf 1597575)) (node (lf 10537312397) (lf 119856431841296) (lf 10537312397) (lf 10537312397)) (node (lf 614467) (lf 136353267253326) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1062972120760156228) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 3473755) (lf 129755928952906) (lf 92919001391241)) (node (lf 30239321546759) (lf 9150341751067296202780) (lf 30239321546759) (lf 30239321546759)) (node (lf 59929625468941) (lf 666609717040283660) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 6272631650169745866760) (lf 1957999) (lf 1957999))) (node (node (lf 1224988445433233416) (lf 819744752043212816) (lf 8560280149878373056580) (lf 1224988445433233416)) (node (lf 59926403964965) (lf 136350717116456) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112082825364) (lf 105013293514772) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147497) (lf 8560027917512914272268) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282175639) (lf 864793393975787578) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135028616763703452) (lf 13154902084) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 97866467393556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 11141021734) (lf 4630683653)) (node (lf 1826977) (lf 9150341748868272947224) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1062972120894373958) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3211625) (lf 8117396152626348228658) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 113260167282716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932113) (lf 1004411577950584844) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 107761266884616) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 837759151089598488) (lf 1044956067614490716) (lf 5570207763)) (node (lf 855780147877691534) (lf 1135007169977434156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885333) (lf 891802892548751396) (lf 8120885333) (lf 8120885333)) (node (lf 2056315) (lf 120955675049996) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 14228414548) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297241) (lf 113262180548666) (lf 136901614297241) (lf 136901614297241)) (node (lf 942147) (lf 15571083368) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 7231952420594004721684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 828755797709619242) (lf 2617368583)) (node (lf 4362346521) (lf 8855256894083166552088) (lf 4362346521) (lf 4362346521)) (node (lf 1630345) (lf 1004392885984198664) (lf 1630345) (lf 1630345)) (node (lf 8255266891) (lf 1062964973599031378) (lf 8255266891) (lf 8255266891))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 8117513246216660074546) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 11274649640) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410819158163) (lf 860280997248581652) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 7453313342881852227592) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 1080953531236483100) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606373) (lf 1117005965339246636) (lf 12416606373) (lf 12416606373)) (node (lf 104576584825607806998102042) (lf 12819152934) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020102025499227553884) (lf 8117450174931155845132) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107389979) (lf 6715299469142098378768) (lf 6107389979) (lf 6107389979)) (node (lf 12550758555) (lf 131954281152576) (lf 12550758555) (lf 12550758555)) (node (lf 1990819) (lf 990896933328093234) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 8707610890496253411364) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 8560118002699601379364) (lf 155655)) (node (lf 10478164980977407000588) (lf 9150368766067990708240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564855) (lf 1117012562409111628) (lf 1564855) (lf 1564855)) (node (lf 1062977070777794724) (lf 105015709433912) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 9740061028098951421956) (lf 3195219) (lf 120959433146436) (lf 9740061028098951421956)) (node (lf 55528357437477) (lf 117657945423896) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576127045770) (lf 945830694914506760) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792233005) (lf 7231754255613330292744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745239183) (lf 3539327) (lf 8707854095871248138296) (lf 11745239183)) (node (lf 32438747488267) (lf 11274911784) (lf 32438747488267) (lf 32438747488267)) (node (lf 5704818709) (lf 1004413777510744084) (lf 5704818709) (lf 5704818709)) (node (lf 7986667575) (lf 6789068428839538032652) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 136350381572140) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 1080959575597350958) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556749) (lf 891806191083634730) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105535) (lf 90169885884436) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3408175) (lf 1044925281288912932) (lf 1335443)) (node (lf 8117288054694580748428) (lf 7084252369413516525592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 119860995244116) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 909835982755938374) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 3244381) (lf 129756465823826) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 95667980976156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 860280996711710732) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 7231862342004387381256) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 954870333050617872) (lf 1062957271984472132) (lf 79724190736521)) (node (lf 11068532857727317475340) (lf 9298275998224501112872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151175) (lf 1004396186398179364) (lf 5839151175) (lf 5839151175)) (node (lf 8121131065) (lf 6789149493632830849036) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159239) (lf 12886237248) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 12214435894) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 14966898758) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 111060607123476) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 1826971) (lf 83567984345112) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 136355548954736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 1004418179181199434) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624500363) (lf 3178861) (lf 7748515314347014651954) (lf 13624500363)) (node (lf 57727112241189) (lf 119857237147676) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 1004418175020449804) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200706664) (lf 120955406614536) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 82814444134824463330082835) (lf 1116999920173121560) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959233624260750) (lf 12885426220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 189124053745748) (lf 945860936114782244) (lf 189124053745748) (lf 189124053745748)) (node (lf 16980599027) (lf 6789203536828359393292) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715094446217) (lf 14631329882) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 9150566947541339553850) (lf 12416524441) (lf 12416524441)) (node (lf 1925349) (lf 1564788) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 828743703081713684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 111062620389426) (lf 10134560903)) (node (lf 12953329821) (lf 102264782405656) (lf 12953329821) (lf 12953329821)) (node (lf 1908873) (lf 12818907144) (lf 1908873) (lf 1908873)) (node (lf 15906726091) (lf 122609640308818) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3342709) (lf 990889782341763122) (lf 702640716170477700)) (node (lf 128104447402121) (lf 7822203205952626606120) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929188018558074372242) (lf 9932890132) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 828737106011947016) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981044251920580612) (lf 837761900606865448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 1117009263874179116) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139083) (lf 1004410480183771174) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 7453376395475658784780) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 9297843639466133225488) (lf 14698127515) (lf 14698127515)) (node (lf 12953542813) (lf 954876376337989708) (lf 12953542813) (lf 12953542813)) (node (lf 7315726437) (lf 1062954527366152242) (lf 7315726437) (lf 7315726437)) (node (lf 3391763) (lf 107763145932836) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 7748515306650433257508) (lf 1106053)) (node (lf 10537361549) (lf 954842291477512208) (lf 10537361549) (lf 10537361549)) (node (lf 1441222253865320504) (lf 1117024657037197388) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274567) (lf 909834883244310596) (lf 7047274567) (lf 7047274567))) (node (node (lf 92919001325703) (lf 3424599) (lf 111063962566726) (lf 92919001325703)) (node (lf 10773348921001831055364) (lf 138548666662936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 1004423672310235144) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 102265520676922) (lf 7453376426261984362564) (lf 11745222791)) (node (lf 129205167055019) (lf 113260972589096) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 990896931314827284) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8707529812508821061644) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 837769597188259894) (lf 1677910035) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 9150539919346505515054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492372788973043788) (lf 1004423674591936554) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056383) (lf 8560027921910960783380) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3277107) (lf 6789167522324991524902) (lf 872488965)) (node (lf 221199) (lf 756688303235072024) (lf 221199) (lf 221199)) (node (lf 11953868503918561476612) (lf 138552693194836) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642281) (lf 1004418178912763974) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033271307) (lf 3514795) (lf 14764900444) (lf 5033271307)) (node (lf 100616656707719) (lf 9150404801462079504412) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920488879339913230) (lf 14966423564) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 91268592222216) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 13087408144) (lf 8707854103567829532742) (lf 9731940489)) (node (lf 11142328850567594852390) (lf 11677319212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 118211661586583) (lf 14966620196) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 6567806579146423091212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 1335372) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 117659958689846) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 14094426194) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 129752305074196) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 108863060230186) (lf 13221601413)) (node (lf 1564815) (lf 1116976278525018136) (lf 1564815) (lf 1564815)) (node (lf 13893165191) (lf 122604673818632) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 1062960575552520266) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42332338626571) (lf 3285391) (lf 7748524321546269409330) (lf 42332338626571)) (node (lf 31338833158153) (lf 783718697226567720) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222141603906) (lf 1062926485121916940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 7305712368694143107080) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 14161191059) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 113254932774956) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 189124053745688) (lf 1004423674189283364) (lf 189124053745688) (lf 189124053745688)) (node (lf 16846315739) (lf 7453313345080875483148) (lf 16846315739) (lf 16846315739))) (node (node (lf 828750302635278484) (lf 16644595832) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136902151184537) (lf 12885524544) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925351) (lf 1004403883919212594) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 8560172037099036901396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 129754318340146) (lf 11208417415)) (node (lf 864779649611399312) (lf 9150449835259330035736) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 58829174317131) (lf 1004400582565707784) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250187) (lf 1062972122370768988) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771370446980) (lf 3187075) (lf 8117450199120411656248) (lf 85771370446980)) (node (lf 128105521160329) (lf 819747496258879528) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241820755) (lf 801722103908155412) (lf 6241820755) (lf 6241820755)) (node (lf 1126035163082014898) (lf 8707745983091911983112) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10268876947) (lf 1116999921246863400) (lf 10268876947) (lf 10268876947)) (node (lf 1351829) (lf 14630469676) (lf 1351829) (lf 1351829)) (node (lf 9224371956933029675210) (lf 1004423674323501094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910172) (lf 7748542315054057996300) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 85771570872336) (lf 14698111115) (lf 14698111115)) (node (lf 16980074653) (lf 1080977167783411788) (lf 16980074653) (lf 16980074653)) (node (lf 7852630117) (lf 882806688410271800) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 120957285662756) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 882795694703280164) (lf 1597573)) (node (lf 121506840682645) (lf 7896161305839299887120) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 117661569302606) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1004423676336767044) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 3293529) (lf 129755660517446) (lf 9731907717)) (node (lf 1026913085091496068) (lf 756690502258327580) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551710733) (lf 1062924286098661384) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957302051044) (lf 7231790284410349322248) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187857) (lf 734170311808974864) (lf 909834884653596740) (lf 1187857)) (node (lf 1053937981793255562) (lf 9150539916047970631720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112149942421) (lf 1044916484390510612) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 6789140486433576091660) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 12215148598) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 12819251250) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 8560036929110215540756) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 108862791794726) (lf 1409392645)) (node (lf 1319067) (lf 7600815246673852039192) (lf 1319067) (lf 1319067)) (node (lf 15369674949) (lf 119861129461846) (lf 15369674949) (lf 15369674949)) (node (lf 13282196222757368004648) (lf 1044943978019749958) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9597722763) (lf 3260771) (lf 7231952437086679138354) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 9150449837458353291292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714439) (lf 882782499154460684) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 6789167505832317108232) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 878294296514854936) (lf 8707908148962381332554) (lf 1204243)) (node (lf 96218744414351) (lf 100060658843692) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 1004403882979688484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477880) (lf 107761535320076) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3825410069) (lf 138551552344140) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719529) (lf 9150666024534118629430) (lf 106115288719529) (lf 106115288719529)) (node (lf 827459) (lf 14967079004) (lf 827459) (lf 827459)) (node (lf 1157563659344281792) (lf 7748434233061047418900) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 11409457194) (lf 7231862348606289805445)) (node (lf 2214830105) (lf 95667712540696) (lf 2214830105) (lf 2214830105)) (node (lf 1630405) (lf 860268901815189512) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 122609103437898) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3457393) (lf 7748542335944778924082) (lf 42333143965709)) (node (lf 10920940896786378440740) (lf 92364077367336) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 120410953392339) (lf 860277698713649172) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 8560090965708674318344) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 107212853313564) (lf 14161240211) (lf 14161240211)) (node (lf 16308953267) (lf 622636) (lf 16308953267) (lf 16308953267)) (node (lf 51133398212635) (lf 1062972118612672548) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 828739305035202572) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 116561118134336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 1004411580500721714) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 8117513229723985657876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3457357) (lf 115461069619256) (lf 1122313)) (node (lf 352291) (lf 1116976278525280280) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 882780300131205128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 129755190820972) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3416479) (lf 8560181064089500958776) (lf 5301739535)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 51132995624981) (lf 1004403881905946644) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 8560235080896750436360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14295408787) (lf 105564055535660) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796951) (lf 1117024657037197356) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 14966669354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 8560235083095773691916) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 7822176171160722800656) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551351525532) (lf 14227767372) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852564517) (lf 1004411580903374904) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 7305712384087305895972) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 801730901410463780) (lf 155653)) (node (lf 85837127537679366701088780) (lf 954842291477250064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 1117010363385823308) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1044940129259290680) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740061023700435124228) (lf 3490127) (lf 108864805060676) (lf 9740061023700435124228)) (node (lf 1466531) (lf 8855392002071987912728) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 909832137216704520) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930637) (lf 6272523563778688778248) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301985295) (lf 3383707) (lf 8707809059874974351416) (lf 5301985295)) (node (lf 58827026571307) (lf 8855301938875533361192) (lf 58827026571307) (lf 58827026571307)) (node (lf 7852499029) (lf 1004411578487455764) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 1062924286635638792) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 1335340) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 927837185985052718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 882798991828877354) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 8707908114877520871436) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3457325) (lf 8560280132286187012132) (lf 1204363)) (node (lf 121506572181645) (lf 136349106503696) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 138552290541646) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 107764958265412) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268844169) (lf 3490139) (lf 13556940874) (lf 10268844169)) (node (lf 56628540153895) (lf 10469343260) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249052438445024641036) (lf 860277698176778252) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211023) (lf 90169080578056) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784716) (lf 837759150552727568) (lf 990899677946413124) (lf 1224996691971784716)) (node (lf 59926403964941) (lf 138549740404776) (lf 59926403964941) (lf 59926403964941)) (node (lf 990909030104334484) (lf 122605479559188) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658034805) (lf 8707601870102859120652) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429659287) (lf 12483584058) (lf 14429659287) (lf 14429659287)) (node (lf 31339772715033) (lf 8855301946572114755638) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297944732) (lf 13154115652) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 101165002326036) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 801732000922091558) (lf 4630814725)) (node (lf 1269911) (lf 783709901133545496) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 131956025983066) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016103) (lf 108864469893190) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3260777) (lf 8560118010396182773810) (lf 13624270987)) (node (lf 1384489) (lf 116558702215196) (lf 1384489) (lf 1384489)) (node (lf 1974417) (lf 909832137485139980) (lf 1974417) (lf 1974417)) (node (lf 1657386792662171752) (lf 108860778528776) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570224147) (lf 878307490654584856) (lf 1062977063193772136) (lf 5570224147)) (node (lf 1071961176664260774) (lf 12482723884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167513) (lf 1004411579561197604) (lf 5839167513) (lf 5839167513)) (node (lf 8389615707) (lf 127552744914956) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462601) (lf 14228676692) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526441) (lf 116560715481146) (lf 12953526441) (lf 12953526441)) (node (lf 942115) (lf 15839256684) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 7748461254658811691028) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 101167015591986) (lf 4764852231)) (node (lf 4362346513) (lf 9150404799263056248856) (lf 4362346513) (lf 4362346513)) (node (lf 1908933) (lf 747672311309844488) (lf 1908933) (lf 1908933)) (node (lf 7181262891) (lf 1062964968028889170) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 8560235103986494619698) (lf 81000834017453136196747268)) (node (lf 128104447402149) (lf 1080956277062205480) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361377491) (lf 765693306889125908) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 7748461248061741924360) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182728842672787832836) (lf 1116982328255512604) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606357) (lf 1135020364117164076) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439179) (lf 14966636582) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 8560172032700990390284) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 83572547584016) (lf 10537361555) (lf 10537361555)) (node (lf 16845856939) (lf 136352327729216) (lf 16845856939) (lf 16845856939)) (node (lf 1597603) (lf 1004423675128807474) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 93469494558756) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 8707691955289546227748) (lf 155659)) (node (lf 10478164982626875768844) (lf 9150404794865009737744) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564847) (lf 16107044940) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 122607895478328) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432583) (lf 3277139) (lf 127556503011396) (lf 84122371432583)) (node (lf 10773096719422698307588) (lf 119856968712216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053962173196812426) (lf 1004418174752014344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630630988) (lf 7453115184498247565320) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892722831) (lf 89619861889040) (lf 990893080876646456) (lf 13892722831)) (node (lf 90068884478223274941366282) (lf 1080956277062467624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852433429) (lf 945860935041040404) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 7231790286609372577804) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408773) (lf 138549404860460) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 1116988373153185838) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995575837) (lf 909832139498405930) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 6567779561946705330196) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1062939679798427684) (lf 1597587)) (node (lf 270363) (lf 702645109854011416) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 9150566961834990714964) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 1004413780866187334) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3277149) (lf 14093811794) (lf 1138699)) (node (lf 100617059377319) (lf 7084369465202851627036) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556239) (lf 765688908842614796) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194343) (lf 8117306057544056471560) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 963859940119330832) (lf 8707773038774536716358) (lf 9731956877)) (node (lf 1351139264859291660) (lf 864786790262095916) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7986667591) (lf 11006369828) (lf 7986667591) (lf 7986667591)) (node (lf 8658034793) (lf 7231871351402665394188) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429642887) (lf 13087801408) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 1116992771199696950) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 13557555274) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 115458653700116) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 97867943788586) (lf 13221568645)) (node (lf 1237135) (lf 927825091356885016) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 138554572243056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 990902975072010314) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 8707746006181656166450) (lf 7453250302387237781643)) (node (lf 31338833174537) (lf 131951865233436) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757764691) (lf 990868890211549196) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507192107241) (lf 127552476479496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 756694358065217564) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1080969471201902636) (lf 1466419) (lf 1466419)) (node (lf 189121772027928) (lf 945846088077295652) (lf 189121772027928) (lf 189121772027928)) (node (lf 16980599019) (lf 7305712370893166362636) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349897) (lf 16107462768) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 131953878499386) (lf 16711622825) (lf 16711622825)) (node (lf 1990885) (lf 950367) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 7453367392674450538516) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 115460666966066) (lf 11208302727)) (node (lf 10805780625) (lf 864774696439644184) (lf 10805780625) (lf 10805780625)) (node (lf 127556637982856) (lf 9127583752) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726059) (lf 1044956066809110620) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 3252619) (lf 1044932977870307378) (lf 702640716170477700)) (node (lf 101716168319113) (lf 95668786282536) (lf 101716168319113) (lf 101716168319113)) (node (lf 8929206032956583854226) (lf 14966489108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 7453367386077380771848) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 878307491728326696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515685) (lf 1135023662652096556) (lf 1515685) (lf 1515685)) (node (lf 121510733373595) (lf 1004411579695415334) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050861) (lf 8117459182130410602508) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550627475) (lf 6198808649475800924176) (lf 12550627475) (lf 12550627475)) (node (lf 16980123835) (lf 963883575726948428) (lf 16980123835) (lf 16980123835)) (node (lf 7852597349) (lf 1062972119552196658) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 108862657576996) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 8117450188125295378468) (lf 1138821)) (node (lf 121506572230797) (lf 9664299024) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 1135043453861691468) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1004413780731969604) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778631) (lf 3178841) (lf 115462009143366) (lf 10268778631)) (node (lf 10773348923200854310916) (lf 9150666008041444212760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 1044940126038065160) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 6051198663690790535176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 105564055560256) (lf 8707755023276515573828) (lf 13892706439)) (node (lf 129204361715851) (lf 9150512894450206359592) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 990873288258060308) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 6125057699778824273932) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 864791194952532022) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 117659421818926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788973043740) (lf 1062972119015325738) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023663) (lf 8707601874500905631764) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 97867675353126) (lf 1409359877)) (node (lf 188431) (lf 6715371531134182948888) (lf 188431) (lf 188431)) (node (lf 11953940561512599404548) (lf 9150666041026793046100) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 990900782491205702) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885804043) (lf 3162467) (lf 129757942218856) (lf 2885804043)) (node (lf 127005875314855) (lf 102265050841116) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893198023) (lf 860285394758287372) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 1116982327450206224) (lf 1044943972986585158) (lf 10805715085)) (node (lf 11142328850567594852366) (lf 1116988373152940076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 860285396368900132) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956185273) (lf 765688910251900940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910037) (lf 1597516) (lf 1677910037) (lf 1677910037)) (node (lf 12416639145) (lf 131953610063926) (lf 12416639145) (lf 12416639145)) (node (lf 1827023) (lf 14966997074) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 9933062164) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 120957688315946) (lf 11074183301)) (node (lf 1826959) (lf 1134990677302935576) (lf 1826959) (lf 1826959)) (node (lf 15503909063) (lf 14966227007) (lf 15503909063) (lf 15503909063)) (node (lf 16175145129) (lf 1062960569982378058) (lf 16175145129) (lf 16175145129))) (node (node (lf 42333143932939) (lf 3375473) (lf 8117459203021131530290) (lf 42333143932939)) (node (lf 57728185999397) (lf 819747494782402600) (lf 57728185999397) (lf 57728185999397)) (node (lf 102157552558725185994768402) (lf 1062972117002059788) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177961) (lf 7453286321284087955464) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 12013723795) (lf 12013723795)) (node (lf 11289920815357025861650) (lf 116553870311468) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 189124053729304) (lf 1044940127917113380) (lf 189124053729304) (lf 189124053729304)) (node (lf 16846250203) (lf 8117396131735627300876) (lf 16846250203) (lf 16846250203))) (node (node (lf 828746454143238280) (lf 16912769148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614182553) (lf 1080969471202000960) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990887) (lf 882803389875388466) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8707745989688981749780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 107764488110136) (lf 13355901063)) (node (lf 1335331) (lf 954846689524023320) (lf 1335331) (lf 1335331)) (node (lf 43435877294091) (lf 860288693024784392) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846250155) (lf 122610311397468) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771571798148) (lf 3219847) (lf 8560172056890246201400) (lf 85771571798148)) (node (lf 828755251310133384) (lf 7822239234749645635624) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5704933445) (lf 1004400583371014164) (lf 5704933445) (lf 5704933445)) (node (lf 66528306159701) (lf 882780301540491272) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117108257235091) (lf 1134999476013858856) (lf 117108257235091) (lf 117108257235091)) (node (lf 101167016476820) (lf 16107044908) (lf 101167016476820) (lf 101167016476820)) (node (lf 8191345281055680184474) (lf 1062972118746890278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 8117477196528920117260) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 9150287701274697891856) (lf 14698373275) (lf 14698373275)) (node (lf 1581213) (lf 1117005965339246668) (lf 1581213) (lf 1581213)) (node (lf 7315693637) (lf 1004410481391730744) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 127554355527716) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 8117459195324550135844) (lf 1138823)) (node (lf 10805813389) (lf 116557896908816) (lf 10805813389) (lf 10805813389)) (node (lf 1597507) (lf 9150548944137946316878) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1044942878508122180) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325701) (lf 3342681) (lf 13288505414) (lf 92919001325701)) (node (lf 1368103) (lf 756690504405811228) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 105012488208392) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554573168874) (lf 7748299118475156291592) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 8117513256112264724548) (lf 9346855575561)) (node (lf 1053944578863022218) (lf 117659019165736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510330671253) (lf 1062954525352886292) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 7231862344203410636812) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 13087719478) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 7822257256844736544822) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 14966734898) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 93468420816916) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 120957419880486) (lf 2483134469)) (node (lf 1319063) (lf 8043537104443686584344) (lf 1319063) (lf 1319063)) (node (lf 14295801989) (lf 9150566962934502342742) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044840) (lf 1044943972181205062) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403029131) (lf 3309923) (lf 7305739413381651562546) (lf 10403029131)) (node (lf 8486322024707362447522) (lf 954848888547278876) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 1004410478438940684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 8707628889501600137224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 89620398571544) (lf 1062960570519355466) (lf 1543675923)) (node (lf 131403384971431) (lf 954863182198259756) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 882810541331480612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708339384) (lf 108861046964236) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214797321) (lf 13825761358) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719513) (lf 9298276005921082507318) (lf 106115288719513) (lf 106115288719513)) (node (lf 876647) (lf 15570108479) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 8117369114535909539860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3178821) (lf 6789203553321033809962) (lf 1105927)) (node (lf 2214830097) (lf 7084369463003828371480) (lf 2214830097) (lf 2214830097)) (node (lf 15637995717) (lf 666607518017028104) (lf 15637995717) (lf 15637995717)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795))) (node (node (lf 42334217707533) (lf 3482023) (lf 8117477217419641045042) (lf 42334217707533)) (node (lf 10920940896786378440712) (lf 927833887449907240) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605092925651) (lf 738671709124853780) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 8707664918298619166728) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 954870333855924252) (lf 14161436819) (lf 14161436819)) (node (lf 16308986035) (lf 131948912148524) (lf 16308986035) (lf 16308986035)) (node (lf 104575551798932480008470554) (lf 105014367256612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 7305793435686459179020) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 5756068777307456864272) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957843482) (lf 9150539929242110165056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925315) (lf 909832140035276850) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 8560235087493820203028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666164741) (lf 3490125) (lf 120958627840056) (lf 22541666164741)) (node (lf 417827) (lf 1134990677303197720) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 1004410478170505224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 129757338304620) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239499) (lf 3441021) (lf 8707755016679445807160) (lf 3154239499)) (node (lf 1044936279962468488) (lf 9150422822457658785832) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 882786897200971796) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 945830696323792904) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 86321931657349) (lf 10939367468) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 1135043453861691436) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 860285396771553322) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 8707809035685718540300) (lf 1007727) (lf 1007727))) (node (node (lf 18143888187405) (lf 92368640737296) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1080980466318344268) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 909832140437930040) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 7453286336677250744356) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 7231952429390097743908) (lf 286725)) (node (lf 10478164982626875818004) (lf 9664036880) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581247) (lf 1135024762163740748) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 1062954527768805432) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740061028098481635332) (lf 3539279) (lf 111063828348996) (lf 9740061028098481635332)) (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 909801897895477256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 3408255) (lf 945857084602859576) (lf 9731956875)) (node (lf 32438613270539) (lf 9150449844055423057960) (lf 32438613270539) (lf 32438613270539)) (node (lf 6241820693) (lf 909832138022010900) (lf 6241820693) (lf 6241820693)) (node (lf 8121147479) (lf 6051198665889813790732) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295441557) (lf 1597484) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730988573316399126) (lf 954858784151928878) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398229021) (lf 1004410480452206634) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 1044912087149379596) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3506477) (lf 8707854084876131860516) (lf 1335435)) (node (lf 14832345237) (lf 138548129792016) (lf 14832345237) (lf 14832345237)) (node (lf 1614019) (lf 8043744303011894837332) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 122608700784708) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342585993) (lf 3539291) (lf 120960372670546) (lf 11342585993)) (node (lf 56628540137479) (lf 783712102170083356) (lf 56628540137479) (lf 56628540137479)) (node (lf 12249124504285601103884) (lf 738667311078342668) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584210991) (lf 6567779555349635563528) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784712) (lf 864780748316999696) (lf 8707908145663846449220) (lf 1224996691971784712)) (node (lf 59926403915789) (lf 9150666016837537234984) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960574849172) (lf 1004393987374891044) (lf 120960574849172) (lf 120960574849172)) (node (lf 8121131113) (lf 6272640659568023879692) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 9150449851752004452406) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297895580) (lf 14966882372) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658067521) (lf 107762072190996) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 7231952430489609371686) (lf 9463472261)) (node (lf 1269903) (lf 819738698689380376) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 136354072559706) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257833) (lf 122608835002438) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476885643) (lf 3309929) (lf 8707691962986127622194) (lf 11476885643)) (node (lf 31338833174565) (lf 9150539909450900865052) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107815056) (lf 945860934504169484) (lf 16107815056) (lf 16107815056)) (node (lf 1657395039200723052) (lf 111059801817096) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570256915) (lf 10939990040) (lf 5570256915) (lf 5570256915)) (node (lf 1071961176664260750) (lf 105558217064492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120885273) (lf 909832139095752740) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 129751768203276) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954912905) (lf 14362894422) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 117660227125306) (lf 12953526425) (lf 12953526425)) (node (lf 106994141370981130044981282) (lf 15838576735) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 8560117993903508357140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 107764085456946) (lf 4765048839)) (node (lf 10805813401) (lf 7084387477402337886232) (lf 10805813401) (lf 10805813401)) (node (lf 1613961) (lf 1004393985495842824) (lf 1613961) (lf 1613961)) (node (lf 16040960235) (lf 1062972121699680338) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3277173) (lf 945853786067976242) (lf 86321394720907)) (node (lf 101716168335497) (lf 1116985074618040360) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056162730178) (lf 1004396185324437524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 8560117987306438590472) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980732527781374738436) (lf 1116999920441557020) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466533) (lf 14227767340) (lf 1466533) (lf 1466533)) (node (lf 138003542139091) (lf 1004400584578973734) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599021) (lf 8707745985290935238668) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361547) (lf 8855121781696298680336) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 138551351017536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 1044932977064665138) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 97867541135396) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 828752499174735908) (lf 286739)) (node (lf 86322065875085) (lf 837748700628860944) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 16643981388) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 891820484734795844) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454791) (lf 3293523) (lf 129755526299716) (lf 92918464454791)) (node (lf 10773348923201055662114) (lf 131951596797976) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8634058124478159274122) (lf 990896930509520904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016382146554406048989228) (lf 8117197971152999383048) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 89620667195420) (lf 8707908139066776682552) (lf 11745222795)) (node (lf 90068884532266470469812234) (lf 1116985074618302504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 945837291984273428) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822122132367603810436) (lf 11678277678) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 113261375242286) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 945860936517435434) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 6789140490831622602772) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3522863) (lf 93469628776486) (lf 7158066364012550996100)) (node (lf 270351) (lf 85772107743256) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 131955623329876) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 945864786217418822) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3293533) (lf 127558113624156) (lf 1812045835)) (node (lf 96218610196615) (lf 819740899189112860) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322848423038629232654) (lf 12818939916) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194319) (lf 8560027915313891016712) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 981874338628845584) (lf 8117513257211776352326) (lf 9731956873)) (node (lf 1351139264859242508) (lf 927837185984806956) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 103367511432038389123694614) (lf 12819136548) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121032761) (lf 8560036924712169029644) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429905047) (lf 1116999922857476160) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 116560447045686) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 13556768842) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 120956211920916) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 101166478721066) (lf 10000375941)) (node (lf 1564823) (lf 10200907800) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 138555109113976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241449) (lf 1004423676739420234) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 3260781) (lf 882803391284674610) (lf 1155085)) (node (lf 57728185999399) (lf 136349911810076) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026216531) (lf 1044940126306500620) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 129751499767816) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 89620667007004) (lf 10403094675) (lf 10403094675)) (node (lf 32439284424723) (lf 1116998268757737516) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248285167640) (lf 1004418176631062564) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599003) (lf 7748434228663000907788) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (node (lf 1876163) (lf 1826932) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 7748515297854340235284) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 120958225186866) (lf 11208351879)) (node (lf 12953329817) (lf 105563317338136) (lf 12953329817) (lf 12953329817)) (node (lf 1663051) (lf 14966390792) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1062970471157170268) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174300680324) (lf 3424633) (lf 7453367412465659838520) (lf 79174300680324)) (node (lf 128105521160357) (lf 9150368779262130241576) (lf 128105521160357) (lf 128105521160357)) (node (lf 8929206034056095482002) (lf 801722101760671764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 7748515291257270468616) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187332) (lf 11275624488) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515669) (lf 14362001452) (lf 1515669) (lf 1515669)) (node (lf 120410684874907) (lf 1004413778718703654) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050845) (lf 8560181039900245147660) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 14698111123) (lf 14698111123)) (node (lf 1532061) (lf 981897974504865868) (lf 1532061) (lf 1532061)) (node (lf 7047258181) (lf 105015306780722) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 111061680865316) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 8560172045895129923620) (lf 1204357)) (node (lf 14832345243) (lf 1116971880478769168) (lf 14832345243) (lf 14832345243)) (node (lf 1441222253865320480) (lf 116562057658446) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449927751) (lf 1004418178778546244) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342520455) (lf 3211609) (lf 120959567364166) (lf 11342520455)) (node (lf 11342749829) (lf 9298239960631389061144) (lf 11342749829) (lf 11342749829)) (node (lf 59929625469003) (lf 1044909887320743944) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 81372987424776) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892968591) (lf 119857706909763) (lf 891820486144081988) (lf 13892968591)) (node (lf 837765199679471754) (lf 116559507521576) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510330785989) (lf 1004423673115541524) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 6272631652368769122316) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 878307492667850806) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 105014769909802) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 91269397528596) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 101166210285606) (lf 2483101701)) (node (lf 778255) (lf 7084306412609045069848) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 9298239993616737894484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 990900776048754758) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885902347) (lf 3195235) (lf 15570206824) (lf 2885902347)) (node (lf 100617059360903) (lf 864776895462899740) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 1004400582834143244) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 93467615510536) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715081) (lf 1134996725959720976) (lf 8707809069770579001418) (lf 10805715081)) (node (lf 11142328850567594819598) (lf 1135002771930857516) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 1004400584444756004) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200477928) (lf 97865930522636) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 31337759285257) (lf 131952334995532) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 136351656640566) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 14765514844) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 7305712375291212873748) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 127554758180906) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 7084333434206809341976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 860264503768612872) (lf 14430036103) (lf 14430036103)) (node (lf 16712016041) (lf 1062972121162809418) (lf 16712016041) (lf 16712016041))) (node (node (lf 15944059559941) (lf 3408241) (lf 8560181060790966075442) (lf 15944059559941)) (node (lf 57727112224777) (lf 837761893560320040) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 105012756643852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 7748434226463977652232) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 117653516156972) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1062954526426628132) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 8560117989505461846028) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278472) (lf 16913031292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405433495704) (lf 1116998268757835840) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1892547) (lf 1004410480989077554) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 8560181044298291658772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 108863999754296) (lf 13356032135)) (node (lf 303139) (lf 10201169944) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 828737104602660872) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 1062977062656868447) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3375485) (lf 8707746009480191049784) (lf 1171471)) (node (lf 1044936279962468516) (lf 100066832859176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7852433491) (lf 860288693830090772) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 8560181037701221892104) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312403) (lf 100066497314860) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 16643981356) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 122606687518758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 8707773006888699510796) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 756683905188560912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2072769) (lf 963886874261880908) (lf 2072769) (lf 2072769)) (node (lf 7315693605) (lf 891817741928415288) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 129753378816036) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 8560181053094384680996) (lf 1204359)) (node (lf 121506840682637) (lf 9150539902853831098384) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 119860592590926) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1044942872669577284) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268778629) (lf 3391835) (lf 120959835799626) (lf 10268778629)) (node (lf 30239724216359) (lf 7822176177757792567324) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 122604674252808) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554371817700) (lf 8707529810309797806088) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 18143082815497) (lf 756694357259911184) (lf 8707809066472044118084) (lf 18143082815497)) (node (lf 8633913991695749628042) (lf 119858042454056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960574963908) (lf 1062930883168428052) (lf 120960574963908) (lf 120960574963908)) (node (lf 9150697582724241866934) (lf 7453223273088327909388) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 1116999922186387510) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 864791189114060854) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944788) (lf 12819300408) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445859000902036996286) (lf 6567806583544469602324) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 127554489745446) (lf 4630618117)) (node (lf 1319055) (lf 92369177608216) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 131955757547606) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860028456) (lf 1062958376529264710) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476770955) (lf 3342691) (lf 7453313365971596410930) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 10469605404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974479) (lf 891817738975625228) (lf 1974479) (lf 1974479)) (node (lf 70926084186217) (lf 97865662087176) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1812111379) (lf 107212584615960) (lf 990907374527807570) (lf 1812111379)) (node (lf 131403384971407) (lf 12214255660) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553853078) (lf 1004410480049553444) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 111060070252556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825410057) (lf 13826023502) (lf 3825410057) (lf 3825410057)) (node (lf 101717107875993) (lf 105565599039546) (lf 101717107875993) (lf 101717107875993)) (node (lf 942183) (lf 15570821224) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 8560090972305744085012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 8117369126630537445418) (lf 2617319431)) (node (lf 4362346525) (lf 819738700165857304) (lf 4362346525) (lf 4362346525)) (node (lf 13356277897) (lf 1004384089891045384) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 1044950575089516626) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957888517) (lf 3506545) (lf 8560199075189475590194) (lf 24740957888517)) (node (lf 10920940896786378424328) (lf 954855485616783400) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 118211795902611) (lf 1004392886789505044) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255348851) (lf 801715508247674888) (lf 8255348851) (lf 8255348851))) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 136347495530540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 122606553301028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 7453367388276404027404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 684626311150501904) (lf 6107144219) (lf 6107144219)) (node (lf 12550824107) (lf 117660629778496) (lf 12550824107) (lf 12550824107)) (node (lf 1925283) (lf 945860937054306354) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 8560280123490093989908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 127555697705016) (lf 22541666230281)) (node (lf 1351843) (lf 113259898847256) (lf 1351843) (lf 1351843)) (node (lf 99740291233316286277107722) (lf 891817738707189768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722712141) (lf 5460866824533992112136) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301723147) (lf 3506557) (lf 8117477220718175928376) (lf 5301723147)) (node (lf 1044936279962452104) (lf 864783492532666408) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 46734814781461) (lf 1004410478975811604) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 8560280116893024223240) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537345173) (lf 13086851116) (lf 10537345173) (lf 10537345173)) (node (lf 30239992635415) (lf 7822239238048180518958) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294605) (lf 801734198536060970) (lf 51133398294605) (lf 51133398294605)) (node (lf 909407) (lf 945832895347048460) (lf 909407) (lf 909407))) (node (node (lf 51129505521685) (lf 9150341744470226436112) (lf 51129505521685) (lf 51129505521685)) (node (lf 532543) (lf 1117009263874179148) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 945860937456959544) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 7748434241857140441124) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 8117396144929766834212) (lf 548869)) (node (lf 10478164982626875817996) (lf 1116971880478507024) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564859) (lf 14630469708) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 1062950674377728056) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740061028098951421958) (lf 3162451) (lf 115461874925636) (lf 9740061028098951421958)) (node (lf 24741763391493) (lf 9298113859841822457880) (lf 24741763391493) (lf 24741763391493)) (node (lf 981897982089117834) (lf 945860934235734024) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722466349) (lf 6789032397843495747592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956871) (lf 3506559) (lf 8560280143281303289912) (lf 9731956871)) (node (lf 58827831877675) (lf 954855485617045544) (lf 58827831877675) (lf 58827831877675)) (node (lf 7852433477) (lf 909808494965243924) (lf 7852433477) (lf 7852433477)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 131952334995500) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 11677564974) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 891817740988891178) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 1062926485658894348) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3359023) (lf 8707908128071660404772) (lf 1597579)) (node (lf 14832345229) (lf 6715317487938654404632) (lf 14832345229) (lf 14832345229)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 909835989198389318) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342651529) (lf 3178845) (lf 127557442535506) (lf 11342651529)) (node (lf 88859811084653856798556166) (lf 7600842270470639566876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1004393985764278284) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 6789140484234552836104) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971768328) (lf 89619861962768) (lf 1044942873474957380) (lf 1224996691971768328)) (node (lf 1351139264859291684) (lf 9298239969427482083368) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1761367) (lf 860280998322323492) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 91268860657676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 954863182198439990) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 13289119814) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 108861583835156) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 8707691956389057855526) (lf 10000343173)) (node (lf 1564827) (lf 864774695634173976) (lf 1564827) (lf 1564827)) (node (lf 12027664488512300269574) (lf 138553095848026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 945866978798223434) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624369291) (lf 3342697) (lf 7305793456577180106802) (lf 13624369291)) (node (lf 22542605918217) (lf 117658213859356) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 945832893937762316) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 115457848393736) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570453523) (lf 13087473688) (lf 5570453523) (lf 5570453523)) (node (lf 1071961176664227982) (lf 954868679756480556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 909817291058266148) (lf 8120868889) (lf 8120868889)) (node (lf 8255135803) (lf 9396191244) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715631349909) (lf 14631067738) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711688377) (lf 119859250413626) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 15839518828) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 108863597101106) (lf 9597689991)) (node (lf 10805813393) (lf 7896044216647034552344) (lf 10805813393) (lf 10805813393)) (node (lf 15637979273) (lf 860280996443275272) (lf 15637979273) (lf 15637979273)) (node (lf 16846266603) (lf 115461539659858) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3309941) (lf 8560280139982768406578) (lf 86321394720901)) (node (lf 128105521160359) (lf 1134999473395957800) (lf 128105521160359) (lf 128105521160359)) (node (lf 8043744303020015894674) (lf 12819005460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 8707691939896383438856) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046451145187346) (lf 92369915838504) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1466517) (lf 1080980466318344236) (lf 1466517) (lf 1466517)) (node (lf 121510733439131) (lf 1004403883113906214) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 882782500563746828) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550643867) (lf 9150269686876188377104) (lf 12550643867) (lf 12550643867)) (node (lf 1581243) (lf 9150666030031676768320) (lf 1581243) (lf 1581243)) (node (lf 1876069) (lf 1044940128856637490) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 101166076067876) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 7453367401470543560740) (lf 77978150488493595035746308)) (node (lf 121506572230805) (lf 105562780467216) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441187619047669792) (lf 16912449612) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7986815079) (lf 1004411581708681284) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907719) (lf 3342675) (lf 13154287684) (lf 9731907719)) (node (lf 88255274378863047984037892) (lf 136349643374616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458688581) (lf 990866691188293640) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824868412175078228012) (lf 8559919828922833928200) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13892706443) (lf 10939293740) (lf 1062950674914705464) (lf 13892706443)) (node (lf 102816082649227) (lf 1134999473396219944) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 1004418175557320724) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 8559955859918876213260) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 1004418177033715754) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3162419) (lf 6567806593440074252326) (lf 1089541)) (node (lf 778273) (lf 9150287705672744402968) (lf 778273) (lf 778273)) (node (lf 11953940565911115702338) (lf 136353669906516) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 66528037642343) (lf 945864779774967878) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3318163) (lf 129757136912476) (lf 2885787659)) (node (lf 127005338443943) (lf 100066027552796) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879339945998) (lf 9396019212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 8707601867903835865096) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 10939924496) (lf 8560235114981610897478) (lf 88520417976457)) (node (lf 1433647) (lf 954858784151683116) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 11006631972) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 93467883945996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7896026202252887867526) (lf 113262784528460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279021593) (lf 9150539923744552026166) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 14966931530) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 127553281785876) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 107763548586026) (lf 11074117765)) (node (lf 1826967) (lf 1080947480969183256) (lf 1826967) (lf 1826967)) (node (lf 14430101703) (lf 9298276037806919712880) (lf 14430101703) (lf 14430101703)) (node (lf 16712081641) (lf 1044946171204460618) (lf 16712081641) (lf 16712081641))) (node (node (lf 15944059559947) (lf 3342701) (lf 7453376416366379712562) (lf 15944059559947)) (node (lf 57727112241161) (lf 138548935098396) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618214931) (lf 1044912086343999500) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194345) (lf 9127755784) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 12013707411) (lf 12013707411)) (node (lf 63225878470707) (lf 1135012667535654956) (lf 63225878470707) (lf 63225878470707)) (node (lf 1549304248285167640) (lf 990882084351082532) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980598971) (lf 7231952416195958210572) (lf 16980598971) (lf 16980598971))) (node (node (lf 720660063086346376) (lf 16644333688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288604825) (lf 138550948364346) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876131) (lf 860288695843356722) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 8117450179329202356244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 127555295051826) (lf 13355835527)) (node (lf 12953329809) (lf 8855301930079440338968) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 860285394489851912) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1062970465587028060) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771571798154) (lf 3449251) (lf 7748515317645549535288) (lf 85771571798154)) (node (lf 128104447385737) (lf 7084369471799921393704) (lf 128104447385737) (lf 128104447385737)) (node (lf 1744981) (lf 860285395295158292) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 8117450172732132589576) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 1080956280485314600) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416491669) (lf 1117010363385823276) (lf 12416491669) (lf 12416491669)) (node (lf 138003407790235) (lf 1004418176765280294) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980484317) (lf 8707754992490189996044) (lf 16980484317) (lf 16980484317))) (node (node (lf 12550627467) (lf 7822122127965194256400) (lf 12550627467) (lf 12550627467)) (node (lf 2072763) (lf 13825065036) (lf 2072763) (lf 2072763)) (node (lf 7047258149) (lf 122607492825138) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 115459727441956) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 8707745998485074772004) (lf 1335429)) (node (lf 88521223348365) (lf 113259361976336) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 9150539936938691559502) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 990899676537126980) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 3277145) (lf 127556637229126) (lf 84122371432581)) (node (lf 15369314469) (lf 9298275989428408090648) (lf 15369314469) (lf 15369314469)) (node (lf 51132458688525) (lf 1062954524547579912) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 6567707497755597504520) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 138549404860483) (lf 7748542345840383574084) (lf 7600842263877932630150)) (node (lf 1053944579064422562) (lf 8855392010868080934952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510330785941) (lf 1044940126843371540) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 90169349013516) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 981884785264377910) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 136351119769646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 122606955954218) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 7231871355800711905300) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 107763280150566) (lf 4630585349)) (node (lf 86441664369572614215221262) (lf 756688305382555672) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 9298276022413756923988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 1004423676470984774) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3228003) (lf 15838642284) (lf 5033517067)) (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 828739303625916428) (lf 13893197967) (lf 13893197967)) (node (lf 8855513644349823500462) (lf 6567806576947399835656) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720655664502898824) (lf 878287699444989976) (lf 8560280153176907939914) (lf 720655664502898824)) (node (lf 91277957943849737030778894) (lf 864791188308672556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951430) (lf 860288694903832612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315186360) (lf 101164465455116) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677893641) (lf 131954482479180) (lf 1677893641) (lf 1677893641)) (node (lf 16711622839) (lf 138550679928886) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 14764728412) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 7453286327881157722132) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 129753781469226) (lf 13221798021)) (node (lf 1318945) (lf 7895990173451506008088) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 630578720997998600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 111063493148746) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 24740957921293) (lf 3441009) (lf 891810590539431986) (lf 24740957921293)) (node (lf 57728185999369) (lf 864783491727196200) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 122604942688268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 8117369107938839773192) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013756563) (lf 89620667269148) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 119852807847980) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 1062939679261450276) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8707691942095406694412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302635262088) (lf 1135043453861691459) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 113262583201856) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 891817741525762098) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 8707773011286746021908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 111063023042616) (lf 7305658333200028598407)) (node (lf 319523) (lf 1080947480969445400) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 1004403881100640264) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 127556167565416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3391869) (lf 882806689819557944) (lf 3154255887)) (node (lf 1044928033423917192) (lf 9150404808059149271080) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5704933397) (lf 828743701672427540) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 8707773004689676255240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108525670547) (lf 102265520603180) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 16912449580) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 12819185706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 909804098328018956) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 756683907336044560) (lf 1286173) (lf 1286173)) (node (lf 2072733) (lf 981901273039798348) (lf 2072733) (lf 2072733)) (node (lf 7852564549) (lf 891813887665029176) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 11006804004) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 8707773020082839044132) (lf 1335431)) (node (lf 14832378013) (lf 117657408552976) (lf 14832378013) (lf 14832378013)) (node (lf 581699) (lf 131955220676686) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1062957271447494724) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 3440987) (lf 127556905664586) (lf 11342520453)) (node (lf 56628003282983) (lf 92369446043676) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928551661581) (lf 860268902083624972) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168868) (lf 666607519426314248) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10035172900632860393480) (lf 89619861700624) (lf 945863681672626244) (lf 10035172900632860393480)) (node (lf 24741897609229) (lf 131952670539816) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960574963860) (lf 1062972117538930708) (lf 120960574963860) (lf 120960574963860)) (node (lf 2039929) (lf 8117306059743079727116) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 1135007172595253302) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 7822284278442500816950) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510666338460) (lf 14966784056) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105473) (lf 6789167512429386874900) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 129753513033766) (lf 2483200005)) (node (lf 1564833) (lf 8855193843688383250456) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 136353804124246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803303) (lf 1062958370959122502) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3178857) (lf 7748461271151486107698) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 1080949679992700956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695889) (lf 891789698409218060) (lf 1695889) (lf 1695889)) (node (lf 13577380161132323242088) (lf 101164197019656) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 8707908158857985982556) (lf 3422724115)) (node (lf 131403384938639) (lf 1116992771199516716) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 891817740586237988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200363192) (lf 115458116829196) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 84122774184073) (lf 963886881576763476) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297257) (lf 12482871354) (lf 136901614297257) (lf 136901614297257)) (node (lf 942187) (lf 15570108511) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 801722105317441556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 7231952432688632627242) (lf 4764803079)) (node (lf 2214797329) (lf 100065759117336) (lf 2214797329) (lf 2214797329)) (node (lf 1908935) (lf 860277697908342792) (lf 1908935) (lf 1908935)) (node (lf 7449960523) (lf 1044950569250971730) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 3539313) (lf 909824989048946738) (lf 42334217805837)) (node (lf 101716168335525) (lf 963862685005742120) (lf 101716168335525) (lf 101716168335525)) (node (lf 133605361361107) (lf 1004393986301149204) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 7231952413996934955016) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 13825065004) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357895706) (lf 765703202493775910) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 7748515293456293724172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3959644179) (lf 6420151563962208682000) (lf 3959644179) (lf 3959644179)) (node (lf 16845856947) (lf 119859653066816) (lf 16845856947) (lf 16845856947)) (node (lf 1990851) (lf 1004418177570586674) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 91270471270436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79790579942186610048679940) (lf 3408207) (lf 129754720993336) (lf 79790579942186610048679940)) (node (lf 1368227) (lf 7896161310237346398232) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 891787499385962504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792478797) (lf 6051162634893771505672) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3154239495) (lf 3539325) (lf 8707773031077955321912) (lf 3154239495)) (node (lf 1400875) (lf 7822284270745919422504) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 891817739512496148) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 8707854069482969071624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525703317) (lf 119857706909740) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 7822257252446690033710) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605909) (lf 860288695306485802) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 8560280119092047478796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 864770297587662864) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1135023662652096588) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1004418177973239864) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 8117369123332002562084) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p38706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f32274c42b09d13e5e28585071f2d4a5e205810923194a160d19284a52b09f4024926d0b8e03ca949c27d0c3e481c00882bea52309740ed82048ff721643fd528f814609ac0e64aef8a822f72544c5411635296e2a38541151128d635586a90bc928ce20481a1072123b647788ec92d725ac52d8a35074228ca52dc3ad074e2bba4b5c3af074a0eac52d4939a51e24e41d6896aa51f0ebc1d58942a51b187c32b528b80d6011c0544f778922127c7bb52358c0e48d2944c7830f161dc257bc41d008205a491b843489d31bbc2744a7195ee29c2943c42b084a1482942c5b10e2e114c29e52838b62456493687170a794a068478fb309fa42aa274c15b09d125c64b889ad0752252293fc4290cea179293ec5d500420afa93dc239048607325d2c04900d602a240ec65d015e171418588bd1096207257bcba507520e7c57b4ba5960a0e8c5d2527980ae10fa538ca6314820e74538527782a213aa93ad26924d949ce023818d24e30074054526f9aa213c46a6526d80d60afa935c5af0b621392934c6270c461e721a8c27b06a1499e215815109d147563d791d4a4cb10ac27452638c0a03ca930c61100be18e4042925f918a1f4e45787d2a2f309fc30f82ba904f45e4413525d81ee0cd292dc67501920c6a1a3c40b068d49662f68638a4af1acc35885e4a4ab14a42a74431883a10c2929c279015e0c327c0c46b0972115a7baca2f13ce035c5284f09837a06dc7844f739ee63dd47b084911f013dd67b98f75091e3d92928c5ed0869493e13e82df072a0b027bac4951ee73dd47b9849b1eb93e7e7d181b71d7d3ae675c81b71f3d49363c587810e79492e0d1853a90371084331881b2489492601e9242a48f08e412181cea48b09e405b830ca48717cc21b4863915e218a920c2390486075291fd18f02d148f645787f0a4770ebc37e5239883a12740ff919d239a48de43287f390961fca91ac05701e548ce24d849d1d2145663149158a46317f430f91eea45f1a9420180f7066548b635286850d8948ae3d28412a45317d432e8279015e468c18592279032201a912c6e10a1604fc0b48351244720bc3f55221a3de1eb43ce521f884e16cc2d88456a43b41cc1688fe8a4371cc4399879ca43306dc2858168a42f02dc185482f91e220ba90ad2130d0a1a1c607521396b21a0c5bb5211836e3e92907d20f0bf217d4894520fa02e17c480c41d79fd20b1c81b41d383a608ec0eb520d830a1492905c15b09d90e062008380a4131f3c42e52078c0203ca902c0370865480e213806f022a115a900c60123ff013c07951fd817e121a8fdc5b10d3e00b40f18254a3f321348fbc903104d47d67c482c71f291fd647c87f4a3e709b48f8c1a303a947be3a587490bc90a6633686b681e709f414c40ef81de004c07951ed84fe0af28f5c0bf0911456613f9158a3d319c42448485004a1d442f24419880a10628f3c1dd0abd479635286c6a3c71a9414e8334a3c302fc24551df8ea2137c2ba51dd8bfa19a434c51db809a461c01651d9834209b41dd81d4a3af1d1c0f083d8a3ab1aa43ce51d38b5e101c3aa879ca3a3190c39a51cf821209bc09b48c98b8a232434751cd8a2604fc0b542918bde0a428e5c61700ca112a8e4c26b03a9471e04191c590121f3e47987cea38704c407551c184ea201c148474f898e147239fc74f0f391cee39f87830e7546fe3d78770a37b09d414851bb9196202a8dcc2d5051d46de3ae84a10d1d46d63de885aa3671dbc34d48c9919223c445951b18eba144437f51a384ea00ec8d151af8cb61a328d6c26503a146ae074820d042e09528d4c3e104a9469e219868f234b217c465c8eb119504be10d812f01d11f163e288e50dfd468e1928292a3431c6c0d6839490e721cc478885aa33f07140df8254a33b17dc0208513086d466e2ef85cb087d466636886cb0f39465e27f814102d546562fc8292a3271c6c0d6853aa32305ac8c7c80d0fdf23443f7518d8d5e0d1a8c5c74d0ae9462605e80e88f9310a43e4517d8c3e0b9c1c48071057d1f2633a80c909111f062f587cf0fa61f043e488e3118a1bf42de8638800b0014001917ca30f05340a58254a30b14d438e5183905e23c4470518188160d128bfc5b30d6a12ea8bec6e106a145ee0d083b50399205640a886f915e21ba8bcc90311a5219e47888728f7b1ef4433517790ce23c445f487991b621e240cc8f1103145d643786390f9223128b9c495211145c60d1825491171f144454007800e00048b7c611089145b631c88c18f8223028b5c6390b7a1bda418c7c5106121a63e08868a2d31c947a351678e4a18e243bc037006a3fa240dc47b10ee206a1a0c40b068121de3e48876a2cb208c46d87f6a2c3458478d85ff1e41204e4788812a2c7184c31c51618c02181c7b147e391b61f8a34fc1a7035600b234dc69f0b921a6a8afc1a9034a00b28aec19f033a00b28adc0f70249456603a82bea2af20fc48188f4882b0ff420a515581ae047a8a9cf2f064a415a8a8cf171fea0c8c7f150fd864a3d1a876d0ed21e2124c87e50ed892e1274876514f84ca06840ea50ffa29e43fc24f90eca29f126424990f4a29b17ac39386f6851f09d4147514b8f121e1c8a4c06d00e209528a3c051087d451627985011fb13c168a29147006200d47825147a28a3a4c01d8e7ca28b00cc01c803f1cfd) (ReplayFast.packedGroup 6 0x4c763b088ff8ff623fa98dc1e10e8e0f6a08fc2c7023d4c660f0855ea62f08f412581cea62b06841cb531380d647b2988c32120594c3e30f91eca61b4be420a530b83d215da984c1dd0b0e4c1e3a1855ea60b212c47e53038bea4c0619291a323761a3a96dc26502fe08a28b7c74522de1a9418088d323ee20fc96d8332a5ff07cc3aa85768d930f6c17f91808d871b243ba86c2a5fb097497dc7ab08294be63f28854a5ef04248c052f58d4212ea979c1ff1f5d4bc608492d4a5df06840e852ed91b21b1a975c1db040d4ba69558700a5cf0114972c0bf01e14b8e3a685768ee71dcc20a52e190ae237a96fc50720e54b761d4840ea5b708c41ed52d983ba1d0c264855ca5af21f43ee52d58d5e4602969c6b523014a663538334a5034a6494052d19d82141c76752cf91162182966c8bd0f854b2e3a1855ca57f092c0ea5283859e3fca400c863100149d61348418a4bb019c0348254a4a31f1c400524f8bfa195a924c26d08311f9e09186c50fce237a921c01b015148e62fb92aea46317f4946522d889e14f2915c74311d548a607c8124a44b3fa42fb8ff6a4333a1476683231d69485e7a190b306464152902c041255d47a63578342a3cf3b342f98ec0a38317dc8e0433f88160cfa8d5c04d2355207613c881ca3ab493c8f651a7883a469a8b5c5eb22d50d1613f8344a3a309fc95f42bd84fe0af28e6c27f250546de13f9274a36309ec9125195806648628b7c7a3245945562f891b094e317c48db497184b645524b5c49f249124e601b92508e971d2c8ea481b816e206a484c93912e110fe214843e920f100c92e490592d629c2481c27f246124061fe922a91f3107492148f7864a48a2479c41d240923c6020923891df198c90b48eb8b52479a472c41f22dd236e01f9194852309d4148412f808a04ba458c42923d122be02091cc91471c348e8428b84ea0a2a199c40306650c3613c830c861709e4185447f884211fa42cc26322b5111620f84448897107c225438388020e0a154c27705510a9e13b82a6866b100c19a447b884211ea1c2c40107090cde20183368663100c198428d84ea0a32149c27505250d4e13d835288270ff4209441187fa1042207c3fd081d10ce20e8432885f10742174437883a10da26ac42309a9111e20f84468893107c224444d883e1132268c42309a1134e21184d28ab716a42ad455f8b52157a257c5ad095d1fa642c87e890af216442b484990b2212241ec859107920b642c882c8fcf21643f34237916208da3fcc8b10ff121ee458887a910722c4441484b9162228a3f2c8b10fc9003e425800e9023212c40847db90961f6a3eac84b0fa920d642588348f8f22bc3e348ad915e22b244cc8af11311f6645787d8911b22bc44648d991b62362440c8db1101208e46d8822912323bc448414991f20522468c8f911ed227647c889c908323e4420482191f2208245bc903116d1f2e48187ca90fb240c43e483f920620fa45ec8d111c922ae46888aa912f234444b48a991d622a243ac8eb10e91f5e47587d6912b23cc44a480591e220123ddc8f10f75221e47888868eff24243bf48bb920a1dfa45cc9070efd22de480877e8b8b22e42e248b5916e1712459c8b50b89201645985c4900722f42e248019176171211bc803046d1ff640082368fd3201411b47cb8ffa08da0a4c7e90291003e3e5800e8f8f1f1c00747c38f86003a3dfc7bf001d1eee3dd800ea593015428d92c687b30ffc1ec43db87fe0f6a2b0c5a90ac115762d4855c8a5b16ac29644ad8b5a12b2258c5ad096111e6210847888fb108423e4477884211da26bc42309ad45162849144a54b1094952529585c24a52949c2e32525462e2d7918a974b0b845d2526d84fe49b28a3c425228d49e62129278a49716c4925527f850249fa93bc42b24ed49163319244a3fb10a48fe520b8dde482a8f0c42923c1467620e919ca34717d48d151d787fe475a8f5c42923d5472e20f91caa33701448cd51df8b5e477a8c6c40b23190d0e20583428693102c1a444bb8b6612ea18ac28106290c661408318862f0a0418b45718b5e15c2963c425087d1236214848c890f10a42434485885212121c9c40907250e5e2048396873310241cc44e5885613921f2c40707c90afe13f82be857709fc15d42c184fe0b0218dc281063513b621584ec89cf10ac27342b984fe0ae229fc5b10a7d14f62d8853c8a7716c429d439188120e421cac40907290d76141835c863b0a0418e4457884e115a244c4290911122e214848a89d710ac27545378b6214da29cc5b10a7115e62d785788aeb16bc2ba45738b5e15ca2bbc5af0aed4a7e213929ea5370f0494d527d8c0a47fa935c42b24d5496e140925a8bc7178c93e51938b62464a8d0c409234145f613f917ca58b01b48f652c391c21bf2960c3011fc50d1615c82bf0c460d1295fd159057e187c23552bd8ace09523ffc7ff046d0af62e3860125420af295dc04108694ae60b592b7a46e10d23f8c8af0fe205a240bc8ef102d4a0e0d19283039d20e64778838a56b460c1a852b3a5561bf2958c6af0db14abe37e92ad886a4aae43188e6a55304fc57b52a7a47a239a952c603087d4a8e34886930bc94a86035807508d50cfe3ce833f04a94a7e03a862908ad4a76088810d005910d620e8434a537102438881a107294a6627a850b0a0e)) (q (ReplayFast.packedGroup 6 0x47148de53d5a41210c29e8c7ad0e714f3e082810700594e6e4b892f9a5f2104a98fc1db0e8a0f6298ec719073120de384819b0705207e137840502124c7c40f918106821e1420c83f307864f5240fc81f09860fd49fa481f84de503c2618109263e02f4a03939b0502207c41b83c508321e0c58f89cd07ce0c6c2e885c90cd6504c8ff928d283120de1fa931f04de503c261881f021202f4a03829b1892312c54687a1263a0ec45d993ed106e20845b982ff019a0caa40fc26f281e130c084931f017a501c19d939b05fe0a041fa881f078a10643c1878707e60f9c9e8831b0ba217242ed866b282647fc9469411279e4ed4a0c8af928062c8a40fc109263e02f4a03939b103e4f7c3d193f92639500e3a283ff0f462a7c57a8b1126ae1c1ca0a531d84de503c2618109263e02f4a03939b0502033420c878307e60f9c9e8831b0ba217242ed941323fe4a34a018a9f15f2096498e858f1611500e1d7940aa7bf4c7c05e941f04de503c2618109263e02f4a03939b07ea1724335928d189a4f7c591481f87ea207c54853f987e60f9c1d89402903f0bfc98f80cd149a0fcc1f3832b145a29a49fc881ea83f0f9c18d5415908216b4a0a541d8c623b2ca0dc2d11fe55066a06940aa82f17ec21a53cf880a476c9e782bea82b1a8c45d5413808a01aca04926ca8230f9c92d83f304de042498f80bd280e0cec9cd84bb01e2456402693cf83424f3aa07c3c70f6a1062a06cff505a642caa05cebf20fa0b547f35409a2be00b41ab8394a80f0f9c9a054058d3e14f2a01c31b0ba20afc00880f0a3b702f414091daa80302f407853ff8a8a31029fecee7036e3f1a9fad3f5242a2dca9cdc26f07864c7c1f983e7273602f418d85d901e20054026804f06ba0dca9fdc04f05f94c7e8e780a5263d4fe641f9356a7db0e9c0ca93e98e0e0e0a98fd1cf07ea4c7c3da87b727d20fcc9f653f79e860c947f953f39e6e0c947f353f1a2b212ea9f6d3ed08d2028c9f893f327eb4854625868918154fce34d93eea7e31a6c5268b7315c20ebc90a863122194fbe9f7910d0e52450a9f7c7250e5a443a9f6c69b18922b345ba8c0d242a4fae06f8f44a7d3105c98f53e78a8a151c61353e5835a14fa87ecff721fa42da0acc15902aa09529f1c4e10b452dee343868316f5293e5298683149d4f769ee868715294f8626c8536a7bf18c485953dd8d121a1453b53d7a65a06841b381d0a63f09bc08491cf27ae0fd4202841907e60f9c1b6836b078a0ec41e3925b263e0d1c93685c70ba2130c232869727ba149429085a30aca16bc93453dd8b4a3dcc9edd3d918194c7e92d828102121e4c3cc86b50d5e0cec33786b32682006c0118027018a0954232846108d206bc34d86090a6e179426d84e30b4a4c7c9ec8f73a6c63dca9ecca750a8e2fe298fcc21189231346228acd263e30329ebd18106821e14359841907860ec493653d1821209bc9eb93d123020f0c3c28418a7af0fd462683e7179a1d141f98acd03b62dd417f83db098620fc62488f50d0a1e8c9d38760a7a310149e88a2304de04248c083410f0a10641f993d587620d149e9c011003603c29e8c3f3023203ba9e7c3c503994f363d287430b064d429e5c17f039d4f2695586f6a78f0c7c696531b86024c6a9e2c3db1082213a9c6d38d08654f0e3358318a7831a94180832b103e208c8fb8853066608b497d53bf8e8e4c629dec3010656207c41191f710a60ccc3ba8414a77747dc4268412a773035c78b539987b64e6410347c384b61e8c06c87c2a76f3eb41108f40a76b044415a8346a76705cc0c1802ca763011407453af89b214ea9cfc6b5273d4eb6339831aa7571d0c3b053a9a73208129d3cacd0b1e30329d2c1a5072105de0f1817704514e8e0d6853c907b20f43bf53a1a53a0d1a9cfc115068d4e763d1825b0d0a035c3f348858fd2221296bd2d702492f263a2874317914e6e1dc8419272b1e0c3c29394a7331fe4423531d83b61d1498e8206a31301348c4522d834648b29cbc8c111654e56155834704960e5a9c9c4d923254b4e08a92d2a7231f6c432538f8ef61d829c6c6392717230442e538980a24a929c3c04724ba00b29c2d25d01514e0e2e48318a6b74d6c257420382c2080a9c0c84b0abd4dfe20a820723f71fe442a4831a67a10d23e1c68326bd064e07391fa8323064c0c8835110621f0a9bec6a523c6209c362537b83c607940165379834614f243fc89d10fd4dde34788cf8fb6233a9bac7a526954dce7a08f39091e3cf243ec87d095d4dc6249908ca6df1c4c3ce536d88de4dae35384ae8dd31ba43ce53698d4e0cca9b3c63926cb23044045363a6c6127424b9084a6c74224249909ca6c309940ea535f81ee1a943f3535d8f4a10529add2d702454d6607b8122a6af076c3a283daa6ab19ac18b51718b6245c29a9c7a526a310549a7c761269b2344427534b84c6036c993534982f605bc016534786020f6a364c0f504621b229a2c17f03a54d0e007887108954c8e3d59322a6830d041a386b106354cfe1189326a67b2044432533ba3ee1f7299cc74708de157a99bd15f072d4cd608184b0a6671d542bc53318af215dc26c85a4a65f09ac09b532d83420e52995c0f7264d4ca602680eaa64f105497c8122a64b1a94991d2fd26434b84362531f8d061e8c2c781dd0e8611bc3b093050abd) (q (ReplayFast.packedGroup 6 0x18e445f87bd11ca112c25385291a16519c28a8cef1a2209ec3708ccd100a15dc32c91ea93c3017c16184ef006606dc04287d10f9e1fbc44b880913c239dc6c6839b143232f26c6ce77036e524c92a8e5d232a519c09f8de693c30b0c019805f036e02143e887ef03f62784a338ded027e05a26c5c44b0b7a13526c3c44b09aa3516445886c9a0b17bc9b3829099c33584a4b8c7d1ac2525c71c87970f121cd467f81b71c861c9454745c18c8a11942e04ccd8bd618e446188bd0dee160c6224cc5806a0a42651c24d047e06140e74a198bf246f24f0c05f010a1f343de861103f6112c2948e6693bf006c07640d39ac2034c23286450a32091c3c892c90aea1e24204879708161014231873513be0ae415d801b0ba2122c0c2890507aa380424b8dfa93bf191423185c18a321e243cb8735292e093429e85c118fa324c64d8c870e4a20ee2948c3e8b830b0c2e047fd9bea14a46fe45c1a92e369c6de8db11b92017c30885290bd61c948ba844a8b73151450f40d39ac2191423180d319cd0fee8e2828e866f1e242048797080a328a0fdc5eb0e4a4982069c46518d208fc12681cf0072358427780d3036e16e416188a300be02143e687d110321ef43f785c1143204f409d816d019a0fec0fd80d901be277c4f0833711ca354c1b28de6866f16b408186a719661ff4415883b108e220419b838526d61de41ec924493c3094411f8409026e278265ecd5305be380a659c5ad020608da4efc251047e102c09b89de943300e40b445c180721702451d4971b4d170609f80850fa21fbc0b445b9a92e101c204840b05720aec02d801b003a17442e9831d06ba06dc01c84ef114638e46c38dd704f202bc09f81690fd648f43dd88e70b721704a378e42914706dc01c84ef083e228c13d813f02d21fac3f687bb0f9e034404048a3883e182c01c8de71af609e405788a31bba14a40a093428f7f21a43df48a3819a1e2411f82470a2a08a46f088a31bda07fc3928a2e81a7525c204840b14320aec16082c300b6034c0db8039010a1f3c404829081a700e471c81b701a602142da93de943309343c4823f08121e5c202860b143238e40e780d305860b447018ca38e6a0f52069c1b700be107c01c84ef010a1f343de844b0a523974a3380d31bcd28662e9803909de0b5450c8ca3101e0a42651c05f00721f4c53fc1b70109286616a8407081206dc50c8dd706ba04e4a254a19827e512a3e3c6e128dd034e13a813f01a60a448de85f91ced034e403880f0f7648f4069816a8c8b525c1268407047e10243cb840b24f24b1c0088013002a00bc02a804b00a20ae416082c30ba2174c3058645063a328c244848b094e12fc2aa853d039e49943e38c9f198a32f462a81b70a5213dc53f47c78f2e093429e9265080e10241ae8ccd083e286468b8c5919b233846778d0b0bde017c13a831f015e051c3e3828e9433107c9328a19015e32cc6828c5e9433107c9328c671b1a32cc29484f701a22862682c41f063e02bc1458cb3100e321c3de85290889333671c8d8719fe34fc6eb8e2d0bde0c7c09f86e509ee0a3c26b8ca9911a203a651c40708120d741268797194632a421080b11a0a33346598e391b0e34fc6eb85ef04f2198c18f828f0a7a201c93288050dca38b2666c421080e10241ae824d0f2e317c6338c9318de09d4331831f0bde14f41479265100e33346434d058842101c204835d049a1e5c68b8cd919c233bc2f782750cc60c7c29e828f24ca201c6858ccd8dca2012659c05f080e10241ae8cb31a4e34cc13c813f0f7606dc3e680849967017c203840906ba09d465987bd0f76112c0a0813f1987149c9328ddc99671f34403808301b65082654cd051c4e362c6418d451bb6107c13c831f015e017c09f87c72841328e6668c9f197a32cc6618c55194632a420f827b027e017c05b82910f8f1f1c40754978812102ca4ac62900ea0b02a49d4930e5a1ca473b54939c061c947045491807e06d4a25548f8c9e1cd2a46c4090816522e242848729131744a43c01b0581478633491e0a90b006c0755483a3f60812a40c1bd010951fe2ff92c8a8fb12cc3e4547b90620a4aa3cc611088951de2b191e0a8eb203c91e9470a8e71dbc11383f8a8e306e40b4546f8e4a142c37e546d8a2610d2a35c1f70eb20fe252ac1b514a951a62a284d4a8cf101c204946582b61bbc1ae54638cd21a52a30c5ff228d2e8ea2880e094cb2f9c1d38ba294ab101c205840514ca29541808a46a8bf101c205944ca8bb2d341cf8b3ea8b7101c2059354a8b31b8409f945906a220cc417923d11c205a41d686fca8b30e841cf9454a8af4a9c0b4523b8dc204fca2b8351106620bc91e88e1247605a2a2bc3a3074a51560b492a70df9514e05780e2a8a31f5c405544f8cea0c72a26c0bd0629512e0b4918f05215126308944780be112aa22c03f02d2463c8de54438f121e5c39e54418c224962a1fc6e5287b051c26a543b8f121e5c39c543985261bf4a1bc8bd101950d637086fca8671e243cb8734a8630f340c281d0a85f1024205942d80d60ae2a15c3ff0e8a22daa14c7ab264f098c9935427808610bca12d33d051d1bb6140827f06851ba637686e8a8471d143b05421807e0a2aa0cc66b0d295056081936aa827222c2e254118346073aa03c7830f261b62a01c03505a217e49fcc08527bf) (ReplayFast.packedGroup 6 0x10242058d210cfa01ac16085c70ba2330c31b467da92e31f4392867e863b010c20e8275080e102420582c305aa0ae415d942f0cfa3484008801b0b8e1744637831d0dc2319c62a88070f7a20143318c8298ab101c205831d18ce0a4c18f869d18aa0fdc0784cd981a63682666c61122cd330e35c86988c6b230431a4ca38d721a6a64dcd6101a634b464d8ca3118e20448de80431c45326e16182d5285e326a651cca301a6388a651cd61292e390c30886371ac2034c1848d2d0c22010c8de880f10c610d43e988070f7a328c35c84090816326c03582c11953171c2e886989947017c26585430895325e1ce8bae991b19a48f54c7390c21b84451c8bd0df91bce28992a88cff010c37991bc8997017c0424471807e06d416893f886133684184867f114636f42658d55008611c464b942f05ca0b0c70291bd0e4e1bce40488c1288111c602186110dc209ec20e805f05aa32a463987bd100a10d421984490a1a13ec25384711cda398472885632919132e6de8d2d0dc2101c204840b09960b0c16a82b9057650bc699801b0ba2197418e8c668cff0c2433f8d531bce010ca33867d1cba0b0c646467f883a525c3798d3f1bae38f413a804328ce19f471682c30dbe13ec8de8807101e203443188bd127223e437f8d210cfe2012379cd9928ce19f416186f31aaa39840218c8d89f61ff641891bc8de719f416194670c22107420384090816132c6a486df09f61bcc16085d10ba60d74011814f063a3364693804104f2197440084348de7107420384090816016c00d801d00d60d7462f85d912720c7442d8d2704f2338233ec4070812102c15c82bb003a1ff2265c04304ea184420e91bd2382203c4048863118210d421994410c6e1bcc33e88048613525c203840908160c2473b8d9909960074035835d0ba60aec7118e431936356c73c82c3006e330c8de44cb9b323684203840908160b042e9835d029e0ae41619467292e328c2658d3f1c5a323467f4ca39aaa398468d8c8d80860a4427e88308997101c204840b0582174c1ae80230c16174415c82c31a5a107413a80430522201c407880919861ef443188c119de342c21a84330c6e36ac33e8489199a201425384cb0889321e431843486130c246de46e5815e0382184c3091a5a3684a4b80430dca325c71e942f05ca0b0c70282911012230439694408dcb34446d58ca30dca19746bb46e59a2236ac69986db0dca010c204840b199a0b0c15c82bb285e320c00d85d1190e1ef4245885b0ac610cc24d8c8c999b328c0218409081635ec6338c8706420a3c4078863086610d424d849f09de32346668c549af7010c204840b00d60b042e88cef051e203c4318db10866126c24f8db528ee32b2699cd1100861074690827b1166200c434881119060b0c1484c83a92e102420582b9057650bc02d801b0ba231f46418489094e2392688c46d1a22342a690d4970812102c3058611058201ac63e4d118f22101c3cd8409081633bc2e886770582006c18a4d0b8922010c1498cf5901e218c2194cef880e102c19083171aed0c2618482d51ab50c26a4b830899ab112c2a28084999b158c05f84eb091600742e882c0998700dc407886311e6127c2488cc298e700d46394cc38c22017c403880f10121ef43e988c111ca0214041863704be03e435d935a995300d440382909947101c205867501920c72184c4070816388c7218d5b1cf2010c1848d9518e623cc24f849119aa395c05f944e98e731cc43243098c22017c190828f100e203c40487bd0fa6230422580850a8a18e2069cd61292e101c204840b01a6171c2f385c90b96181c2ff860305760b04161805b00360074035831d06ba333421c83091c8639dc6f68d5b1cf2365420f861104f600d432e8321051e201c3de880508961b9429392651ccd0c26203840906ba102c18e83091bae34cc6f38d7b1bd2107c3088275006a1974190828f100e1ef4402844b0dbe330a184c40708120d74126879704f61b8429e92651952328c18484f51c59328e392840708160c743088ca30c72349c67088be99531b8471c8d531cba00d429484f5028e46f465484d499c3184420f87bd100a2394331865d094e12247284ccd9936325c63e8c9318be319c637865d083e184439282750dc24e5c31c4cbda6ca18da651c6110c72231c4088cc4861338e469f8dd71c8600d437087250dfa50dc14840d381a60c22322ca6718010c262328c6881a7034c3228308993f29e452bca571755191603c84630c8a1e243cb873514cd31ce408829098b300549634a67981a151453a4a57873e0e9c5ea47fd8ba60d72322c24d047e073c02a8ca3258d0c2606987971ac2525c126853d1801034e6b09497049a101c3c484090f2e102c202864508ca118c29e8ca301a60ae415d833700b6006c00e85d10ba6182c39e831d06ba24146bf8dcf1bea380c6398a571bfa1ff4372830894af146467a8e0913c304fc3e385c1a54e4652184c41f09de112c438886d11160c2467a8519287a37f2184c279080e102c019813f036e003c533830914ad034e6b0864508ca034c2318ca309de0b0c2e08ce113c231646498c9b0c2217ac3928639117e230c44388bd0f8e31bca338c870a52050436f84d48f8f17ac3e349e1883e191423185c1058613bc3c8824700be50cc4f08d17193e348430885eb0e4a)))) (q (q (ReplayFast.packedGroup 6 0x20146048d718b6611d46104d0b8b5e14747348557185532462d885af26fd2fde2d885af0b7e1b6c685937f1cd11d3e01e85ed0a1a51bc43088bd0e9e2fd628e8c2e8e9f14342f685b10b5e054427686db0df911ee6e085b10b5e393473980b10bd611ec2778bf517ee38643a78e5b0856482c6f186e10e4a4aba3a7ce4d016211ec6e08e7317ea2fdc3a74c1b8d7213125fbcdc11ce617ac3c387952932396c39a8725295610842d885af0b662fdc2948e37253e11746b88c9104ee01741678639117e1eec2678c4497ef16c42d785b31876306c2378c0297eb13bca558001000600f40188e191922526422e8e5b1c6e1b7c2948d8688f711ec01e80311c321194648447b9ce64dcc72d86df1b8217ac72680b11ce252dca5d8e1909f6124c2d885af0b662fd45fb8be9086e133c23a847b10b552ee02a92a49ce34dcc72d8e71093239cc6e087870f2a1cd427a94b98e4a2ff2a5bc27504f635441b48de2a95716c42d986130c2235c494f8e3688f7219c210847b0f76201402d8443295552d609b84c4a96716bc2c08c06a96317bc01d8292a95f0b4c14854ad918218caa55c60b243e38daa54d453272223e2a53c5af0b6647f2a52c7bd110e135426985bd08de1112a3acc2f0b624f9a424c0650c2e1122371cc0f0b362af22aec1f728e9018637087f30bee1074457813f0dfe1bf412c81dd0dc60d4c1a885870aba065444f88a5107221243f493ed00c24d5aa51c5b10b5e151461c54a1892210ba62cc5cb18b11f163e2886098df171c637549f82d21fbc4308430a93b180c964549b892610daa4cc51926e529c61918a70a91b16c42d785b3090e121401194898bb213b26f3cde710c951ee28d859e891b16bc2d980c90cea1232a3ac7590b4551ce2d785b3090e121400985c9258d51c62d885af26cd51be24e8436a54f05a495386fea6d3040c9b4546da46e0592a34c54b289f225442e544b8146073aa20c22301dd50f63d586a304c64f969768412a7bf1eac20852eda5da214a9cbc3fb01114dfe0a884eca6e716c42d7936b82a2139a9b3c42b24154d8e3b782250b414d6e1ba8350994f330494f8ca6a6a316bc2d993438cd2121299fc58f01b2096c3d1933f26fd00162fb88e111ce20bc4318005086949563d2874326a1494e9b19372a48b3c1c7d484931f491b8e371874506a50f4613683d10831488e3d9873c8e7f1ebc39f51c1827e1b840b4922306a546ee2179175a71618da8b3c5ed1d771cb416686388b7316e45114d7b8bd651ba446d23d111a35ea73cc065054d39de30f8dfc9a1702c424b8d0a9cdb0c9446d4e67863e3aea730c7250a9139763a685709caf19ac34e4e518cd60fbc18d4e438cd61a6271ec669091138e637b8e338d0618ca716c7250c65389e18c8e238ba247b270dc675091505169b2828e815b108c0a280ad0f7538262ce85a503d215e2662c2d5198937d6058865b1be93816308805f0891380632e832324a537f61c382be9bf7184431c4df5893211ea6f6d23f234537a64478de78fe605a26f0c49f0865375e38d93e49b4f00ec01a8e889a77008c0784cef8ac649da5cdc80f10c62dfe021941696fb073c17881d0860f17ec69d42a1995a34b46d082a1060e1494418c407080a51ca183c4ef060e370a3e5c8bd0f8d0c1ea2f85fb008620c46778292854336846968cc3054232b2182d35d0f962132150cdd705410a8e12e937e8543369c6cc8ce71b9204fc2fd8043083a034c13b840708161b8441888db237a2df415082a3053a2dfc182830724a12df6203840908162e6c5be83011675377621b886510220a4a6edc5fb00860a4a659c5fb008651ea45cccb31171375e2848ce69b9f19a434e4da7a8be35da466c8bd119936561a988351005363625980bf0ac6121a059d2ad0dfd018613b80b300c2003a6bfd2090109321e1a88c871065330e66183651a5935eea3481689ac31b4c34d4cc3998617ec2fc8e229ab713dca384d558cba1a3269dc0431a7646f26a4c023002a03b269fc015004603aa69dcd3b01a5330e1b38ce701a634fc1628da1008646f4407886328da142466180d300860b14a3a91bc9a7f0d7c6ce407f80ba06d403f4d3b858a3672699c50709e6399a693c7270df9348641882909a37142421a4d11864a0a3a538c65d14e1342e2ab847c99ff20441464cf5a3761a32677c3211aed3386396863898bf184431b467d828205a2184ccf52379034e6b084090816034c184917905c60ba433e8da119c2010c01b8c5e99c31024205917905c634b42fd84090816187c160805b22f20b0c17491bd101e1f4ca408c6899b308840784cc38282330a66ac1bd0995330ea338e669937482421a4c83806e10d490480828ffb010c3fe467d8812102c8bc82e71b390c260698d61061219f4a4b846a98fb0e9c1d68b3698df174434e4c67880e10242058c55862e522418a467f8fa6132a33ec2e1285d0c2606983090cfa17bc2f68d3a8cfb386c2fd8d5286130c246de431d8ba21a52184cd6101a634b41848c9b19b21074021831d237a201c40788090f7a1f4c43188c10cfa24e427785130a1a19fc62a925918ce017c66a4c679ac2525c1b68cfe98ab525c3088da68cff525c204840b0cfe182c30882c11bea33fc719801100b60074a0181b1044a063233fd49324b119f61848d2d00860c748de88091182) (q (ReplayFast.packedGroup 6 0x2d5c538874f09ea30223a7c6130c222d5c53888b50c5a2d4423d87db05a633ac153882d0b6a16f42d78bc90cbe529c3a78c0913ae23844748887102246f400184d70aae52ac111947a9793010c6904b5796a211ec3ed8ceb0c26184445a872d0b6a16f4a4c93731812197c2778b5580864aba5a8c24f0482057c0e886110c2622d40dc87950c5a1e1c39e872d151d29c62d885b31ade4a7c71849d78b6a16f469348cd8b6216cc640929f18c922d62d885b31bf24a7c6b3482d8b6216cc653481d85ca49b2400c2c905aa31923fdc5d90b961a723edc5b10b662fda3ebc0bd06311dfe16a8c6c8cc31f54438462f80ba4fe2267c52918751336687936719e5123639286f688f70dc467544438986062407742a7854e4d4422184cd054e37043c787870f2a348c39a872508f634543b884a10eba304a23dcd230e4a1234672865d04f220b42f48429099e13bc23d85151a1e108c36f866088f713bc2d885af19fa148420e896b2416216c23d8cf2899f123467285e928e633f401e88b50a0e10d2221c4cd08860a9c2468dc1099e34a43178d510efe34f4a4c8d4d24de35742f487250dbe29c446688c88eff2d446ae462f891a34a432e8323015e17a46c38d3d007a127c5aa44cf9b8213342f482a7091a16bc2d984cf0fae314c400862f1b0a197c70a82790646197421188b3103a21a41978487090a006c2e8921f1c1e14a422591cb00be35a463d82e123d918be6e082a7099a133c3eb880118a61234317877f09e6363a3bfc48d0efe365a33dc67b0c651dfe2f4803d093e10cc43088bd0b5e1c9437b8759044a168a317cdc1099a17a401e849f054e133c3eb843310be232c43287db10b6206420e88010af61e1c2d387950b5e09e405783230cba18bc70080e1234e514c34688050e6a0ffc1eb8bc903b6096c35d86bd0c1e08143fd877e9003314c2df89d7100217a401e849f091a363c057832316ab469c3ac8de293af314c6c98e14916b197419180af093e00f46b647d7899e37042468b550fae361401e8d91094217a4280843310c222f445a8d9711931d7437b48b58db632446c788018dbe37323ebc4cf1b821f5c36d8c91100237323ebcb55099e37042f4878f0f0e1e543b88735116a1f5c5fa94aa8faf107432e82790fae2014739885b0a0e25aa45ac65d064609e42f4865f1c323894250875d13ae23223ebc49f007a107432e832304f222d440288c90fae216ca29858d12d5200632e82790bd22d5c20e8b512956396c27d86df100225aa5abc65d064609e42f48e150cbe386421184a10eba1b7c4644b559b821c946e64b51883a143453891a512d518be32e82790bd21074219885b10be2014465862f0d19133e06687870f321b6412982410b661194a5a44cd9a3e110c1b88d5888870a9c6e08d710886133c266948d1cc9133e2d885b30c26184468444cd899e17bc13a85af0b66133432c8484899f12346b988072961133621188050dbe39ea221cceb1af2197405782a7091a35c46b9803b1b8217bc13a85af0b66523424384851b66006c2e885c9243e36a430884430942127c6dc92c91b49110e21185b10b5e16cc5ab8b5116aa133c22184cd24a1364e36f8e249b0f146ca394d79854e12346bc4d73864a0c7c6c94d71a6a20a9e1538ceb1b0e390401d8dc10bde09d46d78dc7064a468c24c865b0162314c6b884ef0a3635ca720ce410b5e4d8a720cdc109de527401d8da51b9a314c6d985ef0e4a1b7c9574e378c0e49e2715d38b0869378e2d7859d0b4613bc0fb84372722038a6b6c5af10ca217c3ed8d6c9b0f33ac1b88d309aeb52b442e4d738842201c407886329363854712865f0dbe20126b8c5af101e202c3ec8d6d9196038c34781f70eb21682692c5ef2371342e2f7828e9a13390494f8d7299bf19ac18d4c538a2e4dca5fbc6130c222216692929f1a8511ee13d88050dc2348a153c2a71a2a11ec684482d8b6216cc309861119be4a7c681447b892e348c6e087870f2a1cd43928c0c854f11ec153882d110a125c3c387950e6a3032442c47b054e20b424b94991b821c942d78e690aae301a416cdc11cb220ec392882c90771e1c3ca8734905b526472485b108b220ec715474f8b6216cc30986111ada4a7c715472b910a12ba32fc5b10b66184c3088d69253e383a153c47b1b821e1c3ca8735054e384c71287250e5635a432f861304ee1c9428185eb0842155c70a8c911ae21b6c330472b9c4a1c9428185eb084216c42d785b3253e383c308865f0aae3854215920b192237546b886db04f6198640292c28cbf16bc6224475a53e11aa153c7950f0e1cd423d8dc1054e1c945fa874e854f370415386130c223022153cdc1007a17b4280946f10b6219c72c8bf710ba230443287d50f7a10743ca87870e6a16c42d7874f0e561c843968e0b1a1632442e985cb054e10ac90585d9088237bc13d88050cb639ec23a8d7508d60724172928b09861a6223ac4410b5e472c424854508ea2a2c0e4846a854f314c4098dc10b4e30247228277100a198c32f86610efe20b490f846100b632741678637010648bc1534d0b8b5e1474734855718512fd62f685bd0c2618446048d0b0a1a2fd2685c03d26e613bc959946e981316c42d98d75253e39123a7c49d007a17b420e85b10b5e1d3c72c850128de216c4338bf71a1610ac9058def04f6) (ReplayFast.packedGroup 6 0x1ce2a97c359265954b622b8073073154ae1db8738aa53115c2355527850209fc9d1552589c6167aa91c5471499548626d8536aa3f136c8c9551d81be3422a8dc1e90451539e1e494e6aa331bd43af55038a7a540c29b551781820c62917cb5f16b22d0c5b8922710ff21fc91748ff91fe08123ebc7d70632030409b416182c20822325c3cb0c9554562cc930aaa270f7418b551186aa4682a87c1ad073154361e29248aa17526c9a0550985560bd2a83c25f13f5198602f94490cc2020aa82c3f50d3520f62008709107a20da5dcc3ad073e2ee2a81c1a709d5540615583b305e94d362bb857103da4992480c901269a4eaaa7bc01b29ed53fe1e1946ea943528412a54fd8c223412a64c5c90b8e5322a7dc043086d51d602f947518bd53e621c8608a72f00d49cb54f787660b02a7ac7c921ff43fc7ab8f4f09223d42a79c747116d2cae59583ad148553c630b844ca9df124447c54ed806a349402f91c699ff33fc46354c5835a0e5aa28c0432379509601a803b1d2108ae021822a9cf3185c73c513984ca03ba372d4c516e90a3e89c8f8309264492115d4251ce1082e01d86e528a20a3a104c2090456082aa75c0d915b1496692c938b085d53a61ee8372a9cf0a5c17e54e5857e4e8aa71c3af14dd538603882bea9bf0fb407854bd817652f2a6ec0bf01d9407ea678c329e47405c7918493203d2ffe5fd868517fd536e26e802ca9b3533c62454d783e60f92a6ac0512969534e03a91eca9a3482404454b780e252da587c6850d0e2c3aa4dc10d2935533e54685471859528612294a106815336230853ca99701ac0348398a99312fc35b548580225212a63d2a1057d53162a28b6ca987124432254c18c622dd2a5fc22101dd52f610880e8a96f0e2415f54b58176084407854b380be320aa58c729205152b61d08a448c971e143c9864b0e6d3ab67568f90a95700cc7544c878dc204fc6434ead836e3ab2a50c3e1018a4d02a4dc0bd068152661138524a923106413480ee9acf359ca3dc24b026d51d692f8082a8df09bc20c53cd80be4f32a0dc6b50989504e11380eea7f3056427653d78f0a1e4c39a4d678b92171c3cd9129026e359c08486b6a79b00dc04193cba41223ca9d1c10906814e6e19d86b6a7234e4480784991e354e4624f84911e3944ee05e80eca25308e412281369f0f44a489d84931f0d4e36098804501d92c9e5718b0b0d122c9a9c0c4b523d54dfe020851326e71b8491c5175905e0d4a071d1750865002e00580e2a6db099c09b5363827e33920f1c01b063105760f1815c9a2b1e9468a535b8bda4e326f6c03b1bd94ce6131939aa34f17cc8d34d278bd6349a6b8c2631ae123262f888c8979317b45e4407f859601fa995c03d1bc14c969fb90b2a5bb0ed49eb52d98f564c92961c26326550af630382bca36f50bc8db52b58a0e3922957c5f32941363e30c8d8e9ab7296c6ad4d518bf63542688c03b1a2149e601f91bca4df00f4a4d52518bda4aea39fc4070e7d39b613a8e6ca2cf184c8b3522f82064db2913c1e12671482e2c092d8a40b097c96e51e38806478a738c5fb1ce10c2e191830aa3731edc20c4d79835235e2692c0351a4946462c594b29b4f010c6d34e7b84ba4d724b5c41d12d524e620e893891b709d446d4d6d809235b2739c15f08f539c6021843283cf079c1f24e5b8bda23ca726c05125c90c2e057865d061539262fb84349c83158c2454e31a6820c5270cc71b2745380e30c861b0f39380605e80b92301378e0118015026608740754ddd83d215d26cbc2652795364e3c9878d0de228d26c8c243047608a26c7c6650bfa17926c3c79b0f2616c40d5853d1b0b01bc12a4d7985620e5a6b9c2d7283535c620791f9120d35be1db83cb0575302609f8c089adb0bbc9034d6b81a60b241628e029ad3034c1638c689acf16cc08582549ac709fc213862923dd356e5478543187d356634287a30d8912c607c86a3096115ae063856b091535460218ddc9a5302f418d4d218f0a1e343b84d1f8f5a1cd21e8c7b507a134562c1874327564f3447e822b2701343e28585091c49342612e92ea99e70e841cf8a8e98b331642734ce58dc20d42612c52909e2309265ec88709a9329e294943e98cb4e2c92c43bb87760742604c03f232246f25fbd41309a92fd609f86e1256a1f1a477c27511b6489c47748858b6216cc4424b578b6216cc6d4929f1ac511c616a85ef292200242384b51997a46f2416c22126512076170804901e51f6e0a08d5a8e9f13fc37e465f8c22184c4168c090e9e197c5a88b5508f61f6a3a7c81d0c22184c60487250f2a18b43c38735105a1d3c5ab847b19d61f6c54783c9030a072458c82d511992d5e40e86110c26302439287950c5a1e1c39a874f0c16057c547824f0482073c1e483b508ba49b46b5481d8f2a18b43c38735105a1d3c30886130c1651d45ab8bf502be06dc40e8521119a11746b582e500d637f25fac74f06da33aa5aac7250b6a16f45aa4b578c22184c6048725105a16d42de85b10b5e10ac905881d08f633ac3ed949916aa197a40ec6110c263024392882d0b6a16f437e88e1105e1d3c30581b7119a2d4432f845d1ad6376440e813f26b52d4639285b50b7a4812538c03f02d1275e42f88cb0d1520b630886131812184430984f50a06142c53894ab18a633aa3a7c6110c26))) (q (ReplayFast.packedGroup 6 0x1ad427187850f1a192c3b88595090a37741f7879308be575469495c105c64e8aaead47b0a7a1914ac695c52ba71a1c372c6e51499571684690a109263d12ae0c7850f1a192c3b8859507de1934a9386b10f26552469492572746548417395c10a2e4d9c1b955c18a420d9cae244e38f0a1e3432587710b3e377432682032a4e53fc350845f09c656feaba95232ad21914684958c89c71e4ca2e84e30a6d377610195270c961e343c995bd1a423774adf95d3052e0dac92b82fb0de2550c15695c0aba756f43c6879305ee53e415692570de2550cae0c5151f0156fe325878529fe34841f7857b0e43548cab48cf310aa214c3fc88d90e4156ee78b8f071e8e3cf479788ef864223ba271c4e324ad22761ff889cab673fcc82a83212165561e82783211fd10c9e7f5832120a1080e3c287932aa60fdc1f7878529fe192c161878d0ee215ec1938595040633cc42a88530ff223643909522aaeb56ecac34c7d875a29d25e3cc7d148d0c9e1938bc6aaa312fcaa852ed8f564bb497e54f3874243fa9eccc0b16e6037c9ec54cfaaea2f8aa56c2090fea213c97e93d998922f2c3d4939983b60a8a8b2c27d052a00b2684c7ab0d0e4f9c3624ab198fa52b45284a27944e2ac2101d587177a2adc5e88b81169229b45f08bd903b6037c3438301040645941954bc787ee561c1f78bdf177a2adc5e88b81169207743a380df06024e62390c721159a303406f95b28e43533c9ec86a10d0e572a193ccf310a62364427882110aa212c3fc884d2b761a8441f91f707fa5704adf8bc70f56575468483270d822dc45a187210b5253ca684c0df2ba52f1e684820703ba2f1aaead5d516b22dc45a187471a12126447555d58d0e574e6038bbf26362e1aadfcc4317962dcc98d8b94a45f48bc5985569aad22f8a95ec79b0f32464c0d692bc944f0eb451355b5802e00940784cf3ab7656fc3d48414933b33ccada83ad14bd24fe49f899cab8b1e343c986f0a9cf0dac17d464b8cca5714357864b0142539cae8c5fd0d31573e4cd89bd12be26cc4d289c90e0e161444e464b8cca571435795cf07ee192aae7c2970d3157363d5841291af2f742a28a6c845717ec115464bab8a1abc3c294ff0cca19e434c864b0bfa540405288d694bb0e841d68a5c92873d0c3938f46927f24fc1d6894291af0bf417b839b05361a8446b95d117c5235eae68be10f4e1b1446b88392b9e29b2ae8c6a12b7e214c62488d92b95573e9f68ba0ab9b56ec3d4841310a2214c41c88d92b962a349f68bb2aad355a453655cb8f561b12ae4c76f2b8f0db429255c58d9a5712a73d4e70d31571633294c90d314f0613f827d05f12f3601d8d0486631eac3604327972e2dd46248acd179a1eac360830127820cc419380dd0c263412ae1c7ab0d824f9e97092fa94b74f9c52d8a80ab832acc5648aa326362aa2105c31f041556feadd92fb189156f6213842508d556ee130825d145956e60ad852091ff1d140ed88ff0ec12ac6558839f145d56de9d785a2ab6b33cc5da44e183da1382ad9cacd1a122f324cec99d129156c671b846aab5f137c2d255ad814e0beaad5c2430496032c8ae55a98cda12d424253578b2a1dc28abd15726ad26b63d489acab4f03e407b8b8cab4b0bf41c482f6ab4745740ea55a1889e3862acfc15b09d556760af8372a9e30194a7843fb87f60212acdc4ed0a4156660a8851cab2f0d643784a2794520e84513493f92860e8449f49ad8f422f924cec9ad073e2672acad10d1eaa127c87955938bae177435b55918f52104aac7c151031956366248a8d0a8a30f27e9c62108ad2ee62498fd289c313842bc4a6f8f522f82270c57709c21692530ca61074229ba532cbb914c94f3624893ccab1701c4abb4d799af25022a3dc23b28f556162e39584ab13007c00d80110562457c03b5405a8ba5012ac3ca6d04b22ada7c0cf810c4211aaac2c5c90d6d560e2c78587180d55462ea9550aaef1e6c3c687990f0a55daac0c66d091155fe3cd87992afb02ec05c8254a9431e6c3cc833b067a52828d4c79b0f324d04a8b91a8aaf719bc18c5579818a0952abbd269058155d65778bd8aae70d941f25571841a03c2ab7c42b084a1472ab6d5390a41536e21594daaad701340789423804606328abd15728452e4e2a28b92a68319bc18b4111803604449a055698a8e2f626eec35f06ca0bf24cac5971bb9250e4a183a71329559e3c981ad2ace375c213925704fe0a0c1cc55678d621acc3c9842b2a72495c13f8398aacb1e143c9948eaac7029caac43bd814206841de91c8aac309fc13e82f2aa5f0ed4a974b2d81ee2cb244ec5ad244e1d1c44e555f872a0e4c0d491ecaabb166c273555b89b614eaa91cb752a462d92aacc3c92a79555e0be81d2aaab090c8c5555387961ce2aa8c5db0d6d553e3328696a41709fc1418392917716ac9058743113b227445d53a98c32195a98fd31f03b64ea2aa6c035238e3492aa5c6650d310ee61dc946eaa93006401380f096830e7c5a04ddd89be3772aa3c1f307f1551623082fcaa770ecc155953aaa871e343c984db0de155061b28392aa7f01340c6553787a654daa9ec18503a554ee1ac8392a8bb10ac213853698fb31f4a2e5539850610ac37785e4aa6f1e143c986550e7924f649d893d0bc926164c189850bc954d61da932caa670d641ca5531879a) (q (ReplayFast.packedGroup 6 0x579c14982d50d1e422c248909e81c300f40705609ac0258247f18f171d463fa432e8031093e469ab04d6031d0a581e47b8eb4ac0b3f8c78b8fe901c3127c070560385aa3d0c47b9054ac034c948a882d51d055716ae28b08abff3b3416a8ff49d4304fc6f64e839d060c8c1928ea0abfb51ec8e455fb84d657e6a3d81ce86634b8419852fbab964beaafbcbe3074a2e82adfcb0115ea0e8459052bd8d42167c95e95beaa3f1c949b94cf3aa96180c2fe846b0f26347c25f9585103e18142f380ab04060464a3d8d6704ce09aca8f87932a9617f468f86030cf21dbcafb839506ce33caa8fd1592a3d57de3c98d1f06da33ce29286a129b255a467995cba5c2572aafac4f70a0a44f27ecc50b0a0613d47ec55f38a0e48e2af8cd73281557be79082c71e5957b6301954a9f933a041648e8e9e273c841678f1289c700d427191c505153f0e2fb9028946f28dc58683ad15f93f067e08fc909f63f0aaf1c3ab074a2cdaacbc2d11d61559e13581cea44b489476040ab898602aaa8fc3d5120a3afc81a88771fcd530e0a084fd15ed526e6ed933d1ce13a6e01a8081238a0a4a055d49b0f2602ac2318d1e8e4317e485b40ab84061c84a4d842507ee1e143c694c30ee24f4cada91470a2a547c02880f101564b248ff875902324ea422c8e9b1d463e247fb8feb1fe6419caacc03329a306dc0fd4e9baace53447678eb11d963a5476385eb1d3553469bb955929a240faab3d0672bc63b2aaacc8772ab254ae2fc85ef2285547e3c687930c460afcae0959724ad526e39094c32a3e1e1410191ff0f2654ac30c86570e3e1ce41af836d02323bb4a9b8f97293554de7518fe91f1200dc28495369f2f3bb4912803510ee41047ca8f972a6d54963c687930d6a495c7e986f12a865492a95c3f507ee080c08c87931a3e11ac25f813327a63f4ca9594c52bba47c4482552b86da5044aeb551f8c46080c1fb95670c46080c3c687850f261dc4a8f952b0cad559e9e982beaa3f188cade92a11f0204ac09982bf2b824af4ab3951f0b3d57ae1658fdeabd3007415f50278be617b481355e78bde17d42fd9124ab83188c8f654e5a16e144c7d854c38e42552aa4dcec125a23b3c75e804326e548967f48877206d3bee3098ef585923412779c03724713bb691285f90bf6423a74fc6df24713a6e2118275007e050427f95e111c223a43dd881100ca46f41648ef49d333a6428984fd22093a6687b84ff21dd29ce5398e991d3613ec74f4a7394e6144c27e8efa94e73bcc27f8eec90ef0b1cae0472194e60fbc3c2878d0ee215ec1fb83f50b961e4c43b85ff087201447268d3b296a347c2cf857924ca526c9bc8720a937116443bca7307ee17242e3820310ee013c300836b06ca11ac25f93d301e21adc7e994e529364684a70521d8dc21bfa43bc7850f1a29cc3b883f70b92179c2e382030eb204643cd87990c121924af395e9009a0db41b384bf025604cc9c094b501e21adc12a949b29c206841ba8e19264655ac2778877243a3fd4a618feca43b56343228043086a219440891bd05261a1c76682d120fd21de760921d10ed57a6af38a730c1219242e483ef1a521e143c687710af60fdc1fa85cb0b8e080c3c984bf02664f4c69d86b72746474470c92dd0e421654acd55e794e6117c30455e58a1654daabfc3211f3554de21a88650faa06dc04094c980122bda477d08d210a423c82788ef1f4952e6847850b1f494c8e02685172b1d29ce1fb8a72a507419c76595e31d45419e83392831fbd419e16a82c7207929ce30185fd0b9a4f4c5398f80a0233b2c1698ea290ef21dc8338feb00be4042833d1bd238e201c004805f105e426c6729066a03f3faca598fe894e7180c2fe846b1a764f4c1018603299204cc08485cd0f361e64539901f0a62136412a957f07de07d280fc1090f361e648c9852123a2476c9d14a738f2617f4101927d0c06532468f8d3b0266172435a91eb02120fd433c85cb0bce04643cd87990d42579429884eb04aa55fc2b380f1005e01340e7953714e63b2476092d11d8a407c247956926462af2539ca7305aa3fc47c48fe91fda3fdc287848f297129ce845909f1f5e42b4247850f036e29caa9bd537237a203caf38ecb1d824b445e455379fe23fa47f6848f2a6d579e3e988630112484421a8501036e3eb2af2d3d30b92464c8e893a307de34a269dc0151a75578e16a82c91d6140460418c830fa2406480888bd2bc31b7c37f55df9d9a3a8c1908eb4abbb41fc81a8ebf1fce55661639558abb73ac475182c51d7d539610187930b8e1724ac2860907de0dac1b28d29072a5392aecc35f07320f52aebc3d506be543a741ce83064239fa733ce911cce3abaae0c05d238d567e33783ef062d556602e94d0aaa70cecabd55379d463e247f481b7299d53fe3c287930e7153462fa91c7806a471c8de54cf91e600dca6854ada09a038479b53d98082144c91c537780be017481c468f901e202c43188cb1ce21a3c190904e9bbb1bbcacf4aaf807e3a62325c5f52379138e01a808881c3197419180af26ee03821dec5f3241d080e261878529fe192c101826b01420f240ea83bd28f603341e491f103a605f40af95372ab21e343c283ef0ee215eca6794ad1546138c55e8acd155e1a1c1d0907e89c74f645654203814a1e143c9955307ee377423182030d62) (ReplayFast.packedGroup 6 0x4da4a0a816d910620aa0b3c7ab26421042001c16d0006059a2afc5fd0ba2199c90d8656895f11bc35187a30d06160c3a186bf11ba212c441855f046212ba979d2f31e85572e1d4839d14bd56f619d9536ab77144c659555b9e8654ee18f9054aa67422c7a18493213d346e0198d1a80ff00cc03f532b8be64caa35bc66f0d6d54be36695eca04f17ec813532384464c8a1dec67907795496389955a94df1e9c53755218e2a54caa8ac7152a75534e3899520a66b1a9c99a52b5806e4ad2688c5f51a21531638a952e932b1d444ca54b98e9a54529c0c71b29894df631494d2a55b19b49c0472b8b5a1caa6cac27b1b2922360a0888c9f03100c9be4191832a06425ead5bd1f011be637c94b9255a2f52a5cc39d07562eaa956c3a51739080e81e82c51fe502ae1649034811f023c23280aa811f02ac04794ff01460fd4101846902621d6495692bd29714a3e83f9073093e3cda738d07f20e63cdc7f385f31ce24cf48d14a37946e54949478bd4aa4b0eac1d78a6a9ce310cc738803d1e314ab6840907d20e63cdc2f587250a0e00f495654b997c62c841d48a8ea57b1ca439690b4a51f0ea453c51e78a1637b28a9c04924c5023e261808ea2a34544af29153063e3d126b3c2c9207d23be2b381f4811f12fc0474623a972186628385091f65023e0558465011e11a4055408f8f26347c04780ab0146359c690836d04061d641fb83f506be575c8f383d50476092c1ba81312b524a3c32292bd093e12642ca959f2109023e0558465015611a46b3836b06da1864101878d01561e143cc91b7070e0dd41db95a90c4652dc69083f70c12080c055808f2b821ac4197878d0f0a1e648db837504fe028c3ac87932a4a38640988135251e0cfc322856b11de4e42a92c4272a4956a67d890b320e22fd485b559f8cda1212477c49f11dd564e0e182549acf0fd46b3558596422c6c2a28a3c9acf1994ae880ab01460e6c10187931a3e0f5433c8d6697930b245e44d678156028c3c98d1f08c238646b3958caaa349dc2cc958ea0db42b4858906d17ea3eb2a9bc06b2b8122a6454885ea95b161461443098bf6010c18453a98bee10ba795cf2b1e360b247b1539b8bee010428992ada55a1c029b9c03d26e54c067a182c91e4d4a3e79c8f431e6a3d1c78385ed0a261b8400286fea45f48bc7d9850d1f4948be288850f211d479e8f383d48157130c055522587562a3a8f3c79306be0e62579c3a115e5411e12e8af09fc30d841cc4f97abee0e741d58bb49d67042409b4e818c460aea198c3312b9935be5d083a314d9359e35083f72aea2bc446bc8d717c533ce28a8e3695e3572cae649098a862c6a35bc6232735138e75f907d059e40d214cc5ef00be471a070ce8f059a3a02055c29906ca0dc4101923509c603841fa80ab0eb204643c9947b29fe4a3c1ca86b7120a3e8c83e8f371d7e57fc83980390bd20b3c24f90350c3252b23ebcad715ca0e8456946f9961a2bf41d08af085330384a7f83f519e602ac10181190f2651ec14c866f0c320e5caee890504d604dc08487d6853302aca3d80e129fe12fc1fa8cf3040604643c9829927460e5caee95512b262414135928f02e206049e78136853302ac67984e301c253fcaf284bf07ea080c3ac862305321be4ac295c10cae041c09b826b0d1e57c480846f984fe02aca7f95e528f644a41fa82030eb204643c687990f0a1e4c197833f04d6242448283952a660d9c92b8f050bce1a3c37c8e852c0e3a8a37cc2d11ae6118cb02468f95ae28c41d68ae4853341347f38f370cba17d447b9301065e126414c907689c7038467984e306e20d9434746b78c024ea2347c3f50156080c3c9947b29fe4a3c1ca890520fd138e07083f519e602ac101879309c619bc30c947b072e53fc83f890504d652843eb46198676567a271c0e119e602ac27145e38c32402c2f18eae8c3318642f182c51d65186677382c7208d178e16882cb1fc1138e08c90571e8a3b347fa907f05a20c7c0de84e281c333cc055820302321e4c1b591e701c20a04337959f0212207c19d813728f609acaec8463077a0fbc1af836d06360e64782802707aa1c7c32492570db64894a9b8f972be63b3a070d1e719e60dac25f80ab0eb2038430c846306da48bc2f18f05077a04649d19605244a1adc14986590d1e3e5c24f8e848bc733cc1b591e701c2080c30c846306da48bc0558f05077a117c25f8d210eb2046413f96050526201c4068819117a359c38f83b71ade19242f182bf065e495c00d86db2b021be4add830b20b1359e30c87930cae359c13595d52a461654ad4522f815633ccaf240e186d6582c8f387931a3e58040708ecb29822dca070c36b2c16419c0558cf306d634842bd91e72c1658045b987931a3e12fc101875902320fbc07096032b0a570400892c70b2a48bab01c32f2c0653047f940e1ac120cbc0705601815633ccb00560ba3ce080caffcae116121a1c58f55e5a2a20c848a951e7a3ce33cc1b580ab023257fc231836d1e0a3b3485b8eed211a57947d855ff99e65716aff90b2a3cf33cc25f80ab0406479c3e4959f0212207c19d813728f609acaec84632b8957663c98d1f2bb1479e679836b0156080c7a28ff520ae0c7c57040e1ac163a1476091e701c23ad2b05d60120ce188c35b82990cb2582c78b8fe9272200c48d3560b9b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x51240a088712d871fcc3ea816501b202029cbd6c3272e38cc71b849924ca5af429396c4ad874e5c71984a12d92438493285272d855b26b6185292d83116486956bf8bd2499429396bf2d7a5b047ff56bf8bd25afc7fd56c7a72e38cc71b8039093212840db84f72d76499429396c32d7a5b167fd85f508c6116486e96bfad7e433ab61ce371ffe17d4231845921ce5b0686996bf85aa58f4a2456bb9c6e3ff4192846308b2438c8688d2505aa19fe33f880ea72f38cc71b8499094217642e592c700264e5c28584f708b2437c231848b2d76439c2b190e2ad771764244848b094e5aec2b190e8ad7717a47fe90d105aa58f470253978b964b1c00985d90db638cc24c84a1272e135e231845921ce437486a8e410912122c02f90e3094e15540a085292cce135a9cbce33036e172c96380130bb21b6c71b849909423a947ff8ffb091611642aa8ff9272e39047fe53978282135c6a2967a9d4b17a401c83251a4a0b544079397247a1f4c06c808500120592719ce372d76119423184591db23b443088e32888b21a42224e339d4a17d476e91a30e4a203440488bd118238cc38056bb88ca5aeab5ec56309d55aee2858edcad730aac1a353158e224c52986c26301ae4c329afc25b01b24d7aa76c39f15e1339616a94ec854b20bc13b86e1027e20143dd82a519c94dbe2d8936ead6f194c95856b58d122942b59c6e906b95ac62e58694ad5f037c15156ad95261a1c52856ab8c0a0bf2a2ac5251c82148229ac6df02825152116c53508ad049e5328a928243048411681268a0b14142818fb2ad5308fc12681cea8531e940ee858705454b5e07c9428896303e496b84b0a2e712448b953c5a5fa076c9e256a78b4a3d023bcc82110510f663bc83d8ad4b09bca0756a381be1a2419656a180d60d12b4fc1092746460412a86b329c15a761919060aaf30c540609578ad370b141638ebeab2f565c81a4fc19d323f0216dc63105b55a662f7828cad2f19a42454bc78bba173c34e4ab195622f1ab4ac28122a225ea8a1c5f30bda17dc8a14fc38bda3f0a7bec4f30a0e3df2a71c5fd2d261a5268ac3ab29c52f9e54983a917cd313e2378d14986b1a1c3448c3496f32dec5bc8689189d5a4e2e885c90cad5a462eb85cf0cad29265a28b5d075a2922b05c2812c155a3e8c991588e7b38649be9380877f19443d983bf0e795a361ab8390ad17029c0e95689946a1b6267ac5f519ea3442558c40d15615a1e130826313c50d461ce829d20690aa63098377059a18e445f8813105e0aa40048350ad0b233ca29568380a6481ab40c279015e1eeab3fc4631b8159f62d98131098959ee2949448acf302f49c6526f89f649bc95595e099b3013466c56778dbe135a9b2c5ef05aa34949b28dfaaceb1edc36c41f18e1e14da0f6c1f103d9592e022964aace7068c13281ce89031d4c2f284810aed59c611e91b8a47f508401f813f247d59be2858d18acdb015496341ed83da00b2b35c3cd03a554c63d6953089071364a6993e10a721e2c38b82430d3e17942418578a69f4d3c20951fba3f6104a999c1f3266559a69918e468ea71d443a985e4accf351422352cf8bee4b3ab32c0c7091500a600b80290319508e0099422acc7186c38985e4acc3014405f80eaacbf140c70b5647a8f2591c7305649ac925932b2ec8111135596e2858c5a88f300f423c88730865596637e889511c5198e2d685a9016e198c23f4dd39ba60d8c6f8564188ee59042c8565790223312b0dc7b32c35595673193231a3939862d58e6083bf01340ef44798b5a16a423c56538a26000ab28c861112e5912b27c51719dd16462d48590a59f13ec21a92cf2c9b16a42d586df09a1592e05f802c8b231d742c85649910e224ab23c89710d911de2d685a90cb611dab22c1b70a9551e62d685ab28f1590e44b854a88f302c423c564190ce229a186c05f088d077e11092e4816b206405a830d03be1eeab1fc71326f1022e04591c888fb196c23e563b900e58eab1ec8710f7a2044b1dc8bf1a4a1a1c62f56038206580ab1cc4090e221e7270dc0c91c3558de00b802501d945268a482c0ac6b1c5c29e56338856137494e53ad87c64eb2b13c6af231a589c1a154398bf250e2086c01b021a0afc8c656318f9258a4244562fa15e427424c8f40ac5b1bac373879c8a7f1c4c3ce86eb0a7d58ae71e87c92c5304348c05627821a0c6ab12c61f057d588e12d80d7040d4a660819298ac431a9c14e8906a333367c6ce9198ac3f1c3438585e4ac3b1ed41e39274a5f3098c97c531587824c52b0dc70f0e6958663279222a5f34be409256178f6a51ba8f2c64323c958562cb9366a3cb19248f751e38f5a1dc2413c6310f4e03dc8f2882723c50226387853c810f02240008086a953127ca544203a162140484740ab8156080c16982cd1fbd059e3518166ac2718943ce5611a48e08a2b07d07b20fe1d7484041e582f605bc205929d04aa07949a4560d8dda00b494e806b068d582e13f8348ac13098c97d560784c61052b02c3010d7d580e353941502da0cd2b00d2f90245463e8c78162a61b4c3409355f7a45e422485885131f590c762e3831c815741f40558fe6abe7422485284fd1f5957c63388484abdb199c34b55dd9d92125476255d98f1a1e0436c55d78c82191c8f755d5a0e641ec24d907ea6431e043c587348d7f) (ReplayFast.packedGroup 6 0x57ba95bc36b22a1009e0138930935f20e49f6402793560fcc013425393a21e9c4e640279356009c00c80eb04a525f63f28124867f0c6c8c04253935e25f42e685db136e26e434c87b10eca0fac0158021004e176c2ea9627063607d415f92d5047a094c125841907160cfa4dcc429085639724dbc5cd0bb61a724d7c42508523dcc4d9497d884a10a44be89af0b9a176c1fa869c935f3dcc4db87b72d6d25f64be86b90b9a176c34c842508523dcc1fa89b892fb1ae48f385cd0bb6109421487590d2e3dcc4be89af12b203e4351939ca4df257c2c689c2a3cf1ad42138429022a12ea8bfc1c90e7543ae387945ca1d3109c21590e3834614e2870c11522fd437e2fb926e8c7f171c2e9863f2d114376327961a9e474e4479150db84ca546a86cc58d15791da63b487630f394356adb85a4a1a71edca8650d1ac5a13aa807c76518dd3d7699885a29e3b3d7478e803d201d3d7601d80431eb9433e2b28756a18f1994333879c9bd30ed46f4826d0f061062861d2570bca19ac8c050c186aa0fe282ec7810de1409e38893d0a013199433592f69fff28f4590854716293f4e9cf95811fa53fee18986b125ed3f4e3e483429f7f14243fe4fbbabce409c80b85e920293ee60b881d083cb09940f281d09f6f08f40e84fb5a73e1f227cec1a70a753e2e87784f521ed3b76312870f08ad3b662d285a31daf158c2904ed3a7c61692270c4e10b45388e3358e229d7717dc3794eb786ae4682752c17d23593a6e085810509113a5e2f6861301c538e670080f09c674024392900c911b13dc4464e2399be0c5c06083468ffb17ec3fe4deda46e000a6f4c26d25b937963568fd299e304241a34cef8cd634a2676c7af256133960d094e085531b841544bf7a56e000a459c71b2a1d1bde2b18ddc8cf742dc7a3832320b1170e887969d1eb115a63098eba8893017422444dfad1e4a7a269c4f709bd02b624f80ad20c911261659480888b122c71182799c364b4c2434275ac8621b20ccc01b090d054606184b7090d052629490c6823b15a4af8411b89ea433205ac2bf22f201b48c040ad888a09e424c84a108c6119405690db1f6e437476992c90c0e437c7fd8725064a4d92056c46508c6111413c80ad1f7a3a5c2f480b51f7200347df40b5888a017c01885e904f212847dd8cf119da107c26385150ac638dc70d8f8b1f3a09d419282d5015e1974672963b2c7a1eec08e811b016a51240cc81490ffd02b62328463088a110424c84a100aa02b48748ed721ce17c400690e10a32054471b92c70b965afa056c463088a4b2428d85e70b96181c67785c3089240046f284d321d613d436f80ad05a20db48614143894e155424240ad8a52017c01d827509323444403880f0f7a221c05687d30896111c26a84cb010618540a181bb02361caa2e1c465088a170c00690031dba0b54b1e967a801b14a4308841f0e4a13d436f8de9001a0024225886d0f7a21a445e88bf116619ec37b45c39ffa3b5419293650e4a4392222c279093212842e185e908ca11647688fb521a6433c964851b0b96181c86b8ff90e4a0c9416a8d25101a202445e88c10c7a1a0c8b584f519de434213cc279088a170e231845921a911162508ded04f2111427780390bd2119422c8ed11d4a435a222c5c30a2a5b0213ccded09de09e428a844517ee41ac0a08de98dbe18442f885290e4a135444488871182238471c4bf78892137c23184d388ca3b62224c46321c511166f682790a2a13bc87284df08ca3b7213cc4a121d2128422484a104f2126486d80c920ba0c8c6f684ef00be11147ff81b717ed1116250803908c6439c0db8de884f337b4277803909321284222827909a6145486d90e90cea06dc82e832308b2434c02f8bf71ffe118c8738de983f60b5c1b590c097ef17c46f445c388b24342269d06b04f237b426985c289bf06dc0a084230072137a2e1c1b70282108c277803908b2435c26fc05f0a52137c2e185bd089621c43f987d5001e0594067808089a709e40db8ded09de00e42f886df08b2118c26f84d321a9137e0db81410072017c29484d52d86223a269c7250a6909e66f684a1088a112428a865909de12642328ed51da63b7421181410cea17c436f84591d6e118c76882791db214a43088bf68893119476b44459bda1284222846508923b5c28a8ed4889312642228ded09de00e4224851521b206dc24484a70966434402f846321c6134c7024449894212642228e331bda13bc86d90e109161224b5d84df094e12cc2f890d3036e017c2248fff064a37a67368e9b101e036491e80028893017c0db8039084a09f42f2860b0892134e43887f30faa020406c8002888b05046f684ef0932134c232846308b23b747698ed91da21b7c24486110a52129c22284d489af37a4b3b44d39bda050427784990942479c26986df028214a426b84d51a8a51228f3c45908c637b4277803921aa435c2f48ea58e4a06dc29a44d380be437c24584890a521554253966709a538ce21c8dec888b11144444ded8932128471b8e33272e005409c8023258e17246f681b71d4a479cb5dd0df1c8243a2752cfff1c823fea6f6d397002a38dc71992c70bfe116409c8039036e37b427b96ba9bdb3a946f69000a72f5b1c9cb8e331c6e118c22c8ea521c640040db81411bd93a9601c81b71d4a3fe47fe805f0a52)) (q (ReplayFast.packedGroup 6 0x20f27c3c58b29590a6616a82989efb142cafa4f7b8fd23f7c7f382cb1d453dde1f989789ee317cc3454f6f8a122fda7b4c27d05023f8a7b3c2630fba1f8c8fb8853120e1dd420947e781b61a1c3f34f5f8e1e347a7adc9a103b625524bdc0d912f53d4e4ae8587138d0dfe42691f710aa100c07b8263120e0dfc11b4f4d8f4a581c73d891a9e9707a42cb92da9e93215444194149e7b00f4a294f2f84ba4d4a544c95301ae248a395d637178e1caa4c6c98d04fe0a049d18a889e27068c0444a89931a2a2478984c49e3b0ecc1c84f1384fe0a048f44ed58f4a581a768c0f925f13a7e276851e83cf0a0c14081e68e5709f4140872a9d073c4c7e48e7e9ccf1a8c8234dd78e8a160c23793188bab098c2ea4a89822a1ad4b0549d98bba173c34c827d050258dc8a843d98fea213c20740218b0e00821c0c3d90701275e0c2837293ab2f1c8a8494783e6251a4e8c7a925f121163d28410904707843a383db0656208c42249cd8c3e0ba493640058dc2001437e49c9808217dc91d49c5801e1e2c8f28d1e9387088c4dfc0bf265126f62dd89d693732a2458a49b78c2617bc1648638936717ec7e1495f8082257a4d3c5051f59266e46d803f231d263e020814112bf51b421a495b8cba00dc8d349598a0e13d488d44f18a061404278911e9293097412d8a0e928f0a0c140875507c924fe12e825b124924c62bc85730e9a1692494cf3d210a127c85048eb8f564f9234ac5fd0d2922ee3d9948e9173214c20748a58caa0bea44fc0d711030c0479747e9ad36565a395ce831ccd0c161fe81dd0609177e01b93908a5743b47a944c9a15e45cc84e443183ba1614b57442b9f0e3ddc88c84991ecd009e2d6802688530984ae64427a2ee37ea212d04d1fce0c8483f4149a09a3f9c18f8f3682031edc93a40278d4e22e2007c42b004e003c87490eb084a251c4e885470a3a270a013c431125205244ea8101004e2732080c5df086222044e1814913aa49bc395864f0201052600789c30bbe257c4e28425085626e44e484c90b021fa2013c00f086222040a489c30bbe10a4215926f0f460f3401389c925d615c2013c00f004e177c4af89c5084e10ac26488bb0a5644b2440c431125227144df89c28fd3446c283913c8e57003c212842b2be5177e21889d902fa25244e145d58d464bea218c4311389156e8a28fcf09e23f32218c00f2ade269a20dcfe7080308ac839400f8802089c0074401aa92003a07ecf8b0a0e13cc8824019a89e10c2007c019001e109421583710a4100664e180fd0032271207ec9c3084a10ac4ac895b2155003e00789b301fa1dbc00789b3136e03f2013c3fd0806009c4c742538f561b1a0a4c6a30d4a26f48f3898e82031094213917f08d503f621284270856040407e81490932094c7af4101884e10ac080899b09263dec2948f6e84a714a47ad4149884a109c214842b127d03f624f849101f90406212842708564474294911281fb109c214842b1ed214a47b8400f9366109c4e2945d0f2610a42158539049612ec121878b0af2175420090eb1bae003c12980190bbe07dc2d189d103ee10a42158579137a273435183ef2b9d00668748148801f00644e28e9f03ee109ca2e8793085210ac29c824b0976090c3c585790baa43a4875857b0b3e13bc4a389d1031e109421489c9137a11bc78e81dd0b520964200841b001e227c45088a5107222043f493ed282a03e414d898f252e24c2007c1dd04f623ac2ad877b028e50fc395888f01fa04040074e9fa1d2177c0a4c149128d177e2ef895e93b305fc94349bf8a8227424d3c9c30a86251a2efc5df1385266e2138429085644d4294912a92cb51ec0ea495b8a0e421a4acc425084e13cc27a8529222925467be8f5f09ea3d9a4a4c42508564a0249fd1170a52444249bd4832c0d24a6212842b284d1d7e237922a8bab109c2158dd713350526875854713a1046e1638ebc80574034830831f1eb100863a187a50ebd0066adb811b00562714adb811b044a00642bd818506da0d9c0af8425084e10a42158dd721d600844b2893712a20e9c85c8f49217a124c4ac4021a1d6109c2158dd71252418c01085d5127e10341f383f5004e0b040a487292006410c16287fc925343ac213842b1bae109485c90cd127e1ca41f383f5029325244ec89a704b24c7a015c36706da052421390e50a523fe485d90d700861ca474f401980560064213842b031a256c1b3836d217e43a44df81491da2028c4948f4b0a523ff476a8f4c9e973fe47a58ed581ae32ca768ced102931094213842b02924322768c42708563b542948ff92bca3b4276acffd1daa579616887fca17f109c21590bb217e14a487489beab6f4a1c08d89c2a1cb10ac835411b8236141c279842508564a041b390e482371094215928106ce1094215811b2191546e124879ca8a317eca28550fa3061bf2a40c7110725509e0c28520a387089c8e153e38bf6509a9e5c08f25ed1a3632d84910d194e7617182be877f1c441df53978be60c8c34691a511e54e469e58084a5d71e2c3c08738a5bb036c09049ab8cf257924d2c2250a41177e0c49286804f009c40f89aa8bb70fb418d4027804e257c1f989aa8b9b0e2c15f40279356009c4d285df0b9a176c2ea8984934b24c412d857b23ce035c4de80f902460f9c3ef89a50fea4baa789cf1305aa) (q (ReplayFast.packedGroup 6 0x9744c683ef1246076c0c780ff01f6081c11980dd0f76201c1998a190d7e0dfc49a891f131a0fbc491830105024162199c6bf06fe24d448f898d07de248c1808f68846756741004207931a063c07d80ff04661afc1bf893507ea247c1fb891b07de248c0ed8301124a0974012801701d2242c48e827d04e60a041cd83b3081e2484427838110420d341a783331e2a081c1008f33065600fc966915486671afc1bf8935123e0fdc48d80df124d063e35f837f126a0fd448f83f712360fbc49181db131a0c04492825d123a100c497818f07360f241d9840f12322484426819523ee08dc3be8332831f1afc1bf893507ee246c1f7892303b60fd448f892f131a0c04492825d08060a0c13f8281031e24841bc902f1afa416c1bd823686f32634201827f0502220411b837d06f240c2440c27f0502357c1bb8d80831f1afc1bf893507ee246c1f7892303b60fd448f892f124a09744c68403050609fc45983911256063c2d582368d7f0dfc4c680f7123a009400b893b07ea0fbc1fb80e912aa22044a686bf07ee1eac3d4896112c6255e1e586510e75220644085e10b9e17742eb8984910324ec1f789a301ae24ec1fb8025002e03a44c68281110125564a5898d01ee100c141827f05021fd47ad89551342035c180892f19563cc4792823706fa063c78e89929297098c12d895492770dfc4e9492f931a0c04415884706661dec9a347f5933e25e21bfc1e7097a24bc3ac837f0fe924be3ac827d0502247cb1b89d4923b247449781e7097a0dfc4b7492f92ce24744c680250502005c1f783f712d203a444f894a90b3263448e829d12412106250908c86ff0dfc4d84829927601f44b347f593b2261a1bfc98d0d4a274c34187c32c120dfc4d447df8d062bc21f5cbc7208d079e60d81e687d3136429c437f931a274c4ae83e9253a260a0f3c92f06fe079c1f546bfa696255a1f5c9bb1306268c4d48947138e1dd44d841e7925e0dfc0f3898d1306268c4ae80d7128e0fac12d9359138e274c3ef81dd1ea61fd4b1146a792ee251c4bf437f925e079c4c689bb13062574180825b01ae4da499d935883cf0fcc4e5892f131a079c4e989bb07e2268c4c183010d7e4da423688292972210498d89c683cf079c1bf45598da645421bfc98d04fa09fc4d489bb0f4a4b0cb0380cd10aa21343f2888323ee2164a0a929908da0dfc83382c708c61b4c79189b086ff09fc4cc807904fa25b432983b305f1079e4c68403135226ec3d285ad0d4e4b0cb038855109a213c3f2888323ee234442c941526d2588403c896d139e268c0f3894713061d044e38323116e4eac2ac837e939f09f413f942b0e0e273c32882f690ff3dcc823475f90fe1d7a94ed16f13454a5e86b81cea50f2d94526854316d9296e52d8d5b185d36160398d84a4df192432185e4a4af035c9935255a2fe08a243ec0c90cea0c623bac0f904c6036c9a5846f02461dd443e87dc9a131a8c684523b876a4bba915c26502fa073a910d3d3026d47be1f2825506724b128f3c0e501ce435a480c7a50d1224028a5c4d9275e1654aaa44c1817e014407686030cd2130434c4001800200240b44a7f8f0e1e1414d80d304aa452c0d090d71c020b0231ec0bb2ae118ee28b92668b6b18f42da863a902b00cc53f46218c42584a0f2c8151cf1003e00781e4a187003c861463f801e18fa8f2c00f2741476e007964a8903003c2404753801e1d4a241c00f0905470e0079662a353003cb4441ed801e07b28d3c00f2c19064e0078192a2ff003c9bd5175801e47928b2c00f2c3d457e0079336a2bb003caeb5145801e568a89ac00f2b5544b60079164a257003cac44d79801e35e26c9c00f1b25363e0078d8ea23b003c9e7511b801e502288cc00f2691445e00793b2a22b003c8ed5113801e495a888c00f270d441600792a2946b003c51a4903801e240a875c00f244143a600791eea1cb003c8af50d7801e457234fc00f0d3d00b6007802c8bcb003c2f2438190a2213441c883f070142fe3e482792b3e58a2437c6eb0aca13b222ec45d04fa09fc0558ff70a1642fa22ec45d10dd42fe1b68f8890df09f413f80ab10de0db485f486f84fa09fc055836d1f29117613e827f2506263414190d7053a43a401f82c921ca41bc85a93630bf220cc4378863239610d484b845d211543a6141827d1fe63f945fa8ff6a1cb00fc164906f216a1b848d893630bf21514a8750d7931a0a0c13e827f05023f7c81e9033205a410401f86e1027e1f1c39290bb11c20c048ba50cd84fe0a04864d055059240b285fcf8905923eba85ec03f21771b84a1c4d718d4e35c24cfc3f5131524f62f085cf0bba175c4ba89151279265e141827f076e520248ac28304fe0ed45194913931a0c044c8891307da251c1f3894f132e42ec4c9491393220fbc4cf490d921a244ca148914a17709742c394290646495285cc3d5120a05226a9c03d1e3d34de0698d53059a34da855c70f2445421e123951a9f9b172c7e649598a0625623afc5830ebd094e3528252a0c301148e1504784fa5a5223cc49308f1410e3a693569f8752847e1422d8c4a08b26b4cd691a59400e35796b88117067c0454ffd84c657327fcc1a52d193f3e007832f131a4a72030c5a900c13f362e9956c832309ec0c84fc98a2e5542513c40d144d3f0e33791a89f170b54aa6483d8b56) (ReplayFast.packedGroup 6 0x172c34c4233840e16cc5f742078466081c6d74233891e0de414f845f1c1e125471085fd046616c42d786990bb20dec9358e150aae30921bdc29f092a123c1bc8e210bfa08cc34c85d90af61494648851c86f3118c14fc2071b5e123c6d2829f08b236a214fc29f08ca31b214fc379040e36bc6e082330f0e1e542d9837b19d611ec067829f0e6a131408c837d0b6216bc6ae8d4d0e4a155c267437d80be01e43bf8035010619843ea8529118e3334734437b840e36bc119803302be370402f8079084215ec12787870b6209043ca81b70e6a073c52d958d151e147c392863128e220546f787cd04f604fc3de87bb08e638121bcc2071b5e12546e3434f8fa62052103c5af0b664d4410384848667180c34c4233866616cc2d78233090a36ba1a6c05d00be2d5a199c34d09860cca1a6c48f092a1e643c38e2108c61b62199c48f092e08cc35c86d3069a37046588333069e1dfc698434f9b82197c6368d310bde18dcb2b88c6869b11946d243338c0a1a74143c3f701dd08ce1198669050e36ba182c01113bd037602f80dc8607130c0774287892e32c42ec85b10b5e0a1c2618d4908b213b46d48db30aae14a461c429f8bd617bc6ae4287891e3692139c6df0dc23854a388dd484671e1c103823304e639542478e2084e7126c24a8e12846717242ee85d908c646a2103c5d10b5e16cca4691fd090e081c00d9473243e08cc2508cc119ae33242f88463001a3702119c2070af6334c23182a702be147a103c2071c42128465d42078936127466941e78b5e079c5618abd0afa2b220f3c5af23223e1c5fc41919ad634da0c7d5010556545414a82971ff2444c8f241638026006c06280a90396564a08fc6550e7503fe0c2966a81f74df470c40e98a8e308206ec529036e05042a588930f7a221c6c540b38bf6010c27d80b281ab17dc286849b0eba1f1447c40cf8a3252ea010c725085e007e430885d117a23048b54017831e037408f827d004a09fc14080170042033c06a801f07ce0fcc4a0895301d22a241e293b91e4e0b140a440d5819e008406e828304fa09fc140902d1fc6412c16390cd058a0a2475a904d08ce0db482790590de63e6a00fc021023e03ec00f80cd01b60faa00fc021003e263418180cf031e03ec06a819102c6079a00fc0dd131a0b0c141801f04fa09fc00b90331fca0a7408d80ff1225079e0678021031e03744c6827d004a09fc140801703ce03a411083ed1f2a250414e89151225079e78b8f271e0e0b141b681488323033c0c780dd004a005c0c883ed01d23d1a0c8c98d04fe250448a8991053a41020b1c13f01ba263413e802504e609fc00b86e106a620cc41a923d032203a411381f702c6000c14385111fe1064678b8f2705120a7c40140d59222245c4a383ed1219033e01080dd023e03ec161801f002e06c403e80a90e5500860c7898d023e03dc07d81e7094e0a0c140890f131625dc35383ed07ce16a44a6894b12f250a42c381dd0f4a3d3418280d9019e035449b8855109e212c46893092596008440d84ff0dbe412c0c891c0831f03744c6811f01f60b0c13e802504fe0a0400b83d7031e07dc1fc80e9113e081c03c807d105224f41e2829d0fd23f7a103c281131a037408f818f004a005c0fb80e9113e03ec1eb83f90586007c13f8207053a3ac405483c507a240d41d28988840f0a044c680dd023e063c012801703ee03a444f80fb07ae0fe4161801f04fa09fc49e897503620ec405495da831f03744c6811f0586007c13e827f0502005c103818f04660c048168fe31d6a0a7416280a9209a24541e2899284673ddc4a6418f81ba047c0c78207931a09f4140807900fa081c14e82c7258224f2103c98d050609f413f8281205a40cc7ef959706020db4103418f81f60f5c20683f901ba26341618283003e09f413f8281002e063c81690331fbe3ac418080a9036205f4103c2071279063e06e898d0586007c13e8281002e0a740c78fe31d460c0405481b11279063e06e811f04c60b14207818f10a9081e8208f95069a266a08fc11f01f624d44c6827d004a0a0400b891f0602248c4a383ed07ce24b448d80e9124a1d0c2c389ab1e5d047e06e82c3003e09f413f8281002e081a07dc0fb01ba0b0c4c6801f04fa09fc140801707de0fdc4a68953060240b47f1829d058e047c4a740ff922a02a207dc0dd04fa009413f801703ee0fd41f780e9127e03ec0ed8f5b124625dc54480ff27723c9c3f182c5117103ee06e82c3131a007c13e827f0502005c1f780fb123e248c1808207a05a3f8c42c82c7023f24540548eb481f71d641fa83ef01f61f9401281f7002e03a406e898d04fa09fc14080f701fe227c4bd811e831f263407b87e5058e049208fcf17023e3c9a07fc98d01ee00940fb801701d2037413e827f12ee2a249dc8971058e3c9a07dc02503ee005c07480dd131a09f413f885501f603dc07f93b901ae24bc79389a1058a103a07fc7f5240a103c1ce893c81f72154423898d123e249407d892281bb26341bf86bf126a0fd41f783f7124a248c48d891f04ba076c06e884710aa03ee3b9934681bb1afc1bf893507de248c141827f0ff203ec06e834d124222cc48a8997125624642a2893281f71afc1bf8935123e26341f7892306020a0c140904a81bb09cc35f837f126a247c1fb891b04fa0a0c48583f5124a)))) (q (q (ReplayFast.packedGroup 6 0x14a40068c0286f31194030434da34600ec5d1427388d21cd20fec46900c307f4030837918f501860fe82730736093c12081d503ce36e43c385b10f2a10b464e87390e52296c1a68c5300c10de60fe82730736093c12081d50f0e16c43ca8c9d0e720de452d434d83fa327464584fb0dbe0dea0fec27303fa0b440f38db9095213bc0de87fd069a389428d8d2308e259fa1a6c27303fa0d34a0144a98f2a09cc1cd87870e72206a059c6df016507f641481fd19ba3184139839b049e09040ea81e71b721e1c2d887950e72357452d8d5b09521ca428d8ef31a7907f64148c6102be07f42a5947110b235722a5c82918c209cc0de81fd0aba37046878d3d0066057c6a6867d0282530c3e687eb0b6e1c1465e41fd905231840198273037a0e6c127824103aa07f46a684f70fb61fb43e788950892152a3f1c4a927b1157669e85ed29863534a388d5d1d7634d2206c8091182317a139c27318d90dee4148c6118f6010c400406190523184277837918f6010ca0b8861117a216c417886518a2317429084c70fc61b8475d880100c2528a1bcc82918c217e427781e71b72146c28a8c5d191600fc36f814106f613542948c81119a116c6e0865f0e4a0de4682437b89de079c6dc85af111e221c3f988e1232e1574af042739b9a0dec1b6883b04e61034414824f0b6209040e78d5b14b6148444280350bf2220416191bd101a22f437e87252cfd22064148273107610342d8824f0482073c6ad8a5b0a4222144409584910b33746a68033036e050433e87eb247a221c47384d51af614a46a1845b1b81216669a8cdd1a7a21160db8eba9077103441d81e71b72314c2d8824f0482073c52d8515108a06dc675484599d63aec6d2483ba8e2366a266c5cb0cad09ce20681e71b72093c2d882410b5e16dc36d86e10dbe20ec0e784cd1ab6296c0db888509da145409c8af704e5103641487870f2a0edc1e5840d108a1cd42db86db09521b8436f8643107613340db862f10b222161af8dde90b316c42d7947109da57a46b244cd8b6216bc266483b83ce36e462983631bbd103642c871f105220ec6ae8463081921663c387950e6a118c3fa48458e3e1e1c3ca873508c620a43fa8ef31a7a103601a840c8feb079c6dc8d0f0fea389469184f318a639a23facd0f03ce36e428384f519fa314c70a4737806a3412206c5b10b5e37343fa86e10dbe10321bdc241049e21140af81cd18ee20a469c837b006a21646f987370fa21fbc0fe8dff028213dc0b441fd83ce36e43c385b10f2a14540fe4737806a1cdc45a84cb11030b54b3f48598bf6530c6ff94711c163aec6e84845908a33e2317c035058e18ba3b9c7731989211612787870b6209043ca81d503fa079c6dc8c531bfe20a469c85af0a36382c6f986df01661d640c485a290530dac6cf8c6d037a20a41b587950f0e1ce46e68729151d20d68b688e290671b841bb93632306349a414c36b049e09040ea481b849e16c4120881a89f7327464584fb18f5206e0ea8a5a8f9b11243e687d10f7a1fbc29687db08be340a401c7d51029200663d923919391fd66d292391b991f8e2d885af18e24d9c645478f806a1e3ca0b4799814e296a3c7d2090e6d1dfe192849f04551dce8e28737806a017416380848e570b9c73b454b8a961c166a6852911091bce19194a88703467442d882f027e1b849b185f7233a0e0443083a7114519f66a6867d19b91afe30f939c8d4f0104a4f45a783722bda2bfc5290a5a3514a1f45618cbe38b22abc04117ed14b629491ca899f17e490e44a98dbe1b842548d4c895716c42d78deb26ce3992254d4711a6910362068d9a87b717b40208436870346740208de686ff51442fd933d29f50df61d58c9686f706dc0dc8c7686f30a6c40082cf18c108ce01f8ef4840f17dc95994fa83fb1ce452d41e7840e15ec3c7824f0f0e09043ca85af03fa2d646038379098e51c40f3823307de0fdc1fa83f1177e2af45e8877106f60e6c1c08395181a2ea4a18839f14e90dee3c787870f2a0df4606837b23321cda1bdc3cd06f50df612e85af180e1d1c1ff85b317de16c460085a70e0a1ea4ac88855109a212c41f88b70ac24c6c1ed84ab170e0bfc92b92f1142508ce10381e706f251c426385af180e16cc5f785b1180207f412782410b4e0dfc607818907e60fb43a18bd1177e1e940f0837d14ea50c46068705070208cc1da8ba9108a066c4288855109a2244425942b0a5a12a42b04381849e1e541cd83a1072a2ea20f3c1e707ee0e021bcc4cf040e07f41fb81e706f206141bd4379899e15ec1fb8378899f15ec1bf83810312147a206d3671b650fc60ee81e1157a0fc45df437d83620dee2d8879511761912124c4650a4908ce127824103a107f60fe824903ee079c0c2824903ee0dfc11981fd02be081c2bd878f0f0e16bc6038c0b14ea0774351825906fa2f4497e88550ff208043b8837b054d0df612481f707ea0dfa124c1fd04920df40c48381840e16bc6038c0f0afe2fe21bec3f704910dee31686792b8509261038abc83fb15ec124824106f608a41bf8ceb0466081c6058abd0d4607f41be867907ea4bec5e8437d8af60924120837b04520df41bfc2070b5e303c603858715790dee1bd857b06fa4fd46e3437d8f1e1e1c3b8437b8d360fdc14f857b0b6216bc69d84ed06f3147c0f3429f8bb2) (q (ReplayFast.packedGroup 6 0x31de63b8bd898f7114c3154c7794da150c5ee46b197421ac45f14c7188d612f494f4c6d8c06395a630d2f70f0a51ba62ed3ad0955314e2058621240531460de81b91d3930fe78481b91cf930e618985e4984f013c89d4c258d0e2ee45e44c1b82b24992601c76d09552fde1b88524973b3c247434917922e2e725dccbb91fad2f267858f1109223c325cec3a71739278e0ac82270a3d1c6638c87150bc916e62dc89e2978f1d4c5d5c1ed0aed2e8e2ec835c96af19c42554af78e3a12aa544ce230685299633585e494c351942904a19865e2634205866b067625ea33ec4ab07ca19f438e49d98f2a17924eac7650ed612aa4e9ccdf07de1a6a358c3a714d9176e35885da822f030408b49cf8f121e6c36c49c78d3a1d242f242a98e4e0aa24ddc8010ed21a724d8c0c71c79173631385cc92f725ec34b49ab8536034c33e838f100217924d4c71b035a1e7488d49a3a92a11aa4bbc60512ed26860279400933f0afc8bf90e504a9266e00e91a69333087410982548dd31ba48e9859c90b304cc42c49938fa21fbc00148038a1206dc68d895f10ca00244014989817a26249944991a5a613124c5c3d719bd216602688590c7a0d4a4c4c0bd0b5e085c038865e930f06bc12a49858e4a16d24c1c61101c525fe95a8725123621724bdd16509f525e625d84c4803f1c94283801f256925de804869892eb0144076497180a244ea071c5ed01c5258e0e581c30f3925860e581c304a925761d99494877f19443d9924d077e25562b082c092a71e74076494fa2fe09524a6c6a325d9252e86b91ac928f101c1f783e30f721c124a0c0c704a924864909464924f06e4493493f82a606ba093ca6514c2049a49ec7910aed0c9e193909892773fc48298321215d24de2fc9278926b4fcc83f49338d3e14e2497d1c30a6d24b644b854892570c9432d8cf48e7f031c061873e924f0ddc8d849258ea615da491cfb1217a41c21a6c0b10699248697f9366923f0564016491d83de07ac016491b918216d2417c04d037e07143ce882f01d608342d849198bfa518a48bc39f075a2eaa48ac2970d39244e20481a104a924460b881811f9d243e135810904a9161e1da936083bb07743d18587121b4eac98292ca91a3180c861482f802e1e74026911901d51ffe0d181d08f433f3c1a4476189664a7a1a9c07100da09520fcc2d50ff9018e2fb803d0dc2107c09f8513233a3aec457885b10c2096491c81f9105e22f49b183530dfe06543a287a10ec2455c468968100c61ffa485c5eb22c50aa62f582a892134c740d284ec919b17ec95448b98a261ff245ac5f7257522be28988af246e3922451c0c504a9227e1e5873a91233fdc85a82d51d9d22161e981d291030ecc6bc48598266197a41dc5fd120657b241ac835037a06dc7c648359d4e06e4749428d8bea0a32030c06123dd20a60308d84903701849c2462180c218820b1c06102c5200603090c68feb0184868476980c21da2007c061001d1f8e03095788fb70184b5947cd80c25a7a29fc0610a7d1e76030957c8f2b0184b16478780c245222afc0610abd1d2e03096388e7f01848cf470580c2380a374c0610e7d19f603086e88cbf018488a415980c205622d9c061222116c6030925c8b5f01848d545a180c21d2a2b0c06124d1157603091b68a97018490d44fb80c243aa260c061230d12ae030879c84ab018412a44a99ae6404223dc7a12a310de612e91fb25210a9e1328d9103a1093e030962d27f1090605f84c11c7907f651e89091629079e2f588350df90186030846904820de421681e71b72370415381fd18a61fd4675925110ba230403081e71b7216c42d78131049e03bc6a4955c83fb0a9c23d83791b8217b40fe82410a5210b403081e71b721e1c2d887951a9a04c402180ef03ee088c6758d0f17ee06c439a852114b50a9e0fe82410a52079c6dc84a919d60a9c6298cc889530de40fe82410a5211ec2548dc124a2218445e84fb0956357439287e289570de492888651022468c6e6837903fa494442e88c110c222f42f682410a521c949cd87c70ac21d6465184aa88f737040fe82410a520de4216847b1a1e494443088bd06f210b423d8d0f1ce637042f687870f2a1cd42a58e6928e237bc09f85a706d6382a2a5c379085a343c2f6872527b21f1c36d854b0a4230ba2a5c379085a343c2d885af28e213b409c85a706d6374227dccc928e2335c3e38cb4849f0de42168d0f008217b432f806103ce36e42d7967d0b461ae40fb86330a8a2fda0fec37900c207f46e085ed16ae093c2a584a9198213ec6a1967d08f61ae4020843510ba23042b08e448a971184030424f83fa01842308dc116ae12a427d824f1a8513ee5e48378849f37045ab83790bda00f4254843510ba23048b38df910c222f41538e450f8e0d846ec424180c2093c120846906f216c421687870f2a370427d94a70952523461387350a4230fc0af8725054e335a27dcdc10f0e16c43ca87351cb21c9461f447180d60ba49874273853a580a127c5b10b663062120c5b108e209cc322837900c2079c6dc824f0b6209042d78c3f0146029c50f8b1b09f60744629818502fa309c2d084f307ea37fc1d58bdc89f7018403c85b107360f145ee87a91da112a61bc842d0fe909ce03087870f2a09ca238c46f0b6216bc61c437986f236921bdc7250bd6) (ReplayFast.packedGroup 6 0x40c41849301063e43221cbc3d52486005c0248ba51eee0e5a99bd2cd15854c9e8d082b72a71490e0099242a63306145b64c39a632531461c531f9fd242341928f38a63b3e247d883251e0d465e02289df01511a3e8cb868ea6371b94a699522a6330ed488d452da07e426429690a88cef130c00b867694c329841b9437d86fa2e7c1d28bda82c703040b15311922230fa982c5210a4a165c276511fa11e41947f490bd1f493cc67989304992315e42bb85150b4913e627c8c91223d4c2600d91ec9e633cc41d483af17c54c165808b21075a28f297fc5a50b46159c290463b8af218ec492515fa416457a4cec5790a2a2492358c99d0d614be69668acf0b122b0a579cb1915e62bfa22ad5851ffe501429d845529b545ae8b5825482af055c12a52f181a60b2c63452ef81a60b1469652db9b86127c656453f83464de43cb853ea59b162c2c78c30a597163c56352c5aa8628d2961ca9114da29a43a292c18f4a4d3a95dd5250bc94ace2d18517249b1d4c3784e658bb219cc73284aa9ebb49349254677946a19da1a6c49906993bde8968f5d0a493a463d78f249d173bdc74584911d213bde24f84931ded4aa6764903b058e3fc2437c86f0a494a8e2d285650a4144163d98f24a1d31a4c3d7910521d24dba94eca3509554a465268b75075a2d22159c7af0536034c13f82b299033204255463f8f6618fa935d1651a3d243e672826b06a6243c8f652698fd23f9a8bdc26b22f54976af58ea2a4af0dcc1f7835ca4a309fc3c587190ab949363c58c80965f031c243435196762d1c1a88b2ea44b3e241648f94a43f0394073802ca437548c76c8524a41315942ce52059baa14f2901cb3d053a2cc28fdc3a9073a29128f7c25d0825474e0be966aa38b05d40c3802ca36f0f548d6ce190dc92db65b28b750a822db28d5c18102e200b28cfd5e3169a0e7459f51998e3218aa8cbd197169a0ea4528519787560ebc523491da2fe24728c8cad714620e7c5694f2f85360aec2b0c0d30ac124f65ac8b3115c22cf45af8f2f16e103ee07d88b2848f091c49e51878486032c872518389d24a028b5c1ed2cc9458e0118e3ca22b47dc88a51579f2a40dc9ec9040a29328f4580839f15e944b62928521042a159c2d149878b62261a88ac29d253144461fc83552a6916066038bf90b022af2664cb1d0b0a2a7a254c4a928150f961fc8cc907c943ae2c78a9e8a7f14fcb1a85e4a1a317b46ba842e9b4b069c6d24c7b8e2e31ea4d2c5a3134a1672866c0cb22fe07bc1fc505fa0be3d3c18f9004a18f1abca9b5067a6023c5a82dd1c71fd1075e0eb8ec0a0633ce47f4831f209d349e1108d26a05f01cc0d18456a02317bc43b4fe1980646fa1cbcfe1072d3fe6008801b270603ca7ebc4c102b214827dbc3f907cb0d541f24f8da6223f7a7b4c5ef006a3da27bbd0e521ae0f52693c3671a4d3dbe70c8644923b24741fc4f6985aa51d27adc5250c462fe27a9c3f906be35127a6c86523393cce86b802d09820742031c8f100c53cc69128a6c9e5f11bc1394f25a7ae1b62062c2810382130402a825500ee03140164f1d995a370c1928d2c9e2b101c1ee854b06e53c4638d81ad072e0d844594f0d86ca351277ac4851dea121a784c317062a3bd62e4801301e50e561b2836b072939f6958957a9cef561c8464e73a11641bc75d8fae9cd335dc6e183211a5921be43785209ccb186c38e4e598b361492159c2b31c59395632982fc8467184c1194e45a8b6383a716c6910d2643a46664e258eca199c34e4e218d26357270ad4072445384eb1a82c09c1f35dc9e38cac9c170a6c06982c1201e2552702d04f1e720c8c8464e038bda37fe2f4908c9bf31a246274df3a09a41fc1918f369bdf01047c44c9fa0ea4f3483b4a6b9e8a124479c47218bea1c8252ecf35015a41c252bcc9f122e29745354917922e295a6f5c1b9037a3a5261fc24b1f6d2e7661f8b9c9bcf337c1f78e569bbf55cc1fc4dd9849a08fc150836b1ada07326eac24b22fa0d1a6e8d17d039d36e61b58db89b9b149424185a29b8f117c70c4dc18f6e52426dccd6d1af936ce2ec8d289b5f008c18a46778cee17926c2cd8505e5322e64583f89b5356147ff8da589ba14e25cbd5af0b452e4e52c8b93172d367e0e98d9b830a26e21dec5f70bf60ef48154d8b817e12ea6c2c61f0f0d36063ca85209afb0dc40e9463d809a18f26bccc5127f935ce110956a9ad702f4a6f944c86770cec17941dd8d0a07726b2c797049a14f26afc179005935768b287349a9b0bd403582f524461e5c1df469790021a5a0c9c0e5032534c63398d309a8b1d54a6b4d43895620043ab4d3da78619aca8b816283d70d941f281ef03d644b269cc79d01e134de41484569a6b4a841604d3187c60c5a693c3e507f1348e11f8251026d346e3da874a937326e45904d0f86a60ae20facceb0f3a07d2681c267045133f63b3874d2be23dca67cc5610f0d300e3b38c0299a7319c11e8cd299d704cc095825499bb4d342724cd7ace61c72669d5170ba21e1a666c719095533263c583df072901861aa80609983102c1a1918100da32724cdc01b133532f69cf84c49977039c4cf4cb580823dba658d15908d50446035811099571eb43a54ca389861a6a64ec561057d325e1c584aa9923143c2ad4c8b86be0f924cdc011133532069b787170bc9))) (q (ReplayFast.packedGroup 6 0xfae98e931f00824c7487e931f1aea48e49cd86e10d0a41c2025c465009504463728da52a45012e1b6836b026a04441f983f500960264311846908c218241f58dcc80970dac08883e70096490c18a9387026a0ec4a168469190e1c941034b5b90fa4542088c3d500960d7c07d86448097012c40f8cde8097490c1b5813500c6337c1d8841707ce0444054804b08d2321c5ad915121fa4eb4392855d040f0db4311836b1dda0d7c1034c87a64a321a266c5d30999081e9ce82069eef42047d1851320e5269e87084c48407269c1014cbda5be42024e9cf37210241cc9b99062934f141c28190888a0b14144d3850b216104d6234813483df40ec85682c91fe104d64e9873b08c211948a989d300c60edc65e8135025a1a6c3d68d1f011e2f343cb870f19e23ddc9e19355004607bc4c34cbd93a61184232915300c6460c3d68d1f179a1e5c7bb8cbd1a793dde38f93851eee3c5c7ef8fe9007a184c4d9939d26b52f361db806b0b9a15749368d1f0b8e57b2103c2071e4a18e44628863085e3ce45e68fe8a73b4e5c1af836d0c46081c2178861117a4e741648ff7286a3f929cecf9520821f1c8195397a2ae422a103cff3211642d483786e1040d37365fc8dcd0c894e4695e907d0e4a42029c3cff720b23d1c847831f29354e167a18ff32a76321a9c1d113068d4dee79c80391f494cf601e8f1693a7274c980c0632a092c961d68b24a4e318c483e518380c61a6a8abd03705923fa2868c8af1fc9321e845949b1fe5274e234915313a6337c0318c8721a202ac58450d1a85e01aca16926d0212171c721834493a711949218cdf00c628dc83991531fce526c4e981488abf157cae84e7d8bb25ac26ddc01524e134ae04789d496b72d6c56c863116b9321e322836188c23862134c4ef2305018e031826908d2434425e82690f9211942348063220a34ac1b08f3121fd29ae06d8a6b12510d86261806304d211a49218dbb06c10e5e922953317ea29721b0c4c300c611a48828d2b08c20f5470c85b9280e321c1ba8397236e0d84992931d01b60e1c52e8bf51e8d34ae031826908ca11a42308e7d0d7234ac868c7b72cea4ac41f393409a5728dc840907520e641f439285071a5539f60318269098611a49218cdf1b771edc73e967499bf11847b783d4990f4a2c99e4c7ba94a1faa62eccb318f63fb24cdd08f2146124c7a3406384d21b3433c84c3097a1194234846124861ae48a993c319be266c054802f008e317439d8c870e3e1f24031862321a254ca031c3dd0c46434484b90b5211641bc7d78dbf1b76018c7a150d19e4a35d481b8fe904663e92792c5bd0c26455a62ec4c30d9a490c13493c3133602a40238cdf22a653a4261924304d2337c62e83e707a9317626186cd248609a4a2d86d506c20e2c62e4d758bda35d421a4c7b9966124c78b426984d21ecc2348c7b22a63c9263dc2690f6611a4792826908d21cec13484c308c211a423284bd248638f46438c7a9a5718448684c7b8cf21c7c1b6835f0c4634aca99924526b2010463d8f1726021ff29acd031223d34ae7bb8f171a5e3fa46958fe51fd63e240318ff6990f1ecc03585cd0e6931ee24990a32a3e41a2134cc87098611a42309243002e09a40249153280e501463d915f8dca16e4ac28645242e37cc06d82cd1e4d31ee1b58269a2be321c26184bd08ca11a4230924326f64d640558b0915c242e48a887b708323ffc71e86cd047609a4a69925318f60fa42b085a2a6f7457c64384c3097a119423484612486005c1ea935707e64deca0395d922a259d4a029581008e548c1fa8ef6a6f7130c921846908ca12f4643935722be0f542308e3d0d9a31ec20284c3002e43a43fd83f326f61e2c1b68ef70c4616949b1537b880a130c00b90e90f6e501440084ab0a6e011c31183e70eae15949f09363a4a62fe28afcc87098611a423092431c320d849ac804922a6501c8af535989864d5a1b0c4c308c2386423493570092454c054940706c2532a9abc6e50b72561432280db20cd4d4683b8f37092641ca863c86f14b5321e2618ba500d612f42309243190e122471e85d122a246b415f4c8789862e9403590c7285e11a4643926d068a189c11e824b299a4d448dc90b90dc94d461ea967507ea31ba643c4c308c238645d2846508d2321c37281490b725614322953301b60b4c78b4c878986118470c8ba5190e45443724c87870e0e2c863942f0daa12ac71285e70986118470c837500d602a40178ba52516119431186e50b72191406d903121923cd46438f469eef3ddc841908b206e3ce430882c917993dde7bb949aa67b490c02380a922be0d8ca65498998ce2622468d34f11a125de26189768e6f0b5439b418f8766063a480c5831201263e27e898ea1874d3c86152f184425262928c49f2679482e130920aa30b18948c251e58f064942669c33919a522be02088ae9393144c4e446ed8dda4792379c03d0de53f362ec8fcca5df4bc46ce4587a5de3672116c1a10b0d01ce039822ca69f549c00b53498ac614542e4848b0046172c2755347813e025405280170059158634986910986005c2f2440385361582013c403004d4cf632e93968a6b13fc29a47cd88161f32905c6a529d900362f5800c99eb0c9467a466584ca58422afc6650abd446e905911aa677551c7db50c99f123e6c18f8f069eef) (q (ReplayFast.packedGroup 6 0x49d48ee80ef1ead4b7e51e8b1f13f62c2434386c311be215c21496171601077626381dc9abf062c6af52cb949a01f450252b98e7a45e2936c68520fd49163098804a4370d4c9874a7b8d0a29ea8fdd15929c202228dbc0531f3d432e8c991590a6e14e431394e0964f1cf415c937d057606acb1a4b0f961e2c9a5a8d5cd082629bc624402784b2009a40dc7a927764da210cc5ef0592184c5a8420f808e0864107881a815b02b486551a7a59631028cbc70f011e1eb44e284aa9f0f3e1c5614b2f83da2cba563cac70a8628b24bdc5fd0c8625ea119c72504652a9e35286a3154d0cc661e833118ed46465fc8c010a8629d28c1c7a31861457e04c8292a23f037c19550ed843e085412a4f4f9e9e41ca2b3c5250ace148285dc93314b540ee0f68578805308840144f8d9f1a40fa7fcc21b042209522adc6450d0e5632025c04b0262156a7e9c0412571055e0a981569f97189c4ea831c9ea310244828d9c9e9f02ac3fe8fe697931aac315455ba32e012a27cd5f30ab6144427c452b83d22f22096d0ed0a5604b42478f509793165c6814bb997922ee424c849f1f9530f661e8c2c9e4b2d5c2424f0b9c821764b5e4ed78a421494a2a85632911159e2b384ec9ce72d5c24548419ce63ce442090889ce739cc24d849d1e8939ce857849f1e811bce379904c92531f24338492387ba4542338c923125119b633686710a965a4a738c5091f45389e76b852496af19b45ab4dbb9b7657da1f5d58107d536ee2b1928089cf158c2734d67a6f6010401e8f06828b26dc2f781449a2b0b248204ccd8e963272639d0bb2065053e0a795b8979b2e5c2904b29ad265742589ce450dc92a86204871110010e5e7768c7280971194025412da1da3d3a04cc0431e1501a63bd935280cf1cb40dc8a4080c75394846404b95420e5c03383f307ea10140258923251e11a423089290e76018c04c881f025a21f458980f306ca0dc415e8e711ce63b642928ffe80c7018c234873b08c2131425b84b51b76490c1fa804b165201248d38049015201a45d2924300c603cc7fc85c9257a457c2458b7907d242cc81f82cd1ffd2ca62028b1307ce496a589d1510dca386457096a101552a86980806780ce0e5c234804b251e1cec7984067a2a6019a458c4091999019e0338469072e1cea033c8b1072e012c4918929251e019c25f87c922a21a3a033c8b100960e5c947806300ce248c49484690d1e4544992903b0d0e496c396940d07de2a824cdd0731fce32f465948b180c6012c1cb899b0cd211b4458869b23ba1a6404785c7097e1cec9c8962b26260fbc0558ae515f62bb4b028b1295432ca455089fd267e2c12458c39700c611a44588bcd0cd21a642e3873b26264e440558b20979b018c025899b8d361dbc92948b188c2490c1cb8063116238f47e98b0325a64a2ca7448b188c2269a1cbc36b1162012c4918929072e0f1c1b683f307ce0fd492d91512435248e5e693711e8922c6980839786d60e5a1f5c8b109550e5e1cb804b133611a41b6871f06be0fac491499b86da0e5c4cd806300960edc654926d06be3bb438f86230d361d6404783ef0ede0fdc678935524a614949ac91dd08aa10d468f88610e1e22f49438ac30e02037c7a3499b86d6266a5e6c4911a29266e1b6899a9247188c88f8f251245266e23483970e3e266c0259243076e018c713942d1ace1c7c311835f179a0fac9ac8f25893e32cc78b4e278e3e2f344c84c5d9252317468a908c979b188c1af8bcd0cea515492d83ef07d6248c5b3868316d50fae1f59324979b29743119533248a3c8c21583eb2179266e1b6806300960e5c9218dbb08d2266c34d8d1f0e1e1a6c311867923660fdc2928c77185a2b0c96c8b8e93374f5c8d380470e3e1a6c3ac87ad27ae2f348d38fd3005e54cc922899b1e4a4e6c7f493971a092cde9329280872f0dac59b83d506ea012c713846908c212fc8db91510f920d7c1b683969c4f2cdc0318e270d353d6e07d86e49c4f0f54204836d1a561dbc38d852514b52f9ea2a8a5a872f0e5c4cd4b37966e11845f34d1589323ce25f3c063098a0f5470c8469248610245f393ad26ae01ac7138d1516060fbc3dc4d158b9a56f42554be7a2a246da59bc04b07aa490c031869b06da1dbc92985251c7a568452d4b2599ce36641c0c51307012c0e969925b21c128fe59b919088ab010c99e41358c223faa033c067147e2c9458140679a2a2f9a025c46508d2012c39d804b230604d4033827d00921e4c3c2946f0832490c5d2823b06e20d9422a86232722274c643ce731ce1019e0259183026a0124033881f06e20d9458480f30c464e444e98e71057a39ca033c135009211848c180630152019c6434e73859a2722738cfaf216a06e473949c9a06640dc7ca89c92081321e1fa84c509760fcc1b88ed91eb504d6025918307ea04d40318e71190e1cb45ae8c0b1612304c342940ca307012c03184690e7628dc584907d181618c46064b37a3f62cdc1d18a46a18343041b9503ba2a20fb492d4c3d951a150c61e4f0b807600fc78549239fea248c85b4c73a23e354421b8ff718e63f926e6c78d011e322a1f5c623263a43f498f93d90b7a0faa6b3d0b31f623fd4119903e809711940254cdf9ace3fd2103d31d0a1643f2025c46906d60db41af804b076e1c7c09a8c870c46081c936860b16b2) (ReplayFast.packedGroup 6 0x4b670c91fa80f73d5474382cf1e51014e0ab835c805724bc015805306f201ec79881dd07462a3c1fa812d27dd0e8e1d78d7918921a141fa8c4c83bb3cc41b883a3075e06f462483f5189a1a1478082d31d5d01ee1bc8053005624bc0ee8a8d151e18c403d910c83bb3e7c1b881dc86f300ac1bc95051e610e8e546941d151d0de6029892f06f22a340159271151d0de60ee91b724c5077602984a9125d02ce4308725125901ee3438a7480a700ac05992350c02195c30d928d240e014c009920100f65a4c49781dd06f22a3c1d2872914be3c445f3842b14e90de61d783a32a822ed20eec02b016648d43008657240e014c009920100f65a4c0ee969306f214842928e4121fe29d20eecb9d1af20c8c75c831b07ce251a096ca8d0d0a2a42059c07b005624bc0ee8a8d151e02cc5488685025a1ca478182d1205504b603d81dd151a02cc9368a90816700ac0ee892f025a02cc96f8379997a2a02144cc310a8e31320eec28900f600ac4978379075e06f462481dd18990de6144807b27ea41fa198d3ff18990a2605982888547538429e4289805601ecb4983f707de0fd479882891af220d41928321173a34a475c4289a8460c6c21241bb898254fa059c92f005601ec09683f707de0fd4aba845f0376386453080b30c3e386486594e10a2e4a2429e41bb9e6218b4ac688d716a2214c46c86c30d0e1912096c3f50bfe4a34059cf3124d101ee594802b8e7602cc03d8289150204b40158a91151a1a1449781bb08c6018a0ddca8d0d0a057c0dd8187240e0a8a0ddc62d145a06ec53a42a39d9a0b447fa4289816613bc096802b00f62a4454686850c5a1c7c49786490aa6226c44b87f310c20a24198852114ea0a8c38784d90e722a2c3da84af14da29f4ad095ca8547149429084ef15221a1453a82a301e647fc0098015005e3b5c612842b0006392406f8f6485474bbc2f183732c2a0a8a198c4ef25de48d42f182a303ee000c74e82d11f250a8e53a94ff25d628b406f83310f6a0a8c39c433194da4304ae542a38f0633349e98f44851313bc2a9889710c22a34342892f0316481c2318ecd05a240ac95a901683771e8c34280df0b1e08243fb87f911b223f49c786c0825b00ac03d8a91151a1a147fe40b380561a6a03dc07b005624bc05983a907461a6c096870f25d653fc39c8d1b0f6a2f845d0868523420d9c628412d87460ea497594ff18ee1ed43a5828881673e7c198807b005602cc0968527037632f461641bb8e3e32f461885490d0a225c4309300825b1c7c61e812d0a863104342910f0a0e43d2096cc310d0a3b9c88790f506ce3bcc37090c48167192403d966c805702cc9e88711125e00acae583f514d900ae9e880b3151a1e2c01591e30af60fdc1f783f5145a29a453681db0f560a8c06f8a74805702cc4a293d10e1649bc32487110e1e19a453a802b15020de40dd8fc1025a499400a80f286f352ec93380fc805702cc4a293d10e1649bc334866b00550cc634d80b380f624bc9e8870f0e2202cc1d18289975a150c5d840b380f64f443878c3d0f1618b449780b323c615ec1fb83ef07ea55d463b87ab2b9a214440b828902be06dc9fe8ee905ba142c1928ac327322f0a144c28915860de45e142898a862b1c1bc8bc481674f44387870b00f624bc0598f9e825b1dbc09683f71a76495a0ddd235258e005492b40b38cf21d64324862d24ce52ec07e89c124de19a40dd8ee91dc63b8476f80b321be3a9c8ff8e86837730f40dd807d14360fd425f83310d4630520eec6851d9901ee49781dd07b213bc38f93f50d3601ec293870f0a921ce444b87b510c22f841d4828887b30774975892f204e2ecc60583a307e2478c2bd859b07de0fd45658bcb17c255d41ec951c87e3272c32491dd1c8600aa0eec92f03ba409c1f883a907460fd45d043f1a5d619240ee83f127a21c2c37195d123ba390c2ee802b88c600aa380d4650a3d1bee38085b70df500ae01581798ede1492015d3d10e1e1c2c321864902f2062c903876f0eb24bac277871f0a3a13b431d94b5025a417c015933d0bee4ba2371c75923c63b9c88781b71f8e062c7e4947f06e2440c87a80b320150fc63d687590cf21a1c8f190430af61b8c1f783f5180e2efc5e883f10e8e4f143d5832305450776277871f125e4fd434d807b0a4e1c3c2a48739112e1ed4430828907520e8c6288be5174206249c99193156e07745ef42899dce4c040db845b1f8e14640f8407b8d364fd4324871f00f606f41d18c511e06062c9038eaf05123b6c2318ef09db713bc00283671db501ee34d93f51dce01ec0db8fc703124cfc22d8519259243ec88191090a52469c600533fa21e13bc87a92390dc20d9c862533da0be4ea401553019dce443c95a90f49a372f9468d8bb69eaf264c043492f925e3d5c93ad391164124be51e8f571ffe561493a892f25bf0fd4798492f9eae5a4c58f896d147a3ffcac28b2916121a1c4975275ad262c7c4b68b2129c62c8c342892f0e5206f4781492f89de3b9c0db8fc70316481c80587fd21ea17fc22d8519125d3d5e39d8f57147a06f44b692df29fe0fd48ba9274a5bf2c7c58486870d363b3293accab22913d5e39d862d08be4b7c08c84c529fe3d5a7fec69b20fd3d5e08c862d147a2c7c584950701b61a1c36188dd11be1f9442b81231ffa03d458084bb0f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf64187874b0f6a2b844cd8a4d07522d22187cb5908c64a1c22f94ff04fe1924321864f22f202d4187835b2c2e12fc51f94f486b706242628b0321c22104188927f1c3616548b2835b25650f66231845f29fe4bac13f86430c9e1fdc1ec8711204e156409581331fae159c9da8e01230232ec42c90c08acf557c90d83590c7a159a2acc4c501de0c141f68b03261d0f6623194ff23a202d4036830510b20c3a1a4c0f10c8600ac22f812d04f33dec57040f180561b94a9183492d265a4407892352402481c30080130cae470c30e93e116b2122c33840f186925a4c0158ae12a461b947bd807b0c3e2c9c86584d908be38648e894e10022006c29e87830f161e4c660831b29d2062428b8b5904f203c47b9434988c600aca9184ef15c21b9422f8e1929a61b3c36b8b5906924804b4183d90d1e4a3a1ecc3f307ea106411d852507d2168a1a4c6470c82130c7bd91d1016a004493f913b18b90c3ea7f92eb1e2a298208ad4ff050219ac4bd407b8bfe4a32033c0df01b627aa030c6b5022a0d22015c067246a0184015846b00f631c41ec915880f700ac0308067246a24b426186b9061e15644828a37270256142dc80db00f647fc18285c7125d156681a8ebf09c641f483986131ffe17b401b863709de38aa187c02b00c2019c91a84c307e603bc1b883650c464e444e98deb190e28f2070d235002e47fc02785c713be0afc41689a90a4a0874138407b80f6038416b82cb1e5906967138ef480ef1484292852f21a9019e030892d005612a4ac28fff161201dc86584d909b6069403382390a324e4452082b79bd63e7a11cc29b01a6432c261801708d61b54366845322b214bc40084ab21d254443ab4067a64a24d48a880671c364c7428c8670834b432c26d84d90536034c25484c301de0fcc0c481a523c208e439e95110e360adc35785610daa350a11cc9051f3e41dc25e8a3b08de28e20d2c4c301de0fcc86584db09b20a6c06984bd29f257648fe81a50e7a06b415b867706723fe20d2d159120a11ac4b8842480ef0184254892d00563ffc58495850986005c9c081a501de0c3c2ac84390876186c34e866b0cd242e43db8419047208ec11e8459019601dc6d4802c8c370fd49c8890513fa036c79b45598056130c496806109523ffcac29381034a03bc18784ef1e9e1b3448283e7147a388c0de903108871ff4751430fa64a24d43968b20834b0fcc0c48905206a3afc7f38f9f0ee641f2030c92d0056018491a920724025a0c0098015034a296c3698ed714d5069618780612d06480491a892d0056069494983d986ca46820d2c6d3034a19ec6f583650e52186c520430f805624b403083d90c82561497784c3240e0054b4192010c0248d400b90c7034a0c3c22186cb0da219ac45844438c82296c36786d714d6360493f430f8ce60c3a1ecc3d91b8e4a4a1ecd683246a06949c08ac7061f24141f38f08834b3e7c1ec40b58c3e02d2030c92d0056110c4e480611ffe296c97786c10c8e190486592b9034a4544187932714ed0c3e8a886c12572432c261801706260c4453d91a11d6e386415a8367151600b20d2c6af0986005c368894713b101864e48443125a00ac2618017145a561497786c10c8e190403086af0ab219cc15a8a970bca1c641ac952106e608ec0d28189031646e4016830f07f21ebc716915d1fc12a5e335867514d7130c2dc846314d61912339c6af120a1edc7328a7680c3190432384c3002e45e48f6801b00e254842f28559062a19cc1f683e707c209c40304a77920a0434a0f4a2d9392110c496802b0c8e19045168a77152e2b1c865833909b6430c87e8729148206f42f14ac7a7024634b388904952f191c3208a770986005c36090cb0672136c2f290c306220c4c53d91a10e36386415a836722362a2e22d805894f743f4394946508c6151a53bc6af0816130c00b91512302251c12592ba945b00ac4e48443125a4ae439e86c1120a0f9c2ac935521fa1ca459049c9888624b401584c313923ffc52d92ef0d82191c32090cb25721abc7008a2d067226241b993ad29d251941c6838f2a7212ac7fc85a10f6e4302516c6af230208f48dc8f309393110c496802b09862724ac286c10c820c1415f930f0d5e38044ba8a2d0672262452f4a2d89861abc70089752302092ca9080ef1a92336498249c98986191c4e489051ea2464c39e871b1c324e0499382b50b42116c4169499218127262618dc0905b005c0c4818b04e226a2221c92d005627242218fff14b649a495c86af1c024204261882d1f3e3e8c2858a80928f1abc36886670cd6200438d8cc08887130c22186d3128e1092221c4c3145a109422180bd12ea297ea098524945b1aa42ec86410c8e42047f385f91d7e130c00b86d101de35240c483ed06e63e7c1ae862f135640d24e4c02b0da624d24a3cd29017a20b4a7449459fe20b44764492f88d612f422b492d805623be327873a91b319c432248538956188438e48358036007447788288fef1ed4b0e874b2c4a45e440f94848fd30f9c40f944c803300642a74747a11e3e948e090648dc7002435346c18fd2497230dd219059627222f1cecd1d460c947424547a1fa4c7c283845524721b847f282d11d79150e0008080895f00dc04043f18bda17cc88643d986ca0e8e7d1907321023aec831437994f629da0eec685152d) (ReplayFast.packedGroup 6 0x9520f5c1eb07f1139e5e88c7d1819137621989bd01c5136e8d28f7089630064200c65305f50f66290853100ed0ebe1ae94651f3903ae3ce80ea874b4b1c00a87f4873b286c50f854114450a8e70c82a286b71abc376434989b61482187d19f0fad0ad626c852f1e4909e65ae8ad9074a2ce2129c25301be036c4f742539576035c50842398bfe4b1a0fac48f2141078e2998c1a8307200438d8456805703e49ba401980321cec00c802b24e901ee5ea885308d5006603d81830032074c0158463236606140b9c203162901ee00c81d32d0600ac0b9807b034905ee9f3825280f701ec25f817a80f700640b981d32d0600ac0d2801900f60f440c181d30c5a00ac110823882f70064a5f81d282e701ec00c81d3016a00ac140817303ea078c132817f02f645140648649258e19c458441e380f6192400c81d3016a05cc0fa807b0306078c140802b098a09e443e8675273e459430f927f25d60d9c3788171030a139c231884104062c1a13cc01903a600ac03d818302e602d40fa84c507a2118c316867115362c2c57e92ed08be4bd211ccb1f153e2c044a68b1083c701ec00c845f1e25060e327807a822b08fc12681d480f701ec59486d300f700640e9802b00f647240d18d9a80f701ec00c81d32d0600ac08a914f01de069208ac1150032074c01581e30306366a08ac07b0032074cb41802b022a06968a88ae0822b006408a914f06050456261811500f6006435c81d32d0600ac6cd91f1034a09948a88a9915ca2b5c56989f5074241fc7f38f37209a036432e8cf4834b00642618183a27247c203dc01903a600ac0d2817300f6493c9428d9a82e70a0405a81d3265e472402680f1817a435a03dc1a50032074c05a802b03ea078c6e3845f2d260a041b389b91466060c0b9807b056a03c401641e3822a00640e996830056078c94286570bfe08e45728ad715a60e847f3928f080108e649a931f21fa1ca42838185163106960d281e283eb0a0402680bd28be435c2d741e38056367c00c41a58c8e19042618281022a00640e99683005647c411f8265231206940f193810e7a1c6c15a827883c7118c25e87c903c62b9456b8ad329e62b620f1c9350ce21be20d2c6470c820a0433586d10d9617943ca8f5c822b00640e9802b23e6366a070c45f12f102d611e92be80f7078c987402b8056006407081d280574bbc08a807b0c9e192401580b50e2253fc4ea869a816b187c8bc94ff143202d2015c02b00324bbc08a861f00f633940d294ff0e2219240ea82650c3e09fc27d9110834b00ac00c81a508c6074cb41899b047206140fa4239a5a20b447fb85071fd107d659d839d168d069608a801924824bbc30f890f00f607d467286490e3e075413294850022074cb418935030a4b1c0d2407b8032045430f8ce503aa099492092ef121e07d4a4280750036074cb41830f2d2648c403d82b51c320c648a8931880f704540fa830f00f6187c015801924824bbc487923119ca0754132948503a65a0c11c919f13350c3e00c81150c3e339413f8647061e1abc51a952105750c3e3698019022a187c67281d504ca4904977890f03ea521403a801b03a600ac18782b51c324c64b41893522a22d6c18a8463124619c45e883ab0a8d0c3e0fa84bd0032045430f8ce503aa099492092ef121e52140e99683005602d4187919f08c61f2487f8b58861f24d40c2836706fa43f42818729128a51fc2a341f58032045430f8ce503aa08f40e99625261e07d432494ff0e22187c13f918104f3060461c41f5822a4c3c00c861f24824bbc48781f51322045430f81f500f6006492092ef121e48c4987962519ca075411e827f03a65a0c4c4823908be38645b680f1222d08e649a90fd0e5206920fac115261e589400c861f19ca075411e86470472118c0fa42398d5e187c13f86d1218626ac38a932c83eb006492092ef022a187c4878ce503aa08f40e9930f0d5e46044c481f5097a1f243388b5883eb006492092ef022a187c4878ce503aa08f40e9930f0d5e46044c49683005624d425e87c90ce22f441d581a586ce151a08ac01903a65a0c7bd40f18192269a015c01903a600ac070c371095100ae00c826d03aa067c8ec81d32d0658947bd401980321cec07880e1003200ac372952315c21a3c977811516b212a4271827d246a2c9c86592a123a211ac084897709ba136429895a123420d5485f90ff0266064c0fa41158d1e2dcc5708a051d7e41f403e863114a103c600c873b01c2006401586e52a462b841f983f5095248d4235844f01e251bc3c08371034a3bda078c6e5089e11045b98a0501e204549658ee481e3110422780f1075e293208ac63101e329445b0807d04be12c2070c4c3003200ac39d86e52a462b8497784a916b248d423584bd01e21a3c271937d2196038426d84d9047242fc87f40f18f6e0fcc1fa841906e208ec03b4019803200ac078830f022a48d4b418349250e46cc292411581e20c3c00c8279053620ec069811529fe02d4655869a84f300ac13c43498e1e4f4434d430f96520062078c6d3003300ac18792352402481cb418013002a00649438b591dae19c200cc0f10c86006422f812c8033149c1879207005e5a0c900923501e21c7c015938108be022411d940f147e4a3c8398f9f1eee0062187c0f100560d24570928725de3dec97594ff08c6)) (q (ReplayFast.packedGroup 6 0x12ac3a0925301de07dc1f695692bee5a1c6b78fff147628d42478d9e89bf105c25e86d50d9a1b4c025846b06be0f540c18ccd081211ac1c4838b18e2137c25590d515870fb43754183881231bc93186050022060c34e4417878a105a25cc46b039e188425c902e873b419c561839d01ae2db220bc3f50d360fcc1b683f50762012c20b836b080a1b3436987fb08d62a2c4298ffe9b534a0c570485387b21494429852095130ed41fb83ed18de0afc5444d9f9fda07e484f42cf9d0a0b3c7934d9b8ffa43447c44d8b87164a0a6bcd2d5058135beab492c105124b0a60cc5ab0b5a30626a6c793230123fe2c788fe9a87024c94b4d3d85fa0bd404a8d3788060b0268dc46308ca0bf24eec78313b933fe320862908d533f63298c7105ed334e5ef858317a12b3e8758b2295932ae455e8acf0b062b22666c8b314d52f365e685a481d7071c02681c102fa03aa1a2c345250532f685890ad0e4a249265dc51f14b532ae5108a130b062892626d3a7189918ae255862b0ea5214e2d1856510a52e5e2d18b97249931f619c811698ef572c6b74c4793b214e2612c7d3001202122c4c5ef19fe18e22bec57d0b12311a27bc4091849037627b80dc92170b344854ab5a90a2ad2633d34f27050d36192834c831f4d3c0c746eb8cce1baa62ece451e3919be1228cd28c7f175c31f433d8cde0cf24c8c3b3132129961408a649397005c26189ca936b005c26189b492df005c261896e988b006c8664c418e9a4a8a062c1c9018919f6203867c933f09fc4cf4a7f84fe29fa31dc7530c7519463288d4c90b3319c42c499d8ea6267261cc66f1cc930963d78e2c97f71d9467e49aba8b634f22edc5db2af50a0e14189aa8b4f14242d340058bee00125f3cf972b7d2f1673e95ed0f722bda23ac47505f503a652d95a129b22a6c3518c1501d229f25e1d4cd05fa117c29e4bb5917a1bea0f4c1e90b96499a5c6c6a317192aa65658aa922de2aca4ecc243049627625d9d6a916a12ec638e824522552ebe06d8e82975b005c6c780e0974f16145514b9f81b2280a010c5eb0a0e00825ced2831ffd2e162ca84ec86531ff41944b83a2a600625a8d24708d6504469b497b802e11844bd4b4788d6131425c844f10a52d167da887c867b0cf4a8b4b41838602744a9490b8e4e242a59dcfcf1673444c8c04b2d813a024c016499b8f06266a566cacd0b0a31122a3c4a9251a3dea1c8c54707212c667b58f7f1e3e4d947464b1788ca4b240e94b0788ca2c1a55cd58315712c2e57f8f06960f118c17b4aff836e3a1257ec1e70dbe1b848354993836e264a579c4591c312ba68b48f42924b29ec85641e9a6d607a44924a7b9d923fc49b2909492f311644bc42338c4613cc53d823319662ba2578c61115e113ce27989b3203217ac80a491f802e058c08b891e95e317b492c4ae98aae3e224d3c3cb134d1f2e7c48fe50f963fda530d08b1f5e42d475d906e8467422c8478fe904663e921cbc6231ace4e1c56b83970e4a298255fd08b04563fca54dd4d9153655a255ac0171a7e476a052c0a5155b028c0254aa5882e1ee2515caad156a28ac55f920b15492866a3d81cf02e2060450c4ad79f1235447d24aab8a3a2aac2764ac7a4223b0255dc7f300052a767fb9041058e3b3a4fccae9162e2a744fc8aff0d4a096c5784ab9981e1614623491192220d1a555d5990a492a6eb438af0952f062452d499393260212545ccb1250529ee7ef8cb3206d29de7eb930494d74a0cac2491192224c5a530cff32b76422a529d2d31c364382484c5d326ce2422520c03700823a4a330c6611d5528ee7f4908b05aa3b024e9d283137125764ae937c8b03274c2c04661a03619848114925a4ce4dac2e98924947308ac8414a3785560bda51ace951d823af44578ece94670a6c0694a2d8d462e0a514c5a3143d289e7e79180943f3fc485682d51d91286688e932e9423030c71e49f7836e530a4f7c2b922f24a824f5c3631f99277e6d385f9052650dc26749dd8f0a18aa368c4e524ca458c9a6456b8ad61b423b1ce490bee4f22375c7630dd6433a4ecc0cb0d3d26a63928efa89e726cc2fc85ef224d13c627884f292b326a4ae645819f0e1602279c959224613cc89e49d38b0215f42c58ac88ae707a42b949c9a66e2fe24ded2a10571048606c812093534b8436149a7879a012a4cdc78b0f261e5c6404991876a012a4c4c06122b243824bdc40b098a438433484b722d5209e5c28a11174e2ff45fd8827160d253631085e4928f2f445c38a131ae22fba0c3c0ef030e085c4a94945a4663bc42508e888acf41fc2b3907286fb0df4579492f921e2d62496ca0501b22a8a487ca1301ae2af2451d0d9181d0e865ec8bad074230ba424d07f20e63f9c3bf8f36907703dc9ba482d85e600623fbc0c111451f5e32d93028f6b1e7499447739a8a21f4999473da0e63cdc24e907a8de30bec00c46ed975e0e7c5ed43a7874e0eb45cf46d1896e0952365cedd003638f2360ca5316822d3a33acb45073e2ce2092d229165a0492033c0671536035c4fb431f9d463ad418f8e848ce7127c777465d8172362a26dc4db11f1195e79c8323209d187626180172589186e1848f168b5f3ec47cd83231e0d159e75f8f3724a241320f2c1e5109115665138aab14520e9c55c45478496461a2a0c9ff140e0eb44ee44fb9f9e) (q (ReplayFast.packedGroup 6 0x187207dc4bd002e06a40c485250a42165c2ea8409076626442b687830c8206b41b5835f282643b407d80592c651906235936718e22424a9645d5835206240fb80ad09de0dac1af84f30ada1ecc1ea82c3073915b6037910500de0dac30481a903121494a0983ed06be17520d4c36d0ada2644235840900de19041f780ad04e21494290883507661ebc36c92b106be57040d4456d86da01bc3208e9100de19041f7852128ca1ebc07780ad07aa15b41b585d58db24ac42ea934122a11906056827100de0dac1b6912d07f214944298647076e2644320846a8c8f148429285a309b23b4c203940711760f544138cfc8c8303bc29283d90c3b3b6446c45d58db21874372456d852e53e2056c06f002e10141e383c30f6e0ec41b683f507e6012c056829d8d9e191c32085250a42360476c85a30bca175426c8c38834b0a744fe41738ada121a074c92922a102b61b583c30f6e0fcc1f392b12cea03a407792832682069204cc4f301322e1c0b9894681332ee47918cb30132457c795880f247a05a409f80ac904f4d1c06089868ed333f46388a6a8bab19043238bcd0b46310433b45659de23bac24c8e8881d35764b3a87b707621abc797406f80de03a417882eb09e615941728079058619e41cd83c307960d7c1b686230dd20e7438c87250ed22da45ed8a1d18661eac99c85d501ee305c9cf8b908ed31594ae4869a8e83556c7f945658d72159403780e905d60bc416190dd0e821da43ccc36d0c451da638c86e90e4a30ba3a0c56500de03a417582f1058613bc38c85270dd21c942da88c51132152238ccff30ffa422a374d08f0ffa3fda34bc0ef043a254a2b2c06f0796159227bc6930d22466427b45658aca01bc3cc80e88acb572403783cb0d3631bc36686d50ff603a403782eb014e0ecc38e836d14b6149429094130aca2c4c25545658dd615941f685a28c371ff47f2921d1fed10769bb8c82851332a414f954b0e3a2752074c0e906d601bc1e483cb06da0a241fb841d07660f0c1cd80ef0ede1d943b586790c46548c54d8a5b1c8a1a849b78bf9168e477492945718c363ce220ed5c905131a6c074c06f079601bc329801701d21a4434986cd05120dac17b428988d61ebc6b18288873319142dc86e501b632b2144c46b18e2525c64040e980de194c25e86cd0daa11ac63782c307660f2438c80e906d60bdc67e9497082e12ac2978e090ae213c40fe8bf91502107414440e98e3201bc1e483b30ca612f436686d508d603a43fd8c6f0586199c48a82f719fa257420b83992a46080c50d844303fa4f6cab492cd24a6305434b80f90ed24dd49088a8687331e2c1d982c30b4a1ba490481f7075e14ec12592d51a520db4311839916ca286c5fc80db1e711c6603783b30ca612f436686d508d631bc00b836b05ee33f4a4b8075082e1c64255852f0a3a1d04290476993661ff44018f888e83062c0c4903b0b451c66ae3806f0ca60dac67e836d08d6148456183d883fb07f4844444388863b02365d30b09d91a5e14d80d3030e0134182824b227635e234acc31083b160c6144417ac5619a4a438488873b0e647f48fa5181241921ccc7fd1b363fda0fec7fd1fe103a61e1806e816f42c4764897f211101be037846901d201bc3988733016e03a400b806f22ea193c2fe91dd2a960a7c5d682510a9502de32785fd0e3e1a5473e8697283219a4550840701a6368413b841d1b9231a46bb8dab0a0e17dc02e92b5006e02dc42d88610f7622f409c835d286a3662039c801129901be07483cd01d201bc68f870f076e012c039836b151607f2039d5c900df1a6c07487b3002e01bc3488e2080df03a41e383b7009612f436690dd0f6631bc23594c7264250cc45d86cb08ae0e640398011003601bc182926327864a0c584925321da214a1cccc53068d06a63c988b3073206a46f243978c4613cc1af8c8b072e07dc5ce41838392012a0b9c29d175103a60b98b29073a454c074809d012607240e181cb02e6060c3b7920d076a105c101839b0cf232a44bd8741298e0fdc41389f903de419c24e9396873b0db407481830ede188c90683b50ed103a620b83d502e6060c1cd867906da1dbc29280e883071a6c0b9c18302e61a4c34886d30d9a1b5400b87191162072c0e48093013a11848a987410a7e49540e4852522a60ed4712855d04060e7458a48b186da060c38c85250da60ed41018769962a0dac54547198ede05ca1adc5210b2a27ac0a784ec830705cc34986910da61b3436a8417002e012c1ea846b081213dc38c88b10ba6114c3b4874d1556296a0b9c6d303060d6c48e81c906de0ed40c28172923b06140be85a486b7060c1da835b0a4a060c36984bd082e005c1b584df0396070c049809d0e82247492a83f9080e0954508820326c5137e2928173951605ca1adc183076a1b4c25e818306d613cc0d887fb18de1b3436a8417298e137c049809d0e820d6c2d281f707da388c3118b9d16c90d6e0e581b10a420d6c4d58d6f10a6383c0fb823286b72a24769835a9adf148427784f3123e214c0fb8233173b43242ab903090a73d4c2d14741839603341508b4089bf11ac5d996a904ca214c2d2418386da12f436a841707aa1b4c025846b0306137c2928b9d082e12f436a86cd0da6012c23584df0a4a4f6c1af83d503061024637839b0cf24a848f6838b2c56) (ReplayFast.packedGroup 6 0x340c1fb87870d9e17442e98cf90eae14aca914199897e31548a8947b005e130c1fc8b59086219c44208bfb03322d946dd859e88634544a9184310dc90666367859503322552218c53d0a721454944435188622b2a135c52513321a7c53b42698b4614544ce8c9113ba1e2c2b741058be217a485a40a39d9242b48588fad29a24252050c4bf2a51022e29786250dce1c72017c08b02fa00bc126826b289500be050808b014600bc11081d2805f028c1e4808b014200bc07280e704d6130c1109297079a5a42050c4c3005e028405180190abe118c25f808b04d64db40828107262e446411284b5208d0286050802f0116130c9b68105020e09a4231822522321774ae88e9b10fd09a6050947b04d62df4017c0a3011605f425f808b005e09ac0e795fb01ce479c2eb85cf258e2eca0eaca1f2be607f20e0c19d1f71067e13483728117028c0cf808b01a6093413581b103aa5aa41b784631b4237246348d2d0a0e1e3a0cfc0a301165aa4135824d03aa034c08c836f18d236f48088d2c8117028c04540f186a22b72045c19f01e200640e9826b011602d40ea804d0cbe068492081c10c8e318471c878d011e349a0e0c0f11af9067eafe80f189f2118c27c846509f209ac3a380f10382015469c813681e30ed41e6874709f200bc71b83c904d6073c92380f104d6073c0cf9411005e0ae44e940f1865e26340d0826b265e1f3402880f08e8f00bc27c9317025659b42e7876c89f3028c26183c90e8e0f34b4984cd2d220ed425f802f04d61d4c3b6812b27a647acb1284f9038218f412a44f9a822491c60d89310b3e160427c92a903f91db61358a188ea709ac90096832bf11d1e25f83c9005e09ac3a3836d076a2a2c1e6941113711d1e135836f039e2d44a3d85c723fd1c869bc8b6c8daf017404b45659d161592367c76d154919be6ce8b251b9112d609b88411422494a18ec4b5018e0c74843447d816211f2323cd8505f90ef61de920e8c57171c96345e19dfe40948988299227d15be2bc878d0c55122e0638488863b15bc245402f814609ac017817f0c8e039c07292971b2e067418e94110bc24c12017c0a3005d12be35b84aa805f06148bd802e849f450c6ff91270be244920d2c49127c500be0c280a3005e074a094c03727aa12ba04bc4af006e326a017c1850cde00bc094824b2acd00be33780cd063a09ac01781c90386025c1b582a11a7100be0c2866f005e0dac05e80bb0046033418e826b28220a841e2920d10de093c290402f8cde336433780cd063a13bc13581b109860464a0883c906d60a840e79247033a067c1e683c506be4834290886f049e0a0494b802f0d9e0fe41eb8aa5193a3bb43a381a5086a2f34432807b0faa117c9bb84ae8d9f0fbc6d98521170a1492353d40d20fd19be0518647830a57ea320c5f70f89187630e8f631f06126c7bf461d8c3a449424e913e8c3b128424f9120849f322c6e6876d0b2a093a18ec0a30c3a014418e86072ac603ca18ec31d00320c7423182fc8c3b09ac18e896487bb0f745d19512863b061418e448d8bd612322eac7211fea17a47f9458596e22e9c5ac456d99922c2227dcf7f204644fc1a69136890f101489491cf1a1d0e5e1cb8c0a868b1a2488f431d86be0dac1e283c9079a09ac05181cf033e4c5c92389132d5210ec231831d090e0d1225ccc8b1ea657c218ec43904d64c5c923891328225aa40d884c3023212e422c828915c2577cad98327010e0a643e587d085130a2418e44b98876121e13581cf05024a5c05e947a863b553c18e8bc488631614621439798922f845b98c43159629bc218435b8b0a2f7c60e8b7104ba3422056d687015a097c5074349a11a42dc83888af1f610b3e84687fd1fe90a7658f8b090d062c8a119c4d90ea62bda0d4cec9215e42247a0925120a5069675e8e951d763b3a08bca0b034a282207dd20315c102b6b438a6c813302b40c285250a42026423486cf0dae4c5cb5480fb04ca165cb39824e81f702b40c2809908d25aa436b8521076a0f241e681b1097a13bc037801701de0a7482183ef28ca0dac07d892f0ce203a485f893c81f73c5c79c8f07119a3cd204cc0ad030a026407d8783022e068ca669672822f03ec3c48781015a061429280990b2e099472c81f70a420ed41e283c9036212f4277806f26ce2984701836b073a2a2c89694130386024c04e825502a219c41cb81170cde3f3c8ab823302721a9c98e40fb815a061429280990b2e3964290806f04ca0f141e481b1097a005c4e795d9280e1b649588f2509722d04049809d0ce245fc48f836b072d026605681850a4a14841da83c900de03bc04c87850f121ebc76c85a309b20dac07d89bd0ce22c24497906681f706a40e581c3013a03ea0d4cc7112210266056818500de005c04c834923520daca7c40fba5fe3b4c27d409980de03bc05683b5079212f436c92b11d0202645ea801b2b0219c4584892f059e3d0a04cc0ad076a0f2403792b10db23a04a0395d9139e03bc0c285250a420f140d884bd09de0e6c0e58093013a247c07d904306b63c941b5867122a2026458440fb830a14941e292ff191502b625e806f015a03ec329864f08be0f5470c836d07aa102436b86cf0a4a36040d48597260a008c6a4848711b106a6290852507aa102436b86cf01de09c40d49043049e054446c41a981de)))) (q (q (ReplayFast.packedGroup 6 0x3ebc16a8e9481470db40d983b507924c5c05184430daa01bc30182151c4a4b542018c6d021a394210ac2bb201e3cba051c36d03660f241e283cd076a085436a86cd00de116430192351e0a4a0c71284ab043e1dbc1fb83ef1c462b8458490c9153e156c051421f9c4a395c9238c6f0ff6335c6454215a62e01bca9783330cd225e20edc5250dd614820d9c4430daa1b3403786031c4a12ac0d981db07163274797801b1bce33020edc06f08860dac36686d50c06389425581b306da3c141cd928303b60f1c386870b15c22994864834316025a1c2078855147a2bac4fd87e5036e456a0edc36b03b60fcc57080670bad076e1ea8af32b0906ce22186cd0daa01bc3018e2509561c0c1b6836b1e0a0d7c1cd82c307660f2c1e182f7080612f422c841703b60c640fb83f707da1fec636871d219206cc6c8930b0a0a14e41d2843b1b4a289c705805b13260c7a0d9c403053619e42bd821f042a33e4468824b0a721454ab49687081e4b0c428883903650c6678280170bc231b47a98853063117863b7856121d21e5465d41db87660dac17b86cd0daa180c7128403097a105c22c83c307960b0c1af801716b217841fb87fb18da293438e952309de10ec62385151e0a028c0ed84971615076e851909f0e4a076a2f0cb59140a180c00b8aa301b2548c21d931b0dca158453284831572214c8588b190e4a3dfa240cf471e2e3d0c79c872516aa35d2221c06f098a54bc199866912f2044c122845921c21a6c3338ca9053e180c1b6801723660dac1fb876b09023c142218b070adb4a0c2b680a28baf3d1c78b8f4313523c9a1c1c38b057506ce0db81b31d7a3b2c767838317e9156e06f92f31e8e3a14a688f3a895f3c5c74282d51e8504dea3d813702121f8a193c5252bee2c520edd0691fda42f47d44027804e01dc13383f306d60fdc1f6802f07aa076c1af936d28f604243f192b71eb5076e073812b01ca3fe41c490e5250626344b4897312de45bc4b3402780ee00bc01383f507aa0dac1af8ccd00ee00bc01383f507aa0dd404781db06be0dac1c58c032bee56a4292906d162a2fe424d8a3a804f076c1af836b00ee130c193826f0762207c1f3810705724a0c25f80270c462c3c1674027805e130c0138a30864f130c5528077005e0f541fc85d707c612fc666838b095d041e083922083b7076c03b802f07ea0f541ba835f09862bccad482698ab61b920edc07704d2076c137881f0fd20f9ca3d87e283b7130c552836b005e04641ea83f907c20f8c193887d03b6324456485a31fe242bc84e834d1e810c9e01783270f922bcc6489585159228a2193d39f0d6a325a134c07706d6175c13783b1103e11641348487256e36a2134c02f00a256d49e98d3b296a393469c82b9035e4a0c7ff94f904d20c9a2ebcf5310a62b2450f893b15c1076e0288d6a832b014471c402795ca2b545698ae715322b445718adb0f4e1c1c3a281db032a009a2cfc56505aa3c8a2c2c1b71f5d15be99091e28107020c92f8dfa8a57136456444fb8f06417225ccf47093e423a221c4ab0716255203bc36d00ed107645e861a80ef01dc17682e708c60b0c08c845f0c463bb42219377083a416a25ac72518410e5e1fc87730b45095e61a8bfe83ab14549634077876601dc0ea84c306d60bdc27c801b278612d48948ca90f0e525434d91b30cf20b0c1e584bf1c7a4b8c25f826f04ae44a46818f0509f6028c1cb90c909720d6c55392fb156d12e601784c31456303497981ff22d112d60ea807709860dac34d84b905ed075603b84c30d361dac25a912902124db41b59009066646cc1f7808f25ee496c18d92e3004614942c087f503a912d603b84c3096a1a6a27cd5771f960b0225cc76b07660fdc9e98e0a896b0fbc0478cef25ed10c62368f48872f130c1cb437997de4da45c343278986046428f84d915924fd42f0429996f2304c3428c10833300bc26193dd005e130c1bc407787860dac161811900ee1164311871908861ba439287c1010e06dc90887fd1f1101de1b585d5076601dc17b82c3023212e40cc862309f10666099812b04fe00bc08c8051296a35ac2188ceb06a61e1c9638627096a487c0d784830a6e145427d95b32bbe0c9c14c819889f7161465e44b986d60f2c03b82f704fe0ab425c846a89f31c64221901f0ffa0a6484144b9826604ac0178051296a33ac25c81a7096a296a25cd4b5243e00b471c80bd1b9912d64f18d3a8863171c30494d50f0d06667c48ea31fee55647f54135801a3fba03bc36b05ee0b0c1d983cb03323acc15682af04ae04249b6947b097e04d422c8457096a01dc2908525011e022c6014135897e0d7c782827f08d6175425a94f9087610c499290fd263a1c9409a8d7b0f8e16f47f287371d7904d647488e3102223048de81350c7110c6017931b022210c225ac02f0986548c9ed956929b24c9487e931d1a121c942858c16886317947fd802c86332b24051419986d60bdc4ae835f07960ecc78291290586130c08c819907da0fbc3dc843122a22d6c69889550806006c18c95530bb212ac38e93310b462b247f885e1064a3d02218c4c30f7244a408c84bf086234c443e86b712aa100c255805b00360c642ec871d0a4e4cc42d18ac909f619847c58ec8886344a46a2885309722b24b178b58833331548a8895d225200bc261819904ce) (q (ReplayFast.packedGroup 6 0x91e276801d0b9a115c2b6407383160294039837104670db4375407387ee34ec261829f0316029403984090466495ca198409005e0f7c3ef423387ee130c20493d31952102c160818b014a539c93e407380e60fdc69d876f09860a7c21d94b506664b8c6958e9f0a3e14cc675420b80ee0bf2039d5c903161dbc03980a50a4a00641b882f680e7062c03980a508d501ce13f84c3053e062c3b5876500e5062e3b580a50466082c3b784c3053e4774123807703160a22123c24708be118c6b28aaa84170294691820a84671dbc05282330f2e0ac432a93d106d635a41b68463064d0ac611980cd09862ca415882ed06da118c15042b189862ca40c580a505130ac4179423387ea082c32a838b005e1ac4261829f0bfa57442ee84bf0ede0a248ee820b014a195403b83f71952552c1c58233072e41ec1ad8350872f062c10580a50caa01dc1fb802f2aea0e2c06686791546156455b840f109e2084196828505e508ce1198e5c871717f40c584c32ba22004105865507ee552c678862d0cf200bc38d83b92aea56345c986a52b86235a158c37108c605e2144c18b0416029403b802f05e60dc415b8a7484170294261855f0031062e261829f0bfa09fc30f85e50cd2240c14d80d31b1e12ac3b784c307ea0fdc1f7839704161c4438d838b251a0b8c158837303162eac2318aaa841717f430f8a6504fe1794052820b0caa1cc400c420ba52619a414d80d304fe17f401784c302324a3414482c305ce0dcc804818b09f2525400d93d31266033c9298a5704150e5e30f85fd06ce0a0c380407380ea0a6c0698403014a02841cb86eb00e625dc38d82c08feb06dc29a47e9805e0e2c2e6838307aa4f4c8e743338cd20cca0a2c03b059205121c6c27f02ae0e344a0802c8fc70afc2e9805287071e2c3c1840307051d3e36f874e830f092c0c38953008a4c5a3efc3f507a91f2e33389c68f8b46745da88608f73558c71b478f8a2622d23c3c5ff2cd91dce2fc803505a246f23b6cdfb289215142654757858a49e2206c5ef05aa103469246e3837a021a094c6e302511d4e0db8cb48e93258c92146359a2233d440485bb0c691c6601785e08b4313142d0848882df12cc235416d82da4cd20aec16f02b91bce02e82c706850e6617683988dd3005c00a801d1a9249521ced5f707391ad693b87490ee119f645484368b9f233c79e4577a0fe3cdc37990728a7b0bd402545219a4601da0a5c14b19d5137e01d80351d091146161804b09510be63db92b083b72e7c5a9402b872e0c7c015414f8a7a14e43c1878b0aee1fd203dc04703a100ae015839703b6053c26285cb0bfa1814301873b0eca1dac03d84df14a501ee262840b08c21144227801900f60be226fc1db00560e5c0a784c50d6a102c2fe873b13aa1dbc30283ef09be438472e84610116006415582f889bf12cc58141db8056076c34d441d9c661cb4a5841db8bce17f4302860303b60e5c077876f0eb21cec1f793550dd6080c9c88c2f16ea4834292903100960d9c22a84350586107443043978bfa181405286eb00560e5c34d448196922f4406f8ab687bf01dc51982f6872f029401586030c0a17f48d9836d08d60e5c1ef8077292e0bda1efc36d0a4a0fd401783d50812080c6958d8b16290e5e1db83cb09bd0d565668c0c83fb0fdc34d407b855601ea0edc3f7029f1a6c015c6030bfa130c34987470e76053c0ed83f3031205f425e9523272207f450e8c3717fa2f6c0158c1683fb089410141db829e17f430287470d261b3426186b90c06076c0fe83550b4a080a1aac0ef06aa094c24084551e710d5639d939116d107f625e81850dd6012c16184ef0e7617241b383f9272231340fe8517134a0e5cb18933283b7130c07785fd0c0a1d1c375814f008e1cec34986d50c061064a8683670476012c161846103b613bc1aa85170a721b9439d93910dd21c6457e86450b72184406d8f3a86ab13bc2fe86050dd6012c161873b0c064e4462681fc83b717f439d85cf2846563c85d414f8c061d4c29085fd0c0a1d1c375873b0d261b5436685cb0b8e0dcc0a7946707be0d540ed84ab0e360e3c98282f507f2543402543dfa25a0dcc292852128ca53a41f683df1db23bdc33e47538bfa1d1c39d86030ea6188c61747538bfa4e443a3c4c3063d1bae17e80188133130c04c411b9fca046c8194317862e4542367d07b1f463cdc839906311e242020ddc22303751ade07b897c8cc3087c36c465f823e1782317c6a30fbd186e08f80188bc3012c00c408d805e023402545d7880a10244824585a1e2526c8034273949629141398a428ab72f441308a7484173f9c79b904d1dda082a29dc51306fd110e1d68b4e882f464c29d8d4d29290fee1788182874b0b940c14155a4ca499c0aa81d087330b8c17784b0868700d41fd431f863e087e10f80d3053601bc2328399271203bc0c4834306d62c1a1ccc21f049a1e5c03784590a7a1194069829b073248d462e92831b7a31a46968adf0c261cdc2f785450c5d0e6610f824d0f2e01bc22c853d07920f2c1cc4343ad520cda10fc21f063f118c03743198d9a43a210fc0a308ca01ba051c01706da028c07783051a9201bc22c952f2712180c120805112ea45fc05c84bb098a1b54a0983f71c4a3fe428f87fb095615dc29984ec842b161476541b3a0de3af416a8fe4821b) (ReplayFast.packedGroup 6 0x221c40888e108e60a4a0a3c44d0b7a4552000c679028e0a140009325213e124424c80011ec6051c2fa827b1e1e119422c8e8f1eda017c299836d1ea909ee142846508b23a3c7b681b700be12bc1a141918d72129a000d09f09220004845414b807e24dca228c25101d0206294827c800342d4232827b0a16051c01f86790322052c22c84d50a6a236c407880d247a1f4c45e80010df61c7c394854f023202040db85428103324c0138ee480031d640008ef90a2a089c2d240018a16236c407923d036e00043e9803f01020464a09454fa826064229ac27b08b21354285819102961a1ca0984c3005e08548538515150513560a3827d0a52425a239c6892bc109f628585f502821b7c41784d511b6221c34488e10e7109ee0c88faf029701440a54191a13e12548564147a13e124424a81472242408c71b846509de3bf48a0923506e20d941b585f10f72047c7ee90e7220e00cc0db81910e525ad20c8c13f0dc24a9a0a3d09f0922051c845416983ee03ba0a3c14708ca3b2a0a3d09f0922126441a8051028e052e28d80f70446052c0c8818c828f427c2488499106a05a47c8814706ca3ef20a3c4591faa017c6798fdb0a5238dc277860704fa3ecc2f88d1700a2427c0a3857f194e52947cc888911c221a4223846f017609ec38f94348177534c05d427ba13e196c2f8827b19e63f6c36f842108b23f5471b84ef194e222c2e2860b0a52051ca5288e100a211cc29a84c3005e563434187388a6b345c34b44738c0e09f4121899d18761ca47e282df296d02ee29b9193126614e46d287830f1602ec05e823b0f1233e20b4c5350c0e05a422c901c82d314d430390290a1601e42f381692042145423986e10b824002239c0791d5a40a428588530736017c019865b0842153c39185c1200209ec09f91b1232a1fac91e87bd100a1eec47386170c2a11cc37f84470eb620f22e0cead06be214a2a7c50b0b8213a429396590a9d170628590010dfa04fc2e0485383a61cec20e8a8482d340a428581688a6b124424c883500a24b1c0ea845909de14d48108169203914d622c805103aa00cc429912f226606dc2f885350e520dac87c485380a2075496384ef214e05a60a08033036e14a463d8168906b3c848b08e3708ca33cc964845909de3a3c7bc8f0f1eda3e140a08529294a1fac8ca473989ea57820a6c1b70e71052e0a6814b1a7d0646111819090632aec44d482f901a22f4407803f0dbe22343a74199833200bc2618a4e904f1b4c39d4735932e1cd2346c5f30d191efe01b844883c719541e941738476078a0aec19d02b9031e063817280db01b463e47b5898615623cdc4c3002e0a6c06987af25391e5e15f85d304fe171c59c82b889bb004c62241c78bd21372062c1c70189151e16185468327099c0c94791825621623c4d34f16751d1e07b87b483c7092c0f147398a1217cca6480968e6b1c4444043d387a61cea38cc067154653ac4fa45dd8bfa177432a87190da6552c8ee93db0da6029c22f84c5016a12ea38cc5dd005e19549ed45dd8bba1c0623480188bbb1b4c594855f049a0f3422f8089232116de161804a8b0f099492a45838c06373a2b6c4ef166d15864c8837289d751dc2b185d902a213ac6f18158894f129c26245598056390a1ccc04f0c020e640794533837a0b441a145218a96006228ec04529b913f602f87bf289113e614d80d3290a01b40388998881f1dbc10f851d0a4a130c03787af0da61d941b882f50536100c06985610d9a1e5210fc21f06e21d1c68d421f8da6130c10f86930d221ebc36984c3002e1b3423282fb081e1dbc28f440f8536034c3ca85e50eca100a205c4c3050d05fe0bf968a87bf339c27e8db08773091411e8228872f4a7c1c94307a92a384a0a7c02d10521a7c6c3814e852f29645488a6922de29320fac49b03e909462e3829723d9069607b882e832300bc07740f783220694017932301ee368469983711a5a0db45cd8306834b03dc1b88d2d032220c4a2f8da1138639a46e481171b8636ac28381a483bf0bc4025419181ee36840c883711a5a37246da850d06fe123c0ef8daa83230b0c07b8cc301a61e443c484090f2e045c93e836f0ee21ce46e48d991b6a370c6ce83770eba1ca45dd4117858635a40c1858681ef045c01780f702fa045e08b8409080a012c231943307aa006207bc0f70f360944b308978822f119408b846301a60a6c1b782f6822f1194069829b08c60bea07bc4c30f361e241cb86d901ee0c7c069829b06e20bd207bc79b0f120e5c36c84c3019a49f418f81910f361e2436c86790986034c20384090f2e102c202873529262bec08b8aed160a098c07b8d9d277a0c3a1cbc6d30ca63724b418d2d0986370c2318da11986010c6cc86e101aa51046da438b9fe23d0419290ae86b716f42db82d719c105ae020816b246e10da1a8c3cd0e7611a48e9433780a25372193c263081e21543f2812301f2308c5f7858318390bb65918583161103c68a880f08317118c83984ef08c6117c052811903160ef400c8ebf20ea0b0ca5942c1858600620c5c18b1ac10a268948247848e0a24052818b0e7601cc691820b06e200bc158c2b727222a3a144c719048f01cc052802b0a4200bc0c5833706d6130c052829f19521dac039876f0d3219a440084bf25c60fdc1b68f050a3e091c387871b0fbd))) (q (ReplayFast.packedGroup 6 0xa86015869c8523034c3fb8f3284f7034c132894e847f46ac0e9421d8342003a109c0d30e0a100c17d41ef8ee21d3435a418783de427c00090b3047e422ca99848f01a642b405584f9058603bc10e821300de12a42289679030e244c3cb423f83de00048598465095208ae0698465014507be7f981ef211608ac8598465047e09ec50f84a1066e3d0a13dc459212e09f48538081216908fe7f981ef211611947658035045642cc22c90971f5e224411f90ad04fa429c25384f520de09ec653423f83de422c02a822b21661284a6e8f428457034c0f7908b08ca08aa0f7c2c303de42cc148804b0a3a3d0c85a849d215a08fc1508fae847f034c33481bf038a1cfc11f42a1809606c47f980430a260a8406487412b750a8633496971c82155426b90a68523034c0f790b30457028c25441ef936602ac161849f09363d0c85684f9017e270c2228faf0ac6429c0f789f71d9507be05f804b276206c40fb898e8157034c16181e7009600bc14880ab05920e9c859822b08ca4e5c24f849b20ce07bc3a4906084570b2c16483a705223fccad982a104564e5c2848d5085930b2c15082910586079c02580ab005e06c4166906706ee08ac9cb84f3063e00e421a885f1196218444b82c922a2337c24f8d5507bf18c42a9437785420a440f3850908ca4e5a166c0d303ce0114161804b005e0a442e080aa859340b41648fe28597034c14881e705960114161804b015600bc0b180ec8597034c14882c303ce012c05582a10596142c01781630362419c01c82cd06ee0d7c837898b23810dde14882cd1fe6419c16181e700960a84165850b036242cc1ef8376859b0a84148906700720b0c0f3804b0596142c0d887250bd60e9c66f83df059a3f94a1a813f28ad0f7e148835f01550e9e14882c303ce012c05583a3805e0c7a1bbcea120dd0b36164832518e50b2e1488ff71a2a42d2150c1e705860a440558183244a3eba003c0071f5d0a46161923506d60dc41b282538586079c02581b1190e0e8a003c0071f6509360698952847f15ac71e422b88ca079e941822b03ce0b5c165903c84574a0c7588ecb059a079e1b584e283b752548c9929e839b14347d9414580561a620a0c25303b62a8a08bc117074e2a0208bc6ed150904562fa952a81ef1abca0d40d3822a36741b58dc91a5a03dc67385f9022a367420484050a16034c6de8117126e203c406882f247a22f46d894671b3204fca1a9445232a1c7c0d88c6905e20f5208bc11708ce35a2069cd2d01ee339c2fc803f01a60b24148880d105e22f46d887c728ce366207bcdc91a5a03dc0a08dbd195a00ec4d480d28283118c08b4115822e0e6c0a08dbd03ce051408a81cd19cd045608b81411b7a119c63481e71b920e6c069840906d204546cc8729037a0ddc53141cd9b921ca40a08dbd03ce057c204824d022e119c11f839b039a31a40da80d314c60ddc1b28d9883cf0e6ca1d414581a60a6c23382f3022a175a0a0c62d028236640a28ce728ce36c406982cd0c26372439386df09fe079a0a2c39b01a60a6c204840501ee0da417a8c5d0eb5050606982a91b91045e0698da1022e05046ce8145198632b46cc80f719ce1c8c6e441459b9205146d0803d0282367408b85ed01a60aa44858d99118a519c1b4886307be10d20a2cda1007a033408b80d3028236741668d2d18ba342c40488c122cd05061b58dc9028231746568d2d022e034c39281448283033437e4117822e36f46d08ce7008205041158cad19860a84a2f8d9906d635dc6e48d6d1bb236742fb851328b22954634422b9b42033496d86d30455050608b8ce70cde03342e78da1080e1014a338db11a6637240a085f7233a218445e816b28d657822e7cce71b42173c6968c5d0c1635422e7c5cf1b4119be6d08cc30542173e1b5866e892717cc19185cf1aa9045e6de80f7195a1d8c6e186d3022e08ae6d0849d092636d46d5876f1231045e07b8da106e234b408b8c5d04551d8e6d083711a5a045c07b877f19591d6ea21830e8e47144c41946fd81ee0a82320c033132518563d591ee8bb31b843b1400b80160592275c499235d09ae04c84c482a3087405f856328ee13ac0a885d904d5135e0a084d68c1714246d040a9814a02a22f3c6411c91020e02f80828b8b2ab43a445c18e9203b22bfc2eb0095153e1c48d0e8a872d8cb018b3486574da43bc832a866b1a9419a45358a6a029430d453595660f1c5de84c3179600bc5348259177e342425f8bc08a67118400c44d58ba6531415f40078a663e942e485e70a0e001c3028fb109aa239c43192b51c9210bc9578e951ace126c7d48fad28ee11847d5800d1f4d135600387250a663e9428385e709a9001e39285331f4a141c7c48b7f10ba23044db8f95000e07e474a45338c0e3ecc3928f8908b211947d38e950323184439b4007800e3e24021842d0c462dfc4328811295e3e8c1728532800f10b42f580a50e4a188c2308fa709aa18442f588e111ce238c3de8863118239243198191000d14ce216804b0c5a00bc7c4804316fe219440894af1f4601bc7d88faf0a6611947d245339f122dfc43288110a66468c783453396fe012c0218865102252bc7d181cb038600bc673804512a51356a1a83651f41129e1b38fae88e7116484b444d8be220bc736427da69214549638013002a3c2a13dc5f5111e) (q (ReplayFast.packedGroup 6 0x140c42d92cf0f7a0c3431988291a0e36346864829938659a2331cdcb0a0e02c463580370a0611dc96796548c73372c0a881b118d6141c2d59469256918ce71489c31a01054623c8131288205446e5850708c23404b2384691a3105466e5850708f204c400b80450162057c02092cf016611a473a8e5f08ee393c0a88ab488f305146e58cb908f2328402085130166333c281846918ad140e28985ab2ca24ad223bc47710e653ba23cc14506e232940a28dcb08f2315c95a886510221dcc1b68cb688f305146e580430a0e02cc2348cce848316b42d594f0845f16b42d5822f10da09044298e3a848316ac39294790a925924717422f8b56222c44b964d0a921c9472f4145828a02c46e5822f1c3e116423184651c7e39d464c94790bd61c943de88bf1bf60b0c16a92351aad08be0a28dcb0b5a16ac12084791b46118c2328e3b192a017c223886d10d6222c44b88751bea393c2a8822f09de13d4281966d1cbe4d24735422f88c6593472f827d045e128473545518b563464b37964488f3116422f8e1c8483051412084591b4509066e581450e4a16b42d582411c1a11e42a4889310ce221c6fa964d1c5238bc13e822f094238d223ccdcb09ea140c7178e3504fa33cc7148d4109320c945ac42418e4a17c42d685ab28f21844438886d10d61ef4408889710ea22fc2a485511bea18e4277850b09ea140c0d882c3048211940528cfb1c2e083e107927284830b0c316846b246a468c6a38d4f04fa352a11ac3251a4905166e5803d08fe372c2838235028a00f40588dcb1c92216c3de822f093e39d471f8469061a3262117c5ab048212fc25e822f180213645fc42418b5a16a42d58beb17da13645f44235828a372c2fb8479007a02c42d685a908be12d4724824110c239d472788ab093e164425982351cd512d62838dca8483372c01e80b2846b158c5f641459b9600f496780b11cc620a442d87bd028a38bc22f847f1cbd0516a3c830d1cbe11a464440b1848232bc0588669028a16b42618235097a2fbc06d8a168163372c05888350bee11e46d6447f8a0e02ca058c6030482372c2d6845908c602c441e866906661ae436a84bd1b7e272c6ae84b48163118c22c86030b5a16a42d58633197e38ec058872510b21524449889510ce238c331847f1b1216fc72b875909192166277850b29763402319c4650b5a16ac319947910a7111c02f8c948c6721b443587bd112e21d445f86631b7e18442f586030b561c942a4863309de142c35c94bb1c86338a41ec5ab1c9e38a4392947910da225c2a484ef0a1652ec68348358b5a16ac015883508d2117c63c8e0d00be111c43588750da6390c8ee8d830cc6384241ac2411972372c70e8725106a01bc39d8b751446036c60648358b5a130c25f869b18323d7c610482f8d9a552a059c5ab01651f9e393877d8bee392491c885d0b7a45b23bbce49236a51e2059c0b31c9115ce4568592848315cc64684bf048115ce12085730d3616646d182411b9615cc34d802f0b5a16a425f8073183a3054a5c85132ad633a22ccc073271109062b9869b01de08bca5c85990482537428e91dd1b6e368c026804f18d636fc91787768ae715cc6e5477783f234ba2b9c4c301de16b42d49413044236dc6748511097a323460c8c1d182a13642b942358b5a12f45af422f8efa16a411782350eee301c5b88a210fce310a414c5f31bc10c362d685ab061911de2488476900b40fc24f8f26900311a405547f7813a024c88c894a8fc7012c1cd80188fb71d7428184ce8f77118c424479da00a127c80544e598b213923cac0110036350a3c4c03f231e0a4a04dc2632c01024601780170136024413d407b8346099413d807b23e10b3632a82cc8ef3451c235476382fa5a2a3adc0ef02822724b5342c98c5a0b223a4c19326d91d0601784c329b2548c34393da8e7f0b0c300c7fd20e50d061bb874d0b810cee08482ab2a2a0ecc0c78cf10682319c052860106751c86390952284bb3df47ec8fb284b72a8c12e825b13fd19fe66280350cfd171617b895d05f9034e06985c48a9f034c2a7415181a60542388c0d312c102ee06980ba80a7034c029470581a61f8a0a7c0d3029d0e36069838c8417034c10546fd81a61cfa0ddc0d303751bb606987f68b43034c2d0431981a60c62051c0d3014501de0698076826f034c09b40eb81a603aa013c0d3004d157e069855e8c8f034c323469781a61a5a35ac0d3133105ce0698172856b034c15a420f81a6083a337c0d31ce5055e06981568cdb034c8cb419381a6064a310c0d30cd9182e0698c1a8baf034c7fc43eb81a60faa2e7c0d316ad17060698f248b67034c4ea45b181a634aa062c0d3018915ae0698c028a97034c69c452181a633aa1dfc0d3077d0d4e069835289ff034c4dd44f981a6267a271c0d31051135e069862082c7034c0b144c181a62002255c0d30fb5129e069879c88e3034c3ca444581a645c221dc0d30e09056606981588813034c2d9440781a616c2202c0d323a90f06069854a874f034c260437781a612aa12ac0d304a90d5e052928a8523119400c41cd81a608348e282171051060628781cc801f0f4494d8357005e4c541bb83a708e235b403581a107821c4400b9531001e4c4486094ff030207141488a26874f0f0439d437783c60f0400c42cd81a61482165c43b00b1) (ReplayFast.packedGroup 6 0x4a020e6cb4902f62cc20a7c64f028f053c88240eb8f52026a037c4c301de116426181cd01d6076c0a382c303ee01bca09835f045d051e2a4846108be116425e81cd09860c140ed80eb03d21da422983f300de0fdc0fb83d5035a0fb40f38dfd12ba083451d9413028e147419c952327b624ec24d8348841b09ac7ff41e783ce02647ff41e98a92118422f845901d6073426183b5079259cc8ac81e70a3a26e20edc36b039b03ac25e845908be11842618017096233fc950929f039a004c05c80bd017e4b540ed94950a62468434b86eb0a4a37741288bc6839b118422f84c301da4fec00c40eb897a117c23084c3002e03ac25881e9039a4ca20f4d29f06e202e405e92d505fa2c9a075c45908be15242a684c300de0dc43048099042e08342718223002e03ac0e68363017a02fc253855103d2296c30484530db21e0427d867683d314c40f445518986005c6f285311b25153626180eb013255aa2a4c14f08be441229dc40f0ff514761b68a5e8a07146c3b84343836e0d0a25ac1b7247d0c8685b832120b112ae01a8aae892b41cc7f390810a763e8a247cb450ce111fe6f6896a88f3141c87e40dd9d7e41e47d180dd20e911de23186ea885f100c8f64409871e189c15f801d095508de197898d222500a60148236874f00a445b435b84424542186cfb10a1e42ba13ac2751bde3fa213ac043007e3e92048c26504523644122809124f509062ac92d2845f0ef41ce41bb939a37420d2c1a104f50646a7382f682eb1c943be4169a7222d720a8c6112071053e26186d3063e1cea0a3c5d707f1051601781a481a7034c9c64131925a2d62059c0db154502c62f684348053372c0a280b3005202c465081311c6e118c2328ca5199e315c662880f1132142c7304131828a00a40588ca10166372c2778459197e591c0ba8ccf08ce315a058c029028a02c466380b308c602cc6e5845908ca05a2058c0b30a3205140148131194a02c42328c56826338dc05940b1828a00a40598463199e0b540a280290166118c6678dcb016233442f884590e4a32fc6fd9177061900a60598dcb08c600a409884ef08ca38dc22c965b2cde1c942858cdb03223402098c0290166118c6e5813108ca38dc22c814f028e3254b238c7e829f3464b238d00828f05d40db8e3b1a82053cb2e8cc4826302cc0a38515037604c405984591b96398444a88e3113620446628725112e230cb2380b11c6a38fc6a088c906d60d6c6fb41319b9602cc0a385150376591c39281510162372c2d48c7f1c6a38fc098875d081238a455a86fb03ee15cc47341bb805202cc2318d1908b238ec0ba8465192905d62d581b704ea0c320a3c14700f202cc2318dcb08b208ba0a3c0b3028e119464441478166372cb26888711c211940a3414f8b561c942a641479b961b7c01480b308c632546bd8c5a805300a42778146805352fc099812b074e00bc059805100524b1cab581bb097e1724072820d183212240a7414782ea52fc0598dcb0b5a398444987bd110e59340a38519048105d605984631b7d05a626384f5045d054622c80b2828f02cc23284630b56322472f944908b238ba059cdcb02a202ccb2f84b5016702cc23c81510162372c0a385f7006e15440b48371085e11dc2a481751ca6123c21b847f10ca20443b9447782a2051c05980370aa211e40b4804d016239bc23b94dd1c9511fe6e580b10a920db4703416982a2051c05980371b96140c0b4442f8162372c6a785491aad05a60588dcb1a26152468e414788f205440a280b11b9616a465c8e1f1c2e1d740a388a702d1051e0a28cb91b9602c470f81511c2e1d7423c85a9028e05a60b48592828f372c0588e1f02a2385c2048e11028a32e423c88ad11ce051c0bac221137d051e6e587bd0162387c0a88e170812384405985ad19f6051c70684b30a4a30520a3c5ad0b56017c0a340b388f205440a280b11b9602cc65c8e1f1c2e31e40ba84090a3a3842204c4952c8105d605981510cc502ce6e585070b2211e400b8151016202cc7378c8f085e344c1b88d4f008611dc72580bf137e083410b8175081110be0a88dcb0082118471a877708d239aa059c0b11b9602cc0208549193218cc6e5804108fd02ce0588dcb085e347464c83711aae010c059863388d239d2217cdcb0bee126c21745919b9617dc0a8814501623344665849b0a1a10be2c888ab10c210ba23cc4790c6605140528c5688f311e40a8863919f619f40588e1f1b96054470b875d0be21bfc473889910520db46f848298b561ca40de854c8dff1bfc37d86e10e52374a33ec1510c72198eb2f8dca8c73198c31c45498bee1522331cdcb0a0e00dc6e592b50166216c43087bd11560c343318e3508be39aa331c49b0b2118e60588dc48c6704c463545519b9617dc0a280b119a2332c2a4c49b0cfa164223cc15f02a216b4afb8525048312fc60a41519b46054423c8dcb0c6600bc3318241009a088c99192e5190a391c01b92ce848300bc3318dcb0a92090464285031a0d152601b804118b509062618dcb0a0e16ac05992cf1c92218444b85490e52090428185511a1a33dca3b80770c4118ce0a884790c72198c3198c851386090662d8dcb0a0e01040598c950b561e3c967885b10c232243de88970ac651dc2a491fd0e5212cc63a8c7f0482318c17384bd0c4118ce6e58037256a))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc1b594dd029e19641b8835d02d6089c98584f109da148c1d0416b83ee41cc83b907f1f46418c1f88491027e3ddc0b5466387ee053c02784c3002e1b5493e8c6f0ff6245418280ed098245fc05c866304ca11140d2871c8cc749f4161836b0cb20e641b8835920e641f47d180411eee42049c8877c8cc3422c7d2908f206e20cc8324659a46a0b0c1b584c306e21962181c4c306e20c0c91a836b0586196622c84650f7203bc71b835903ee13bc7d190751d7e190602f86408607013c26186ad0f1a1e141cc8303029e5374a09930b04360dc4a0995f706d610649c8852516d230ac60b8bdb143a1dd45fe432186423fda2acc5591ca910263c184088a9f0dac39d4493893e124a121c2430a9d12761b5849c8957010c255422f86d608ba0b9c6e702e50e76776839c89bb174c5cb40a1814a0282012c02509b9194601987f489fb107c27e45ed8bda46ea20bc4170a71121e13784868ab3156432845138a261f1218ec5cf063913ce279928106fa3e8c83994c320f118fe4a18f368c7300bc03b83d48c6b02cc50380df13e518ce14c8b5c80d301a497d46278e1e452a302c6050c4d18a623182368c4f158411b46058ca608de2328237272218140e986288c0b11941b8823727220bf42548b0c85db1974262423788c61cea115c2372b81087e45189c8819f14a417640a388c6119414184c3019e028c00c40cf8c4e0a0c35c89b508b2118c2328603045639543788e3700ae14ec10f83332ac61814067863301761912319cc470c89033e23282830456395471b95630c4e118c06793910c530adc53c422b8506130c231822a8c4f0a0c261846308ca028c39d45c586d61712312caad01dd18166378a648ad317b42b4449d852a012400c41fd898607f20a9c4c302a510869e28bbe87270e4c6d38ea900623c6a203c6fd23550ece1d98f610076404a1d9c0431aa5005635786ab0d5a4c24ac04011802a00441e483b3035d04be5848a7507522f42046c01b002204bc04694bd080d05260578f371be6052483d83711f4607fc210828320e6127434d83f7157910866f9814906e23e8c05786d320fa42041b290630d9e2784152c4651d7d02be79b8df30ede358483e8149209a18141b880af0d3a3e8c32c8669007241dc210860506e23e8c84085eb06ca418c3e389e111c23afc152881d2069154632985508c3f4d3c0098e0124a9186e3d487a7169518260068f3a805303d401446018f461a0c47f449b89363b322ffc5f50c6917e62fc92b481171e4c04584ba829706dc285814a8bfb42fca4545f990ca1f543df45dd81621c9463245cd814a2e92278c4ef2bee49dc27845698ad24e2c05840b381b202ca2dec02f0d6116b64a48ab68b5701bc235415b803a1afc7f3846302b6007439f96248b3317d487a415b89de16ac2cc85ad02b6451c7e045ad803a1afc1b94599803a1afc7d185ff0b3116ae277801d2c4a0b0c35f80150f760dcc0ad92a51f81166674c815b06e50d5e2318599058645f42d683570b5516668be85990bc116b6171822e85d30ba402545ab9fce3ddc3004357a2fa16642d58357003116ae171917d05863f9c23190730ffa141c8404599a2fa187c0d88ce505860b8c1748ebf1fce420401a85f9237a203c3e98863256a41cc22d84cb20e916460218a40807f010401f94aa894721e4251455b8f5a410a2a5cb2b1665135e21780aa85db1d74602422381ca43942eb41e785da2c720a9c02b105e088c141869b02a6135c01586990cd246cc92981e689af117c0528019097e04cc1fb86f10dd611d4a4a804f035a152a0f3c4bf0d360fd41fb802f0cf22af42ad8c0b17a24b6451692fa82a7029434d815300e7091c039912882a746cc14180a508d600ac34c86690d3600bc2ee815307ee55ac9294153814a0a0c235869b2366135c00c8655005620bc14f8ca902a6079a26bc69b005e0dc40bc95f7056e2a02141c28308c611de1b582898e7611942c8428385061a6ca97846508c600ac8d9831f0b660db403b8289258e00442e692830a0a2c52144c46505060c7c34d859905110a0e232847682a70fbc2d9876b06e60a0c92b94650e3a054c29c443b8876135c23545a98e76164e234861a8b23006437583712d160ac22c1c2b7151d15ce2fe96aa8ac3119c00c400b8fb248f40ff84a10015156632785518f664ac435784c30f661984413454dad0a35521a7d445101e00241a7454985aa19fa143c2870d350cce199821f0b05109e213967a8a3b513409b44fb88be46b227ccaf30dc9115e161864f0c7e4ac415d80aa872700f401b80431cfd0e3e16183d100960f1c00c40758c5201d427c436184c6097c523435989f64af43f184fb0a920e6c28e839305fa0d8417e809f05ea130c00b838f1102115c1ac802314b6062468d9304871f0e3c22bca970ac10e4e3f18549073614742a68365234215441708393274a1c54232930514b50e5e8d084570c4a0e5a2a8cdeb151d15361cd851d0a9206241b491a114b515261cd81010a3a1ac2298d4cd0dc914761cd873b09f7194c3f1445398ee45221ddcb8b18264a648fc8ed486932b246378bc6867342348b9908484a33fdc76786f3208108be6b6801884471ed497b421784da06841dd414b8bd60b540a5420d8e4a00fc49b8d05101a16f445e8d7a83d31e5c05541e780ee0bca0edc4ef0c16) (q (ReplayFast.packedGroup 6 0x56cc5b944d99fda0b5476244238846548a05dc539017651ea264c02f098629345368a8d1a1229f2263c52b03b112765e98b8917e23044130881a892b1eac30d8b4c88f7167c147c001051d114e130862e888b3b340db8fb0887f3afc8398c9f20fd09567e7917f04a910f617e8b2082f7563446b817b1725108e044928687ff151c3dd43f194b60f244dc43a3814a01da1c2c1e1256d0df6017819914e90d467bb907320fa2bc483a409182fa02421a7c7270f810d2e03e8ad8867f1e7478c41e58d4a079219cc6411f450cb60db8fa2863f098c5024303a9ba087a165d57f1f110b2698e81b70bc5048e05685b91726235cad38f67024500fe01f8f8e824f00bc2618ab10d0e049a153c5fb0b310a7eaea849484ef1f0c5fc426b8c321ff212ec61326b508ae053822a84af05f4b394253843e47ac42040c18182032425d42519e1a0fe2123c0ab1641000e3f98509000509062878002845705f444242298bea06dc1a7864a843f13240fa833884035a646ed94211fa107ce0f98463097a193c369836b0ca6130c1b6826b0c46080410f80ef2826016210fc62316ca03a45fc42018fbe0f541f9875a83e7118c25e845f0c9e130c1da8e1904d6296a0f4c4fb07a90786039831e82a74fbc39d8b2080e7054c03983f5194501ce65180a500e6328c0fe80a500ee0dac0f0802f0b6207a41ea87e90e36274a0f4c4c3053e328c2d881fd06da1dbc3b280a500ee0dac0f0870f00561a643348cdd269a09742c08a1f162907860a984c3014a01dc2af41dd8d4a4bea0edc4670e75076697c821e83af2a4c0ee8a50833f095c0cf41cf96f218ca0cfcb6704ae2dac3418b5280c301841fb806107e601840cf8b23039e2c044fd84bd162203e49ba8ae083a3062402c41cf963e0a744fd81d10ef6073a0e8d6091601073e0e783ed15f1073e58087a513f62c0458f9607109a20fc3528aeb0d422b84364934a833f01841f984c3163e00bc51e8b0104c212fc5888d0915c1018656783f5153e15ec664858b162a01844fd80d901de067c077874d12da073c3a691be839f1a4434987af105e1b4c1bb916516420c7c31f419f95c22c044fd80d9163e1a1c3d592d726be3d14588824115d501861fa802f147a09642618b1f16022b8497e80df0d0e34244288855109e2c4441c87f91042447c17f81cf03b207cc1008af902be0c04575808f00c20a6c0e88b21033e147a0e8c74d0f5a189c3a58b1b08a620dc57a41cf805e28f48c5819f1642091c2ad419f89b2151458d419b858607a20aec15d02ef05f4113805882bb05dc0ae817d00a6074a0bbc15d17b205f4132839b07da0fdc1e483b5079a2ef45f28b0117422f8c3a286f5135a1c1c0bb857b08f623ec57788ed239a0b24397417782fa01620aec3f717ca05dc0178a0f02fa09945a483ed177a0ffc3a2923b07920d7c1e6805900222e845f1857b0b2e2f4438389ad17be036c34481e12756208c48688fd11ea0bfc18084c710960e9c5c0815d277e375c35087a11f9e11b49f88bd682ef05f4132923b07ee2f941f68bbd169205f413287ff17ba00bc5078ba103361c240bb837306960a9c2cb8bdf17a2475c06d86891086211c411883910960bfc18083851bae2e0414d806117ad05deab1828507ee2f941f68bbd169205f413287ff005e283c91a819f0452436c0bb852324f613b402485cb01e5067e2bd859717be2f440f080db0d12208c19682ff060220945c0884b1bae4c1c5eb846d131106761b680268237251474686731dfd03c672a801880a70fcc08d83ed187e09941cc80a7247603c41a8837300a61c142668155815649d2078c8ef04ca0e6408d80a7002201641f68155044e30fc017801700f630fc8c681c103a248ec017801703620dcc1ee84e900a644d42e5843f033e13cc36980f082ab30fc91d870506e5046e0088265073248ec0fb802f002e06c41b5968b03a630fc03d923501e608bc93192950b961cec0aa81db07e60fdc127837d1f462db42ab8003186243dc87790f321ea41143f5868108461b7c13b924480b300bc00b82650732004491d858700b2029c08d9235045e0dac9788365252a57dc1298b1482370164053802f002e09941cc80110b0e0fb491d811b049606740e181a323b60dcc49087050a3e09744008b14823700bc00b801104ca0e641814059805e005c13283990022161c91d931703a64a5c1e480bd0f2e074c1e4802f002e004413283990b0e4a5c05e80bf06be0dac0e7819d2cd659cc1fb81f70362141402c846301562c844dc851f0872046c71287fb0d95046e05585d502361c94190825082373ebc7f9906f2b6648fa02cca3502360e72008c265073248ec0fb809d2ce6073c0e9849d00220164332835f00a24744afb8525162a28d408dca9d03ae046c42291f480b30274b3981d304ca073c008849d2cd64c5c00983992476089c1f682cb00b210f41d183f104860afc26a822b0ba20cfa1f8d3171c620fc21d1c3a303a50fc68a88b6c873300bc00b8794860b28845128df9142d0c0e126858682d702ac4dc414f8d5e1e82076c4c301de0e64331836b009e130ca6e865906e203b41ac836502d503b6261804f01da02e400b830522fe0c0c1cc86630db20dac132814f0ba6172c53f95ad23fd053e02784c3002e0c1407680b9034a09948bf84450732198caec83ed1a92) (ReplayFast.packedGroup 6 0xbc1fb8ca300c2042c07380e5026e029403a807f04ce056c51f8ab1025618f48e283531149056e07280e707ee328c05290e50a4218f4628413789862dcc01783f700ea0df414e81370e6a2d645bd8683088504de36086830ce904ae0528c508217029401783f7194601842618b7307e64db4084810b07da485405d407faac2259a030c15307ee01d413381f700e2029403083ed026e454490c83710b5e19ec0da807f00c604aa03fc1990cae000c7a6406182a601fc030412b82323d5a03fc071014a00bc0ad83ed0442089c92d8c51043e29d2030c0e70256054c03a826703ee01c4052802f0232056c766908d044252d41138fb118a20c348578a75000609040fa806110ca1fb4956956112721f3c97b8223216601fc32382e3207d056e1fb80c682b317dc85b415382a605640ad814882b305640adc3f703fa41fc1be80a51d7e0884196415989862dcc1f98071014a00bc9b68109021601cc5268b4916622d7c5ac8429086243fa0a9c267014a06541fb81530f6a01d405284c302124db483f80e5053a0cec0ac85db19e10566073828104ce0d5c3c882ad02b609520a9c7b50502099c0fb8071014a054c17d81a702123acc156907f20e61e4490f85f31f4604e40ac8fc11fa5069e13380a5032b0fb428e41538f6a01d41fb815320fd01d605282c300320db40ca807500e2526203ac36d005e029403a8a7506d607840cec2c916b1065603a836d032a0fb413380a5026e0e145ac419580e2089cafb8bf880eb0db403a418d814a4a0a03ac2c300ea06340f08071014a130c9b686710c423a6a0c6c075058606541f9818c832b078403a87330e62039403884bf0c92190c1f58227043d063607280e702560784038802f09865a4c1ea9691097e439435a825280eb0b0c1338071014a063409580e701ca02ac03a846a831b0dac0f082c304ce01c4052847b07da496c01383b7031a02ac3e689ee831b0294894415389860a72099c37329d236bc1ee40bb8176033c1308296819f07745c692fa81772d245f28b8122de2ef2041d0b305ae3b32038c0a50232118c039845900e202ec161807727de033c8868ee721f6443c2f584270106440c01980351f46402c28c8e36819f029405d8463041638dc2778071014a0b0c0398119216e42cc766834f0dc502ee91a80bb00e201cc23180a52b8a06740a940bb88c601cc03880bb0e760dacb52839b014a571425f802f09862c7c5848b01164628f42298b10817701c425f807308c602ec39d836b06da033c1c781279fea42dc859820d1f61033e1cd84c3019e2c7c58081671621033e05295c48177029400c80bb164201c40398463014a0dacae240bb80e211640398463014a00bc38f93ef06d6022470c95c52b09022605283f50c7101c626180712bfe031c052846308b2033c03b83f527822bcc044820b0c520bec1fb8e3700ae181c0938483017633cc9c8835520f5033e044802f098609a2044c07108c6130c39d83a32bfd01c623180ab08b201c406780890476118c9eb873b0586029413f82430356092ca3d87490329033e0388af30586116423180cf04de02ac40f8b270576090cb1a40cf95e60b0c0528639003101c6067802f098601c4ae9958c825b0cc45484071819e00bc2618071187a1a1c943407188c64c8406784bf00e600bc038837d23c60e3c2cd9575099101c606384630e760dac99080cf00e212fc039842d014a347c8f1855b0e0615ec2cd851b1d5a0fbc261812d0d0e14d460f8c43159611bc91380df09462282096c4c316e62d7c5b88b430d7a1aec44e40cf858648d4231807108ba00bc53a845900e6029405588911fd63a8c0db8f89019e0634865851927b5033e32291912642146428d8fef019e3fc2063c4c327e901c60d382d5050a0b0c23180a5005e114444880ab00e2031c0998af3025a121c31c4133814a1164761837b02663b1a096c0510256118c05582c315e604b400d819a826701cc23180a5005e296c28c8026818f01c405281a705aa1164761846301560a14448802f08a20b0c25f87c91d8a031c2578051017a04b452d864506f6577428a8ec6825b09fc22c80a515e6501431c881f0705031e08c834c80e3069c0528463050a0b5408c80c702663b14038834d095d01c6231807308b20b0c14281a705aa00bc22880a5112202ac06381331d8a04b432d8ec30c22107c13f85f500a202f40f890e500e252dc34f893f005a17440d9813906361b841eb8d9483e352d4290412d814a04b2099c4bf00e602943e4812dabbe2d62063c46327ae069c16a8285097e01cc052812d0f92577c063412d834e029416a8463050a224422c8ec3001a3b1c05582c32bba3b1428a8499095e04ac09991472336182c2e3812c818f069c05282d508c60a1444884591d8600347638725015600bc22882c3097e1f24063827d25ee29ec25084af0266090c29041a7850a0b0c25f807308c600bc22880ab053613a40d386870d06000423687c903e24f5c97b83831a3e150a0f8c02f08a202940ce41a788c602ac13f8459014a00bc53a821500aa069c9ed86450872146405d41a7814a118c0178a75042a116484b80ab04fe22440399321031a464428c851b214e287c067d1e3019d063602a802f011207c40d581a7049651ec28c8193031913a623184c309d2000460544e9897e01cc23184c30f92))) (q (ReplayFast.packedGroup 6 0x11c40bc86d0814b012c869802b08ca1b3436984c3002e0294348926b0816494c05d91e50b6502ee20583f70d9a023c261801703c202ac27b87190df23cda052c04b0056119436686d3011e130c00b86b918de2f1c05280ab03ce42248568ff11f7e010c05d8fad028a494a052cc6f1cae012c0f080a52625031e06380cf8da6078417a86d50d9a19a4b18934305421d341598d3c818f015c0f085590da60bd4067809f00d60b0c0158465011e130c00b86b924a6039c0638349081e080c5fc40e783c202441fb8b591cae0522067c09f014e0a6c23286d50d9a1b4c26181e1019a102cb3c80ef1a920a846378a2702020d642608d350e36048a063c3b3018d015e0f08019019e028c329860303c20bf40768e370a9e103cab183331cae1a7436a84c100ae3cdc83b8149092e039c83d40578986005c30181e10ca60bf471b840f18de1f2c72b83332ac614ec2a7805701da028c047835901fe07542d18c47133a2ec481d40ffa722313431a8f4081cf0784a4e939101cb0adc52840cf8da6023c23540c7817642b2048c09106b102ee84a8983211102969889180814330fc03d408f8da6078404780a108c20bec22c8c708143118405d408f83c214cc36a86cd011e16cc260846103c215cc34e408f83c21b4c85586d50986005c3c587170e361c4c297918506320a84334866b08c20bf417d837101da105c22c8245047a15e420c8ddf134a0ee2044c9831d2e40e2041d07520fa260c839407f85ea055203bcbe517322edc5128c2315220e7c6b84073879a01cc0ed81d280e7015439d846701fe08e2038c3cd0e76119ca3f81d280c3443c87b84912201016e8398ebf20fe256c826402f863a122a013cec909363b0200fc0370869007600f80a5003a0db400c401d803e029400c801d00e6020c030805b005e0fd4aba80a509860e6c04480270c5a117c70c8076803b01cc00f8061011e01c405287ad00320dac1b683b700fe1d9c2b5843b059a1c2c38794c7014200742b680c7031a2c52063c55b2b3501fe00f80a500c200641b6807300e24a2429295f7138201fa05dc1e10031020e00f80a5003200bc03080a506da020c044802708be3dba041c36d06d6016c0308083005e29d403880a50cda01fc398870d01424f4c0ce407f80c21eb4047807f22ea0dda041d5b5208d01fe68f806080ef1b94ac688d70d0e256203ad32b11e63a1a00fc06100e601d400f845f0caa18b402d802f00fe55d40478071014a130c08c92f700ee020c70c85bd017607345b940bb884a41fc75f907306e205347d1408380c2023c03a92f7003e1954316805b005e01fcaba84c302f501d625f87c905fe007c22f865500e601fc01784c300ea16f42738e190dca563431682c300e200bc34386c311aa2084338908d019a356c1944075897e1f2400f845f00e601fc1618061011e01c4052811900ea042419d834725260b9c7f382a7087d01fe1fa806080eb007c17f86550c5a12fc02d802f098655d403a807f0e8255a44ac94d880ff12fc3e4801f00e6016c03880a500ee43fc4d0818a80eb00bc2618abd14ea12745e8837923f24bf200fc0a5032201d41b5873b003e01c403a836b097e02941b291a108e9007e03a829506d60b0c03880a51346016c017806107ea12fc039808f0eb201c405293cb1c721f243388a5720fa3afc839801f210101d6052820a80d35714041836b20fd018602d802f098601840348b73163e312c5658a8d04b201d45f087a5082a0ea44278821097e307c9fa8c0b189e0d1462182ff1ea63ff203ac81f00e901a626193f5097e018402d802f00fe207caba80bb00d22f946118d09181d02ee5708b49149a2d7c1d4816680d3016c03f881f005e55d408484c327ea01cc0528ecd097e02ec0348ab71582342455e406980fe207c26193f5097e01840178069025e2f447338bee80d301cc03084c327ea016c03f881f07f20f841f18311097e1f24017957500e202942c782530ce201a42d184e127a614849988019035e0edc46b40bbaaea46043508d5925f623745e88ab714da12043fc858f036e082203fc4c327ea12fc030805b005e01d4aba807f019e2c045eb8bd1156e2d245f28b8109021d7c3d181031f020cac5ef8ba105fe1d5499d407589864fd40398061014a3b34038908d00b60464137810700320dac1d88ff50bf621dc15c903e80c3016c03083c304de207c1f380bb014a1474261807327ea415c83f807517320c045e7407580b6130c55480a51d9a415c0178075037a29a203ac02f09860c045ca8a59170e096403a40bb814a00bc2618b7315462d0c5268b7704b201cc9fa8b591d9a41fc03ac1b50c01018602d802f2aea0b0c26180c700ea2dcc6258acb151a2f849ae8855109e1fe443d88211816037c2c7806080eb12fc02d80c7005e55d416180750f56033c20a92fb109e1a84351882125ee2b045f78c2316be0bfc1a24075956e2d245f28bd7090229b45e887a30d46163c36288dd11aa1fe443d882100c31294b5181610ff9016e26183f300b60fdc9fa405b87ee0fb425f806106d6078403a8071014a046405d832f021226349b68ff51d9a4234a8585fb238e016c02f8193253e426205dc06106d6078403a80a504ce14740fb807109863fd4766908d00fe17ec4018b7306b63ec203fc02f0175018601783f719460184526815307e6) (q (ReplayFast.packedGroup 6 0xf0432186490c4219bc3a8816680ef078402880cf044e0884afb852517f2087c95681f3185a0dac31683f703ee0e6c037862104a612dc8c185d71baa2e3c35286c711be215c9ef83f300b255a2037c2c306be0e72028c46306d6119403780cf043601440fa95a5038202bc0f582f70586089c06681e108b201dc9db90951fe23b2449d805f022a0d0a03bc0cf043607d4108835305360fdc1138221019a07841cd80b904f61974b3a861f2bb2023c12083270792334c03b40b981ee562a037c0cf07ee08840f0806f0172042614e81268173033c108821b01560d4c055805103d607040fa80b90712066a037c0cf044e088428283f703c25764a03806f097a04248a38bf90b92172c8f5930b2a0604942729095215e42b4858800d2149042606782270872074403781e1280e57640a380cf00a20fdc113821b039a07ac05781f5011e02e496a824301562f240f3867712764c6a00ec01d0211005e00b8b2c820f00740834281803a0c0a03bc01d00ed025600e8094811f0074047427f803a0c7a11fc017047d038600e80e084f700741764271803a52fa137c017080d09a600e863484cf00742d6420f803a083a12dc01d04b5069600b81a480f7005c03d4131803a04c20c3c01d030d050600e814084c3005c13d421d802e087207bc01d01ed097e00e8a1a84b300743744255802e46aa126c01d0b41091e00e9440815b00740564245802e1372120c01d195501b600e806c847b005c4cd4223802e357a033c01d00cd082e00e87468413007448741fd803a15020fac01d049907c600b8b2e83db005c49941eb803a25d20eec01d184d076e00b894a839b00744b84163803a058a0e0c01d227506be00b92968357005c4e241a7803a25220cec01723b5066600b91a8832b0074a094193803a3dd20c8c01d04e1063600e89e4805b005c016418b803a27d20bdc01d140505ce00e8a0482d300744ff4167802e17920b2c01d13d1058600e8a1c82bb0074509415b803a28520aac01d13cd054e00e89da829f00744f8414d803a13120a2c01d141904de00e8a00802f007400b412fa0e63fa41688ec080eb17cc03a412da84a46f2095c68717f104962be8694824711a411b41199eee15da08bc04102ca1fbc43083db11f242ca04fcdf3013e485a065d39101963e8c839906326fe4202065c6230cc2045c02080cb1f65045e05581171f5e40f485a892720dd045e2b487e7208104469c8873b048d042e377964e821302cc06f89f0820f18d403380b301be0eac4f640a184be2d6403e810701422d845998b3f222a1f72083c25f00fa028459e80fb135e1f82081c7af097a0d02080c0252bb2135a07fc1a100d64d82077c65301cf0094a0340cf803a03ba065cf951f5e0aa47d040c7a5020e8205dc025050502be00e8336815317ec3a940a5804a007414340a1a5ba0492035c8ef020201ac050826502fa2dd45a487a90986281403c84bd014e48ec5af8be71da102865ba8b490f52130c03c9291097a0252035c0a50986005c05080a90986005c05280a100d60094055853d06b203b4230846506e24a3c9c88350814305f404980a0814b0294053826502fa06c4477810103ee130c03c805300b248ec277859b0b2e12f40ae8be71f4620c42a989ad015e0c1476882631846240460e40af94263b445f740a98ca6012a052c06b11de040446b80a5098616e432280db06b23cda052c4c30b720114322913b1a92053c1fb8b93107604b2029c17d00a501ae261802500d617341748359280e3854228846508c202bc1ac80250986029405440afa97e062449a87208153009414f40a587da0894a098373126a1b9498d8e19075d01ae132817d07da01ac05384d50382014c91d835d252a275a04fd1510cf616bc1b28e05013e1c8c4028380813f41c479a8323209502565a48a051da22d7a047c01717564c2ca42406580ca2392041c013003602a203fc0250d3500f679b9073007a020a012c4bd0049015e30886132091009602b846500fe03b4012808f07ea0a841b886690a4a57dc9b1408f804a015c03f915305c2130c07684650d9a1b4c047801703c21cec04f80a5012a103c27b837106ca080c08b86ce814b0784012802b00ae01fc076915308ca024439e80e6812b454c01580950542395c33381ea813f015c03f915305c21b4c0f095ac804b1dbc366802b0daa13fc3c5805700fe454c170804901da119404784c3002e078415087fb18de395c0128669013e040405d837106ca3bdc32f83910e39027e15086690056395c36686d509fe1e2c232809f06b2395c8a9809503d5027e07686d303c202bc39d935102d101fe26180a52826029402b81e100fe1784067802b03c21784369853d0ab21dbc72b86cd0daa13fc3c5806b011e130c00b809f018e0d6427085a3268e07b4065967126761ac2063c0af02221b945138e1913b20c1a05dc78b0b4a38241ac8173015e108a03fc0a50d9a00ac36a84ff00ae1b4c261801703c20094348926b00fe029c8f240258986005c02b90d3004a1b3401586d509fe1e2c15087fb18de395c334808f0986005c0f0809d012644d42d284e10b460fa401681ed0c7630fc0654025805607841fb817d0542395c61f8669004a1fda052c057018e1b54025802b08ca1b3404784c3002e027404980a50cd226c49a18e3d0dfa0a8429f874d0aea) (ReplayFast.packedGroup 6 0x1ae407f835920fe3cdc8268ebf0bd2124c01890730212181c22c84a120f633cc96480dc805f027c32984011caa044c08a84bd024a560400d8d37005e016c235402f897a194c09295810186006c00980e7005e17043038e3702c226548ef8b17021e06441c64113897a027c72a84010ca6039c08a87b70832051c11d958100360e5469b40ef897a1f2404f80250d7238dc2d281d90351027e23280a70ca601b416180250d72255c25e846101de0224035803d02a61844089816f0ce203a443e82e106e2027a089c1131e7105be2f684ef27b5054e79d81138e5a0292085c06d0586009435c931f08aa260c3968f3b1fd617fc84c408980da0b0c01286b905d60b94074931f08aa0222077c46112ae194c07380ef01321c82077c46112ae029c32980e7007a4a448dc823b0a6100f632982c3004a1ae4947803c81db2154426888323ee4cd48e59298815b065c27e406d80da013c05640df85860bac55f40ad815a12f4329802501be05bc3e481ba81bf194c7a1865301be127c0768459211503b632980df094242b432980df093e0004845806d04fa0f241e586e501de14da06fc653004a42ca056c0ad00da194c16180250d7242cc7a1909f0cb633d41b58ff2815b12f43e4816f16b101b60368653004a03b47a180ad0166042c089817f221a3c040de813101be054a0bfc06d0ca603b47a180ad097a00043e4816f026102b605686530216044c16181f708e605fc71b835909de062419c8ee482ff044c72a410b81da02b43298f4302160f4c9c880a48217044c9a28e371ca902b625e811300da194c01280ad01da0a3c08587c902fe095c115816f16d902b625e806d0ca60094067828f0f9205bc09880cf0159042e25e806d004a194c14787c90c3a5654089810a82df194c0129216821712c4329802508d64a840b7810b292a033490b8ab082270094329806d00d6119403dd0b32116000424f92e71e8501b6329806d00d62d6406782091e8501b60bb84bd0962181432982c3004a1ae483e8f43211642cc76580310be610cc928886510be41543ea88cb0f9201b484f868d0226154406682ad2006295c48b84cb299e425c06b929f00f62af2089c65302ee39540128ecb1e8600c48598605211617cc219885f11961ae425e925120aa1f2484f865b0d161d6443287d520fa039c258829b058606b43d987b717a20d9408983ad14ea132c9969495212d06b625e865301ce0454258860504260494354957b2a26006c2028d37035a11d2089c11317e503b607680cf00d639520ddc001216502b63298f4280df01bcaab80ac8233118422c937d00b712cc3e4810b0ec2464c22f92a1072e00ac0a686b90b56016c15a82fd108206a41b4922f17f1016e259814d0d721f243b091930f5e016c04884c70351016e0a4873d2c1e016a085c4b30ec2464c22f92a1072e1bbc38d802b023a1bdc08585630f92074c8fe84850b9205343cd83d903ee0d6408c41af80d6033a0d5c73b06f5069e1529072833f126423e419d805606660d591e282f3013c0e9417781da39520b7c551077d00be2e7802e82d71ae424a40598f6601620b3c17d03b50586012819882b71e4c2044157804a33b20a7c025237d051e0129674826f4e5408f4127804a4ac2092c0250db1047e01296b6822b0094aec41138776056a087c5cb04890426191854c801700e40054059804a115a008c17d021e0f241fb922b002209941cc80592ce60f341da836b01c200ac0898597021202ac8ac824314a60532089c11502d5043e0be8059044e0f24915801104ca0e64b3983cd076a0dac070810f1e962db408a8113162a097c5d78bf8822b47443158ce4822700ac103410f82fa016411383c907ee00441e6836b01c200ac2ce94f9013207540878ae116ea2d644488725030d043e2ea932521fa4c742f18725029619447f740e1879a07cc07083c906d611a40be9693099a118c02c801100560994b3981af00464c145b683ed044e0c5a070c265076a05f40dd939f029901be0d3806f04cd02961348abd16ba035c0ad402b804a46cc05d80a50a4a0534087802500561a64334882f029a047c08a81e101c2551425d410f8226043c111411f804a0a0c03f876f17ee029208ac1e10e0207845c180a503c21cec03f927503c212a405584510126061461f84d50ed61d940bc840311a210ba07bc7b12491029601291b30506080c07b8025050602940f081150586047c092845f08d2050400fcf391e6e3d1c79d8e850bee06f402f801f006e35fa092d391185d045605281e10032454c234873b272205845628b691642035c9dc8f3705a63d0a07bc3f700fd033601282f8817f3fdc7a390b71a2200ec3bf8807101e202484787bd0fa6230422c846521361db476740b994ea0d2c09b408fa1a6012a03bc26d079e029c8f8406f84c6053a01fc591095600fa028c3f7019d013e047804f00ee01440678227044207dc2d5857f00de012a047c177019d013e02880cf044e088429281e1019e089c02882212bee2fe410f80bf00ee0fdc108821b011e094c2e480b9019a1de4271802d033e013cae28126819b02340ce40b9844e086c12c408f83c201440678227043e01dc1088221043607dc25b816f0e2215fc046804b033a0b0c0ab839c80ef07cc067822100a2089cafb81e10a4a2fe410f80bf255a01dc32a87310e66)))) (q (q (ReplayFast.packedGroup 6 0x454498f931d02c63f0c2848017024a04e43cf815d261a045a00dc02f00260dac00a803d004a01a400d87b300de4c9487e8725164257142578067181901be0098ae1005e01a41b58015007a0094ae284af16b2019e0c3849909b1006e034811501ce019c1bb8459003601bc04a86ab01ce004c05582a32aca1b92037c02f003601a4073811506ee1aac009836b007a2b8405584af296e48ac098401b80d2019c22c80e7022a0ddc35486ab024e00bc009836b007a00948a885e3264a0cf4abd9513003604048f6806f147a0314584931d14ba278487e406f805e0dac012803d00d70db4164406988c6019e0178025002a00f433880990f322fe202dc479263d00be0178015007a00942328671002611a4073961900b212f403c8bd117de05746068b0901f20eac02d40598026023a00ac4bd002a019c5ac805921a60f341cd817316be2dd45a480f901d62744059807900210166033801315c2005403483b700b101a6009806b002a0f540338ae100962d640f9806f007a009403484af093e13e451d406b802a07cc009806708da0f1c1d880cd02e601ac0508ae080d709cc518401580260a44017803d004a0224420801300ce020c0378075011201ac03c809304de02443e488ef012a02ac00a809d03e2047404d809f0f6e085c2ae409f9f6e0c3a04dc01306e60fbc0ad8102812b004c5704091807a00940d3833f00da32ca044c06716b1020e009804b005d01d6037846901e101be1b58013045e004c00c80131dea48d4033803d009201ac07985c9091223bc00d808304de389c6dd8b69028218fa033c06700ea23ba033c07500260064037803d004a4544009806f007a01d40a4808900d6019c2328469097a0dc477a863f1c4e09443a6814f0ac62544617407580de01d2044c06f0026434c025801900eb009401e92b680df12f43e4406780ce041c05283ab17a101b673881a680b730344e8815c807b00f40d7803d0026034a01ec04f005f0064009c03d005e01ac0bb8012807b033c009402f809e004e02d803d005e004c01286b9097a01b43e491e905be159c00984bd00da1f248f4805b05be4b5412590bf007a194c0ab80cd04a24d841ac406d897a00f401780130aa2194c0ab80cd01ce01b416180250d7219c4235808905560abc638806f14ae492c12b902f21aa131c05b406f8ca6004c066803d00b6022416f806f004a00bc3388bd107fa047c3cf806d05861ae475f907320fe3cdc83b8413006201d407181c7109a216c307860d10ce0e9c3a1819e8113016c329803d29cd016e329803d05ee0a6c72a839b002628dc0178393023e1e7c2a880cd00da009425e805b01d219c423687c925aa03d45a4827f082605cc4c08b75167a02545af885110aa026c068883911064fa441b80ad0959016e25e802500b61f248a88b5880b7194c00980cd17a20ff401e8e55073600bc1c9811f0f3e01b416180250d722d6498f85e31cb6038c208885b10ca217c2dd860f0c1a2134433881111960e9c66280250d723fb478b8ff5033e1d0c7b8403d805e004c2a88653019a1184053805b05d604dc358803c80b7016c053802f002600945ac808905ca123c8f440898026194c0668551005e0b0c01281370d62212202dc461097a00bc012808901d2042c49a402f802600bc2a8865308ca346c048802f0f72346a017c45906d61194036802f0bd2004c19782c30d7212f4063805b013e3a12063cf3b1fd60c94688880710162064465830b09d641443e49090813f17a41618c5f118e204402d8cc51e2d016e2f482c318be231c40888bf103218441858d11018e1f247f1402f8026154403682c3004a1ae47668f4521323fd4018861100be17bc7b4840d18be036c45f88c50f7a1f4c22584cb0362299a009c06d0586009435c809f002600bc02d845921320dac7fa85ef18be231c408812c80b7016c009809f00da037430880ff01de3cea07fc06d0c220b0c35c80ef0186424416f849912563faa077c6530b89037603685e900b600bc009809f0ca6039c16186b90c6e116445f88c50f7a1f4c0638e851e7659ec02f844b1e7e20542938f07117614641f840c7858617a431b88c7102223143e988bf10ce1ef4688836b1fda3fac751819f00be112cb3d8555102a149c7f78f890a321392061c61302a1016e009836b013e194c25e82f70026045402d8125080653dcac0405b804a00bc04f865308b212f45ad82f70026039c3d9872107921b9457993e10bf900be009809f0ca6171423540138026027c72a84010ca6039c08a806d0586009435c9223005e11ac30386051c6e13bc9c885b5118622f4063805b01861d643d7879b029e140c36d8b17056e45345178f4701b20552063d07f1e6e126483b40c3989a58bc9648b170b05016e9a28358805f194c0739223097a004c04f84010536009422084590ce24e445f98b8b02da4a62009c09f1caa100432980e7022a12f4089802f07ee1ebc12685c10026006c0618d3700b606441c683972b621ebc012904280b7027c200802f0f5e194c08a80e7097a093400d8d371caa0464ab195b0805f027c72a805b01de00bc3d986532ac602461b882b080b700bc3d98113097a027c72a840100b652542fe80dd06b202447a5817d0ac638dc06340dd804a41fc79b803d0c0a38dc250859720f5016e0fb84bd0f92027c72a806d004a) (q (ReplayFast.packedGroup 6 0x7605180ad050a0dac01884ef07ee033c2f082c3015e117c234801f003a0822057c0ad06d6178416180a30b5213bc01583f7019e0fd40048759272202947a38f371e861bec27388e30d0e246a018c463006102b6051859509de00ac1fb80cf07ea1d648a890fd07de386c056915105fe002498f867108aa179c55e8bd10b7e1b7421084da815b000428d8465059229d2051c02b0012028c054c12b0025028e1fb80a902be033c01580a306e2016a054c3f7019e00ac3118e37040d028e1fb80cf005638dc98e836d28fe0a22037c68700dd02860008840813f1a8c0f24013802630b204dc013163d026600981ce812f004c0eb409580262dca048c0130531023e00983fe8113004c14e4087802630d2041c01316f10206009818c80df004c54a405994723faa019c00d08ca3d1c5748f3926fe0d7c79a400d801a142c7a3400d9e863a140068f1702963d1a006ce8500662bfc7a1800d00020dac0518f3700121cb416b85e924c201ba006ce8515fe3ce4006836b1e6d003601980b110c2225c39685528003000405d8008800301642318069001a3d1c00080431e2e33cc22c86091e7d010e0348ae900861194742404385aa00d422c94fd1e75003602c846300d200042f48499010200ec00682d5046a201c407880d10121ef43e988bd11821db4021827d08b2424c84d87250dbe13d42da86830919010e22c9090801b126402c800d0106119413e8ec4801b003423284591d850036040828508c601a400085e90cf20034021408388ca3b1a040c49908c60a2402c8069000202041b58ff7026a11647f5408184fa33cc7f6400188c60164000827d214e3d0c23980810c0e11949648faf09a63b2a040c4631e863fcc0c38d11100e221c02c8473000209f48538289216a020427a8faf194e0d8c837405988c601a402c84591e7611dc7a184651d0a2ba430887371e2d016623b867909420e2c856845900b21c94232892480170a241b58ff3001601a47a190b50512078400481052346020c40688bd0e72429c13e8363215a1f6c837400b80d20a240f0800927ee3fcc7a190b51f5e08542268e6d0a16020c853880f001609f4856408380021f5c84f4069809e0a22033c2d3041900c601880671fce3fdc393873b08ca12a421e40678026019c396873b010638dc05d800908ca08dc04480690a32074c0434089802608dc39d80bb00121194303851b162e021e15b96ac80cf02ec004908100ce33cc11b907908b2003483a40678176420400487250e76020c0338236810702ec004846506e201d40e980e480633fcc23282c127221194765860720fa42d411b802b0012041400080af1e8611cc250803119aa42b43e892c919e622f47d7874f214d01d60098051053101a6004805900d23cfc7a1800d00df116479d40698012128485290ad08b2003484a40679e6e128483d40639e7e3d0c0d58f3a80b33d1c25090b0809b06542924043a16a02fc23288908037004c0a640098036423400484651d9901064d3873a803742dc00d8ff50086002476680410a0e016481f804d20fe060c1fd82c32166184c2ee404d80b240fc283801b1fea010c004804d1d990166283801b1fea01040048ecd074a01643fe404d8ad20132004c00900370dc40204009801201e411980408013006c23180088037118c846845f2132006c031907f06da0102031c2d11fea42dc95a8507255601042fb8729286a0da4838404180820dac7fa805f00c642dc846802f1d9a3ec4add800900ce3d14164878f10ca1fccadd812901ae594a033c04100ce42cc1b58ff5005e3b347d8805f211a42dc45c82c7207e0ef40db87531d7607dc83893d30e55019e7d8805f211a019c7fa802f1d9a14240fc406786d6010202fc04106d6017c0178ff508c642cc766854900cd017e0178444808300bc0e98fb11d9a41fc0da805f0082019e22c9098808300bc0e98fb11d9a41fc0da804100bf002453a40418082118c85940419f6200bc766907f036a00cc16b81fb216d00be2328fb100824234284802e808311940d88fb108d2423485990b7008214240588861112e1c942a9405988d21a9a026c469216500be7d8804100960b0c017907f1f7e3fd417082ef207e15a4859402f80960b0c216857f059d002684680091fea00bc7d88059015201349f540599fea56ec85b404d815200f60fb80ce805f42dc009908d00123fd495a850710b621943de888710221dcc83f82711e8a19c44208225007a42a436f802f2166117c84c852d00be14a4173844709a218840a1403d8a2e0502004c371001100be009967b213212cc0a6400980f20024026836b03a500267d881b7211a142401b803d086a00bc43290990faa117c8598009010a0b0c05582d722b241fc1ba83872b5100268468509036e00244af81f701b2033c7a2404d80263ec40db908d0a1200dc0c6803d086a00bc432886121321f5444b845f010e0f7c859403d82b24232017c44100f211ac009805f036e423401b8509086a21943ea80850586025c1b5907f089240fc0a6802f03ba4b4c987800303ee4f4a017d08d1e8a03643a94025809a091c140401ba11a00dc85b85f7086621943ea805f0bbe06dc66a85071f6241fc1b782ce802b4dacb1f92768027006c234801b005e004c02581c308ca072c0d88059030601e400a803d004a0dac3388bd116b2) (ReplayFast.packedGroup 6 0x224004404780062d22021c003045a0c3a018c1fd156202540b5818f0062152a020c0990c62022201ec3f3019d00ce0018a4c80631a9441588dd120e1b1c14d862d005b0bd400782fa8047113c871402180263afa00fc0010ce10076009800f00064af41448623003a32cc847908b00ce3e9200ec2751f123fdc7f481b91c92218444b8552802701e40d38013003a000c659401d801e3f9a009c079034e10b4007802b09de01b42838501221e03f4806910b0026024c0e281bf00f2069c216826f04aa018437684a70b86526a009c079034e083c99182c30efe3d62007c00f1ada0dac9c8400f86d635b439d800d80062dd2005c0032a45001e04a8003800e002c03f8003001a13bc007946100d1003e0038003001a13bc6b981952bed003600181950006002413880a9001a1492003c01d0042001c0008122800f003c001802b00120074022808d0042008c01680bd003e001c21280131cee00c43ac83210e52144a018c00300560024003801d008a02340108023005a02f473b85f3001e09d4009801f0a1210dc42e88c110ca20442128c3f296a00c401980a7001217cc04680070f2e3e343ab916708d23fca019c21703420f92018c003003a01140468021004600b405e800f187e00ac00481a508d2066cb4580888047008c0b38d3a8043013c001401f800e0b2a00ec00302f2003e1388002800f0dc400e800f06d63e8c8409073000e0d94831803d115d00760068002801f00ac0074013832a0a02007c39b000600340048623001e002c00e8d6d056e0134009401d801e002c1cd8003001a0d9400492bd0e76032c04b85cd056d003e1cd80030012074c6dc8041257a01d2001c01d006201fc00f915121fa000c00783cd0e7653fc02181d3187e04cc4e68346800700c40048091003a007c00190fd00121ca41e293f28007011c00e8033263e115487e8507003e06c4004803100061ca49f980e107f20db41af83d7263a47040104003803a00cc98f845521fa141c00485f1003e06c40188083086e219443088bd286a0084491836707f24c740fb8002808f007487e800900624fdc39280908067118c019403981c2555a019c289001200749fb801f036243f41b6835f263a081c01087c7027e00cc47380390fe100c600e800b005643f400481b10eb200c498e8047263e3aec9cd80210e520d7c9f940478056007487e80470e4a118c99240478002011c015801d00624c741fb80a50c52118c0194047801600ac00e8031263a43f43ac871f033a01c49cd931e80630074005802b21fa00243ac80310e3e01cc1b3931f0042141c22a85d880630074005802b21fa00c4021c185001202a42838787263d00c600e800b005643f400483f727ee1c940528031030a02a2018c01d1e2e00249fb90fd0a0e010c98f401d86e2001e0038d6d06d6074c00e400786d6001c6be801c800f00740d8804908ca0dac053802b01260444079873b2722093c94a82bd06ea08741b8800706ca29840188bf5027e423c2d390808063029479a401d8016011c00e836b00fe002439d939101210076005807f003a011c11782e31ada0dac023803106e23ecc74a8fa51f4617e47ca40478016011a018c00b0062011e03f801e8063002c03f80510062002c0234051806200e40af81b9036e0dac02885e1056e069c1618d6d0b9a00ac9c8907d206a4a3c12e405186d60a92023c00900aa036c53a40318062007c1b58f37037200240058f470e52197c04b4031801601fa00fc01d0012002c98f8031126a007c78b804700a24c740dc847f01ae01560b286850101014600f8f17003a4c7c004804712d6218445e8031126a17cc87e8729286a0d9c7f24047803a016a00fc031003a4c7c23c8009064a1784161893522a24c7c0058051263a0dfc338804728fa007a023c04722a2002404380a10ce211a428b8461019243f40f6806280a30dfc0dc868900dd00c60188009003a4c7c87e850700a2178c95a8861117a0d7c02a8fe5108a0db498e4055864a133c79a4051a1fa141c22a804b03be0b0c0ba93248063007498f845500121a1434490fd0a0e23e442e88c10062012c0ef82c3130a4c92018c01d263e002487e85e306da4c74422835f00433f941928f34803b00741b58465000201ac53a401d800229d411b8469056e0dc449a800900160a2487e84670ac219542f181bd0e52025a009ca870d0a004a005c00b004238dc0188021001600740158009001a0e2c98e90fd0a2202a2018c021001601541b6823905110086005801d00560024028802107164c7c054850d21f900861b8802b003a002c00495f70151002e1fb80cf001600ac00e8021015a0fbc1fa84ef00120fdc3ac80a122a243f41c583930bc64c7c17f80d517a22af453a85bf0dba136c9e2814501ae01f42b8400b805600740188021015a4a24006800b06da1464375845b0a6d00362318068801700ac00e8031004202b41fb875922a243f498e80af0146002c2b7800d05921c940c940a387de348494480a308b64812057c02b0042007405685e3000224d40da8a74815b0dac1b8852508c60a22051c45b062a030400d4021803a00841b882488043012c161802b003a0fdc3ac80cf08d2028487e93250146008498f40a387ee00ac00e80cf01422af4234838b046e0db498e81ff006500c6015801d07ee033c05081990c89))) (q (ReplayFast.packedGroup 6 0xc00a801906d600941e68049000202e200ac00500060254007803b002a269ca608ae0802b000c007803b00461cb439d8b74800b00740028db90006007400283c903620b0c00b953d016a0bcc2c98b6d0c9a00540d18039178608fc3c9823d007e006a00ec0050792005c6be86ea802f029c002c00506d60b0c00b846305ce0bc4018801f003a009495a805d10ca1f5440a836d0051005e002836b003e00141e5836b0076000c3928b74800b00b400b846305860014011907305c640d401580090be64204011800f08c641cc75f805d006e18b400180950a0e4ad4641845f10b621941b090750f7a1f5404f8617288e02144758545169900160198017005a000c558837508c606f4027800f1d823b3c6f592d10e520da40028ebc805b164c00bc02d004600cc1b88016805b00b414d8003012a227c0b581fd1562010c3528907105647dc3f288d300a21cb43634051800629440fe8361037a456a027c46900490136018801f0052009c42280248093004c4d383b7079632c40554015865e0052005c00b0839011619780fa8087063c0214041a73e010a01fc313008500ee0058ff280730ab4021403580160b72018c00b1fd100be00582d88053002c7c4402780163f92012c00b1d45008e0058fe6803f002c7fb401d80163f7a00dd1810085005e0268fa280270f2c02d40118786016a005c02b0016005c009400b800600242fa800b009e137c149880d117a203c91e836d012a0074008801f08c6006c3118a5d09721a0c4ef401f8022002c14288910366007c28587c7027e0854538401f8016043200ec01700b5006e001801100160a143118d5115ae419479c8ac71d41005e015801d0036002c00b8ebf050a000c17e84630b26033c1f98763044e009c524401d8056007400584630586005c0048ec10efe3a1200bc02b0012007c00b8023004a008c0148017006a0b0c325880f10c64ad425c402980360a1400582fd002e00d4161864b101e1f4c2c9864d011e335422f9082804700d4161864b101e1f4c00b82850036002c011845f05f9008e142801b000600d4161841b19aa016200fc01b0016074c01c8032803b0a1400d800b05f9006e1b682c304d6002c00d8ec100060b0c00d8011003a419431184b4803b3e9400dc36d003a006c00f800b08c63b2a00fc2c300060a3440688bd003600440058e951d7a1f1c767401d83c2017a00dc1e100be118c161801d000600447d7906f003642d200ec03500060b0c14588070f7a2024460880f0fa617d43b683c9000229d40db84591f4d006e28584b48023004400bc00100062d62009c00b003100461b38011009e000c0098619196500461af80130056000c008826a8027005c0158012802f002c142812e80270a14005803f1d823e9400486230451004600582851bb6526c659880f002213bc0c0886305a2010400986f71f81004e5dc878f08550046277811b0aca1bdc539400b88ca004400581c502e206fc0be81b100260a141058093002a00ac00b826f065e0024376801f0ae20c2447b904e8017119400184690026016c00583f3078600f439d801b09de548a00dc0030ffa04c479c400b8036269c005802b0022006c13883a508d2004c27787fd1e7200ec01180088037000c234801300b601e414280210cbe2ac40fe950906c2010c35b80308023004c03c801d0736269c00d83c9078a026c00180470022062c12d8aa32b9a21543f2812115b1006e234801d0026016c1e1846108ca0b94001801b012a0784142802f04ea1a0c01180cf07ee2dda011c1e1050a11947dd84610006004c01180c31a0a1c9405f401b8026016c0018201100e204c3de82e507362f4453a83090092037c02280290852006c2a280ec8093000c17280130612037c8418065206d0116009830900060b94142827501be086481b40298612420c73c9036803b11a400e401b80ae1622009c0130006119400d807900560084169800908d2008e84580292935004e1618023000602542db81c903960e6c0238079076a0f340088aa30c2a214440b883910020254161829b239a004c5b78837167d008e23285b700f20f144008023008a422c6f489cc808b01e42db83c50006008c1f9802b08ca526c234807a80470b4c010401b8586006c03c80d30041006e161804b012611a416982c5207a0e6c022801b285a0afc3598e0102ce189200dc2c300960684161839b00963a94312401580062b840f180a70092000cab18b6d07925a2c05a801b005656842278023245a00543c1808b0ac607ba024c0030092029c02a822b04ae014202ac00316ee010c02a8003000e2a8c03081690f862f42030c05500062a8c02180070092558c030858d0792096c0538e7b10aa21343fc91f72d16057c1028231066a0a6c1b8882c80c305ec13b8b6a809300ac024405580aa016e0018ae080ab00cc029c3d100ee000c028d56316d901360db80208087000c59840418e7a161201cc1bd065900a6845849f1e85004e1d582da8023000c04a83f700220784909800880231784021801101c2004c01c40118086004400995568023000c04a802b00120fdc020817d1f5e010c001809502d6011c13f841310aa00ac00481b103ee0ff4082836b00223fcc04e809303861e24130813d027600a2021c0030d1e01341cd80530085013600181891e62099491d830e8093) (q (ReplayFast.packedGroup 3 0x82005c00500a60002002c00506d6003c1b88003056e2932002c001000e0014006800b078600441af804b06da18c402684630075002e00085e1000a0034015800b0c9a11a401e808f0e52007a002c001078e197a000c00108c618b40028003012a011c015827f002a0e6c1b595cd00620ef400f8851102e141c0098017004a2b84017829b003606c41da86d7287a01140208b5e8037001400181e8802f11a400040138002118c00a836b0062007c2838003012a011c13f839b2b9a214440b862d0e3e004c01a8ef30dc20d7c0134015800200143804001800a000c04a801500320dac01d80012982001402d4001800a) (ReplayFast.packedGroup 1 0xc0008005078a03dc5bb80070002000c0058005078a00ac00483d10d0600646f4807904f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38706 : (runProg 6 (evenMask 217) (s38706,get4 s38706 0) p38706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z7224,(R u1 Z3 1)⟩,⟨(R Z692 u30 30),(R (R Z4790 u86 86) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),Z6478,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3684,(R (R (R Z7511 u24 24) u88 88) u122 122),(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5038 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5996,Z1911,Z1911⟩,⟨Z2762,Z6715,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z318 15),Z3880,(R Z7666 u122 122),(R u15 Z318 15)⟩,⟨Z1025,(R (R Z5264 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u44 Z2147 44),Z6135,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2991 u26 26),Z6881,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4297 u48 48) u86 86) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1364,(R (R Z5460 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2355,Z6303,Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z7032,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,Z7280,(R u65 Z27 65)⟩,⟨(R u94 Z714 94),(R (R Z4894 u48 48) u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5833 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6564,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z184,Z3738,(R (R Z7544 u24 24) u88 88),Z184⟩,⟨Z925,Z5071,Z925,Z925⟩,⟨Z1944,Z6031,Z1944,Z1944⟩,⟨Z2806,Z6749,Z2806,Z2806⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3998,Z7763,(R (R Z376 u24 24) u40 40)⟩,⟨Z1083,(R (R Z5308 u48 48) u112 112),Z1083,Z1083⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6166 u122 122),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u44 Z3079 44),Z6914,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4470,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1401,(R (R Z5604 u48 48) u112 112),Z1401,Z1401⟩,⟨(R Z2397 u112 112),(R (R Z6362 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R (R (R Z7319 u24 24) u88 88) u122 122),(R u1 Z44 1)⟩,⟨(R u79 Z746 79),Z4935,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5859 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u100 Z2679 100),Z6596,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z7574,(R u65 Z232 65)⟩,⟨Z969,(R (R Z5168 u48 48) u112 112),Z969,Z969⟩,⟨(R u104 Z2066 104),Z6068,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2881 u24 24),(R (R Z6796 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z4074,(R Z7850 u122 122),(R u1 Z415 1)⟩,⟨(R Z1176 u88 88),(R Z5351 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2245 44),Z6199,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3124,(R (R Z6955 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z594,(R (R Z4658 u48 48) u112 112),Z594,Z594⟩,⟨Z1430,(R (R Z5683 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u49 Z2521 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3320,Z7108,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R Z7433 u122 122),(R u1 Z100 1)⟩,⟨(R u15 Z764 15),Z4988,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5964,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2717 49),Z6666,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z270,Z3842,Z7619,Z270⟩,⟨Z999,(R (R (R Z5204 u48 48) u86 86) u112 112),Z999,Z999⟩,⟨Z2116,Z6110,Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z6821,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,Z4178,Z472,Z472⟩,⟨(R u90 Z1316 90),(R Z5395 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2321,(R (R Z6238 u24 24) u88 88),Z2321,Z2321⟩,⟨(R Z3201 u30 30),Z6997,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4738,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1481 94),(R (R Z5747 u48 48) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2538 113),Z6434,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,Z7186,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7235,(R u1 Z9 1)⟩,⟨(R Z696 u30 30),Z4811,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5809 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u122 122),(R Z6490 u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R Z167 u36 36),Z3699,(R (R Z7527 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z877,(R (R Z5043 u48 48) u112 112),Z877,Z877⟩,⟨(R Z1920 u102 102),Z6007,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2773,Z6721,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z334 79),Z3886,Z7683,(R u79 Z334 79)⟩,⟨Z1037,(R (R (R Z5281 u48 48) u102 102) u112 112),Z1037,Z1037⟩,⟨(R u44 Z2151 44),Z6140,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3037 63),Z6889,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4306 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1375,(R Z5478 u102 102),Z1375,Z1375⟩,⟨Z2365,Z6315,Z2365,Z2365⟩,⟨(R u127 Z3252 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R Z7291 u122 122),(R u65 Z31 65)⟩,⟨Z719,Z4910,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5843 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6571,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z188,Z3745,(R (R Z7555 u24 24) u88 88),Z188⟩,⟨Z941,(R (R Z5098 u48 48) u112 112),Z941,Z941⟩,⟨Z1989,Z6042,Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6754,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z4024,(R Z7768 u122 122),Z380⟩,⟨(R Z1099 u24 24),Z5312,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u44 Z2191 44),Z6176,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3087 44),Z6920,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4538 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6368 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7353,(R u65 Z64 65)⟩,⟨(R u79 Z750 79),(R (R Z4943 u86 86) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R (R Z5869 u48 48) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),Z6608,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,Z7591,(R u65 Z239 65)⟩,⟨Z974,(R (R Z5183 u48 48) u112 112),Z974,Z974⟩,⟨Z2084,Z6080,Z2084,Z2084⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6802 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z429,Z4116,Z429,Z429⟩,⟨Z1181,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1181,Z1181⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6210,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3151 127),Z6959,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z605,(R (R Z4696 u48 48) u112 112),Z605,Z605⟩,⟨(R u90 Z1434 90),Z5700,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2526 113),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z7117 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R Z7493 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u79 Z787 79),(R (R Z4998 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5974 u24 24) u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2732 113),(R Z6672 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3849,(R Z7629 u122 122),(R Z294 u86 86)⟩,⟨Z1006,Z5215,Z1006,Z1006⟩,⟨Z2133,(R (R Z6115 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R Z6828 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4206,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1322 90),(R Z5401 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨Z3217,Z7001,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),Z4750,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1529 94),(R Z5789 u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2542 49),Z6442,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3403,(R (R Z7205 u24 24) u88 88),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7251,(R u65 Z19 65)⟩,⟨(R u94 Z705 94),(R Z4869 u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5814 u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),Z6539,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z175,Z3719,(R (R Z7531 u24 24) u88 88),Z175⟩,⟨(R Z888 u26 26),(R (R Z5053 u48 48) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1930,Z6016,Z1930,Z1930⟩,⟨Z2781,Z6729,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z343 79),Z3927,Z7733,(R u79 Z343 79)⟩,⟨Z1064,(R (R Z5288 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2155,Z6154,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6899,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4422,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1388,Z5492,Z1388,Z1388⟩,⟨(R Z2369 u48 48),Z6336,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3256 127),Z7050,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,Z7295,(R u1 Z36 1)⟩,⟨(R u15 Z732 15),(R Z4921 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1734 u36 36),(R (R Z5849 u48 48) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,Z6580,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R (R (R Z7563 u24 24) u88 88) u122 122),(R u1 Z201 1)⟩,⟨Z951,Z5125,Z951,Z951⟩,⟨(R Z2002 u40 40),(R (R Z6048 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4036 u48 48) u112 112),Z7792,(R u104 Z392 104)⟩,⟨(R Z1151 u24 24),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2230,(R (R Z6180 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3106,Z6933,Z3106,Z3106⟩⟩,⟨⟨Z565,(R (R (R Z4606 u48 48) u102 102) u112 112),Z565,Z565⟩,⟨(R u90 Z1421 90),(R (R Z5639 u48 48) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6378 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R (R Z7402 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z754 79),(R Z4950 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1798 100),Z5874,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2691,Z6622,Z2691,Z2691⟩⟩,⟨⟨Z251,Z3823,Z7599,Z251⟩,⟨Z984,(R Z5193 u86 86),Z984,Z984⟩,⟨Z2104,Z6095,Z2104,Z2104⟩,⟨Z2896,Z6809,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),(R (R Z5382 u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6220,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3162 127),Z6974,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4716 u48 48) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1439,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1439,Z1439⟩,⟨(R u113 Z2530 113),Z6404,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,Z7134,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R (R Z7499 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z810 u112 112),Z5010,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1874,Z5980,Z1874,Z1874⟩,⟨(R u113 Z2743 113),Z6696,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3866,Z7648,(R (R Z298 u86 86) u102 102)⟩,⟨Z1016,(R Z5238 u102 102),Z1016,Z1016⟩,⟨(R u44 Z2137 44),Z6119,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2961 u122 122),Z6846,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u90 Z488 90),Z4248,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2342,Z6280,Z2342,Z2342⟩,⟨(R Z3224 u122 122),Z7010,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4764 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1536 94),(R Z5793 u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2546 49),Z6455,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7211 u24 24) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7256 u122 122),(R u65 Z23 65)⟩,⟨Z710,Z4883,Z710,Z710⟩,⟨(R Z1657 u88 88),(R (R Z5824 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),Z6556,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3730,(R (R Z7537 u24 24) u88 88),(R u100 Z180 100)⟩,⟨(R Z913 u86 86),(R Z5057 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1934,Z6023,Z1934,Z1934⟩,⟨(R (R Z2802 u86 86) u102 102),Z6738,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z353,Z3974,(R Z7747 u122 122),Z353⟩,⟨(R Z1072 u86 86),Z5296,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2171,Z6159,Z2171,Z2171⟩,⟨(R u127 Z3062 127),Z6905,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4454 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1393,(R (R Z5505 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2384,(R (R Z6350 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z7065,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R (R Z7311 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z742 79),Z4929,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1752 100),(R (R Z5853 u48 48) u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2671 u36 36),Z6590,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,Z7568,(R u65 Z221 65)⟩,⟨Z964,Z5146,Z964,Z964⟩,⟨(R u104 Z2009 104),Z6063,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,Z6781,Z2859,Z2859⟩⟩,⟨⟨Z406,Z4056,Z7815,Z406⟩,⟨Z1167,(R (R Z5343 u86 86) u102 102),Z1167,Z1167⟩,⟨(R Z2237 u108 108),Z6188,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6949 u24 24) u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4620 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1425,Z5650,Z1425,Z1425⟩,⟨(R u49 Z2512 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3316 u112 112),Z7101,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R (R (R Z7410 u24 24) u88 88) u122 122),Z87⟩,⟨(R u15 Z759 15),(R (R Z4962 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5958,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2700,(R Z6628 u122 122),Z2700,Z2700⟩⟩,⟨⟨Z262,Z3829,Z7606,Z262⟩,⟨(R Z992 u24 24),(R (R Z5199 u86 86) u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2110,Z6102,Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z6815,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4156 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1265 90),(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2304,Z6228,Z2304,Z2304⟩,⟨Z3177,(R Z6981 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R Z1470 u30 30),(R (R Z5734 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),Z6416,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7159,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R (R Z7506 u24 24) u88 88),Z141⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5027 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z5991,Z1893,Z1893⟩,⟨Z2753,(R Z6710 u122 122),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3875,Z7657,(R u15 Z309 15)⟩,⟨Z1020,(R (R Z5254 u48 48) u112 112),Z1020,Z1020⟩,⟨Z2143,Z6124,Z2143,Z2143⟩,⟨(R Z2987 u26 26),Z6871,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4270 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1344,(R Z5415 u86 86),Z1344,Z1344⟩,⟨Z2347,(R (R Z6296 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7024,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,Z4777,Z676,Z676⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5798 u48 48) u102 102) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2550 49),Z6460,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z7218,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7226 u122 122),(R u1 Z5 1)⟩,⟨Z693,(R Z4792 u86 86),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6482,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3686,(R (R Z7522 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5039,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,Z5998,Z1917,Z1917⟩,⟨Z2767,Z6716,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7676,(R u15 Z320 15)⟩,⟨Z1027,Z5265,Z1027,Z1027⟩,⟨(R u44 Z2148 44),Z6136,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3018,(R Z6883 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z500,(R (R (R Z4298 u48 48) u86 86) u112 112),Z500,Z500⟩,⟨Z1366,(R Z5473 u102 102),Z1366,Z1366⟩,⟨Z2356,Z6311,Z2356,Z2356⟩,⟨(R u127 Z3249 127),Z7034,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,Z7287,(R u65 Z28 65)⟩,⟨Z715,(R (R Z4899 u48 48) u112 112),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5834 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6566 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3739,(R (R (R Z7545 u24 24) u88 88) u122 122),(R u100 Z185 100)⟩,⟨Z926,(R (R (R Z5084 u48 48) u86 86) u112 112),Z926,Z926⟩,⟨(R Z1946 u40 40),Z6034,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z6750 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4002,(R Z7765 u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1086,(R (R Z5309 u48 48) u112 112),Z1086,Z1086⟩,⟨(R Z2187 u122 122),(R Z6168 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u44 Z3083 44),Z6915,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4498 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1402,Z5605,Z1402,Z1402⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6363 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,(R Z7331 u122 122),(R u1 Z45 1)⟩,⟨(R u79 Z747 79),(R Z4937 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R (R Z5863 u48 48) u112 112),Z1783,Z1783⟩,⟨(R u100 Z2681 100),(R Z6598 u122 122),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,Z7575,(R u65 Z233 65)⟩,⟨Z970,(R (R Z5174 u48 48) u112 112),Z970,Z970⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6070,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6797 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z421 1),Z4080,(R Z7852 u122 122),(R u1 Z421 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5359 u48 48) u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2246 44),Z6200,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3127 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z599,(R (R Z4660 u48 48) u112 112),Z599,Z599⟩,⟨(R u90 Z1431 90),(R (R Z5689 u48 48) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2522 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R (R Z7489 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u15 Z766 15),Z4989,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5967,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2719 49),Z6667,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z272,Z3843,Z7620,Z272⟩,⟨Z1000,(R Z5205 u86 86),Z1000,Z1000⟩,⟨Z2121,Z6111,Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6823,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z480 u26 26),Z4182,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1317 90),(R Z5396 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2326,(R (R Z6240 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3211,Z6998,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4747 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1482 94),(R (R Z5748 u48 48) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2539 113),Z6436,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,(R (R Z7188 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z7236,(R u1 Z12 1)⟩,⟨(R Z697 u30 30),Z4836,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6492 u122 122),Z2594,Z2594⟩⟩,⟨⟨Z172,Z3703,(R (R Z7528 u24 24) u88 88),Z172⟩,⟨(R Z885 u26 26),(R (R Z5047 u48 48) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1922 u102 102),Z6008,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2774,Z6723,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z335 79),Z3895,(R Z7684 u122 122),(R u79 Z335 79)⟩,⟨Z1046,(R Z5282 u102 102),Z1046,Z1046⟩,⟨(R u44 Z2152 44),Z6146,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3045 127),Z6891,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4310 u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1376,(R Z5479 u102 102),Z1376,Z1376⟩,⟨Z2366,Z6318,Z2366,Z2366⟩,⟨(R u127 Z3253 127),Z7040,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R Z7292 u122 122),(R u65 Z32 65)⟩,⟨(R u15 Z726 15),(R Z4912 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5845,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6572,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3746,(R (R (R Z7556 u24 24) u88 88) u122 122),Z194⟩,⟨Z948,Z5116,Z948,Z948⟩,⟨Z1993,Z6043,Z1993,Z1993⟩,⟨(R u127 Z2837 127),Z6760,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4026,Z7774,(R u104 Z383 104)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5316 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u44 Z2197 44),(R (R Z6177 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3088 44),Z6922,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4540 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,(R Z5623 u102 102),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6370 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R (R Z7398 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),(R Z4944 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R (R Z5870 u48 48) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,Z6615,Z2688,Z2688⟩⟩,⟨⟨Z244,Z3813,Z7595,Z244⟩,⟨Z978,(R (R Z5187 u48 48) u112 112),Z978,Z978⟩,⟨Z2086,Z6087,Z2086,Z2086⟩,⟨Z2886,(R (R Z6803 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,(R Z5370 u86 86),Z1235,Z1235⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6211,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3152 127),Z6962,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z608,(R (R Z4710 u48 48) u112 112),Z608,Z608⟩,⟨(R u90 Z1435 90),(R (R Z5702 u48 48) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2527 113),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z7129,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R (R Z7495 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u79 Z789 79),(R Z5003 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5975 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2733 113),Z6691,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3854,(R Z7631 u122 122),(R Z295 u102 102)⟩,⟨Z1010,(R (R Z5218 u48 48) u112 112),Z1010,Z1010⟩,⟨Z2134,(R (R Z6116 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6840,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4212,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5402 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨(R u94 Z3218 94),Z7005,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4751,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1530 94),(R Z5790 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2543 49),Z6444,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7206 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7253,(R u65 Z20 65)⟩,⟨Z706,(R (R (R Z4872 u48 48) u102 102) u112 112),Z706,Z706⟩,⟨(R Z1629 u30 30),(R Z5816 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2598 49),Z6540,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3725,(R (R Z7533 u24 24) u88 88),(R u100 Z176 100)⟩,⟨(R Z889 u26 26),Z5054,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨Z2790,Z6731,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z344 79),Z3931,Z7739,(R u79 Z344 79)⟩,⟨Z1065,Z5290,Z1065,Z1065⟩,⟨Z2156,Z6155,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6901,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4426,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1389,(R (R Z5495 u48 48) u112 112),Z1389,Z1389⟩,⟨(R Z2371 u48 48),Z6344,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3257 127),Z7051,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R (R Z7307 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z735 15),Z4924,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u36 36),Z5850,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),Z6586,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R (R Z7564 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z952,(R (R Z5134 u48 48) u112 112),Z952,Z952⟩,⟨(R u104 Z2004 104),Z6050,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2850 127),Z6777,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4042,(R Z7795 u122 122),(R u104 Z394 104)⟩,⟨(R Z1153 u24 24),(R Z5325 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2231,Z6182,Z2231,Z2231⟩,⟨Z3115,(R Z6945 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u90 Z1422 90),(R (R Z5647 u48 48) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6380 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R (R Z7407 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u79 Z755 79),(R Z4951 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1799 100),(R Z5950 u122 122),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2692 100),Z6623,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z256,Z3826,Z7601,Z256⟩,⟨Z985,(R Z5195 u86 86),Z985,Z985⟩,⟨Z2105,Z6096,Z2105,Z2105⟩,⟨(R u104 Z2897 104),Z6810,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1260 u26 26),(R (R Z5383 u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6222,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3164 127),Z6978,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4718 u48 48) u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1440,(R Z5722 u102 102),Z1440,Z1440⟩,⟨(R u113 Z2531 113),Z6411,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R (R Z7502 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z811,(R Z5022 u102 102),Z811,Z811⟩,⟨Z1875,Z5982,Z1875,Z1875⟩,⟨(R u113 Z2744 113),(R Z6700 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3868,Z7649,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1017 u88 88),Z5240,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2138 44),Z6120,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2968,(R Z6847 u122 122),Z2968,Z2968⟩⟩,⟨⟨Z489,Z4250,Z489,Z489⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5412 u48 48) u86 86) u112 112),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2343,Z6288,Z2343,Z2343⟩,⟨(R u63 Z3232 63),Z7012,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4766,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5794 u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2547 49),Z6456,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7212 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z7261,(R u65 Z24 65)⟩,⟨(R u94 Z711 94),(R (R Z4885 u48 48) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1659,Z5826,Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6558,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z181,Z3732,(R (R (R Z7538 u24 24) u88 88) u122 122),Z181⟩,⟨Z917,(R Z5064 u102 102),Z917,Z917⟩,⟨Z1941,(R Z6026 u122 122),Z1941,Z1941⟩,⟨(R (R Z2803 u86 86) u102 102),Z6742,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z354,Z3978,Z7755,Z354⟩,⟨(R Z1074 u86 86),(R (R Z5299 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2180,Z6162,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z6907,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4456 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,Z5591,Z1394,Z1394⟩,⟨Z2393,(R (R Z6352 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u127 Z3261 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R (R Z7316 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z743 79),Z4932,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1753 100),Z5855,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2672 u36 36),Z6591,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,Z7569,(R u65 Z225 65)⟩,⟨Z965,(R Z5158 u102 102),Z965,Z965⟩,⟨Z2029,Z6064,Z2029,Z2029⟩,⟨Z2860,Z6791,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z408 1),(R Z4058 u86 86),(R Z7817 u122 122),(R u1 Z408 1)⟩,⟨Z1168,(R Z5345 u86 86),Z1168,Z1168⟩,⟨(R Z2238 u108 108),Z6194,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6950 u24 24) u88 88),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4634 u48 48) u112 112),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1426,Z5652,Z1426,Z1426⟩,⟨(R u49 Z2514 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z7103,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z7411,Z88⟩,⟨(R u15 Z760 15),Z4980,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1847 100),Z5959,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z263,Z3830,Z7608,Z263⟩,⟨(R Z995 u24 24),(R Z5200 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2112,Z6103,Z2112,Z2112⟩,⟨Z2912,Z6816,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R (R Z5387 u86 86) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2317,(R Z6230 u122 122),Z2317,Z2317⟩,⟨Z3182,Z6992,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),Z4733,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1471 u30 30),Z5736,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2535 113),Z6418,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7160,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z155,Z3677,(R (R Z7508 u24 24) u88 88),Z155⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5028 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z5992,Z1894,Z1894⟩,⟨Z2755,(R Z6712 u122 122),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z314 15),Z3876,Z7658,(R u15 Z314 15)⟩,⟨(R Z1021 u88 88),Z5256,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2144,Z6131,Z2144,Z2144⟩,⟨(R Z2988 u26 26),(R Z6873 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z496,(R (R Z4278 u86 86) u102 102),Z496,Z496⟩,⟨Z1349,(R Z5417 u86 86),Z1349,Z1349⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨(R u63 Z3238 63),Z7025,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z682,(R (R Z4780 u48 48) u112 112),Z682,Z682⟩,⟨Z1553,(R Z5799 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2551 49),Z6462,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z7219,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z7228,(R u1 Z6 1)⟩,⟨(R Z694 u30 30),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2574 113),Z6486,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3688,(R (R Z7523 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z864,Z5040,Z864,Z864⟩,⟨(R Z1918 u102 102),Z5999,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2768,(R (R Z6717 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R Z7677 u122 122),(R u79 Z328 79)⟩,⟨Z1031,Z5266,Z1031,Z1031⟩,⟨(R u44 Z2149 44),Z6138,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3024 63),Z6884,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1367,(R Z5474 u102 102),Z1367,Z1367⟩,⟨Z2357,Z6312,Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z7035 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3533,Z7288,(R u65 Z29 65)⟩,⟨(R u94 Z716 94),(R (R Z4900 u48 48) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6568 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3741,(R (R Z7553 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z937,(R Z5093 u102 102),Z937,Z937⟩,⟨(R Z1950 u40 40),Z6035,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2815 63),Z6751,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4006,Z7766,(R (R Z378 u24 24) u40 40)⟩,⟨Z1095,Z5310,Z1095,Z1095⟩,⟨(R (R Z2188 u108 108) u122 122),Z6172,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u44 Z3085 44),Z6917,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4500 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,Z5606,Z1403,Z1403⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6364 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,Z7333,(R u65 Z62 65)⟩,⟨(R u79 Z748 79),(R Z4939 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),(R (R Z5864 u48 48) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6600 u122 122),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z7576,(R u65 Z237 65)⟩,⟨Z972,Z5176,Z972,Z972⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6078,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6798 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4106 u48 48) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1179 u88 88),(R (R Z5364 u86 86) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2252 44),Z6202,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3128 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z602,(R (R Z4680 u48 48) u112 112),Z602,Z602⟩,⟨(R u90 Z1432 90),(R (R Z5694 u48 48) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2524 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z7115,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z7491 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z4991,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5968,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2727 113),Z6668,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z275,Z3847,(R Z7622 u122 122),Z275⟩,⟨Z1004,(R Z5206 u86 86),Z1004,Z1004⟩,⟨Z2130,Z6112,Z2130,Z2130⟩,⟨(R u49 Z2932 49),Z6826,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z481,Z4184,Z481,Z481⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5399 u48 48) u86 86) u112 112),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2327,Z6244,Z2327,Z2327⟩,⟨(R u94 Z3212 94),Z6999,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4748,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5749 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z6437,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z7202 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R Z7237 u122 122),(R u1 Z15 1)⟩,⟨Z702,(R Z4840 u102 102),Z702,Z702⟩,⟨Z1606,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z6535,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z173,Z3704,(R (R Z7529 u24 24) u88 88),Z173⟩,⟨(R Z886 u26 26),(R (R Z5051 u48 48) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1923,Z6014,Z1923,Z1923⟩,⟨Z2776,Z6727,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z340 79),Z3903,Z7685,(R u79 Z340 79)⟩,⟨Z1048,(R Z5283 u102 102),Z1048,Z1048⟩,⟨Z2153,Z6147,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6893,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z507,(R (R Z4354 u48 48) u112 112),Z507,Z507⟩,⟨Z1381,(R (R Z5484 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2367,Z6326,Z2367,Z2367⟩,⟨(R u127 Z3254 127),Z7041,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3543,(R (R Z7293 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z728 15),(R (R Z4917 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5847 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2647,Z6578,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z199 1),Z3747,(R (R Z7561 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z949,(R Z5118 u102 102),Z949,Z949⟩,⟨(R Z1999 u40 40),(R (R Z6046 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2840 127),Z6761,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4030,Z7783,(R u104 Z386 104)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5319 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2215,(R (R Z6178 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u44 Z3091 44),Z6929,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4548,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z5634 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6371 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R (R Z7399 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R (R Z5871 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u100 Z2689 100),Z6616,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z247,Z3814,(R Z7596 u122 122),Z247⟩,⟨Z979,(R (R Z5188 u48 48) u112 112),Z979,Z979⟩,⟨Z2095,Z6090,Z2095,Z2095⟩,⟨(R u104 Z2888 104),(R (R Z6804 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4126 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1247,(R Z5371 u86 86),Z1247,Z1247⟩,⟨(R (R u44 Z2265 44) u48 48),Z6212,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u127 Z3153 127),Z6965,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,(R (R Z4712 u48 48) u112 112),Z612,Z612⟩,⟨(R u90 Z1436 90),(R (R Z5703 u48 48) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2528 113),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7497 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z790 79),(R (R Z5008 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1871,(R (R Z5976 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6694,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3860,Z7644,(R (R Z296 u86 86) u102 102)⟩,⟨Z1011,Z5220,Z1011,Z1011⟩,⟨Z2135,Z6117,Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6842,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4238 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2339,Z6264,Z2339,Z2339⟩,⟨(R u94 Z3219 94),Z7006,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5791 u102 102),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2544 49),(R Z6446 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,(R (R Z7207 u24 24) u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7254,(R u65 Z21 65)⟩,⟨(R u94 Z707 94),(R Z4874 u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5819 u48 48) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2606 49),Z6548,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3726,(R (R Z7535 u24 24) u88 88),(R u100 Z177 100)⟩,⟨(R u90 Z904 90),Z5055,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1932,Z6019,Z1932,Z1932⟩,⟨(R Z2800 u102 102),(R (R Z6734 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3955,(R Z7740 u122 122),(R u79 Z346 79)⟩,⟨(R Z1070 u86 86),(R (R Z5294 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2167,Z6156,Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z6902,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4428,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,(R (R Z5503 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2380,(R Z6346 u122 122),Z2380,Z2380⟩,⟨(R u127 Z3258 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R (R Z7308 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z739 15),Z4926,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1736 u36 36),Z5851,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2669,Z6587,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z211 1),Z3767,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u1 Z211 1)⟩,⟨Z960,(R Z5139 u102 102),Z960,Z960⟩,⟨(R u104 Z2006 104),Z6052,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2852 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4046,Z7806,(R u104 Z397 104)⟩,⟨(R Z1154 u24 24),(R Z5326 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6946 u24 24) u88 88),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z579,(R Z4610 u102 102),Z579,Z579⟩,⟨(R u90 Z1423 90),(R (R Z5648 u48 48) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2509 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),Z7098,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R (R Z7408 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z757 79),Z4955,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),Z5954,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2693 100),Z6624,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z258,Z3827,Z7602,Z258⟩,⟨Z986,(R Z5196 u86 86),Z986,Z986⟩,⟨Z2107,(R Z6098 u122 122),Z2107,Z2107⟩,⟨(R u104 Z2899 104),Z6812,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1262 90),(R (R Z5384 u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,Z6226,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6979,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4720 u48 48) u112 112),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1445,(R Z5723 u102 102),Z1445,Z1445⟩,⟨(R u113 Z2532 113),Z6412,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7142,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R (R Z7503 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,Z5983,Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z6703,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3873,Z7650,Z300⟩,⟨(R Z1018 u88 88),(R (R Z5243 u48 48) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u44 Z2139 44),Z6122,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z6853,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z491 90),(R Z4262 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1341,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2344,(R Z6292 u122 122),Z2344,Z2344⟩,⟨(R u63 Z3234 63),Z7014,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,(R Z4768 u86 86),Z669,Z669⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5796 u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2548 49),Z6458,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R Z7213 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,Z7262,(R u65 Z25 65)⟩,⟨Z712,Z4887,Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5828 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6559,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3735,(R (R Z7542 u24 24) u88 88),(R u100 Z182 100)⟩,⟨Z922,Z5066,Z922,Z922⟩,⟨Z1942,(R Z6028 u122 122),Z1942,Z1942⟩,⟨(R (R Z2804 u86 86) u102 102),Z6746,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z364,Z3982,Z7757,Z364⟩,⟨Z1075,(R (R Z5303 u48 48) u112 112),Z1075,Z1075⟩,⟨(R (R Z2183 u108 108) u122 122),Z6163,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3068,Z6909,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),Z4464,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1399,(R Z5599 u102 102),Z1399,Z1399⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6354 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3263 127),Z7069,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R (R Z7317 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z744 79),(R (R Z4933 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1754 100),(R (R Z5857 u48 48) u112 112),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2673 u36 36),Z6594,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,Z7570,(R u65 Z226 65)⟩,⟨Z966,(R (R (R Z5161 u48 48) u102 102) u112 112),Z966,Z966⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6066,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2870,(R (R Z6793 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z411 1),(R Z4060 u86 86),(R Z7839 u122 122),(R u1 Z411 1)⟩,⟨Z1171,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1171,Z1171⟩,⟨(R Z2240 u108 108),Z6196,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z6951 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4636 u48 48) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1428,(R (R Z5659 u48 48) u112 112),Z1428,Z1428⟩,⟨(R u49 Z2515 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7419,(R u1 Z91 1)⟩,⟨(R u15 Z761 15),(R Z4982 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1848 100),Z5960,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),Z6662,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z264,Z3831,Z7609,Z264⟩,⟨(R Z996 u24 24),(R Z5201 u86 86),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2113,Z6104,Z2113,Z2113⟩,⟨(R u49 Z2917 49),(R Z6817 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z455,(R (R Z4174 u48 48) u112 112),Z455,Z455⟩,⟨Z1287,(R (R Z5388 u86 86) u102 102),Z1287,Z1287⟩,⟨Z2318,(R Z6232 u122 122),Z2318,Z2318⟩,⟨Z3194,Z6993,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R Z4735 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1478 94),(R (R Z5739 u48 48) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2536 113),Z6426,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,Z7167,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3680,(R (R Z7509 u24 24) u88 88),Z158⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5032 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1896,Z5994,Z1896,Z1896⟩,⟨Z2756,Z6713,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z315 15),Z3878,Z7663,(R u15 Z315 15)⟩,⟨(R Z1022 u88 88),(R Z5259 u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2145,Z6132,Z2145,Z2145⟩,⟨(R Z2989 u26 26),Z6878,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4280 u86 86) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨Z2353,Z6299,Z2353,Z2353⟩,⟨(R u63 Z3244 63),(R Z7026 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z684,Z4782,Z684,Z684⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5800 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6470,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,Z7221,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z7234,(R u1 Z7 1)⟩,⟨(R Z695 u30 30),(R Z4797 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),Z6487,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3697,(R (R Z7525 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z876,Z5041,Z876,Z876⟩,⟨(R Z1919 u102 102),Z6006,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2769,Z6719,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z331 79),Z3885,Z7682,(R u79 Z331 79)⟩,⟨Z1032,(R Z5278 u102 102),Z1032,Z1032⟩,⟨(R u44 Z2150 44),Z6139,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3025 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4302 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1369,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1369,Z1369⟩,⟨Z2358,Z6314,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7036 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7290,(R u65 Z30 65)⟩,⟨(R u94 Z717 94),Z4908,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5839 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6570,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3742,(R (R Z7554 u24 24) u88 88),(R u100 Z187 100)⟩,⟨Z940,Z5094,Z940,Z940⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6752,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4014 u102 102),(R Z7767 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5311,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨Z3086,(R (R Z6918 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4508,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,(R Z5618 u102 102),Z1404,Z1404⟩,⟨Z2401,(R (R Z6366 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z7341,(R u65 Z63 65)⟩,⟨(R u79 Z749 79),(R Z4941 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R (R Z5865 u48 48) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2685 100),Z6607,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,Z7588,(R u65 Z238 65)⟩,⟨Z973,(R (R Z5179 u48 48) u112 112),Z973,Z973⟩,⟨Z2083,Z6079,Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6800 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4108 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1180 u88 88),(R Z5366 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2258 44),Z6203,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3140 63),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z603,(R (R Z4694 u48 48) u112 112),Z603,Z603⟩,⟨(R u90 Z1433 90),(R (R Z5698 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2525 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7492 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z4996,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1860 100),Z5970,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2731 113),(R Z6670 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3848,Z7627,Z284⟩,⟨Z1005,(R Z5207 u86 86),Z1005,Z1005⟩,⟨Z2131,(R (R Z6114 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6827,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4190 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5400 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2328,Z6248,Z2328,Z2328⟩,⟨(R u94 Z3213 94),(R Z7000 u122 122),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4749,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5750,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2541,Z6438,Z2541,Z2541⟩,⟨Z3399,(R (R Z7203 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7249,(R u1 Z18 1)⟩,⟨Z704,(R (R Z4855 u48 48) u112 112),Z704,Z704⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5813 u48 48) u102 102) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2596 49),Z6536,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3706,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u100 Z174 100)⟩,⟨Z887,(R (R Z5052 u48 48) u112 112),Z887,Z887⟩,⟨Z1929,Z6015,Z1929,Z1929⟩,⟨Z2778,Z6728,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z341 79),(R Z3911 u86 86),(R Z7687 u122 122),(R u79 Z341 79)⟩,⟨Z1063,(R Z5284 u102 102),Z1063,Z1063⟩,⟨Z2154,Z6148,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6898,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,(R (R Z4356 u48 48) u112 112),Z512,Z512⟩,⟨Z1382,(R (R Z5490 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2368,Z6328,Z2368,Z2368⟩,⟨(R u127 Z3255 127),Z7043,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z7294,Z35⟩,⟨(R u15 Z730 15),Z4919,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1733 u36 36),(R (R Z5848 u48 48) u112 112),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2652,Z6579,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R (R Z7562 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z950,(R (R Z5123 u48 48) u112 112),Z950,Z950⟩,⟨(R Z2001 u40 40),(R (R Z6047 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),Z6762,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,(R (R Z4034 u48 48) u112 112),Z7784,Z390⟩,⟨Z1129,(R Z5320 u86 86),Z1129,Z1129⟩,⟨Z2229,(R (R Z6179 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3093,(R (R Z6932 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z562,(R Z4592 u102 102),Z562,Z562⟩,⟨Z1414,Z5636,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6372 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R (R Z7401 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z753 79),(R Z4949 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),Z5872,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2690 100),Z6619,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z249,Z3817,Z7597,Z249⟩,⟨Z980,(R (R Z5189 u48 48) u112 112),Z980,Z980⟩,⟨Z2096,Z6091,Z2096,Z2096⟩,⟨(R u104 Z2891 104),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1248,(R Z5372 u86 86),Z1248,Z1248⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6219,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3154 127),Z6972,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4714 u48 48) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1437,(R (R Z5704 u48 48) u112 112),Z1437,Z1437⟩,⟨(R u113 Z2529 113),Z6402,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R (R Z7498 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z792 79),Z5009,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,Z5978,Z1873,Z1873⟩,⟨(R u113 Z2739 113),Z6695,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3861,Z7646,(R (R Z297 u86 86) u102 102)⟩,⟨Z1012,Z5236,Z1012,Z1012⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6844,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z486,Z4242,Z486,Z486⟩,⟨(R u90 Z1328 90),(R Z5406 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2341,Z6272,Z2341,Z2341⟩,⟨(R u94 Z3223 94),Z7007,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4761,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R (R Z5792 u48 48) u102 102) u112 112),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2545 49),(R Z6448 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z7209 u24 24) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,Z7255,(R u65 Z22 65)⟩,⟨Z708,(R (R Z4879 u48 48) u112 112),Z708,Z708⟩,⟨(R u94 Z1645 94),Z5821,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2610 49),Z6555,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z178,Z3729,(R (R Z7536 u24 24) u88 88),Z178⟩,⟨(R u90 Z905 90),Z5056,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1933,Z6022,Z1933,Z1933⟩,⟨(R Z2801 u86 86),Z6735,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z349,Z3971,Z7742,Z349⟩,⟨(R Z1071 u86 86),Z5295,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2169,Z6158,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4450,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1392,(R (R Z5504 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2381,(R Z6348 u122 122),Z2381,Z2381⟩,⟨(R u127 Z3259 127),Z7058,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R (R Z7310 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z741 15),(R Z4928 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,Z5852,Z1737,Z1737⟩,⟨(R Z2670 u36 36),Z6588,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u1 Z213 1)⟩,⟨Z961,(R (R Z5144 u48 48) u112 112),Z961,Z961⟩,⟨(R u104 Z2007 104),Z6055,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2855,Z6780,Z2855,Z2855⟩⟩,⟨⟨(R Z400 u88 88),Z4052,Z7812,(R Z400 u88 88)⟩,⟨Z1155,(R Z5341 u86 86),Z1155,Z1155⟩,⟨(R Z2236 u108 108),Z6186,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3119 u122 122),(R (R Z6947 u24 24) u88 88),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4612 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1424 90),(R (R Z5649 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2511 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),Z7099,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R (R Z7409 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z758,Z4960,Z758,Z758⟩,⟨Z1817,Z5955,Z1817,Z1817⟩,⟨Z2695,(R Z6626 u122 122),Z2695,Z2695⟩⟩,⟨⟨Z261,Z3828,(R Z7604 u122 122),Z261⟩,⟨Z990,(R Z5197 u86 86),Z990,Z990⟩,⟨Z2108,(R Z6100 u122 122),Z2108,Z2108⟩,⟨(R u104 Z2902 104),Z6814,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4154 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1264 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,Z6227,Z2300,Z2300⟩,⟨Z3175,Z6980,Z3175,Z3175⟩⟩,⟨⟨(R Z617 u108 108),Z4731,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1447,(R (R Z5728 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6414,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3668,(R (R Z7504 u24 24) u88 88),Z139⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5026 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,Z5984,Z1892,Z1892⟩,⟨Z2750,(R Z6706 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R Z7651 u122 122),(R u15 Z308 15)⟩,⟨(R Z1019 u88 88),Z5245,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u44 Z2140 44),Z6123,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z6861,Z2986,Z2986⟩⟩,⟨⟨Z492,(R Z4266 u86 86),Z492,Z492⟩,⟨Z1343,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1343,Z1343⟩,⟨Z2345,(R (R Z6294 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7015 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R Z4775 u102 102),Z671,Z671⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5797 u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2549 49),Z6459,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R (R (R Z7214 u24 24) u88 88) u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,Z7270,(R u65 Z26 65)⟩,⟨(R u94 Z713 94),(R (R Z4890 u48 48) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5832 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6563,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3737,(R (R Z7543 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z924,(R (R Z5069 u48 48) u112 112),Z924,Z924⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6747 u122 122),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3986 u86 86),(R Z7758 u122 122),(R Z374 u24 24)⟩,⟨Z1082,(R (R Z5307 u48 48) u112 112),Z1082,Z1082⟩,⟨(R (R Z2185 u108 108) u122 122),Z6164,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3071,Z6913,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),Z4466,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1400,Z5601,Z1400,Z1400⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6356 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3264,Z7070,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R (R Z7318 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z745 79),Z4934,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1763 u102 102),(R (R Z5858 u48 48) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2678,Z6595,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3793,Z7572,(R u65 Z227 65)⟩,⟨Z967,(R Z5162 u102 102),Z967,Z967⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6067,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2880 u40 40),(R (R Z6794 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z4072,Z7849,(R u1 Z414 1)⟩,⟨Z1174,(R Z5350 u86 86),Z1174,Z1174⟩,⟨Z2241,Z6198,Z2241,Z2241⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6953 u24 24) u88 88),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z593,Z4652,Z593,Z593⟩,⟨Z1429,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1429,Z1429⟩,⟨(R u49 Z2518 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R Z7106 u122 122),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7424,(R u1 Z92 1)⟩,⟨(R u15 Z763 15),(R (R Z4987 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5962,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2712 49),Z6663,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z267,Z3832,(R Z7611 u122 122),Z267⟩,⟨Z998,(R Z5202 u86 86),Z998,Z998⟩,⟨Z2115,Z6108,Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6819,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,(R (R Z4176 u48 48) u112 112),Z459,Z459⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2319,Z6235,Z2319,Z2319⟩,⟨(R Z3200 u30 30),Z6995,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),Z4736,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1480 94),(R (R Z5743 u48 48) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2537 113),Z6428,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,(R (R Z7174 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z162,Z3682,(R (R Z7510 u24 24) u88 88),Z162⟩,⟨(R u113 (R u65 Z853 65) 113),Z5036,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5995,Z1897,Z1897⟩,⟨Z2761,Z6714,Z2761,Z2761⟩⟩,⟨⟨(R u15 Z317 15),Z3879,Z7665,(R u15 Z317 15)⟩,⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z2146,Z6134,Z2146,Z2146⟩,⟨(R Z2990 u26 26),Z6879,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z498,(R Z4294 u86 86),Z498,Z498⟩,⟨Z1361,Z5447,Z1361,Z1361⟩,⟨Z2354,Z6302,Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7031,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,(R Z4788 u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5801 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6472,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,Z7223,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38706 ok38706)
