import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s39652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 882782498684698636) (lf 57349)) (node (lf 270351) (lf 963869287243235380) (lf 891820484265033796) (lf 270351)) (node (lf 1126004372998078634) (lf 1080969471201902632) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 105014367027236) (lf 1876163) (lf 1876163))) (node (node (lf 40133852274697) (lf 3162443) (lf 7748515297854340235284) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 79167790317584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113812943986823) (lf 963882476215304236) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957100675276) (lf 108864469516348) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 11745239183) (lf 3383707) (lf 7748542328248197529636) (lf 11745239183)) (node (lf 16107700398) (lf 963869282075574296) (lf 16107700398) (lf 16107700398)) (node (lf 990904631520952460) (lf 9150503897146556252218) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 6789032397843495747592) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 97863514685490) (lf 12282159239)) (node (lf 30239992635415) (lf 7084387479601361141788) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 1004384090159480844) (lf 5973401625) (lf 5973401625)) (node (lf 2105591) (lf 945830694444744712) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3211559) (lf 1098955282677694476) (lf 1204363)) (node (lf 1564823) (lf 963872585778118714) (lf 13288276038) (lf 1564823)) (node (lf 11658630518499183001628) (lf 1080983764853276712) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 7047258149) (lf 122606687289382) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3490135) (lf 1098959680724336660) (lf 1138699)) (node (lf 57727112241161) (lf 7379517363785671557136) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 7527172397661583638574) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 14966882372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956873) (lf 878304191582781456) (lf 765703200144965670) (lf 9731956873)) (node (lf 133603213615283) (lf 981894675969933336) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618214931) (lf 9150512912042392404040) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 6125057697579801018376) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252196339615170568) (lf 113262784528424) (lf 101162049568824) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 7600977378459460927516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374874) (lf 945860934504169484) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056889) (lf 6272631652368769122316) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 747678907909849108) (lf 4630814725)) (node (lf 12953329821) (lf 918844286085726280) (lf 16375513192) (lf 12953329821)) (node (lf 12953526433) (lf 918833285130780716) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 1004403883919212594) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3539297) (lf 7453286336677250744356) (lf 42332338626571)) (node (lf 102816082649227) (lf 1116978477548142616) (lf 102816082649227) (lf 102816082649227)) (node (lf 58829174317131) (lf 9150449850652492824628) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577896691) (lf 1098987173548294214) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 95668450738200) (lf 120957419880486) (lf 12013723795)) (node (lf 64324987412517) (lf 837755296490520604) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443400389) (lf 122606687084582) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410315284664) (lf 6789167505832317108232) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618171440365453450) (lf 109955995164716) (lf 1098979471933636664) (lf 8043618171440365453450)) (node (lf 66524816023605) (lf 117653515894824) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853197) (lf 1004403881905946644) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 91268860657676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 9002812830075578630164) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 1117012567442522202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 927843783054671916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 105015708975160) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3539313) (lf 990882084149493796) (lf 702640716170477700)) (node (lf 61026049810471) (lf 100059182366744) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634058124478159274122) (lf 9150666023434607001652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675405039932047412) (lf 16376389748) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 10537312403) (lf 117660831105048) (lf 93465468174378) (lf 10537312403)) (node (lf 134702591025331) (lf 963856087935975452) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 122604673794056) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056437) (lf 9002839845076273135624) (lf 2056437) (lf 2056437))) (node (node (lf 85837127663781805736230924) (lf 819750800632234030) (lf 111056580591676) (lf 85837127663781805736230924)) (node (lf 136351858475188) (lf 963869282075574312) (lf 136351858475188) (lf 136351858475188)) (node (lf 1585337443753328672) (lf 1004396186398179364) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3457297) (lf 101164465455116) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 891789699013197836) (lf 155655)) (node (lf 188431) (lf 1116991674574110772) (lf 909834882774548548) (lf 188431)) (node (lf 35738222026797) (lf 963880277192015912) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 1098983323445657636) (lf 1892547) (lf 1892547))) (node (node (lf 79791760533807327459983364) (lf 3359055) (lf 108861583835156) (lf 79791760533807327459983364)) (node (lf 127005338427527) (lf 1080943082922639376) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023109831) (lf 1117005965339246636) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 1826876) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3539327) (lf 120957285662756) (lf 11745222791)) (node (lf 16107700368) (lf 900819985864507416) (lf 16107700368) (lf 16107700368)) (node (lf 1504262753983479878) (lf 7527172407557188288576) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7986667575) (lf 76974940848136) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 1116999920441557020) (lf 9002920932959310135346) (lf 13745439023113)) (node (lf 101717107957927) (lf 8855274910680699322396) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 860285394758287372) (lf 8120901705) (lf 8120901705)) (node (lf 2056439) (lf 1098953083654569992) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3522857) (lf 738671706776043540) (lf 1597587)) (node (lf 8191210140627507527822) (lf 1116994973108994106) (lf 108858631192646) (lf 8191210140627507527822)) (node (lf 516151) (lf 819750793317302316) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 860288695306485802) (lf 2007269) (lf 2007269))) (node (node (lf 9597722763) (lf 3391835) (lf 747687704002871332) (lf 9597722763)) (node (lf 57728185999369) (lf 8855337954478412857360) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 7084369478396991160372) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317723713640) (lf 122608700555332) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 720655664502898824) (lf 918841536031588368) (lf 101166210285606) (lf 720655664502898824)) (node (lf 8929043885775664726162) (lf 1117004865827602456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512451469747699730) (lf 9150566955237920948296) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 90169080578056) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959660571) (lf 131948912074792) (lf 882806689014251576) (lf 3959660571)) (node (lf 35737953558581) (lf 9150503880653881835548) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733373595) (lf 990896930777956364) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056833) (lf 7305649320498383061004) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 7231889370199221420052) (lf 13221568645)) (node (lf 352291) (lf 1080973874818842696) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1080962874132037676) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1004410480989077554) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3342691) (lf 801730900605157412) (lf 42334217707533)) (node (lf 1053944579064422562) (lf 100059182333976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033081278475) (lf 8043681235024925491252) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880275) (lf 122609103208522) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 100066497314840) (lf 6789203553321033809962) (lf 14161436819)) (node (lf 64325524332597) (lf 963856087935942684) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832672917) (lf 14965997631) (lf 14832672917) (lf 14832672917)) (node (lf 140754200461496) (lf 93467615510536) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 33537051025421) (lf 113262784528428) (lf 945863679390810172) (lf 33537051025421)) (node (lf 35737953443865) (lf 810743593928343592) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 1004410478975811604) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 7748461254658811691028) (lf 13355786375)) (node (lf 125356406513826) (lf 79167790186512) (lf 125356406513826) (lf 125356406513826)) (node (lf 15369576645) (lf 918839882200645676) (lf 15369576645) (lf 15369576645)) (node (lf 1925323) (lf 1004411580903374904) (lf 1925323) (lf 1925323))) (node (node (lf 918820095354028164) (lf 3342709) (lf 7453367401470543560740) (lf 918820095354028164)) (node (lf 11142328850567594819598) (lf 113254932512792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 7527172402059630149686) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007283) (lf 1098993765584617535) (lf 2007283) (lf 2007283))) (node (node (lf 12147990677) (lf 136352529055768) (lf 891806191687614506) (lf 12147990677)) (node (lf 101716973625493) (lf 7379481341585722294300) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1004411577682149384) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007261) (lf 74772696760328) (lf 2007261) (lf 2007261))) (node (node (lf 88521223348365) (lf 918829992434565166) (lf 14764703804) (lf 88521223348365)) (node (lf 33539064487979) (lf 837769590141796392) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1004403882979688484) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 891789696731414540) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 115458116829196) (lf 1138821)) (node (lf 1319055) (lf 963877534855512118) (lf 134153572876356) (lf 1319055)) (node (lf 33539064438813) (lf 927853678659469352) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 1004403883113906214) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209028) (lf 3539279) (lf 120956211920916) (lf 79791760605869320014209028)) (node (lf 1035923583015338118) (lf 918813493921415184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 1117012562409111596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 12818645052) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 878287698908119056) (lf 945846088681275428) (lf 1187857)) (node (lf 32439284424723) (lf 1116994970222805016) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717255) (lf 9150503900445091135552) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 6272559592575707807752) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 98966985670696) (lf 97863514914866) (lf 31337759285257)) (node (lf 135802102669479) (lf 7600923335263932383260) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495359512) (lf 105012756185100) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023663) (lf 666609714691473420) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 7748371182666264117268) (lf 1409359877)) (node (lf 270365) (lf 918841539252813888) (lf 9002956974950468698186) (lf 270365)) (node (lf 1564855) (lf 918829986595848236) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 891817740988891178) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3277149) (lf 765702100633337892) (lf 11476787339)) (node (lf 1400875) (lf 85764859985944) (lf 1400875) (lf 1400875)) (node (lf 13490503876) (lf 7084387492795500675124) (lf 13490503876) (lf 13490503876)) (node (lf 1974511) (lf 1098986074036666436) (lf 1974511) (lf 1974511))) (node (node (lf 5570224147) (lf 1080971122617221136) (lf 91265371176998) (lf 5570224147)) (node (lf 33538930286643) (lf 1080981565829988376) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134419) (lf 9150566957436944203852) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 9002749773083725561864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361547) (lf 136352529055784) (lf 111063023042616) (lf 10537361547)) (node (lf 35737953558569) (lf 95660598984744) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 1098983321835044876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 738667310608580620) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 6789203541226405904404) (lf 11074183301)) (node (lf 1400995) (lf 1117004870861127756) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 900819985864507436) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 14966734898) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 101166076067876) (lf 81000834017453136196747268)) (node (lf 33538124898341) (lf 112155286634520) (lf 33538124898341) (lf 33538124898341)) (node (lf 129206509478091) (lf 8043699249423435006004) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 14094426194) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496389) (lf 107215269134360) (lf 7231952432688632627242) (lf 15944596496389)) (node (lf 33538661720085) (lf 783712100156801052) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960373522580) (lf 1004392885984198664) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056427) (lf 97865662087176) (lf 2056427) (lf 2056427))) (node (node (lf 51129237020685) (lf 119859854393388) (lf 1098986069003108412) (lf 51129237020685)) (node (lf 94300641436780481642561560) (lf 918829986595848232) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14832738461) (lf 14966489108) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7748398199865981878284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 891794094777925652) (lf 13355901063)) (node (lf 1368103) (lf 1116971880478343184) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1080969471201902636) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 1004418177973239864) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3449251) (lf 8117450188125295378468) (lf 3154255887)) (node (lf 11745419407) (lf 136347495268376) (lf 11745419407) (lf 11745419407)) (node (lf 13758980293) (lf 7527136375461634375738) (lf 13758980293) (lf 13758980293)) (node (lf 2040053) (lf 12818645080) (lf 2040053) (lf 2040053))) (node (node (lf 1677910035) (lf 783715955829489692) (lf 828760191998033970) (lf 1677910035)) (node (lf 828761849185206420) (lf 7084360458003596869660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 945860934235734024) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056879) (lf 107761266884616) (lf 1056879) (lf 1056879))) (node (node (lf 720662262378037388) (lf 1080959579020197934) (lf 120952453791804) (lf 720662262378037388)) (node (lf 67623924949035) (lf 1116992771199516712) (lf 67623924949035) (lf 67623924949035)) (node (lf 843843) (lf 1004410480049553444) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 76971720015884) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 134149814779916) (lf 1138823)) (node (lf 1269903) (lf 878307492936286266) (lf 107759119564868) (lf 1269903)) (node (lf 33538661785629) (lf 1080977167783411752) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3293523) (lf 990873288056700948) (lf 900799099506311300)) (node (lf 22542605918217) (lf 7527082309176361648144) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 1004411581708681284) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784716) (lf 810737552788455440) (lf 990882084955062308) (lf 1224996691971784716)) (node (lf 102816619602099) (lf 1116998268757737496) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998018190) (lf 7896125307828606435400) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846089) (lf 107215269134376) (lf 909828284765143096) (lf 48932092846089)) (node (lf 135801968418967) (lf 7600959364060951412764) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978123) (lf 1004411577950584844) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 7748299120674179547148) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 747678906030800916) (lf 2483134469)) (node (lf 4362346513) (lf 981891934036115520) (lf 852056) (lf 4362346513)) (node (lf 11806492703664705601592) (lf 819754091852234796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 14966669354) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3440993) (lf 8117333094534983532580) (lf 13624500363)) (node (lf 58827831877675) (lf 900805692213133336) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490503816) (lf 8043618184630142189620) (lf 13490503816) (lf 13490503816)) (node (lf 7852679219) (lf 1004418178912763974) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 10939072536) (lf 107763280150566) (lf 10134659219)) (node (lf 33538661834789) (lf 85764860084252) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 9150566962934502342742) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 91268592222216) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111123) (lf 100066497314860) (lf 134152767569976) (lf 14698111123)) (node (lf 66524279136297) (lf 105557411594280) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869901) (lf 1004393986301149204) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 6272640659568023879692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3178813) (lf 97866467393556) (lf 1006706695)) (node (lf 24741763391493) (lf 981902379597906006) (lf 24741763391493) (lf 24741763391493)) (node (lf 1613893) (lf 1116992771199516716) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 1004423675128807474) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 86321394720901) (lf 3441009) (lf 882795691481989156) (lf 86321394720901)) (node (lf 1351104630041640972) (lf 131948911853592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478226456770) (lf 9150512901047276126260) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724918087124272316468) (lf 14967079004) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836929063844724740) (lf 112161125400600) (lf 9002839863767970807850) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 864776894657429532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184144532) (lf 1004400582565707784) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846315707) (lf 101164197019656) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 131954482479148) (lf 108858631045180) (lf 85837127537679366701088780)) (node (lf 136902151184565) (lf 864790088797028392) (lf 136902151184565) (lf 136902151184565)) (node (lf 8657805401) (lf 105013293416468) (lf 8657805401) (lf 8657805401)) (node (lf 3326221) (lf 801717703512834060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 1098959680723976212) (lf 13745036271621)) (node (lf 30239724199943) (lf 7379400270195359711248) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 963880277192015916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925325) (lf 105015709335608) (lf 1925325) (lf 1925325))) (node (node (lf 5301723143) (lf 3187075) (lf 108862657576996) (lf 5301723143)) (node (lf 16174817455) (lf 864790088797028376) (lf 16174817455) (lf 16174817455)) (node (lf 14832738501) (lf 7527172404258653405242) (lf 14832738501) (lf 14832738501)) (node (lf 2007269) (lf 5460866824533992112136) (lf 2007269) (lf 2007269))) (node (node (lf 5838659591) (lf 864780749122306076) (lf 909824986230259762) (lf 5838659591)) (node (lf 1098977826827436180) (lf 9150395794262824747036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553853078) (lf 105012488110088) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974959) (lf 9127526408) (lf 974959) (lf 974959))) (node (node (lf 990878240020267148) (lf 837768497676632116) (lf 134148204068924) (lf 990878240020267148)) (node (lf 138001260109995) (lf 900825483422728232) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 12819136548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 7305793435686459179020) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 882782499758440460) (lf 90117)) (node (lf 516129) (lf 981883685752750132) (lf 9002902928456405270596) (lf 516129)) (node (lf 1126004372998078618) (lf 1116998268757737512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 122606553071652) (lf 1876131) (lf 1876131))) (node (node (lf 40134926016521) (lf 3375437) (lf 882786896731209748) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 810727101253877776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 1080976068271767596) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 122608834625596) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3408255) (lf 909817290588504100) (lf 13892722831)) (node (lf 16107552912) (lf 1080962874132037656) (lf 16107552912) (lf 16107552912)) (node (lf 1695823) (lf 9150512904345811009594) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 630578718649188360) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 1098976173398392882) (lf 14429642887)) (node (lf 65424633258023) (lf 7379535384781250838556) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882121) (lf 1004392886252634124) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105583) (lf 74773770731528) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3309863) (lf 1098955282677825548) (lf 1335435)) (node (lf 1826967) (lf 981886984287633466) (lf 120959567364166) (lf 1826967)) (node (lf 1564735) (lf 1117012562409111592) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1004423674323501094) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3211609) (lf 6272640672762163413028) (lf 2885787659)) (node (lf 31338833158153) (lf 7379535378184181071888) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 8043744282121173909550) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 945863686705791044) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 878307490117713936) (lf 765703203097755686) (lf 9731940489)) (node (lf 133602945163411) (lf 1080973869248479256) (lf 133602945163411) (lf 133602945163411)) (node (lf 63228026183699) (lf 8043744296414825070664) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926621122649) (lf 6272631650169745866760) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 84628054252200188107210760) (lf 117658683621416) (lf 1098979471933276216) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 7896125283639350624284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191309338) (lf 1004418175020449804) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658034753) (lf 6789140486433576091660) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 747678908983590932) (lf 9463472261)) (node (lf 12953329809) (lf 927851487487967304) (lf 120953259130968) (lf 12953329809)) (node (lf 17248559289) (lf 927840484519739436) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 105015306321970) (lf 16040911015) (lf 16040911015))) (node (node (lf 42332338626565) (lf 3162467) (lf 97867541135396) (lf 42332338626565)) (node (lf 129205167055019) (lf 2953117720) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 7527172400960118521908) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846332147) (lf 1099000917913403462) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 107214061027352) (lf 11140923430) (lf 14161207443)) (node (lf 64324987412501) (lf 900805692213231644) (lf 64324987412501) (lf 64324987412501)) (node (lf 14161584277) (lf 14965792828) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284664) (lf 765686707470549000) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 109964249595948) (lf 891820483057057852) (lf 1286173)) (node (lf 31339638497305) (lf 119852807585832) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810651) (lf 105013293056020) (lf 1810651) (lf 1810651)) (node (lf 3326211) (lf 747674509863337996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 828743699323617300) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 1117024662070427760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512599404548) (lf 1080966172666970156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 122607895019576) (lf 7181262891) (lf 7181262891))) (node (node (lf 7526974222789667537028) (lf 3178869) (lf 90166933291044) (lf 7526974222789667537028)) (node (lf 61026049810447) (lf 105557411594264) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 7379535399074901999670) (lf 1679437) (lf 1679437)) (node (lf 16712114419) (lf 122609640079442) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147925139) (lf 119859854393368) (lf 7305793452179133595690) (lf 12147925139)) (node (lf 99517816152213) (lf 981870486713892892) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 882810539452432392) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056413) (lf 882780298319200264) (lf 2056413) (lf 2056413))) (node (node (lf 86322065875085) (lf 837765199141748782) (lf 990902974870536252) (lf 86322065875085)) (node (lf 136352328261814) (lf 981883680853491752) (lf 136352328261814) (lf 136352328261814)) (node (lf 193522637176864) (lf 860285396368900132) (lf 193522637176864) (lf 193522637176864)) (node (lf 3490065) (lf 828739303156154380) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 9002902897670079692812) (lf 155659)) (node (lf 10551816850932691550222) (lf 1116999922052169780) (lf 13154058308) (lf 10551816850932691550222)) (node (lf 35738222026781) (lf 981894675969933352) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1099000915631702052) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 7748542319452104507412) (lf 79791760605864921497911300)) (node (lf 127005875298439) (lf 1116971880478474256) (lf 127005875298439) (lf 127005875298439)) (node (lf 118211393151111) (lf 1080981565829988396) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 122609640030268) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 95668450910254) (lf 11006705700) (lf 13892706439)) (node (lf 1466419) (lf 1116992771199516696) (lf 1466419) (lf 1466419)) (node (lf 1504245711217672206) (lf 8855337980866691924032) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16712130803) (lf 630578720528236552) (lf 16712130803) (lf 16712130803))) (node (node (lf 48929945346069) (lf 10939105320) (lf 11946098738) (lf 48929945346069)) (node (lf 101717107957911) (lf 9150422815860589019164) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 1004400582834143244) (lf 5973286937) (lf 5973286937)) (node (lf 2056431) (lf 6272559594774731063308) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 7231862348601457147924) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 1116999922454822970) (lf 13556711498) (lf 2214830105)) (node (lf 516143) (lf 837765192095219756) (lf 516143) (lf 516143)) (node (lf 1876165) (lf 122606955495466) (lf 1876165) (lf 1876165))) (node (node (lf 10403029131) (lf 3473755) (lf 8117315080136474017828) (lf 10403029131)) (node (lf 10920940896786378440740) (lf 9150485859658302554128) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57730333745161) (lf 7379517383576880857140) (lf 57730333745161) (lf 57730333745161)) (node (lf 202318730371182) (lf 990899682979577924) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 1204243) (lf 927848735286345744) (lf 828753596807315494) (lf 1204243)) (node (lf 8929061900174174208146) (lf 963883575726948376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470512453668770955282) (lf 9150666034429723279432) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024345) (lf 738665111585325064) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6107144219) (lf 131954482479144) (lf 9002893914660080746552) (lf 6107144219)) (node (lf 31339772813353) (lf 8043744272225569259548) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 1004423672578670604) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 7453223273088327909388) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 93468420816916) (lf 10000375941)) (node (lf 417827) (lf 1117002669690388552) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1116991671687872556) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 891817741525762098) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 3178857) (lf 9002812838871671652388) (lf 42334217805837)) (node (lf 1053937981793255562) (lf 102258474024984) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99739700883462732043010058) (lf 8855337974269622157364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880243) (lf 1004423676739420234) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 107214597963800) (lf 801734196187250730) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 981870486713860124) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482261) (lf 1004379691844468744) (lf 16443482261) (lf 16443482261)) (node (lf 2056315) (lf 765686709349597192) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477269) (lf 117658683621420) (lf 107758045659196) (lf 33537319477269)) (node (lf 66524816023593) (lf 837765192095219752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810637) (lf 1004411578487455764) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 7305676342096147333132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 828743702276407316) (lf 11208351879)) (node (lf 125355399856260) (lf 810727101253746704) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495621) (lf 927847081589604396) (lf 13490495621) (lf 13490495621)) (node (lf 1925291) (lf 1004413779926663224) (lf 1925291) (lf 1925291))) (node (node (lf 918820095555379332) (lf 3252619) (lf 107763145932836) (lf 918820095555379332)) (node (lf 11745452199) (lf 117653515894808) (lf 11745452199) (lf 11745452199)) (node (lf 51132458639373) (lf 9150485880549023481910) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662517) (lf 1098993770618060882) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925125) (lf 85764591607836) (lf 11409227818) (lf 12147925125)) (node (lf 134702591025317) (lf 7527055294175667142684) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713690646) (lf 909832137216704520) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140754267570396) (lf 74773770502152) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 121506840682645) (lf 963865988708352046) (lf 852028) (lf 121506840682645)) (node (lf 33539064487963) (lf 864791188308672552) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 105014366797860) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 909804095509331980) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 9395961868) (lf 1204357)) (node (lf 1564833) (lf 1080971125167358006) (lf 945863679793578052) (lf 1564833)) (node (lf 35738221977645) (lf 963882476215304232) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990851) (lf 122606687060006) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3162451) (lf 9932963860) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 1080943082922672144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 1117024657037197356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 134153237332028) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 89619861667856) (lf 9002956954059747770404) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 900825483422728216) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998051014) (lf 7896134310629814681664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880279) (lf 6567707497755597504520) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 100066497314856) (lf 1098976173398622258) (lf 48929945329673)) (node (lf 135802102669463) (lf 8855301932278463594524) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 122604942229516) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 7231790286609372577804) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 738671708655091732) (lf 2483101701)) (node (lf 2214797329) (lf 927847087293972544) (lf 990902974870650954) (lf 2214797329)) (node (lf 1564847) (lf 927837185984806956) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 1004411579963850794) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3318163) (lf 7231889378995314442276) (lf 13624270987)) (node (lf 32438747504683) (lf 783712100156669976) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514207752328) (lf 7379535397975390371892) (lf 110514207752328) (lf 110514207752328)) (node (lf 2105585) (lf 1099000917779185732) (lf 2105585) (lf 2105585))) (node (node (lf 5570256915) (lf 1116999919636250640) (lf 990883183661121574) (lf 5570256915)) (node (lf 31339638579237) (lf 1117010363385823256) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309248211) (lf 9150666036628746534988) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 6272640657369000624136) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643867) (lf 95668450738220) (lf 12348751928) (lf 12550643867)) (node (lf 35737953558553) (lf 98959536521256) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1099000914021089292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018049) (lf 8117306059743079727116) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 801722101559345172) (lf 13221666949)) (node (lf 1466531) (lf 963883583041880142) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 918834384642424876) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1004418177570586674) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720907) (lf 3342697) (lf 828752497295687716) (lf 86321394720907)) (node (lf 24741897609229) (lf 113254932480024) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455051) (lf 8855355988668131672116) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 14966997074) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 109955994902552) (lf 101166478721066) (lf 29139004497941)) (node (lf 64325524299813) (lf 810733698323677212) (lf 64325524299813) (lf 64325524299813)) (node (lf 134155184259220) (lf 1004393985495842824) (lf 134155184259220) (lf 134155184259220)) (node (lf 2056411) (lf 801715507442368520) (lf 2056411) (lf 2056411))) (node (node (lf 51131384569877) (lf 131948911886371) (lf 909835981346619452) (lf 51131384569877)) (node (lf 106115288719541) (lf 1116988373152940072) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827035) (lf 1004418175557320724) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 765688908372852748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 9932603412) (lf 13356032135)) (node (lf 30239724216359) (lf 702640709391581200) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834057990151) (lf 1116998268757737516) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 105015709204536) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3473785) (lf 882795693897973796) (lf 5301739535)) (node (lf 16040452263) (lf 981880382318559256) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 7600923351756606799930) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114357) (lf 134155384815704) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910023) (lf 810737553593761820) (lf 7231952437086679138354) (lf 1677910023)) (node (lf 1098979476296319140) (lf 7379508363183486566428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553951430) (lf 1004418174752014344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056831) (lf 882780299661443080) (lf 1056831) (lf 1056831))) (node (node (lf 8117288054694580748428) (lf 1116988376039227438) (lf 6980042812) (lf 8117288054694580748428)) (node (lf 94905178124558541550665754) (lf 900822184887795752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843811) (lf 891817740586237988) (lf 843811) (lf 843811)) (node (lf 3375385) (lf 990868890009960460) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 9002956940865608237068) (lf 1204359)) (node (lf 1564827) (lf 900827140340645946) (lf 1098986069003272260) (lf 1564827)) (node (lf 95507501207548606221221916) (lf 1117005965339246632) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876069) (lf 12819152934) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3342675) (lf 81370840498196) (lf 109960357789828)) (node (lf 57727112241189) (lf 7896017190651223769104) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 7527082325669036064814) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784712) (lf 819744752043212816) (lf 9003001990056021557284) (lf 1224996691971784712)) (node (lf 100617462112403) (lf 918844280247222296) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092016033906830) (lf 8043699260418551283784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 81372987424776) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 109964249595944) (lf 12348522552) (lf 84626873552489231146975240)) (node (lf 135801968320663) (lf 7896107269240841109532) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 1004413776973873164) (lf 51133398212635) (lf 51133398212635)) (node (lf 1827007) (lf 666609716570521612) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 7231871355800711905300) (lf 4630618117)) (node (lf 270353) (lf 1080969474624847936) (lf 16375513176) (lf 270353)) (node (lf 96718788228421268288241696) (lf 837768490630152236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1098983323848310826) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 765702103586127908) (lf 7453250302387237781643)) (node (lf 58827831894059) (lf 918820090991050776) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490487432) (lf 9150422829054728552500) (lf 13490487432) (lf 13490487432)) (node (lf 7986896979) (lf 122608834773062) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403094675) (lf 13086556184) (lf 9002893904764476096550) (lf 10403094675)) (node (lf 33538661834773) (lf 783712100156768284) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832787653) (lf 9150666042126304673878) (lf 14832787653) (lf 14832787653)) (node (lf 136905775554745) (lf 747672310840082440) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 102265520603180) (lf 101162049798200) (lf 12550627467)) (node (lf 66524279136281) (lf 109955994976296) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 1004396185324437524) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 6789149493632830849036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 7748434233061047418900) (lf 2617319431)) (node (lf 55528357437477) (lf 1117010368419266646) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512800755778) (lf 864793387331960876) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 108807456308923179341512744) (lf 105015306682418) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112709673787525) (lf 3457393) (lf 11006345252) (lf 112709673787525)) (node (lf 1351112876580175884) (lf 136347495235608) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8043708269824413548682) (lf 8043744285419708792884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1675405039932162100) (lf 1564776) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 10182836931262867980292) (lf 112163272884248) (lf 11408998442) (lf 10182836931262867980292)) (node (lf 93091568025198314593222676) (lf 900805692213264412) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 828737104132898824) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 136350381572140) (lf 1098987168514752572) (lf 85837127663781805736280084)) (node (lf 105565532897460) (lf 900818886352863272) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241853473) (lf 1098983322371915796) (lf 6241853473) (lf 6241853473)) (node (lf 3375377) (lf 97865930522636) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293829) (lf 3260743) (lf 7305793440084505690132) (lf 22541129293829)) (node (lf 56628540203047) (lf 7526974222785304559632) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 1080973869248479276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974501) (lf 1099000916973879352) (lf 1974501) (lf 1974501))) (node (node (lf 5301985295) (lf 3219847) (lf 7748524313849688014884) (lf 5301985295)) (node (lf 16174669969) (lf 900818886352863256) (lf 16174669969) (lf 16174669969)) (node (lf 121509793800333) (lf 8855337977568157040698) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547829) (lf 6051162634893771505672) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 11945869362) (lf 5838921751)) (node (lf 1098979476296204436) (lf 6863008536317934354460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909375) (lf 120955406614536) (lf 909375) (lf 909375))) (node (node (lf 990879889489035404) (lf 864790095440904244) (lf 7453376426261984362564) (lf 990879889489035404)) (node (lf 138001260109979) (lf 918839882200645672) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 14966620196) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 7453367388276404027404) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 9002893890470824935436) (lf 155653)) (node (lf 221207) (lf 1080962877555081268) (lf 111063828348996) (lf 221207)) (node (lf 1126004372998013082) (lf 918844280247222312) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 1004423674189283364) (lf 1925351) (lf 1925351))) (node (node (lf 40134926082057) (lf 3391821) (lf 882786897804951572) (lf 40134926082057)) (node (lf 100617059360903) (lf 900799095143464976) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 1117004865827602476) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211051) (lf 122609103093820) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3441023) (lf 8117477209723059650596) (lf 11745222795)) (node (lf 131954281660560) (lf 1116991671687872536) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028197556295) (lf 8043744288718243676218) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 7231754255613330292744) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 1080971123422527516) (lf 107764085456946) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 7527109337371195686940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 1004393985764278284) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105567) (lf 1098953083654438920) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3326247) (lf 6567779561946705330196) (lf 1597579)) (node (lf 1564815) (lf 1080966176089964602) (lf 13288407110) (lf 1564815)) (node (lf 532543) (lf 1117024657037197352) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1099000915765919782) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3277145) (lf 747687702123823140) (lf 5033271307)) (node (lf 57728185999397) (lf 7527172381168909221904) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 9150566940944269787182) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657395039200723048) (lf 1004418178778546244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715085) (lf 900827137522073616) (lf 801731997163995174) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 1117002666804314136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668972421186) (lf 9150548940839411433544) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 6789140484234552836104) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107194376) (lf 119857706909736) (lf 107764488110136) (lf 84628054252200188107194376)) (node (lf 9076653868811560468630) (lf 8043699236229295472668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 105012756414476) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 738667308729532428) (lf 1056881) (lf 1056881)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 6789167512429386874900) (lf 10000343173)) (node (lf 303139) (lf 963880284506996808) (lf 1098999263142838360) (lf 303139)) (node (lf 1153027620231119008) (lf 963869282075574316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 122607492366386) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3195235) (lf 801730899531415588) (lf 24740957921293)) (node (lf 129204361715851) (lf 95660598951960) (lf 129204361715851) (lf 129204361715851)) (node (lf 50032947060747) (lf 7600959377255090946100) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443662547) (lf 14966931530) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 98966985670680) (lf 91266445148198) (lf 12013756563)) (node (lf 33538930286629) (lf 918820090991149084) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443400341) (lf 122608700391487) (lf 16443400341) (lf 16443400341)) (node (lf 136905708437688) (lf 7231889363602151653384) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 33537051025429) (lf 112161125400620) (lf 909834881834975292) (lf 33537051025429)) (node (lf 66524279119913) (lf 131948911886376) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 122605479100436) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 747674510937079820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 7305739396888977145876) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 702640708586242064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758963909) (lf 1116994970222805036) (lf 13758963909) (lf 13758963909)) (node (lf 1958123) (lf 882810542673657912) (lf 1958123) (lf 1958123))) (node (node (lf 918813498284261508) (lf 3277173) (lf 1098968476816998436) (lf 918813498284261508)) (node (lf 11142328850567594852390) (lf 109955994976280) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132458688581) (lf 7379562420672666271798) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712114419) (lf 1004423677276291154) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516339626117) (lf 131954482479128) (lf 107763548586026) (lf 99516339626117)) (node (lf 134702322573477) (lf 1080949679992438812) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 1004410478170505224) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105589) (lf 891787497708158984) (lf 2105589) (lf 2105589))) (node (node (lf 121506572230805) (lf 864786796906020910) (lf 14093533244) (lf 121506572230805)) (node (lf 136352328261812) (lf 1080962874132037672) (lf 136352328261812) (lf 136352328261812)) (node (lf 193522637144096) (lf 1004400584444756004) (lf 193522637144096) (lf 193522637144096)) (node (lf 3522833) (lf 828739304229896204) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 111060070252556) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 837769597188259894) (lf 120959433146436) (lf 1319067)) (node (lf 33539064504365) (lf 1080973869248479272) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 1004396186532397094) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 909808495569223700) (lf 79791760605869319544422404)) (node (lf 819750800901554310) (lf 810727101253910544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489772093634) (lf 1117010363385823276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 14965997628) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 107212047581200) (lf 134151425392676) (lf 13892968591)) (node (lf 32439284441139) (lf 900822184887795736) (lf 32439284441139) (lf 32439284441139)) (node (lf 1504262753983479822) (lf 9150485886046581620800) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16712130791) (lf 630578721601978376) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 13086588968) (lf 11946229810) (lf 18143619751945)) (node (lf 135802102669491) (lf 7379562406379015110684) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901657) (lf 860288693293219852) (lf 8120901657) (lf 8120901657)) (node (lf 2056415) (lf 6567707499954620760076) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3195179) (lf 7305649324896429572116) (lf 1089541)) (node (lf 2214830097) (lf 900827140743299136) (lf 120959835799626) (lf 2214830097)) (node (lf 1581247) (lf 864786790262095916) (lf 1581247) (lf 1581247)) (node (lf 1876133) (lf 882810541734133802) (lf 1876133) (lf 1876133))) (node (node (lf 11476770955) (lf 3490139) (lf 747687705076613156) (lf 11476770955)) (node (lf 10920940896786378440712) (lf 9150503874056812068880) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12101532535098123534344) (lf 7527091336166825705524) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1657395039200723048) (lf 1004423676336767044) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422724115) (lf 963877532305375248) (lf 882796790993616934) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1117005965339246616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698602707) (lf 8043744298613848326220) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 8117306057544056471560) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 136347495235619) (lf 108863999754296) (lf 6107389979)) (node (lf 31339772813337) (lf 8855419025868775440412) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 105012756545548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 90169349013516) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 765693306419363860) (lf 11074117765)) (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 837769590141796396) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 1004411580500721714) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 828752495416639524) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 105557411561496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99740291233316286277107722) (lf 9150485879449511854132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315731) (lf 1098989372571549770) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 102265520603160) (lf 97867943788586) (lf 1220629)) (node (lf 64325255864357) (lf 1080949679992406044) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 1004384089891045384) (lf 16443285653) (lf 16443285653)) (node (lf 8255135803) (lf 765686710423339016) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521685) (lf 117660831105068) (lf 990899676335603772) (lf 51129505521685)) (node (lf 66524816023577) (lf 864786790262095912) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832738461) (lf 1004413777510744084) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 9002839851673342902292) (lf 13355835527)) (node (lf 1026919682161262724) (lf 900799095143333904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 963875879145439276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 12819300408) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3375481) (lf 7748515306650433257508) (lf 1171471)) (node (lf 11745452175) (lf 119852807585816) (lf 11745452175) (lf 11745452175)) (node (lf 1495245658989871116) (lf 9150548930943806783542) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16443662517) (lf 1099000918718709842) (lf 16443662517) (lf 16443662517))) (node (node (lf 810733704834072708) (lf 89620666974236) (lf 11409358890) (lf 810733704834072708)) (node (lf 134702591025301) (lf 6715425576528734748700) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419007622332438) (lf 12818907144) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1056891) (lf 1098953083654209544) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682637) (lf 963877534318641198) (lf 16375513148) (lf 121506840682637)) (node (lf 33539064422427) (lf 900819985864507432) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 122606552842276) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 9395732492) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 120955675049996) (lf 1335429)) (node (lf 1826977) (lf 1116999922186387510) (lf 9002956971651933814852) (lf 1826977)) (node (lf 35738221977629) (lf 1080976068271767592) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 1004410480183771174) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 3227987) (lf 134150351650836) (lf 110510650499205)) (node (lf 8486322024707295297670) (lf 1116971880478507024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 6862999539014284247086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 134155384815676) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 89619861700624) (lf 90166933520420) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 918839882200645656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999912930287337614) (lf 9150666030031676768320) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 102265520603176) (lf 9003001997752602951730) (lf 48932092846101)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 882810539720867852) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 7305577262904345001996) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 738671709728833556) (lf 4630585349)) (node (lf 4362346521) (lf 927848738507571264) (lf 14093582418) (lf 4362346521)) (node (lf 1581121) (lf 1080959575597105196) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1004413778987139114) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3375457) (lf 93469494558756) (lf 11476885643)) (node (lf 58827026571307) (lf 819740897712504856) (lf 58827026571307) (lf 58827026571307)) (node (lf 110514207752328) (lf 7527109350565335220276) (lf 110514207752328) (lf 110514207752328)) (node (lf 1990771) (lf 1004413780866187334) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 89620666875928) (lf 91266444918822) (lf 5570453523)) (node (lf 31339638579221) (lf 1117012562409111576) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 9150548944137946316878) (lf 14698569875) (lf 14698569875)) (node (lf 113643491687329514818043960) (lf 6567788562548890320904) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698127515) (lf 98966985670700) (lf 120958627840056) (lf 14698127515)) (node (lf 66524816023607) (lf 100059182366760) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 860277698713649172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 738667311682322444) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 7305712375291212873748) (lf 13221798021)) (node (lf 1351717) (lf 1080977173353726030) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 963870381587218476) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 105015306551346) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787531) (lf 3285391) (lf 828752498369429540) (lf 112709673787531)) (node (lf 33538124898317) (lf 117653515862040) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410282221707) (lf 9150503893848021368884) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007157) (lf 1564760) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 109962102112280) (lf 828755795830571050) (lf 10182728842672787832836)) (node (lf 64325524299797) (lf 819740897712635932) (lf 64325524299797) (lf 64325524299797)) (node (lf 134154513055892) (lf 860280996443275272) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056379) (lf 828737102253850632) (lf 2056379) (lf 2056379))) (node (node (lf 51131384569869) (lf 131952334995500) (lf 13288128572) (lf 51131384569869)) (node (lf 136901614297269) (lf 819754091852234792) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 122605479329812) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 8117333081340843999244) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 81369766526996) (lf 7305658333200028598407)) (node (lf 30239321546759) (lf 702640709660016656) (lf 30239321546759) (lf 30239321546759)) (node (lf 98531217821735768226848834) (lf 918844280247222316) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 122607895248952) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 3506553) (lf 9002893903664964468772) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 1116988373152940056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738507) (lf 8855301948771138011194) (lf 14832738507) (lf 14832738507)) (node (lf 16712114405) (lf 1099000919389798492) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 819744752848519196) (lf 101167015591986) (lf 3691192343)) (node (lf 1098979476296319124) (lf 7527082315773431414812) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999917328870719638) (lf 122604674023432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007735) (lf 108860778528776) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084564) (lf 1116999921649516590) (lf 134148203937852) (lf 990879889489084564)) (node (lf 94905178124558541550600218) (lf 918836583665713192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1004411579561197604) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 76972793757708) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 990868890010189836) (lf 1335431)) (node (lf 1826971) (lf 918836589504331834) (lf 1098986069003403332) (lf 1826971)) (node (lf 11658630518499585720364) (lf 1080981565829988392) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 7852597349) (lf 14966636582) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960827576454) (lf 3359063) (lf 1098959680724205588) (lf 109960827576454)) (node (lf 31338833174537) (lf 8855247882485865283600) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 9150395804158429397038) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 1004413780731969604) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971768328) (lf 878301992559493136) (lf 1098968476817358884) (lf 1224996691971768328)) (node (lf 133602945179827) (lf 927851479636181016) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 8855355999663247949896) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 666607517547266056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054144109948558278664) (lf 112161125400616) (lf 101160975827000) (lf 84628054144109948558278664)) (node (lf 7010591510958326464662) (lf 8855337961075482624028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 12818939916) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445859000902036996286) (lf 666609717644263436) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 7305658332095684329492) (lf 2483200005)) (node (lf 532513) (lf 1080971125838446656) (lf 14764802140) (lf 532513)) (node (lf 11806492703664705601568) (lf 864790088797028396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1099000916034355242) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3490145) (lf 6789203550022498926628) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 927827290380009496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 1004423676470984774) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013707411) (lf 10939105304) (lf 111061815083046) (lf 12013707411)) (node (lf 64325524299827) (lf 810733698323644444) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482323) (lf 122604673818632) (lf 16443482323) (lf 16443482323)) (node (lf 141303956283577) (lf 8117315064743311228936) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 105564055535660) (lf 1098979471933505592) (lf 14698111115)) (node (lf 35737953542185) (lf 112155286667304) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241755165) (lf 860285395295158292) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 747674507984289804) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3309885) (lf 801722103438393364) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 1080983768276009050) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953832472922519257092) (lf 900822184887795756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 1098983324385181746) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112710479126669) (lf 3482023) (lf 945846087204700196) (lf 112710479126669)) (node (lf 1433647) (lf 95660598984728) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 9150548929844295155764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724918087124272316468) (lf 1826920) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931263069331460) (lf 113262784528408) (lf 93464394432554) (lf 10182836931263069331460)) (node (lf 101716973740197) (lf 918820090991181852) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 1004403881100640264) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 8117396129536604045320) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 136352529055788) (lf 13556596796) (lf 85837127663781805736280076)) (node (lf 1116998273120780468) (lf 918833285130780712) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 193522637176920) (lf 1099000914557960212) (lf 193522637176920) (lf 193522637176920)) (node (lf 3408145) (lf 828739301277106188) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666164741) (lf 3293511) (lf 7453367392674450538516) (lf 22541666164741)) (node (lf 88859811120685952419553314) (lf 7895909104260166680592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118211393167559) (lf 1117002666804314156) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974477) (lf 107764957872188) (lf 1974477) (lf 1974477))) (node (node (lf 9731956875) (lf 3416479) (lf 9002902910864219226148) (lf 9731956875)) (node (lf 16174817425) (lf 918833285130780696) (lf 16174817425) (lf 16174817425)) (node (lf 13758931085) (lf 9150485882748046737466) (lf 13758931085) (lf 13758931085)) (node (lf 2007221) (lf 6124949611188743929864) (lf 2007221) (lf 2007221))) (node (node (lf 12282159251) (lf 918823944650850332) (lf 97862440943666) (lf 12282159251)) (node (lf 1499191) (lf 7527091322972686172188) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 1099000913752653832) (lf 5973401673) (lf 5973401673)) (node (lf 14093889000144529899582) (lf 9127657480) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 270363) (lf 900818886352986164) (lf 108864805060676) (lf 270363)) (node (lf 138001260044443) (lf 927847081589604392) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 945860936114782244) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 107761535320076) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 108861046964236) (lf 286725)) (node (lf 221199) (lf 1080971125033140276) (lf 7748542345840383574084) (lf 221199)) (node (lf 35738222026805) (lf 927851479636181032) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 105014367158308) (lf 1990887) (lf 1990887))) (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 7453376399873705295892) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 918813493921382416) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 1080977167783411756) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584211047) (lf 1564732) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3506559) (lf 11006574628) (lf 13892706443)) (node (lf 131954281660560) (lf 864791188308672536) (lf 131954281660560) (lf 131954281660560)) (node (lf 43435743043599) (lf 9150566947541339553850) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896983) (lf 7305541231908302716936) (lf 7986896983) (lf 7986896983))) (node (node (lf 963870385950048390) (lf 1116982328255512604) (lf 882803389405626418) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 7600896313666168111132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 860280996711710732) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105535) (lf 990866691792273416) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3424553) (lf 6789140490831622602772) (lf 1335443)) (node (lf 1826959) (lf 1080971125435793466) (lf 9002956972751445442630) (lf 1826959)) (node (lf 516155) (lf 810743593928343596) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 860285396771553322) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3359067) (lf 91270471270436) (lf 5033517067)) (node (lf 57727112224777) (lf 7600959357463881646096) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 6863008549512073887796) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657395039200723048) (lf 107764958036036) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715081) (lf 918823943845543952) (lf 828753594928267302) (lf 10805715081)) (node (lf 8929061901273753084066) (lf 963882476215304216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470404365078690807826) (lf 8855419050058031251528) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 738665109706276872) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 131952334995496) (lf 882806687940509752) (lf 1269787)) (node (lf 1515577) (lf 8855355975473992138780) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 122604942458892) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969217) (lf 7231862344203410636812) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 765693304540315668) (lf 11074084997)) (node (lf 319523) (lf 981894683016511560) (lf 134148204068952) (lf 319523)) (node (lf 1597507) (lf 981883680853491756) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3309923) (lf 8117369123332002562084) (lf 42333143965709)) (node (lf 837765199679471754) (lf 98959536488472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979639883) (lf 7896107282434980642868) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 1004418179181199434) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 107214463729688) (lf 990883184466690086) (lf 14161240211)) (node (lf 33538930286613) (lf 927827290380107804) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482309) (lf 122609640030271) (lf 16443482309) (lf 16443482309)) (node (lf 140754200477880) (lf 7305676339897124077576) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129237069845) (lf 113260637044780) (lf 13153894460) (lf 51129237069845)) (node (lf 66524279119897) (lf 136347495268392) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 882810540257738772) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 765688906493804556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 101165002326036) (lf 11208302727)) (node (lf 98967120789636) (lf 79167521751056) (lf 98967120789636) (lf 98967120789636)) (node (lf 112713432342661) (lf 900825483422728236) (lf 112713432342661) (lf 112713432342661)) (node (lf 2056427) (lf 1004410481391730744) (lf 2056427) (lf 2056427))) (node (node (lf 918820095555379338) (lf 3309941) (lf 7305793448880598712356) (lf 918820095555379338)) (node (lf 11142328850567594852366) (lf 112155286667288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 9150449851752004452406) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641320629) (lf 115461539561554) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312389) (lf 136350381572120) (lf 882798992432857130) (lf 10537312389)) (node (lf 134702322573461) (lf 1116978477548273692) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617969311018801217558) (lf 891817738707189768) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2105565) (lf 9127297032) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230797) (lf 878307492130979886) (lf 720956) (lf 121506572230797)) (node (lf 1531963) (lf 1116991671687872552) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 860288694903832612) (lf 843877) (lf 843877)) (node (lf 3391763) (lf 882782497342455820) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 909804096448970764) (lf 1106053)) (node (lf 1319063) (lf 878307492667850806) (lf 13154189380) (lf 1319063)) (node (lf 33539064504349) (lf 1117002666804314152) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 1004400584578973734) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869320014209030) (lf 3490127) (lf 9932832788) (lf 79791760605869320014209030)) (node (lf 1035927981531652258) (lf 900799095143497744) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7896134315035445444742) (lf 1080983764853276716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 122610311200828) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 945846087607533604) (lf 7600842263877932630150)) (node (lf 30240126951443) (lf 963872580610506776) (lf 30240126951443) (lf 30240126951443)) (node (lf 1504262753983447054) (lf 8855355995265201438784) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16712130775) (lf 6051198663690790535176) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233365) (lf 95668450738216) (lf 134152364916786) (lf 48930482233365)) (node (lf 101717107859607) (lf 7527136358968959959068) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426767385) (lf 1004403881369075724) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056383) (lf 6789068428839538032652) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3244331) (lf 90169885884436) (lf 872488965)) (node (lf 4362346525) (lf 918839888039215168) (lf 13556842570) (lf 4362346525)) (node (lf 1564859) (lf 900815587817930796) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 1004410480452206634) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3244381) (lf 6789167521225479897124) (lf 13624254603)) (node (lf 10920940896786378424328) (lf 85764591550488) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 110514274869385) (lf 9150404814656219037748) (lf 110514274869385) (lf 110514274869385)) (node (lf 202318730371176) (lf 107764958167108) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 11140562982) (lf 5570207763)) (node (lf 1482805) (lf 981902372551442456) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9150548943038434689100) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943320) (lf 738665112659066888) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361555) (lf 136350381572136) (lf 891813887195267128) (lf 10537361555)) (node (lf 66524279136309) (lf 9150666010240467468316) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 122604942589964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105537) (lf 7748371178268217606156) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 765693307493105684) (lf 13221601413)) (node (lf 1368227) (lf 963882483530252364) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 864791188308672556) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 1004413779524010034) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 7231952429390097743908) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 109955994943512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416455883) (lf 7896125296833490157620) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 107214866432024) (lf 828755793951522858) (lf 15944596496403)) (node (lf 64325255864341) (lf 1116978477548240924) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184259268) (lf 860277697908342792) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056435) (lf 801715504489578504) (lf 2056435) (lf 2056435))) (node (node (lf 33537050976269) (lf 119857706909740) (lf 107759119401020) (lf 33537050976269)) (node (lf 66524279021593) (lf 900815587817930792) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810589) (lf 12819005460) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 93467883945996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 882786895388966932) (lf 11208417415)) (node (lf 1026919682161262724) (lf 918813493921251344) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 981890277923356716) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 14966784056) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 3424633) (lf 882795692824231972) (lf 1140973575)) (node (lf 16040452267) (lf 131948911886360) (lf 16040452267) (lf 16040452267)) (node (lf 1495245658989821964) (lf 7379562422871689527354) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16712114405) (lf 122610311200856) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 89620667007004) (lf 93465468403754) (lf 1237015)) (node (lf 134702322458773) (lf 6862999529118679597084) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 14966390792) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056887) (lf 7305793433487435923464) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 981880387217866798) (lf 115454627168316) (lf 121506572181645)) (node (lf 67624059232299) (lf 1080963973643681832) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 882810541331480612) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 945832893065166860) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 9396092940) (lf 1597573)) (node (lf 1269911) (lf 864793393975787578) (lf 990899676335767620) (lf 1269911)) (node (lf 35738221912093) (lf 1117004865827602472) (lf 35738221912093) (lf 35738221912093)) (node (lf 1597603) (lf 1004411579695415334) (lf 1597603) (lf 1597603))) (node (node (lf 79174032212100) (lf 3277139) (lf 945837292588253204) (lf 79174032212100)) (node (lf 31338833174565) (lf 7379508356586416799760) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 891820491177246788) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224988445433233416) (lf 783715955024183312) (lf 1098968476817227812) (lf 1224988445433233416)) (node (lf 92487031319405306755432466) (lf 1080969471201902616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998050958) (lf 7600977402648716738632) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781975) (lf 666607515668217864) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188937) (lf 105564055535656) (lf 882806686598266936) (lf 31338296188937)) (node (lf 135801968418983) (lf 7527172387765978988572) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278171) (lf 1004410478438940684) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958111) (lf 81373255860236) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 9002749779680795328532) (lf 1409392645)) (node (lf 270361) (lf 981890282822516800) (lf 14764703832) (lf 270361)) (node (lf 11806208975238779568160) (lf 1116988373152940076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 12819185706) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624369291) (lf 3408225) (lf 765702102512386084) (lf 13624369291)) (node (lf 32438613270539) (lf 864776894657298456) (lf 32438613270539) (lf 32438613270539)) (node (lf 110514207752328) (lf 7600896326860307644468) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852679251) (lf 14966898758) (lf 7852679251) (lf 7852679251))) (node (node (lf 82814444134824463330082835) (lf 107212852920344) (lf 1098969576328626214) (lf 82814444134824463330082835)) (node (lf 64325255864371) (lf 1117024657037197336) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605092909203) (lf 9150566958536455831630) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445145505848) (lf 747672308961034248) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 98960543219756) (lf 12348883000) (lf 12550627475)) (node (lf 31339772715033) (lf 102258474057768) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1004392886789505044) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 9002749775282748817420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3440955) (lf 7453286327881157722132) (lf 1105927)) (node (lf 29140078370853) (lf 1117005970372755534) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1080963973643681836) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 122607492595762) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093899) (lf 3375473) (lf 9002839860469435924516) (lf 112710479093899)) (node (lf 33538124849165) (lf 119852807553048) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314768011) (lf 7896134304032744914996) (lf 129207314768011) (lf 129207314768011)) (node (lf 1675405039932162148) (lf 1826904) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10182836931263069331474) (lf 109964249595928) (lf 828755796904312874) (lf 10182836931263069331474)) (node (lf 64324987297813) (lf 837755296490553372) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269451923604) (lf 860285394489851912) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846315739) (lf 7231952413996934955016) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 131948912074796) (lf 108857557303356) (lf 85835946946058649289785356)) (node (lf 136902151184567) (lf 837768490630152232) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 765688909446594572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3342661) (lf 81370840268820) (lf 1122313)) (node (lf 56628540153895) (lf 6641530507245635469328) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 927851479636181036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974507) (lf 1004423675531460664) (lf 1974507) (lf 1974507))) (node (node (lf 5301723147) (lf 3539321) (lf 7453376408669798318116) (lf 5301723147)) (node (lf 12953444497) (lf 819754091852234776) (lf 12953444497) (lf 12953444497)) (node (lf 13758980237) (lf 9150449853951027707962) (lf 13758980237) (lf 13758980237)) (node (lf 16712114357) (lf 134153237332072) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 9002839868166017318962) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 8043591149838238384156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1004423672310235144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 891787498916200456) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084556) (lf 819754099167117364) (lf 1098999263142838332) (lf 990879889489084556)) (node (lf 102816351084699) (lf 1116994970222805032) (lf 102816351084699) (lf 102816351084699)) (node (lf 876579) (lf 1004413778584485924) (lf 876579) (lf 876579)) (node (lf 3424537) (lf 1098955282677465100) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 76972793987084) (lf 1597575)) (node (lf 1237135) (lf 927843788759089210) (lf 9002920943954426413126) (lf 1237135)) (node (lf 11658617006051033448476) (lf 1117010363385823272) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7047258181) (lf 1004418176765280294) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960827576452) (lf 3424599) (lf 990873288862040084) (lf 109960827576452)) (node (lf 57728185999399) (lf 9150395787665754980368) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 7379535394676855488558) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040714415) (lf 13154902084) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 837759150552727568) (lf 6789167522324991524902) (lf 9731956877)) (node (lf 102816485367955) (lf 963880277192015896) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026216531) (lf 9150503904843137646664) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 666607518621007880) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210772) (lf 113260637044776) (lf 990893079265771576) (lf 84628054252200188107210772)) (node (lf 9076653869361651925158) (lf 9150485866255372320796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 14966423564) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8658034801) (lf 6125057699778824273932) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 91269397528596) (lf 4630683653)) (node (lf 10805813393) (lf 1116999922857476160) (lf 134155183489116) (lf 10805813393)) (node (lf 11806492703664705568800) (lf 900818886352863276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 860288695843356722) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559947) (lf 3514795) (lf 801730897652367396) (lf 15944059559947)) (node (lf 90068884532266470469812234) (lf 963856087935844376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033081294923) (lf 7527136372163099492404) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 108864469794886) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 13086588952) (lf 11140792358) (lf 14161191059)) (node (lf 29140480991253) (lf 819740897712603164) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832787605) (lf 122606552866852) (lf 14832787605) (lf 14832787605)) (node (lf 140754200477940) (lf 747672311913824264) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698373275) (lf 107215269134380) (lf 990893080071340088) (lf 14698373275)) (node (lf 35737953542169) (lf 113254932512808) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567303803656044572) (lf 1004400583371014164) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 801722104512135188) (lf 4764852231)) (node (lf 88255274414894044227608610) (lf 1080983770423492698) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681079912863791333380) (lf 918836583665713196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205353373736) (lf 1099000916571226162) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112710479093893) (lf 3506545) (lf 90165859549220) (lf 112710479093893)) (node (lf 25841409253391) (lf 98959536521240) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634058123378647646346) (lf 9150566944242804670516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1675403390463279156) (lf 16376127604) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 99516339626131) (lf 117658683621400) (lf 990885382684377130) (lf 99516339626131)) (node (lf 101716973740181) (lf 927827290380140572) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 105012487749640) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846119099) (lf 828737105206640648) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663780156267462668) (lf 810743601377476654) (lf 945866977925742652) (lf 85837127663780156267462668)) (node (lf 1116998273120780468) (lf 927840484519739432) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 193520221224992) (lf 1004393987374891044) (lf 193520221224992) (lf 193520221224992)) (node (lf 3440913) (lf 7231952416195958210572) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 107762072190996) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 9150287701274697891856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486189767) (lf 927853678659469356) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876173) (lf 122608700391484) (lf 1876173) (lf 1876173))) (node (node (lf 9731956871) (lf 3359103) (lf 111061680865316) (lf 9731956871)) (node (lf 12886327440) (lf 927840484519739416) (lf 12886327440) (lf 12886327440)) (node (lf 14832738445) (lf 8855355991966666555450) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 6272523563778688778248) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 990889780730888242) (lf 14429642899)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 860268902083624972) (lf 8120901719) (lf 8120901719)) (node (lf 2105595) (lf 134149546344456) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 900827139937992756) (lf 7748524331441874059332) (lf 270359)) (node (lf 855786745484361882) (lf 981890277923356712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 1004418176631062564) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7748515293456293724172) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p39652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ec136538b807e4e2636e8461270f21d44735385825a339a9c1c2ed01620b2a9c0c26711cd4dfe33b867b0c314df60de809ea6f7019c03984b6a6f301cc3248494a6ef094c3aa874f06594dd60848105005511862248460a6e7005c3009278a6e3182400f92e2a6db1ea42f0533fa6da4cfc56783b317d94cfe1e4933ea6df1d4c2e4876aa6db2c4c67283b717f14dae1268047268e4da62fd9278a6cf06f407e8228900b08c446081db10da201267bc23d19ed4d963aa8400a6c7410489881cf1f851a3e348868f0c314d8645c88ef91e223ba9afd35f26c22b341da8ac8a6c30f341dd8beaa6bf0f3c1dc83cb160d24ee9af893b079a26629afc3cf079625429aec06726b7011404b535985d60b22588cac11622104457853198c664c629a8c83b10dd339e224803f02b24c6c2304c6599ce4d425cac45708a215525c5cc65172a2e2c2048b66a6af175438b84830af126c64d88a3f079225a267bc7a90bc24b4421e4c6599ee31cc2058c64a6ab182400f8292880710bc2015353808e019c04b4ce799ce0f241d98bf099cf300c1db8ce6a6a32c2c56d83b116314d3e00b801f012d4d369a29346a697006c04b5349865a00ac16081bb08094d1e0338292a68b191c321879c862b092c18a4cf78822105c67b53438eaa100a680cd111752102c68052c98f5a4b229a0c7af08894cfe58483b116254cf63169278a67718ec02e865d011a4a0646887cf91661f3a41ad28110694ce607882e8a66f08fc2e89332880b10bc2025335885e1d542025333836607da998c67501720b32137c24d0c620d94137532f848e016c141532d8c3e1972995c69d0d3218622c8c55d0b214ca65528b97018a31d2900d3292432128c9005329895212749145327958229c40628af09f1f4c9c0cc81931f1d4c9e7f181911f354c96254861f08c141167a0904503264552991d25726464c9465483cd195d4c961d983bb19814c8e92b8b0515ee0ed457c53218f121dfc3a3531f8492029c15f531d849a4c7243ac8b310e91fbe319805504d9099e45987ee809b0134133531d809a09ba952c44909d6074495292bf263721dc3f8c85f0fe14c6602a9278a4cb192493253178f1e1e2c14482f4a62b1a2c21580f105cd4c4e34586aaa6071e942f1436f849a0dbc98153119056204a987c83b0fd14c3607587ab0f394c2e22985d70baa1252984c2f50166043426e5307814e0af241dc8f910754c161268369260701441365301820604a297fc1490a710e162148384a5fb1f2c43852cd884a4b3297dc03508bd4be6229806d021a1252148c24f00e60bcc1484323805649ac19183a0a5ef02bc26d52f5836a06c426d52f38baa49b401581af04514bc643092ef920220d2976c213044a04a2975c5e303b24ba645b87ff91fa1ffa973c7a50d12143c35692e5a5022222075c7510e9e1862073c0e7002203aa971c24f05214b8605784dca4cb093c93252df8356168a96ec68b0d594b6e345827305d1145e2eb810d0a2d4b6605784dea5af19a434052d5847a4b34969c5e325a321a445ec8bf11794b3e0269278a59b08f421f52cb8e9a06b41f952c98d1e1e72963c05308d94b161368055258701442ac52c18de21daa0fdc6d102920ca20fcc1f9041a07ea95fc343025a056a95ec62104c54aee31f806108f54ae614c8261256f022c95ac8150f9723ec3e552b38a3a153a3a4c7550f391d163a487810e894ac644e89010fe54abe153826088b7112422d52ad8086048c07252ab848a0d4c168826488c7112423152a98d460c0a3dfc7bf11ca1b7a953c71b030a0e82952c623007e118a951c12f02b54a86312835704c94a7e38d81850aed4a760ad929b90321fb646a87eca533082c45488fd10114a5e027846ca52b05dc381929383461cdc47ac7fb117e23d2948c42902ea1c141c38737108a2404476409f8ea616c204ec09f001e0272941c45525054a3e944816ca50719d405c84dc8ebb1d742004007800e0014941528d815a0bac165528b82da0084944812501c14a2609d8139045149fe2b8871c903f49fc40f426b849a00b4316826a8a2f1a7c28b52878bae1a7c28d528584a60d9c92a52838d720c52412c5d70a2d1f163e2882490fb208c459887ca503240446b488191f2220243cc63124ed1ee63dc8878a4ff23e4465488791ba221a415c8f91055225e3df8896a4fb18ec23c48cd8cba1eee3dd88cca4f709341b48266905b09341334821904223ec4165279849a09aa41ec8f9103d20be41e88eb105d49de126826ea4eb08dc03f92738bc649c608e926f91761f8646e87e0a4db05fc0c1802aa4d706040be802aa4d31d4c0da85b0a4cf03c408d526580e60a4a931c5d3099e145a21ec42508794986345925f8f4a08ec92ec5e30f8f22ec3e388db0d55496e1af813d065149660628112a4af495c92c83c7075e2c1a92cd25719ce0eb458c525787820ea41df8b0aa4ab04f43638328a4a7083c10b81f6a4a32ca42c08d2ea49f06c40da84dea49b187439386d6a497084410c81f6a2ef126c25484a51eed09861228260a17b42f49259176a49349249268331068a430a926d17b0666436a925d24b21ca0ccc8c150bda17a0d2419883452195492e19b834d217d45de92590bda2ee0cf41a990bca2ef435c19c9176a49743348b88341234549268ba90d10672466a22ec44908b9) (ReplayFast.packedGroup 6 0x4a29f0ccc1047a33843d38c4b19764f8418084330bca5004666858b1609500611f80dd025233045f38a0b1412024c04a8b0507ca0f242c08fe119ba0b4c23292f322a64ffe05c8500a7eb1a249fa8c9ca7fb133c2d953fb8caa1aa29e8c23127a14fe63448cd8a7ef4fc466c53f599b24fce2678516a7e308ec07986890d56237c3f1888f0236143c9f7c07708de12ca9f6c56d19b94fae26781bf0ebe16ca9f4c47d0a321e442bc46af91b61aa635787710d514f9e11885e2a7cb08bc9f1c7a708794f860768101193a1a2c15982e6a7bf1f8c43453dd847a1ea421e8869117a17949e6857d0b72337466f93db8baa14b4934483385b620cc43353d98f5210f29ebc51706054f560239276a7a7119425d53d1a73e4ba40ee53cf8f6e1fa40ac53cd8f524b4c21e53cb81e614329e4c67d19c14f1e3f0811aa78b040c93153c3a76a1ab29e0c8db0d594efe0d481dca77b02bc07453bb83ba4ba42f153b990d623829dbc7b710dd4ed69d785e4a7671fec43453b18d121ab29d7c8bd11bd4eb644487da85d31a3417442af855e1a9c41488e0a757046c9d4c7e50d594e9e3f08802a74b225c43953a389ce43aa9d0c8710f7619649b3c6a306114d7e27f80e6a6b34e7c9a6d26f02354d263168268a67706d466f5339816202e4412527384760324939532580c6019411453098f822032938d271273d4c1e10588c6a5f7046435587e58fca2382975c6930a314b5600c8096a593188c9c452c588fa15e2960c0f302354afe023882ca57b2c141f0858119ba061438d929f0a5e0e940a4832aa5730524368832aa557094c9a4528b80964a2a191c431064549862dc9260a54b128c99d52a1849e4d3294ac23125d54a4622a9308a51b00cc95c527d849a4b12632c587252926c61dd9290884b109496a493b8ba64d9a484c0352649241e3a892c8920b24ec4d84903849e4d62480c42b267123fe9af8c6491fb112497d48fb807e4a9247cc663260d23c6225927c91d700f495048e58c4a4aaa46ec245257922fe01f92be91671c3439f48ad8f564b02436c25125190976122825c887f109421f42e788560b9a15fc249057d0af612482bc88eb112c23a447b889611ea1c3c429070d0a06123828084fb091c13e427f848e09fa141c24705050ba621582e885cb10ac1724263848a098a12fc24504bd09961228264862f092c18b443b884a10ea21cc425087110de212843688bf112422f4529889e14a223bc44b08ed11e622584788a4b113c2924527889e149a403c86d100d21ae436886a909f21b4427482990da20a23f2c86d0fc9082e45f820a911f22fc447485f917e22b23f1c8bf0fc51fee45f87fa801b217c006481d90be20723ecc85f0fb11f4642f87d0907f217c41f47c191661f023ebc8b30fad2266459889891b7237446d488d91ba223243fc8dd10fd20de46e883690672374419484391e2210a44fc8f1113d04de47e8136915323f4454488591fa221242ac8fd10a9210647e8840906323f441848c39202230a3e1c9010f85229e48088a6913b240444e488992022222429c90110a52116480884491ab235447248b191aa22c2452c8d51149216e46a885a915f23ac45747d591d61f52451c8fb1145214647d8850902323e440847b791f21eda449c8f911251df6484877c9193240c3be48c7920e1df2462c9050ef9230e47f877c8bf323142fc4811918617e2407c8c90bf1203646385f88417203c105480b901a082a403c81104151f9e405820a8f87201c10541378fce04da006c7c300191f063e0800c8f7b1ef400647b78f6e00321f9c42707e50fd621383f48997113426544cd889a1332295c44f0a554e0e1289382a6fb174c9be536d847a4db29b2c42f26c9027e2e9809ea68310b49a05347849e4d1a9a1c42f26854cde06e9336809b0934026539f84764c0a9cec7a925994c7e331931ea62f042498b52f588aa4bd297bc45525ed4bfe36892fea5b3115496c52cb884e4b2a970c45525c14aee22592baa58f1144963529788a24a5a3aec42f0eb949a62e49268a4f7014493d42f588660bd2134c24d04d1146e2eb851a858f094416342cb84a20b2a164c251059111b6228846c8b5b174c2d644e188aa138226dc45509b5136622a84d8a4b7094c92d525584a6495228ac5d70a29144e2eb85128a33175c28c439f88620e7a1d1c43107450e9621883a4880310bc20043ff885e0ffa149c24f05250a3e127828e852b093c14a42cd84a20b32192c25306490ca612983288a73115c29c428d849e0a32249c453092515ee2ea857a8af317542bc45778baa15da1cec43107390e8621883a0865b094c196432784a60c9a195c25306550b3e12882ce892b114c24a449188a61242246c4530919123e229848e89bb115426e44df88aa137a2b9c5d50ae515d62ea8574888b10b422252638d26498a2dac5d30b6916c62e985b08b5f174c2d745b38ba616ca927c455249d4de62299378a6ab18b4967533184a24cc230bc61726a90dbe318836e8fdf09343f7529f8baa4a7a0fdc25303f54a9e21892a6a73701149a5816ca733067c92cc8b90fef23c43fb41d7845a031492c820703ad0a463248290901320241055397807e11829cad31b08c14e4e0978ce6904f23c44135391909a228645f88a0909323c4424538fa70e1b729c6c1b303e109b6146828f001e)) (q (ReplayFast.packedGroup 6 0x3e5c0df85450b611abe318826885b32de411882d919824f342dd8cdf0f5219f49fa8ce085b301ec5f382d9024601342b3cf6721b60a9c8f542d980f6312c17e8ce105ee327434587a504863a1c7448b7904623fb4355867f11be235c13488bd25de436c2f182d303a250348398129008a4a3a03dca9f189632bc11d86af19824af466a807b036a06cc66f8cbb0b7210249e6407ba57a1f9421986af198201ec92a80bd195e312c54f8a0b14120b6467087ad0d2a2f9c0268567081232ec3aa840508061dac05686c701ca4dfc009804b065207d438c82150f39159e11d93d921b621a43f191eb054e047216cd2bd19aa1f9465786af19821ea403d9255017a2a7c11d8c4b27f24d9c2048cbb0eaa101415880ad05de0394016804f009607d410a8b05285a333416c93f10b72336466f851924d211bc23e851d19ba16040bb85e50ace4fb644f88b8a6cf2a7c657823b0fca495405e86af19821ea495e8cd518964fe474493d9279a50fc43288670b720824079889f11b6337c66c86ab24d21a7c28c87790a3a14b423793eca57b19f467086af26cd1f9665786af19821ea492a80bd153e08eca0c83048d5f01ec92a80bd195e2a7c12087af0fca0be46708be7009a1abc9fb92bca853120428c53f7a4aa1f9417c8ce10f4a2f9c05e8a9f04764fda9e4d26b07c11abe3d286ae8fcb1ebc657824100f6495405e8c4b153e3274a3887e5257b3354930c5b919be174ca3347e5993a4f2454f8caf0476495405e80f102321f6c9778c4b28524c5465d82b128dd01ee92a80bd153e32bc11d8c4b0b6e17440f385c9291a51c466a8cdf1982327417c8ce117ce498493887e500f632ec16c8755291549566578c4b1416282495e8cc1291a07e4a4a8d9f1fda36742048cbb03661d5420183090f5a1dac36392550d624dfc38c879ca92b4af454f8c4b01923354a49c67d0611523665787a9153e08ec62585b70ba217249e685e319aa102445d80c919761f84a3881b30eaa101408c8c9d05860b0407984df0a2e336295eccaf189609049a0948d03f24ccc0fb927b197606c495e8ce105f23274a48d49305660b1c7e752bd995e0904a4681f703624ccc65d934103f249ec54f823b18961e9495e8c9d292650a295ecc4b291a32bc120934103f249eca4892bd153d524e65d8c4b193a0b1c15990b505ae456aa48d01523d2523e16b9108a91b2a7c657823b189616dc2e885c919aa337c0649471193a0be46708be724e249843f2807b19760b643b181b329170ac420252a99efa3ca414d8f388d5f08ec35785e2995f312c54f8b79018a4aa46708caf1982105c7f6944b8cfa039a657d2a919c21ac49548ce10f5a312c54f8b79018a32bc2de867d19a94aa66258a9f16f2031411686a32552330418284170f4e3fb421e80e701e6336427b8516a553512c9548be701ce312c54f8b79018a08b43d293f789ee13f43f2851727ee3332357d271221222ec15386aea897312c5bc8a9f018a3fb42088cbb0eaa1ebca2590150ed616ec0e98cdf1f2e06fc2a2809ea8972a7c5bc944b19aa4aa462580c5045a16dc9cf88bb0fc204640798cd909ea145aa44d26f2891520e1519108a4c34e7c45a88a70e9a06b4a1292610b463364a418c9ca82f22a445b541581e604629fad415282e4fd2a43d42f08c1521634480f325f5520e25e8516a903227445a85e4a8ff1b2c38e547d8b7a105c9e652f381b24bca96dc68b25b620d641a86aaa8f749ac0fd5479835e06c4015533b8b6e16e499d53138f4a16f42f188bb11b60bdc9898c9ca8ef06d40fb47e58caa020c35487e5023951d634484bf28e9202e3f0880aa8eb1aac972850ca8e722a44455471847603c408c87db0fc24bbc45d85e30ee20b9c15882b3197651be0d99334a8db06bc0b081f4a57b0e9c5f385b70476282c50481f9266607dc0a681af0362059c58283e1005601fc14292bd28d7179492c81a4a8d3235c3555467836a49a4a32d36f0a8a07d29fcc0ed021a4fe497d541998963274a0c8409197606cc99a80ad0cee0b2aa31c7130f39518625f945f8d1a1432a2ec6cb0f39516e34682e685b31e949cf9271116e22ec418888511b60b6427786ab0d520a9c313868704c6514c996545984824ccaa2bc05124ed515632e94538f762052a28c869289f22f42f2533ba67607daa26c0f10d164bea657c22d085a0be464e8be7189603c408c87db0fc24bbc45d85e30ee20b9c48082b1056609cc65d8caf0eaa4cd4200820d043a4d041c6879ca897031c2de87a517ce49d4582544981e20462a23c8bb11b61f8445a92ef01e21a2c96e89010542046aa22c09f03f64d0aa21c78b0809510633582c8a87f08e4064843c90ff21fc45d543d8102046aa1dc23d279950e69da86aaa86f08ec040858b286b179492c81a2a867037c0b381f2a8630314a14542f903a21daa16c0810b160474a15d26f0bc950a607882b302324c54a13d2ef0fb550963a684bf0b45508e21d93b3a766068aa10d26b0745507e07d850ea83b1d7c2da53d1846203149cf93d11176081c3f08118a8371c240bd856aa7971a249e5541981e210f621e93df0231505e3459415a7ca504e9dc86aaa82306fc2d953a783ba4e9c08c540f88ca12caa06c0ed02060b9c3468cd8a81711fc30c540980ce4b8aa03c177034550160da85b2a807192424954018432) (q (ReplayFast.packedGroup 6 0x17ec1475453a8a6196aaa5d545028e2c9aaa4c00f08d9551e3db881304c555162ad857f24a154b6a27884caa47386ca969522aa5718741a1952aaa8711ec2949541912e21eaa9fc62128aa2372a9ec5b9166954ee30e865d119e54e646a86d6aa6f1ea42dc8424aa6b4ad413055318f0e10c43ca842d2a614a9630e8725254954ce07d820aaa630f8c1ed952f8dee1cfa94dc12d067e4a6aa96c4310866003c146552b8d72545a44cc899103554a63e0881aaa4f1e3c10d85410a8e16c2a91d52308d9549621884330c9201cc14a552388624994a6d84b8aa4319a496c551f83320232a8ed48704c9546e0348492aa331efc40c55178e4a1b72a8ac42f0862544e0a486d106595446024846caa1f09743ea80ceaa1b13f423640038006001415f882f062d542e09182fea9ff10bc21994feaa13004493c550798e60ecc62c5505885e10cca205381a702056240bc6c7064d1f563ea8816aa07129c23055018e4a01eaa7fc0ad058d4a6e0ac929b11b953f601e81592536098aa7dc49b0c764cb2a7cc041295553de35f81350a5153d60ca8158a9e7235436e54f184ca1b74a77c8d5103153b62178431064e0c942ff94eb802649daa74d4e107b9539e08886a3060d4e469c8856aa9cb53941d883b715f1539656383b317b1538e218842d07b553863c387950e7d537e37883dca9bb011c43c54db886210cca6cc067051952c62c394b0887b08e421e54d78082116ca2ed42f04c115ee29b857a8d9f1b3ca2e54d5a0ce46e41ab90d0a9a700f412e54d18dd21be499554cf8e06160c397545f81f6517aa66c0dd299708fc0fb54c9894a4cb2a63c033054618941a694c5811a4ad413154c380b600d404692fd08b953060df875f0b6152fe3d594bd8de21d0aa5dc0fd01fe00aa9efd3df087d52e638c83a4a96f16e425f922ca82b08eca0a54b584761792a59c70902f60e1aa58c1770e0615a2a57c84910ad52b618586d506f152ae3138460a95322e445d88ef11b61cdc352c7790d49529e935802b06360e82a52c5890b1a15fc2b98b1ea91b0eeca4654a3877605d438283869363194c4d8549b91721792a4ad495293552862c5858915813e6e0e981d51f354ec632993b0a92b162ca4a549f830a15eaa1ac2372869527611b81a2a9375264692858d163d52662bf85811649525e11b9406a92b16242be8b32a9231c0c3994c5582ea05dc62a548d82ea520a0a3c58d24a1050e0a381430451522e2968572a90b05a40f854838f4208dc2c69434a8fb10bc0d98228a853042c3499428a86706cc20253dd8b9a50cc9ee802a94170b2c34b8a0aa8f71a7c0868518a4ab05ec92a53d9865e4eb485e48558a9a1daa1fac23d056610243a681ad27b20fd442a8862a8eb02b4a38c66b059551a697882e6a8cf08f49ec540b83664d0a504c21927061012267c5cb0ea6133c504867f0b5a0864299867928161452a0cc8c328d150463d2823b290950360bd8709041621341c2480b901604620c5c23b02361f6c3f087c31176062c2f253fd8a5a15da9fcc05b05014fde04081a2a7eb054c11581daa7e31fec42653e1911a22ea9eec1af02c207ca9e4c17704154b2e18692caa7670c341f953ad827a0c929b3c1850af14cee1199484a627115c22a85aea57b06cc0fa52618412046a92ac70907093a1e45a85e299c313540de85b299bf006c0b64cd599aa068a66ec807112133669d6811a920309c44804cd58fee1f9a666c07f26993306296929e9977117c06787d910ed32763dd8870989707e492581f702520114049947897cf4ecc21f4b79808a4c940154b05808a2a7e9928096941719d44124a098ea64ff216cd265097101ee03d82d9047e2c146608a9f01ba048c66a8a0919c21eb45f3804d16f249843d48f7b29061092504c2d900f62a7c06e8cd5023e03640698b051982312c11f8a0b141232746668409197610bc0d9934319b216e466f85d324d251ec1144cd98f523b64212822924d623fa666cc9d00f60b6454f80dd19aa2c146608123047e3a249ee943b199a16e466f81b524d207d42a184ba993b01ec16c8a9f01ba33545828cc10f5208f408f80bd0b6e17242f18cdf116e22ec44288db09da1aac25e84bf0d06209466c4a9f960a3304625807b05b208fc54f8ce105f632745bc933303ee32ec0d88409195f0acc163915a953f2c1466082d9047a312c03d823f0d462a7c5bc933303f232ec022840928764f64416933b10d2218486d8cd5117a4bbc9f04b05989601ec16c823f1416282421682fd05ee338464e868b160a037406980d9023e013466a934127921e9435588df11ae22f49778b79195e16e466f85d3036a08a2657c5e323d2442410082d105cd2de62e782d8960b01ec17e8ce105ee327434582d9047e4d043d28b7919aa4cec35588df117a178c11b8b0496f33274625807b05b208fc2e8933703ee07e465d81b124f6524254fc2d90f4a01ec11f8129260203b49258cd90ba2172466a947519bd1f961688fac85b32de416c8cd5189601ec118947d19820bf4670807b04624c4a16ccb7900f608c462582d9082e10446608cbb05fa0bdc3aa8ce1193a1e9434587e50d56237c45e85e30b6e16ec66f84f728211f9603d8c4b16f20b6420b8cc105fa338417b8c9d0d161e942088cbb0eaa1ebc11886ab11be22f42f185b70b7607540e9876b19be) (ReplayFast.packedGroup 6 0x21e02d8191010d356e1978357102d164e2c98d5b1d5d0aee13d82bb1021356e218842f275a0d7c1978331086610b40208e3711d2207413182971ab6542c6c64e37886210bc9d68dfd250a3bdc35a832f0dbd356e19882970532356a2c9c331085e10c414d8e9f0082164c9428dfd275a1ad4197835f11ba206446a8edf1cda367639386dc8b27373c74f804106620a6ca8a8ecd11ba206446a85931da235b635b86de8b2736742c994ff1c6d164e02083310536237440d887504ce164c760812b0892056c23189090386138c6b64593903621d41338449066218f42178431025e056c23189090386138c2c9832d1adb004c01080e3024635b22c9c6b50d8e164a766c42f08620cbc1ab8351064e1b1c749459388920cc412388131036224c40888750a56198c23185931d9a138ca90528189ee548270dc59509990f7e24d845e86630f7c19884fd1c36536c9768d4e9c03022c940865a9acf1cb432e43319c36536ca6f8e9f1c36380476d862107be138ca928d6708be35b443b881d1c36537c7008edb0c420954153833111b9537e70080411d3e380401c83df09fa36729b4c63b0cb538066fc8e011c353bc609781589dd7098ca17845e9dcf04bc760c42f0862545419686c71dd53a6e97e84609d2f028c0528e2d2a9e3a6a725c03508c24bf404543df9c3638041ef487b8f7e21ea713c2a9006a21dc43887d10f7602341dd932c9c130eec1e68c4e9c0310c4219828d001e10c42199369051d359e24d84a91acd357e007927887bf548c1ef8d5f0c42187c6f74d5f9d5e189c70343df87be3b6a6aac8490fcd353e219842d05fd0f7e70d95231a9e0f7c1988d5f1c36548c6aa871f2a4a10c421994db051e18d47048e01054e1bdc6bd4e0180823802704d5230de63ac26aac71f2a4a10c421994db051e558c31a8d551d2e358c72382a709465154aa64d55aa4a01046aa8e0184c63a4440a8d670f7612a49964d5f9c36548c6a783311c4e380422480411aaa098c40d887512120cc46a78d5529b6357a6b5c6a30d01357e0208263103621d4a928d671aaf126c2304d5580821124122842f086210cc153828d051e536cab19553003218146ab82cf0d7235546af88130f7220443318d6a9abf10bc21982cf1aaa23946af4e01aa46386c7048e1b2a46392c70082629c97386ca9295231d2e18ec40a87bb1c96557432d4e4b902a1eec70d95252a463a5c31d843108661a8c725865d0946358c03382951d7f17ec740c6050d01392e218842d0e4e0f8c7324e279c36548ca92955b1c36548c6a783df0662389c020846110ee207413182a729b61bf46bd4e27aa461bf47584e09854e555a700c0332aad37f621784311be704f41964de382ee52446dac8f5033d353e1ef83311bde353c6da4dd98cd24b826dac431085a23fc1f18de69a9f54946f98e0709361c7ca6d8d4f2ac600d46f186f708c2382443986b929e50f7e1ef83311bde3764a928df31c0e126ca6d8dfd1a9e36d470084b703262bea6f5d4e517a937667038e0929c201ec3928e0087bf0cc4a928dd907be3afc74b84490082536c7408d6687bf37ac7138e4b086210b499183df1cf1392e3c3879529d21d02713c7870f2a389c39f8e4a9d230104ab682629c9710c421683dc9c7f01740464e278082112c3c387950e8201eca6d8e811af61c9c6ad4dd98662549471f8dd9007a0cc4a9284491c4e3afc7258e81854e098c40d88751211392ea9295509c4f389c24d849d1d81389e36a8e271c963b04ab382a529b6538c6ad4e4b825a55ac67381931de138c601e8191054653126ecc3312a4a3a4472580771c621274ab58dd904421e542bc84b71de2331c2ae85451dcd38c603b86d51c4e0cc4a928ebf0952541471895251d0210bc1f484b71965392ea928ec11c965542760d4db1af1392e36a8e911c4e549421784310866126cab382a51c960a3414794db0032181416784b71aaa0fa46594e91aa4a38fe74b8deb9d5e555c31d8431085a0a9c01984a304c620543dd865d0e3e4c8c1ef8e6486630cbc76083311bde391c19c8e7c86630cbc7608e3f1bc60cc46f394e91c7e0cbc7608de31bfa36d419d8dea9bfb3804a928df329b6353c02e80351c0e126c31d94df10de15143dc8dfd0aba11ea198c3311bd538fe1978e3f1c4e0ce41998e4b1d21537ea928461094e4802748c0412a4a3a44740849b08c2539ca6d8d5e9c97536c7258ef7054e35ea725c431085a392ca6f8e789c970a9c6af4e279d8254947258e5b1c4e0a9ca6d8d569c4f389c020956f04c1389ea828e2705a2390aab7c49b290d38fe1978ec10daa0d041a68e3f29d310c421694e8aadb20543dd94faaad7010424d82a729ce1182ab4c0412ac9558e21784310866558c14655678082126cab2d48704c5558e00d832d0c0e0a3aab0c05d2abf06440464ec1885e10c42198327064a181c00d8294902f10bc2188eb1102e391a725c42f0862392c40b8ec0aab7556c74b955d8946555aaadd525093612a4aa855598146033aaabd4db1ac555561f48c5c9ad754942188433051a0a3ca6d8057003218146b38d6b09ba126c28188f0aaa7549421884330c6a18ec14a80671acd5546a6d8d66a9cf00cc31d84a300ba10cc216887710e21f443dd808b29ce196aaa7c42f086619d405c82ceaa9b00cc1a088dcaa47386ca9184330862)))) (q (q (ReplayFast.packedGroup 6 0x2cd42dd94011581516e59a85bb158150060b481f4a67703eca2d52cd808e09ba6cccd990bc536be98d81549b371ea496680fb0d1a51a26c5cd8b087d36669d786ac9b174f04433472b88b217542eb8daf0c3e527c6d395411b16548c6cd871f0e5a1cac6c7836d28021184437883d2aa2352c99d8d9926f2361464b837d07c14cee43b87d1267555461b682230baa1e4c2eb804507c255441d2806726f25482aa8c215043a04f40b6854b03ed4cee99d8e3ea80301041b78d829b37550422c8d8b2a4636bca4f861f2802234443a845b09c653846cd854b1b55548e6d785d50bae0dbc6c1829b054e36146a5806726f20114a90c4b10135362eaa08da71b5e527c30f87850f2636cc39f87252a460cbc6d193890082362c6c14da38baa174c35a86b71b4653ce09f85389b170cbca4f861f2a420d8c6c78d8b29e61ae4a0086dd2a8f2354467552380f6364c1a99522aa83369c6d7949f0c3e1e143c98d81007e118443988d52a8236cc39f87252a8e01ec1aa8d92aa8f1c9419786e0aa8336046d795470dee00fca4f861f08c218a443b87f12a82364c1348d8306a2554c0ad55479b0200fca4f861f08c221dc3f884592aa2555caa3807aaaaf550401f832f02b6364caa9c1d30ed236aaaa8cd81007e527c30f846110ee1fc422c8da71b025504aa89547aa8e364aaa8c58d02b1551e6c085d50ba60cec6c586c70ed215440a48538aa8317542e9812b025e04b46d18d8b0da214e2a91d4571b055486197836906d60d746c08db31b1600fc35c87bf08c1546622b92feaa170df418a54f3854a0aa46c18d4b29db011c99e54e786ae098a99dc8710f7621dc3e8886f0f7218ec6bf805d0cb64cec04554e59b324de46c254578c5a515aa70c5d30bae537e33484d8a93f17542eb84970952126c6a58d99280701a424754018c3e17542eb94fb1b324de46c2863d0cba125c254848f00d2352a6cdc4e509d6366a9d2c70302ee1e8c1e6843f10ca1fdc44f88ef034615ac2518736a6131d7c0df8404800f188c47188e7107621d40038460a53b01cca014ef78f621d1a3a4c7ad0e913b9e22d8edf993a196a76dc4a50c3e3b46396829f0cb93a4e10694009cbb1874a8b4e5b80c209fa72ac29b0501386e05284e91c3536c616b8db09c8718341664e3ba98213826fcc35305ae09926edc7530b59370e33586809b7b0baca384db186a2073c94e82649b5319a426e4d91859618149714d898cea137a6c3c1b50b6935fe31d84a300ba11e26bcc3890525325e31e93f8992b55042934b6d87120ca2211c71b293d0b3e246849500d212ea13dc04104c909de01c80331e0907169d2846281eb37e404382770082189c07a81c51b1235fc6c88d87067e04b4132881b04ce0b3c0ad41c5838a09ec19c833f1b8509ee31380411af2206c43a84611daa129476d41c58c4e01046de8e4306a235e440d88751cb6118207ac62700820de46d48db101ea39746bc881b103221d446a81c508c1072e2e781f4838b1b842c48e5481eb189c0208449066210bc2118433085a3b446ed8e93025a35e4409881b103a099c0ad81c303a6072c0e28b6d070209ec6588c95192e03d440388c10f52178a13dc1c316da0fa413d8e3a9da31ae431380412a3235e26d8cda90c4e01046c48d911b0e36c413286b92a3136a66d48dbd06ae397213bcdf9010e09dc6ca4eab85363aba13bce470662371c13b837f1cca10c421683db07c61bdc1bc4277866210cc21682770532542c6b14277825a0cfc01e82771d6239f47558ed104b93aae0968813103620ec133831502b61afc0e98ea30a7a3aaa13bc6250d72098c18a883b102509d6123827504ee4c226d4c341067e376a64bc62700821124123827304f2551a463c1350d7e14aa407d533118d0b3e0e987691b5109ee1988247085e10cc21683130816325c13d8279101e1edc33080a1059d361e16895051b0d3b4616894ff1c593b360c9808c9cb739542528e5a8017002c18b4d79866210cc2168263053635e417f4ea790d623da41fc317107e203a71bc8f710d610fa6bdc7a3087d329e35c83430c461b7a5b6c42f086210b46538ca908162db23e2c7c510ed021e0438d7b1bf11efe3df88729a9f06446a74d7b9b9e35ec9aa8db09b9f10bc21886c706ca0c9a6bdcda126aa35ec6c68dad86ba53b26d2c83d04fd3686217843106c64eb26bdc213043636440f883a70daa10bc3c38795085a36b43a087271715353e2548ce6810f0c2c19880870c4e18946ca88171d620cbc1b0836729fe399473e8dc71c5a0a5c01e8d7b05a2534c40d826702b206547534087810e353a6b8c013004203926adc01901c9164e9d28528810f164c6e783311c6e0a5c0888d5b00820d2c131881b10321f3c46a80871b423694198804102220a5c1a5826310361f3c043887504ce35c42314d7b82563b9a6b8c4e3069601040919515085e10c46b88d7b025e1b1c0ad832d03863b06009802101d13696a8a81231ada35c26d0c33100820a5c1a582631036099ca8a8da1025e05640ca8da49c6f164c73695151c6e155274fcec104c538de21784310d8e0d841934d7986620a640918d789ab7164ca8a830b066236547518dc7007a356c6a78e9f1d82098c14c8e369d831adca8c4e9f82220c2c6ad803d0662205c75883611cca0a5c131881b0f9e021c71bc1231ac5) (q (ReplayFast.packedGroup 6 0x17545e08bc70afe3aa4aba8ec88a4300e476e862104461e143c983a3250a1d042908e671cd63844273829b28b914863c28215054a2ed45e383b5088a2ee21efc0390c42091409e955704a6152405e82270baa08742e985d726f2148c05d83df054a0a9c65d8e671ce239ac7348d5d0892139c24d80a5008a019c22f802b10de27444e48521139932ee1af878d043a0e2420293ac87bf00e43108261103621d41ef8e9d1aae3ad21efc6210072098440d88750ba62f0c2eb8bbf097e3a841ef8eb68a47175c2ea93790f0a085433582eb120651c40508019051a0e2418c844505fe044465d85231d1132ee01c86211cce39ac73484e7093632ea291c2a5068a2eca187c7b70a462042004c0bd042a0874004830f1bae37340f98cdd0ab134862ea85d70c7a18ec6dc93791b9533762748ddd1dba1e143c98dd50e7e1c946908cdd0bb611946a24cdd8956127c6a695771b95176e2dd8b9e861f00246dd830f1d8a33742748edd0f0a1e4c39f8ed70a86175469085951a62176c23292509a8b16ec5d44d318956127c6b995771d7134862ea85d31a6234e4232857d0bb533766dd8009061e3b1427485431dba49f47798eed0b2a17542e9857f0b12348c2328d2c8bf317e439387251ce917e6779872d1cf5176e2ea94991a4917662ea85d70c7a18ec70c93791d69166e66e850c8a43148423987b68b3303cc11d8561a856046a066c07f019914162ea85d70c7a18ec263ce1526f23a62187cdbb00123b743c285d50f26175c39f8e1b1d3a3acc7548725061e166470a85050b2a131c7528497093e3bd474c8607091914162828ea8898f18f412387250c3a11342ca8ea51dea131c35a85ff0bf220443dd88e30cba1b7414d832f0ac116667598ea90e4a187422685d50ba6175c9bc8e990c7614142ca8ea508ae4bfc77a8e49098e1ad42ff824b1022238c36e832f068215869ea8df08a0b17542e98d390b022cd2187cedd1d663aa439280a5089a35143c987850e7e17542e985d71aca00bc255830f1c2a4de474c84b71a4234a469285070a0a176c2ec859b0b32158c2b09306861f3aa42558eb30e4a18742ea85d3048e18f4150805b0cba232c467883d0f6e235464b854f08ae4bfc77a8e490d6a0c3c36e4e1b8f2600243c2873f1b763b749598e1b24fb1c9476b4e1ba4fa386a710c5d50bae38849bc8ebaa5673b74959863d0c763af2959cedd1de6129401d861f2aa221bc43b87d10f721e4c3c2873f1c361cb473d854f1dea181c2ff92b308de53cc71293051c1612c42c695431afa0a9c71f5543808a54e6033809aa9e715fc95d52b38baa175c1678ec2a4fb187c2f7863d0c763af401d95392aa13af62ea85d71c4a4de47614e1b89d600ec30f8449017a17542e98ebd1d9e3bccaa8886f1102386c2a7845725fe397c1258811098e140469844c78baa175c2638d350b02557277ac5d50ba653ca70dc5d50ba617d435a8e1b29e63bb275ec03b0c3e554443988d51d7a153a765c13d06553af630f85d50ba604fc29c86b50dad36ee0048edd0baa174c7658ef50c3a36ec75e8ead25663b9422b92ff027e396477785390d72129439285ff27120cbc1a0927d1c094ace76580091dba3bd46dd92b31d7b3b7477a861d0f0a1e4c2a18ee50e7e3bbc39295430956127c6bb95771d79550e5b185d50bae550c2ae8ebd26f255dc7118d7700b60a8432e88d10f9e160404655438baa174c2eb8d391a4a34d423284bf1a5d36ee5b18001000a00ec0178ead1aee150cabb8ee51dde3af435b855d093e550a5b1c5d50bae18f431d8e2326f23af2004cedd0012375c6e684e9014a36ec5b185411b92187c01d955110ee1f64a8480d096c7375c05e8215043a07cc6e985950ba62d8ca84c1d51b890996310803904c936ee00486291b8a0b5416b8dbb1b6e09a433586290f1a08741b284032a120b326a1c595118d14961f4931e84f71b1c09e8367065500262a2854d1dba00241b78df11c0a37fc6fb861f007613acaa8859510e622c46f681d50b7d002676e854d0a8a002405e8215043a174c0fb827b1d4a3a747568e7f0b2a07545b1427b8072188413d84612aa21294777427b8072188443788771102224c3ec881d04f60984152829b054e395427380a501a2033c0888d431d1e3a2c2ca85249cab3a1419c8e548a4b1b5446385251cab38647358e4f07124a12292c8c709ce029426580d1099a033c2fa8111045a03cc2958131026614946a1c1d51aee4d7471145259a860d644208808801300e431085d50bae0b5c73f8e8f1d1a3a2c74285952aa221bc41e88811126386c46385ed0bea39142958525250a00242ae837d1d064de472a8e12ab17189c13d534b80264d2aac4c66909c1561e378807a88f3018431f8478828f17540a348978b1a34d23dec8970f79561611b95838f421784ac0d3610e6d55fe27a94e0aa7354e4439557d913e1f9aabdc069261555de2ea85d72aed33465ba85bb19a155e6aab854eaaef01a4257848eaaeb139c231557388c650bc13d55718ba6175cab7c0b90cea1382ab6c6c7065555ae00c80e0aa83174caae84bf2a8155762eb955caacf1dc42f1556381ee03e43db555d8afe2cb2aadc6312639555e2ea85d32a31554e020945da8ba118aaa8c4eb08c555062bf8b34aa470a64a61549f8f1a1e14a34c6fd0ed5500610a821d0ba6) (ReplayFast.packedGroup 6 0x39a49bc8e10800718dc13e8dd107be002476e85d30c6a17cc2f885e70c7a18ec1418ebd0c724a042ec80031c2e383c9858057003201a46d18d5300665534409881b10ea1cac70680a70f6e04d470f854308c21412395c78d043a19ac20182cc80073b742ea85d726f2148c31d8e4d0682174c94085d90bde17b471980a71d060fa416882bf000620ac40988e48c7317542eb94e48c6f002476e85d50bae1cac31e863b29ca3b74395863d04fa18ec75e86390c6e17bc2f886350bda36ac6e885d3250217644368621048a0d7caab878d043a10149d683891a82387c70b8e0d1c264c2c05382d106a6015c0348da31aa6097c0198813103620643e0882b0f9e23540988133263e0af4046808b07de03c411988070efa1c8436e486d80963b7431e863b1d7a17c431a862110da02b470b930b00ae01a47098da31aa60d4c019826310361f3c43a808b0222039427e89090a091cae6e8835f027a09f4004878d0f0a1cac66e8db28e5736146e8838906be4eb43c6821d080a37441af813d0012085410e886d1b021cac6cb81f700a605b2436c38924b6183443647c9907a1f226d1c29b054e354a6c2cdab1ba20d7c6e88d8504fa377a6c2cdd100123b746d18d850536369c392953a9bbf04f43c6878519b936ae6e8835f027a09f41ef80090f1a1e146c18cdd809605b40f7876a850717542eb8cdc84fb37441ef80091dba174c2a2827d1bfe360c940854d0a9637dc6f88e050c3e139422d886f107a224c6a18de504f64a146d583891bbe18f4141878d043a51d42024e35815a0b2a141d2850712377c1be825305ba4cbc1418d5100ae048c9a7928c9b573744942827b00120f7c6c1878d044608743c983a3080a148e335886c84fb374476e852304fa36ac2a58e351cee0d147474e358a9a152c75680410c421184437883d0a962d8c3c6821d1d1e0ce472c827b250a10141be83890cd602b416593891c4536ae6e880091b0236aa13ec5231dba18846e880090ba63bd492892811d8e4acc2ec8e9d008211844378877107a2074a158e551d0a0a6c19c82611c9e0b449428e3506fa19ac056827d059550ae1a28e849d8f174c94085b71dba18842a28ea51d8e010422f886f107a50ac73883451d1550ae76e85450f1a087474583391ca609ec942840506fa0e2433580ad1c3e0b2c31e9389853609f616e827ca56716540048ef524a23b746e885d50ba6175c9598d2327124de49ae8ed70b023a8470e8d6f09ca0a6ca6153899dae157475b535d8baa175ca0152b3809612c425d8069255f048c04b528d80961e3410e813d04f600ac05684048a473744291854d1d4149f602d94c4a4e31754580c57f0b1a2c02772c55d1a71148e2918edd0c4255a2763cee509ca3b1a928c72b1b2d3bd62a68dd08a4737440048edd05360a9c291804b0a9a3bd46a98123013a025c03484b09deb35bc091935c9d6b18ac027950c9c5f0bec0724e278ba6175c05784e09c4b174c2eb84f325ed374e6e995191b7d386e35b8ee09c33127c24d8ea89bc308ec9384d818e5615246cb45238e5615346cb43df801236e49aa8d808013174c2eb80092ae2355ca70866909e2138400883df0a464cf46f045238ba6175c33484e10142538427884e32afe3b7476c8ea10a463a2443b87d905aa07540684c9d993a4cb270ac4a52992327422f4dd7804205b26eac05b2519355e0048d5705a60b5cab88e2a9aaf0024a7084f109c600e476e86211baa21dc6ab8ea09bab174c00485d70cd2138401080a100225384271957f00723b743ec881d01a2099419781c302da54246eb4dcb827a05b26ddcc9d08c134c625488fc918f18f402d82a104fd167631092ae8a47187c6ab41798952389a004cdd1001215240bc852300720f7a291cdb90b3a231c29f8dff1dba1524291854b1a62382c43986b711aa1b5c3928e02918f152c16b859d1dba15242918d311d2a3b742a4852310e21eec2ea85d71b76095c46394fb1d064de4709863d29923a326ddc53f1d161adc43988d50dba231e3928e8c8b3b15246dc8df105ae39fa291c6210b3905e60048dd10a923b7429183df02f2167630f861d1be20dbc75943df805a00ec99e8df082f300246e885230a9236ec0bc84e71d8905e60048dd10a46372c43b854907be21bc6dd887311aa224c76e8db90fb2152c224853f0b6e37947058dff1a7e37dc12581350d7e231c052859d001a14a406880cf01de05e411687c31c061ff439281db067a1b726e6c66b0599372e2a48d311d4136ee6f88db980a24cf2291c53f0a96148a6abc45f094a3b5a291c0391dba18842a485231d9e3acc05284e71a6221dc3ec881d019e0984088829b054e38949ae8d7c8a4700e476e862107be148c6988877103a09946a2c35306823912291c0391dba188412283df0a921e143c98e9d1d4a1414724844d026a1afc1a082651026206c41d881110ea0c5c330866307ce38bc4818e150536148a698d5751d89337631e863b1977377c9bc8df487bf0f7c2a585491dba32eca2b8dfa9977555c197836306be37c47058dff1c0617e430f803b0d6e1486252938887bf00e476e8621027a15241ef852106be32ec14d82a71c2a38646a984e7014a0114aba816d10ee070c3ec80d09977152c2a48edd0c4200e4130881b10ea1e143c985238e7e148a4e8c23d0f5210fc968936c8a47))) (q (ReplayFast.packedGroup 6 0xc42ea85d7098e1124254890910ee1fc470693791a4233746ab86310a7a388471181930c71355e6908cdd098e11242f8877d121221cc46a8e0f1d79348626384490be21df4484887311aa17cc5b183df1aa638446908e171d7a54ac6ab4e17898e17c43be84a90be62d8c1ef8d531c42064c673832f1c2d38462f98b631c220d9470b4e1faae21e3410e85d30bae1014334832b0042138270bc5f30d5e2d8a708c51d0be62d8c1ef814d0aa9383626384490be21df4484887311aa17cc5b183df029a383475e8e0f0aa9355e224890910de224c41d84a90686353c67381891aad383e2f98b6307be17542e9845725fe3484a958e208c73354c6738155065e074498e86389c1b131c2f8877d095217cc5b183df0baa388425b8193163e32ee378949896c717542eb8cba8be717c43be82a70c4217542e98b631ba217cc66e845725fe15142a18d211d7a388426383411bbd17ce7068ebd089e2d8c6e885f10efa1e343c285f3103621d44848d85098d17ce2f8877d006618842ec83530be538365b18dd11c1a15342634e0d96c617c43be84a904f9131e2ea85d7098d2d8e5b18e209aaf1afc18a852929661c249c84d53825e04b46a98cdd0da234825b1c5f10efa064c15387850baa1e4c56a857f15b61bc439f45f196c63a0c5b185f10bf6383431c8d570e5637d26abc5f10c0e18846ab4e0d96c6385c6c0c06700864aba6abcd571aa635a601e8db09aa717542e9812b025e14e466e4b638bae17549bc8e1c90f3053413e486d8baa174c35b86b919ba4bfc690472b808e49e2326c12f29e917c6abd8eb68a0b0daca6e42838086048c04c40038c6a18f431d850500061df4abd8e170be20f7c6e882830c9a34841a08ebd2a861534258464d8c6a18f431d80030efa55ec2f883df050614143268057068a3a0a326d57b1c2117c631e863b00061df4282832f0c6a385c2f8828327aa53742ff8ebd069e0d0c02b8e0d1a4117c619f834b1a42383c02b40038a0a0cbc31d863d0c6a01dc6b484ab00060a9c154864d0506015c1ef87ef032617c49858d531c9a12dc1a18b250de23af22f8c3df029a1fbc2ea85d3001e006c93b85ff0c62029e29c855480071414197863b0c7a18d40538d210006385c985800f0be20d0c19f8ebd10f20a0a2f8c63d0c76000c70b80a71a4214141ef8283067217c2001c63d0c76029c690872b00ae35a42558505065e21b4141833f000521b62eb85d526f201dc1ef81930fde12dc567472b8a0a0ccc19a872a814f35a425580770a0a0cbc31d863d0c6a1e142ea87930ba6175c05380570e8e0664436872d164a3af43638d8126f212dc2328b290a8e54f45b14d8184461e4c70b83a32616006c19440a79ad218ec31e87850f2636040c980a71d7a1cfc3928ada814f35a46c0863d0c76064c282832f0d8e029c1a882832ab6053410a821d0c7207c4709c1cf155d029e31e863b0a0a0cbc31a85d50bae029c706ce171af30e24194801b1af136066b484ab000535a631d863d1c41354e9858d791c2d34862ea85d71b0121b6282834d069e1caa282c63b0c7a141471045d9854e098a290c03f08c221bc41d812d062a528c67345058c7618f44368ebd0bb2141469085210e570f7c14145d98bb218ec31e886d1d7a1c9439587930f0a1cfc6a98dd10a9235a26a9c5d90c7618f44368ebd0e4a1cac3c987850e7e354c29d8d69a8022d8a6a9c5d90c7618f44368ebd0e4a179c2f786dd11ce099c66e812f11d2056414180370c664b3c31c45d990da176431d863d0c6a35a4706814d0326354c2aa877d2aee384670b8e0f80ce35e2706c63d0c761e144368ebd0f1a0f7c6e882830a4214146c2c5490ed5148639285e70bde14826b4c63b0c7a21b475e87250bce17bc2ea85d308ae4bfc6a983df1ba20a0c2a18d849aa718ec31e886d1d7a1c942f385ef0dba238c41d863503261df469085052aee385c7269347025a542a690c7250bce17bc252938a90db18ec31e85e70bde18d42ea85d310da337422b92ff0a8a15043628d210a0a14e401f84a50256006c2308ce7261621bc0c98e171ad2393441d8d5290db21b493895869b571f2c3f548e9807a0562436c86d0bb218ec31e85e70bde18d41b5836d06c20a0c690803d025e23a40ac87e90fda20ec40c8263054e1df4abb8e171c9a354ea85934691d300f40c9877d2aee012470b8e8300ce36c404b81230c7121b62f385ef0a0a1294436854b1a4204bc01f8ce708c221bc44985290b0e1bf4ac3486d8a0a129428e85d90aa2053400145d98c7a18ec6d58cdd00ae354c1ef8283054a374400486391c42179c2f78ddf0a0a38942ec854d1d7a21b447188e91126207413180050a5616542a48b629bbf010425295649b57354c1ef82831ba218f431d80571c421cb42f385ef0a8a150c75e8d858a0a148602085209aa718f431d80571c421cb43c987850e8e17542e985d7032a25a46a9812f025a337497f8d819c9a4de47074d538c7618f47108057032a1e4c3c287470e5a1754599857d164a174c59a85e70bde175c673850508ca5514aa085b90bb22d8c97b85470c723af401b8d41a702545a66ec5d50bae387c9bc8eb891cb0d949ea486d8bce17bc6ce477d8baa175c6b493791aa51cae36a863b0c7a1e143c9873f2a0238822f9ce830be317542eb80a7a6f2384a02bc5d50bae) (q (ReplayFast.packedGroup 6 0x1e842f288b92a031fdc42488ef1cee067c1a18732a9f70b2ca7ac0110032026aa79c06700ca0e92a74c7a1046e16342f254e5801e55aaa64c3bf177153162bf8aeaa94b0f1c5d9549995e2160464648218b1650d213fc82104fd52061c78292a8d7161ca035401847a5002a30cc7d079a319a43fc87f0bc9509611a9424a8bb0eec1e78bb4a85b1624572542ba7321792a12c58d28014f0609e832891e74f0447954018f5251447774e4b80b6392a9f0c1430a714f362c495810bc94ef6561858117814e963828736a7230d7c0f8538ba6c217929c4c8751a614e0605680e4a6cf050419447c9880a50cc0dd80e8811700d4254805b118e1f24045532f847e07c298ec03f26231ae4964530b80d2124297fc6b9025a0c5a76fcedf08bd229609688a4a59b006416552b3816a0b2a70ac61f1c29353e30f8d4e9bc7161c6f152af846e51aa950c23328590c8e30983229d071c4c7414d9d8c3a367294dc03f2ae9377e30f8ddea533160c9d25291807a4a6a748c61f1d2138c61a58e30a51b536c950527988664a426d8c1451b6125861188960964316ec59045d98c421762395c57f0e55383e01e8e0e8b27187c2c94749885e1d22934c36d29c53b6e31e8edaa4a310aca99505d81f651827bac1ad28493dbe11d93cc84db09341364ead8c4e3ab2706c3691c193bd620b93e48b3b00cc2ce4c978542325a13bc04104ed15ee389857a921311244844eef8f5210e2767c14d07bd3b1e08192ea9d73174c9344ead8082117a698c61f1a613a3e02784f3277934b63138d2c9d0f188ca8145a58b4a137a741c6150c2649b401584850af1312e11f8c4a9cf31c6c9b34e778e0a0e12287c5e327c2143a72cc1b50b613956038848e9c9f19042484e3380da08a2285c0f30a15389e713905d067240ca713c35106764312712c23f01fe08a2711ce271c463894251920e9c47388c7b84e279c4e388c7b74e27a3fa3896254849d2449388e7be849b1ee93886198829b052e39e2706c36f29d136c610e821b1b4f1b3c1954d778bae040c1144d49846a067a58ec24f08a6192407549618b7617824afc95f12c21862457c57f1639225627285951a8616fc457889486b30c341ac4d478d2e1862212c7a9084934f607986890a1d16a605b85a909bd34b602095729a4b02b41664cbb8f561cfa5d5c23f01ba4c025cdc24108892db637b8744964306ac0ee4b1f8462076a0eec23103b92c763d0949092a73b3cab88e3c914b1ae418a472b8f4208dca4094b08b27126c9cb405f9dae017c2c986ba8d7b119404d46bb8a8e3b622c9c5f1093e164c02f8215043a16dc35d855d0d7a15340f9872b0baa174c2de85bb1a591cae2ea85d3174616e45d546bd8aba16dc2ea8215043a1cac35e854d03e51cae2ae85d50ba611942dd8d228d7b11945cd46bb80be1504769459380be15042f88ed709fa3b4c2a3854d1db238942ea8215043a174c2ae8ec50b2a34b42de81f51755017e2f88e1900be09f2264c6bf026a164a23dc8930a5102fe2ae94f680bf3a842f88e1908de017c26484b1017e555c30f803f08c221cc45285f108de11ec2c88ed288f7555c3c994a4817f17c402f80bf1d42386430f847b19ce0cbc35d94dd1bf51aee19f8e5088f704ac23a847a8993017c05f8ea10c3e17c470c84c91cae04b4673832f067e537470144c980be02fc75085f11c32187caab92cd1dc6380c097872b19cd11ee097812d1ca511d62ea85d3031f1b1429c405f9c3a02fc2f8846f0baa174c02f86c50a72004c0a3c0672a41017e02f8ee3025e02fc75085f108de12c470e8067007e187c6c0809b1b4e011c7018db11d19017e2c084c91d4217c40a68e190c3e00fc23088710f76063c43787b9000611d423d805f0aa217542e9858d0cb21a243d285e3116a22242868e211a46349437b8147198e17340a98b9a828f12fc378814689930534225c5b70aa102fe75085f11c32187c01f846110ee20743f8814d017e112c2db85510baa174c22b92ff0d8a14e400984c91aea395c0c88e751c1a380c19f85d88993174c36285d50a7204ac009845725fe06540c98d5d1ab238346a8833f02b6074c6b0444b817e112c29e8eef032635da225c0bf0be211bc25b8ea11c32187c01f846110e21eec43788930f723b5c0c98d73025e08dc23780030f2652940c985810cb235cc69e84750a521a243d286bb0d7a230c74340bf8be211bc25b8ea11c32187c01f846110ee1f443f8886f1c3a1e142ea87930ba6175c58f8b21163a254c7118cbb017e04ac097812d1dc6394ca4c86c70e8e1bdc5b640bf88e6112c0aa95630f6e08c40d584c91a8e35246ba8ee30112159405f880a9a8f158c2ae8d472532167a65dc5d5163e14f465d8eee9c4705342ea85d30b6e16ec2a881550d8a04ac29c4e2188de12c270bd31b02b53846318836b04d1383e1a582629c1b18c41b592768cc320443308e269c0b38140e98dec9aaf355c6f283511c89355e19f833b1bd9354e27894e09a83150439f4d218f863a1a47cc02100260382475c24511d64c4447c486d88ca0392395c3511d1918e6318872a8be700c4ab045f18be2187475e861f098e186c2f98b6300aa1bf493b45f19c4218e42288d211d7a21b42f98b6307be354c2f8877d0062064c3f7832f1a8134862f98b630c721bf43f746398be21df42f98b6307be) (ReplayFast.packedGroup 6 0x59a45b2840917114db600a802301d12dfe11e87a919ee4db4460886b16fe10fca3083cd082e2ae2b3bd6771626342cb42c7a12c7f08dca1c5461a8c22b924a8c9512c7d2c7e0d585bb163d5a0e31081e094bb260c2dd8a5cac871e9c21f54d78c4e535a4a8d643079a2542b40c7a70d55566e3c587832b3559fe2ee967da75e1aa2b3dd4512739402624e9008906f0e1c41b82e4acef2c6468a82372ad659e2ae2cd0f18e22e4cb3b95c519e959e63d29438acef343c2de8b92aca3594445c5675847a59ce3d485e525a2519ab38c4ff0251418e0c99062acdf1e0c3c8966d8de61d0ab35caf10b1631f2b34c4170816318ab33c2b3229d57ce06a80db24d5078616981e0a48b4d94af99342a48749149215661841e087c09455078f161e0ca344b7f956e59841d38b7f2c222e2ca334b7f96fe519c20b950715e1598621b843f0f4e5982b32c58d1635598e2c68ab8a85b1634a165661975e105c649565f8f321e5cb2c928906f1597622984510965596e0a4855496ff2dfc1d98ac0acb321fc196563fac7e25a28d8c4e723614e2e3d0857f271622ba9ddc23b018e16f49dd56578b1e595a140c0610501595e04081a0acab05a40fc56538dd60de2425c7f111a520de41b884a8e731ce4a4a4ea79d4e5242b28c849277d593e1a89094ac9b46dc39291b8ac9746ccb24d23b0e4e48e2b07d06322e20cfc8664eef8f523bba72dce5b0bc5550618c960f080550de3d08081286e0824aa05535aa6a0232b23c13f0a9d589e7bc96272365591618e86d2ac8725441da894aac8352548d951afa35e46ec24d91a6ac7f28fc1d98a14a72306cc9c88402aac31bac18e837290ff1e643cb81412ac112b643f84ac9497292c2c58966ac7b182c30886a0ac67114cb19563ba31e0ce48865639a1b645ec1a091eca3c31e2c3c185c328d134ee7f891e109ce472a598cd3b0b1a15fc59856378c821252b1ac6c7065158ce22a95ed2c63040c28a562f81fe01d221dc7a3087558b62988576a4433de491084a324712eb62de85b917592ade11e8231046e2adab15d62b094a12ac7b1562ba39e129c7b556299ef2482c2549238ac4f064484756259cf25252b11c6410919587e2fd961e8e73575439c56098d8e5822b10d6210b1215fc522562194b615f4526561f8bfa1a82af6c6092bd9587605580a90451586e0368490ac3319bc1655617861a4952b0ac0b50451584e0f180e8ac230c649a1960f842e0e82b06c45708a2153ab05c00f003203a2b04c6d10aa9581e2548f0aa48b1c9c922560582de0e92ae2d5c50bc1580e33782c8ac03228443455018f161e0c27f876aa52b16f494a4a0f82ea1c14a80495192a20eec50755ff859e12c2afed46f176d52ce13994b2abf7181c30686a091933dd43a688c89b6b05d43828db4abf30efc03d559b8dfa566aafbd5f716a6102c61d55f7882a101c5ab55f587420e7c0c092e2a56710049598402abe706ec16555f18a5e15daaf7c217013d57b630786a0abd711942ac55e9809605b2af3c5cd03f157961278253073d578e9b08734abc31e2c3c1876b0b965772464c8a91191577e3cc879703ca0594a5d8228abbb19943404d478d36351aaedc14d0daa1552190c3210805067692c819cabb3005c01280e8abaf15dc2b981830921575622b84530ae5541e70495068da3094c22b86d10c3124fe49e893f0c3127764ed89dd0c31574e0f380e8aba30d5488b55cf892a01c41d24c8d8b1215f4646476f8ca2195c5e24739a4da15e239ac7390ede1cd2ae6c52f0ae53bbe11e84151ddd07760ee85deab9702c416553f1a7e20e12ae4d2392416126c91054739eea51cc82e52b1a5625272ae3c23702ea4e62ae2c8b701961ffc96955c382ee508aa12c3cd2849563e065958eab8346dc8d6849b234956fe7118bbaab7b1724a024db59b6a1ccaaddc7a10bc956e60638b5aa7334e642ef55b7a2da12a48b255b5830a0e92ad9c5bd018e4052ad8d2e925a505ee0bd8568ab5f1e0c3c8873eab5b1e0c3c883d90e81201640285e2ab570f5c3a055a98f4230920eed2e903b9569e2c08c1eab4b405c3939018ab473c2480b84a91ff956860348514ab3f08fc6bb559da562068aacdc5cf0ed5566611b93c2ab2f05d4a1a559586324d0aac9c3192686085c1d253bf82ea39da969c23108224efa777c5bd25a63bba900c7a124015646381856aa40308dc900558d8f4a1792a96c175033d17763d285dca9471944ac641fd83fa1fca900d4a30b1a54b27b9d2011ee5563e0a981deab1b16249e155878c7654faac0c04108c555ce9448186aad7162c2c68d0caacb1c141dd8736a7871e949e15561828a08a2949c70502ea4a4aaaec58d0f42068c47a8732aab706141d155518082098aaa6c8ef0e5d36966d28812aa8b162ca5a5541847616242f28e5ba4de04523eac63f1cb507fe2c6949883fb21141c341e1807255643ea826083bf077c0fe81e0834b14f494f41a1834a07fc0d0553da90201cc34f8e4e9a772cdc2c08d3aaa771e8ca114b17879e2c5aa99c06f0525548656c8c0107662fbaa11c2352845545e95c83a4aa1b2b3c0a98b42a79b1e849e6550ba20e43ac2538f28a90301cc971517780de5202695cd2b1645207e31e88c7103e196a21dc23508763a9c39b4f739f0645dc7b955098b1634ae2c68d2aaa0708dc2c6870502ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec315862d04060bdc1e9961f29ea048ca38959b0f161e0c3b585b71e7a53d4b7687912d2a01dc197868323c2137cb188069013600b4022837906161b44b4882af2d361294917910b23d6405c2738d2c855f34ac43f82af2dca2c92157d42d0f3e194cb4b82ae90ff44ec86c846110e62354370942d0ca644ba368d6510a23441c89f829b2471080eacd96ad0f161e0caee86fb0ed616dc0538f3d0bf64c2c31587912d2a0f8c73c87912d2a5254ae48b7e814f541c2e581111e7a024c04a86d105ee090c1ec83d32c66048c09096d52a0e5af4258851108fa1da499e96ed0f1657742ff8603014e4e44b2c965f06f2061caef40a7abba17fcb5e8769267a1994101924506be21fc05342038b6e1a0cb01950116621e94b72925d0402080c1188ab3155e4b6c55a550183c23666809922b09ce482a0f0d107227e404c8b592390c420a6c0f046d19e7a53b43684cef88fa39e2368d5072b160e9c3c8969507c60c04b5e87690cca566c34f869d0f22564cb4a85b71e7a125c1978683156e048caf684b1059e4a7c0c2969f0da2172c30d8cef1b3247ac88595012dd6483a897d0e31fea0b4c8b04d99956e44bc5c596cf2de63662897d12f21b6471c14d8dde99df5b3467796f7a3e644c414d90deadeb4cc428056f3ad2e42d416a8facaddf44bcb7790daade353bc37056ef853647aab76c0672d5d4036272900c9a5b5a5c69656ebad2e4872b74c2d322b540ae7df81cf20553bae31380411dd53e7e7cf82d521455a5e16b82d11f720a6c7eb50b3a1660b4416b8fc8aa3b2d145fa841117794876020951c99df33bcb4b8653171544ee8fc91370536439286cd12d21b20a6c8e7503ba43a0a6c89d502ba05640ec14d9084ad3743ac89c829b241d3efe7df8fa70536400ab48d6912d355b9e56191478b1a2f1a79ec6b11e7942ae11793b88f8f0d741d245dd8f4a1f1c2ee4f2d9e5a42ac1538299228d5b9611b925cadc7190c147525d8f4a4972b70cbf9181e0ed45f656df97f2303c1e68aceadbb569c56d857f15a9569e2c695a6a7734ee4b2156db86324d92b6bc58118395406b4b9500ad9f1094566858d18055b36b3c89d118015b1e2128c66a56f10945fc4f0d8c42128c02e92b69dfb3c3414f8efcacd32ee456183cd178d57b61778300aa0310946005439884a2fea79ed4391e7a5b043c896952a02562cb6791b32d225b3479c54399e7a5b043c896c72d2a54043c586831d2657b4ac5830105de1014b679439171a58f67aa91270542468279ec7912d2a3cf2af6c23f2cc23a4c0949301265e07dc08095ed2c7a59a279ecf3d05ee090cb6b56d98ca659fa9ccc23727315b5ea8093012dab587caf056d3981a2b3cb4d95c4ada32d3420b8bc49e7b0e9cb6395010f161e0c34187912cc2562c1f183a506c20d743b585b72d7a4aa4a1c968f2a165a4480982d71e7950e6b4d9438ad9f59841d188fead9b18b4af056cb97f22eec20b8b42a7c74ee49f156c9ac3e5772b40c08503455946b288231046e2abab28d6790bbe30945f7965115b1578637e95e09e0f3c1c24d8f0ca53308d494c4d99ad8a1e7c3298d98a7734ee4b4056c78cca12ec31584650d015b165c48c70a16742cc16a8fa69f730b5c1688fb8a2bb3fc486f82d322b93e1e1688efe9e7b27445dc4f2d9e7a3cb414d8f86ad873ed414c8fc4ad83090c9a056a3ad463becb5fc2d51e455af627c96bb8c565772b51d69305a65a8ab49cefd05363c3288ccfb505423e7a855d119054242aaac5c6432d260bcc1218300a90f562c3138041290d5ac6b5883e2ad73188c88e56b7927216044d156b595a2305c1e68bfaaa031ac4a805311806a4c42b59c37b2d630e241bc56af8c864b8ab56c69f06015a9632182f325c55406b5295012bba13f425d56ab8c7a5aa614d953ead4f00d4964408b8542022ab46c2992d19029e2e180a699df2e2467756a58c5612eca8056a39e9a0a6c79956a1ad423dac793829b1e6d5a86b5090e305424292b50c299054e44d20eec23103b937563108dd4ad3f0dcc1d283e2ad3b3d6c869829922555a667bc82a7220d5a5e3d28d98acef3de48838299227d3ce6b3b96971e723ca2b4bc29d0546429ab3bd12921a20a647ac4f39852e3ce2ad6d1a51eb212a48db55018dfa5404ad655d7a25646ec1508f5aa873303c5fc8c0d0f4608f4a1c55ad8dfa1e4465d86b10cca1a04315959b2c1656b434f8e4f1c460bdc2fd93550f161e0c37e876b0b6e566c3c88b7f292a575c73c853f07c60dea5bfc6830f222dfcb3b55ad824a1ac433286810bf65a4c31586fd26aa1a0c18095ad2d2e5a64954969aaccb599468f569b981e16345675699a5525a12b4bd62925525a462c4858b15b526c613989b0a5535a449545685981e3034b428acead2b1bcc65d569385e60c0414783d3268134ce32b86551a65448e89182a1054e428a891d0bb0532448ab48d69105420a9c8535691a2160a648a155b7ab6e3d22b47cf6723d612a48e3568d80b64adab45d0330322434a95bc033256e098ab43c03f2591543e05182d32a1d518631381e099df2e4c1189460971b5a1c5c68c67082233bab44d2ef26755a1eb43841708163172b43cb5b08122e0aa30d4611a2959a60af95de9b6b0eec6da563f990a163457355c58f4a58faa30c7a12b89317e205841718bd33c62088cf09713) (ReplayFast.packedGroup 6 0x36846d68e649797358c198842f08662f349e78bca979b0cc4219842d1d5e0a845e68bb1081239f29e7c2a11d5d373e198829f1d5d3686198842f0862544c0438dcf1b423a8c74b8eb11b8e113c0978037069e4f3c6b1d4ed1ac54f3e123805b03224f3a74fd4ed025136ae6d5808c9b4b0a9c76e45ed8c4a3a7a2f3c78d0f0a1daa13fc5ed0bd2179c13f82bc8bdb09846d288130bda20ac15e4da59b4a0982b81cad9169a054c5f252d1915e4b44b2146f581e2202a372c70f0ae51a7637a86e50c3106f6219869d0f3906e60de81b8ae030f5c5cd475f837e1d7c20156ff8e1e4b12b75c69b09121462a45c4550c525baa0dcc1b90055135e2969481291615d43c48717042e49b430c84d70b695bf611f9300adf719a426f541d837e50723abc7570eb61862b7cc69310495bb60818518a7f301a49fc56eb8cd21862b72c6b10f395b861a78d9cadab1ec4ac856d380d212bc04d56cf809212bca9e56cd88fa3b1ab5ec0af00960392b5bc4f7015e0392b5ac2dd06054fe6023809aa7db02a40578824a74b13f40735339827e00aa18ac6bf0629197e39684ab0cbd05e631e805b10de05e441e93f88ad756349f6856a91ef1a4c99c9470905309cc9d282ab105223da8b3c4310e221e726c4c0b91b11458e03996b49e8b1c3c3a04803802a008c07241dfa2c6459c2518f44822b08cc0a980c703be200440187f70fc2066c1048114ab730324adc56b58c921242b56c085010629aab4fc7170af15a163678326a9e31894a78567b968601fc55c4b0d97e601fc58646c98d9a1b243ce566f8c5611b2b2fcb1b154a01fc60246c38d861b043ce4ea784721e8c753843e9ceb05840b3937485d303ec1744e739cea39cc1145659847a59eab28c70d0e161862b19c46f28f5587e3358d24ac071ecc1ec8b9a8dc71ec49bf870b0dc61d02b00c6890d554f7e11c93deabe31c0c2c38736ab231c3c39f53f78f561bc44598cbb0e164dfa9efd3df02354ed60bb85872b214b769da92dc9c6f08cc9fb49a38f12543a483c7af07b259b2457c7a529691cbe3d083c11c6e22ba352c47d28f515b63cf94b5117222ec47788db0d4a1cba07ac3cd2739024633e810301ea3b1c04880690ada1a4c4128677249e4cbc022809a81eb048c048c56d02061a4c4128ec70bae08fc0948bab0122175c349890725021eb475a867b01e902463ca86450cd2493c96c822901223ae2483c7ad120e1e743a992d88adb3b1c23f847d2852114c3498103104a175c3d6823f0cfa19dc33d82fd0ada186407589a30f3a10c4af683e311fe39b2af6c6e31975549e21883e311fe38846f355258a821daa4d1d24f0f2a1b2438a82291d72061c01084de8adb1eb4349823f05f63b1c8d782fd0cfa040c4128677249e11fc23e846f0bae0944011946f09be3ae42e487532a4a1474114879d02de1bfc2b689a3024607da2b6c98b132e2654204856c934718541268f39072622b438e42db84ae0b6a2b6c9971346519cb00856caa4b3b1c23e8eb908ae17243d681b5085a1e5421895250cf6532c09192cf01ea14cca938cbb26fe54c447f8f392d6e39ca07aceb9017a4b3c07a854526dd02462b780710925023e387857880030244000808eabc3059406f81f8abbf19143ce55cd8ca22f92adec24f05e9566e99882f4831f15640c7855080db01b42474901a5de2402a67c6510d1623cca67558b8d124f8aaadc2cd05e954f60348098aa5319c426c5517830a39e494f91af2a2d543e3788cbaa8a31e8c11e939d0b125142a09d33b28be223c41c415d80be3b720abc7a7282610e2002c15d000a055aa83d52904b954068d284a5236d526638995f0a77f0eec9df54818e265732a0fc68d283d3a1e01a8e868bb300cc2ec52db8ea656f2919c71b2ab546be32494808af705fc2bd430f889e0c3a41fc24b107d3cf621592da9a5b1bf41bd4ce58d3e1a4c1804905adc254041dc83cb19c90b3e321953c814f029c1678f3d2d82044409186b1060257b4ac5869f0d3a4c2cb3794ed0d061e4469688ff120a556c31594952b9248ccb424d2d8c3653d434f869d261659bca76832f0f2246bc31580492a221ce42718d2ca35f59bc30d94f50d3e1a7498594ed0d061e448d794990e7246ec869829b2255526634e8665002e0114a6294992c124caa8d7d691235e5b4aa80cceb07623432693c6530cae349c2dd8b9ca98b1bf41bb54998df60dea955c76906f548ce91982a5053e42a2919d115052e45120ffd49903fe531262fd6b52466317c688523387960f3c58a5225a36e44a414d90d0a42f1e842f051e1a42e40742739232833b08dc0ce42cf8d621bf479e94ed0cca1e2c3c1876b2d7a0b3c89dc5cb0d010b3e053837b06e604f479e809501265b043c587910bf617fc300958b060212c434f92ab2ab60b3a727c56f0a9d24163c888ff120a57941cf831d265534b6869912b1fc646ec8aa80390536543a695cfe122a60b4c8684d0fa2860a5c8854cff89d63f8262fc3c916512dfe009801b0135029e35880a696bb186449f858113950ab6156882710c92ad655a8b449663343c67f840b174d2ad65fa840b17f52ace6348c5f16b921fe43f91fd093e483a43fc4a509324892368d20b09d6404a30dc015003a026a157d1cb2dee3bac86f40a7814e19fcaf0420380d2393a053c0a70cca0e9c79e95dd0c36)) (q (ReplayFast.packedGroup 6 0x15fc17c89310d121772441c8832626249400f8451002e114c04c8e229107038c17c974f269e220c05e931308a2114c7118a492822290a531c7a10f4a298a989d34f2cb93e1e12093409107115422885011105046e3f1811a94633c0c7c38efa9333115422b8dda910f1a24b3c48838c02183c17c868081c7220c51c85c301c5220e07185b7124608ecba78a35133228c407984bf110613b406489be9107220c44388891176559c28640e3ae9e28d44cc89231462009400b8455296e28e4989897b01c656ca4ccc67d133128b637e816c933328b44cc4a3f8e1e5752516d60d124611442298a3f010612dc5164a3f947a5d3c51a868901e628fab06ca3d12465d3c51a868901e601dc51fc23b0f4a046c3f087e31176237c9cf86ad0b6e194c51f86f12c195d4e228845309615d3e34f974eaea3507451c574f88a61154086851aae9b085c10781f4ae971a4c2895313836a4c4aa13d415284e4cea943c10d250d0c6e18c831aae930f5c388843107420e7c11181812d4a1e72ba3c1af02be07d2ba2c24103e95d0e8dc910d068a47b281bc6290d014096812835320c14096ba19037067a4092ba1c33b06aa432aba0cadf0b1630fab9fc7670ec61e72b9ec5890b1a2beab9dc31907c95ce6322871b2a3512b63d286510b1212b2b9bc2310b762012b9ac5b917c53fee7fd8fab007643a27fdc03900823feab99c0b709c15cc6322870f2a355cbe349820297d70efc1d68beaae5b1994333879cae5716340ba83bb29395ca644f93b4ae4f0f1c5ec5725869a0d148fa57238cd21694374948aae430db41f248eba476423c915910711d645aab8fd1e9238e13ac7f6571d8ec21d8c2ac571b8e2252fab8cd70f15b116962d284f50ab10ed628b83b4ae2f4ce40a4c149253d5c561a59568ac5b1c3cb1657138f221e0c3a35711a22a1c9c88b4dad8f6636b2b87cc25078e2f92b86c58d15dd5c2e2198105016e08a2b84cb4f0b1a2abab83cad10b1a305ab82c70f0e360f82b80c2cb058e5af63398402ad7319143878494acfb125430284e09bb313dc6ec5615a06a0cec86455f58b1a2b6229bc453090605fc2bb85370c310afe86a872521ad002e1f4800b057d55a63139568857b00ec05180cf0fa61f644158877057a17a422f4e17825a385aaded0011dd63ec2acec58702ee56749da52b18afe0f3c0bb92b1276956ee3499636ab731c3c3a355b582065be2ab9c70f0aed547e9bc84b2a9e3494441c54af846216ec2f154639fda50c6b7490daa82f16f492e53e58d3a564296ec6550f4a162c96e53cf847656ea9cad39500094e8e9d193cf1502021453453cf8106020456153a397762a3c03f8ae4a6731c6cada4c9d8952327469852e788fa5bb2965c30d259652bc92a52cd833238fa6bfc05b1afd0ed61da93789aff0a74a8f487dab722a3a404cd7f10fa231a33ac0b90cea0b2a09bc1371011460e35b94f0a0f30d041a9835720a54186830833f06a2460a830d079067241826aac1751aaa4efa3c7c40b27c91e1e3c787870ed5034605281d509d20342433c86711b65802934c5d528c546c6367832c9eeb12fc3a681ad1eea168c4558201111a14322d2c5590b4a155287fc2f125c53ac62b884949bf318946fc4eaf847e07d208ec0452671045e08b82010239201e2148175100d3aae10b84029d4716e425f85a299b303cc66c8d3c9d2f1c541d183a5063a0f922d1c5e3282e168a3bac77507e539f607992e69ccb0a74150873686431d641904c4d858e0b240108c4c9c8f11f4b184e2d851e0a3430292cc9c1b03ec79e48e1817a5042427c84f11c13826b3e939e9bfb1eccb804def836a4b6c2e481f503ee373e27b96bc9b8f0b1c05896149b5b0f5c6d0c7110e8d36562c585e49ac708b4a184c4d8c0a183419595f4985730ac03d83cf17b930ae1e183c7182d256e5188a2f005525664ad8959005530a661495f9165130a61e083cd15f90c5609a831484bf188412f4be9a74643fa5e6d57304512f2e7f091b123492deeac48500962f187cb5c49b787962c5a40bcb370792345236cc2512b790ed694f926486cf39e48d7923286371c441d042bb86360e7213cd47903e1097602a863308d9084e14d9290810f084c6f7843117962dec12e80871d2e00e41b38dc704f2391c40b8357179a30e213cc33108620cfc15d827918710d9e1098def010e00e474b8b7b04ba2f2c198842f08624eb472382bb04f230e41a083331d6249a47324279848e0c44186827304f226dca8342bb886210cc613830d1851021e5e58d95010e53fc7238e2d07d239f212ec25d1c8e39f46d08bca84bb0cbc5e582131bde0cc4123842f086210cc2169513010e3a8c01c844f17d2371c1af8dfd06ce399435a860d1d620a5c164862504ba38b4409881911aa30ac1da82bb18590ed61da86d898570cbc218842d0db238245704be988620cbc5e68bb5042637bc7558330979b084c6f783311d5610c421795131d46113c1098def0662021c01c8e97025e091c219825d10261edc13c8bb097972f2c198842f08662dec6158273176d2f2e218842f189a2dee73e82131bde0b446b14213979a391c19882131cca0dfc5e5842f0862373c5f48bb50566358a109d355179a391c7068dc71cfa2f2c109821b1b2a07c40e78b7b1b430fa46b1d5051c592dee198842f08622d041398b7a979b) (q (ReplayFast.packedGroup 6 0xb5c01c918288e702940e18029002e114c01d84e708ba21bc439888111aa13342f485f50dae43f416b921d065e05b209bc57d08a2114c22b88070a9604dc91390fb23fe0d4c0e4c2d7290d04de0e781c90afa08c42b1845108ae04dc876921506a600e431296f11bf104de052844708ae00ec273845d10de21cc44088d5099a132c2f485f50bee11cc28386d70f6e3ba409b4807839e184c014845108aa115c4df908120620b5ca43832f082a0d14194832b0bba41a42afd41d07ae2982295c57d08a6115c2af80a5100e00ec273845d10de21cc440889311aa13342f485f523ca1574295812f20e2152c36b91da900f11442298457239215748e145a3923a168c403489188a6115c7f4855d1fdd201e44585810afa257440389569117184c300860f0c12294c4af858b148a201e49693128b47172c48e85b70a11157e229845508ae474c2ae91de8a1306ac11888070c2600a400f8601004a183c304801712be256425f855f1286038c3d485e30b4622d43bb8889114e14242ae859e8abf12fc215905d0d1a03ec445859b1152157c2cf4807846206ac0e1802908a2005c22b858114b6293c3788555029a05b44a880e30bba27b41ec905d01f65c6c44888071421254611881ab0f52201420b89cc923b16dc229845508ae108caea8575147e1bfc3c087890f2205bc10b820f043e16d428d895113920e1442689d914c2295c2e789890b96294425f891c93b3114c22b8423147e57543c08575041e254410f84550f22146c10b87890b6a184c014801f004a005c2c6896312ba276449b85cd03e252144ac854b0652279c4a349d98b1a114c22b8575043e1154aea87910a36257410b87890b6a258c37f816f13920e144228861109a08c40d5925113b2250a4f3c4bf231245e41a990c093b335ec07149c988a6115c51f84231296163450a4951874e254248ec8bd10be24724e1c7110e8526fe229845720b6157482a49ab89fe03a24d0c21d0f390716020862709ca07146a1499b8c4e55424ccc7110c7d20be388839e862f04d41f48317105e4c7a4c6c1b307fd25462228950930b189caa9497f86a60d4484e4911a3c2244490484e9200125ee2e6854e92cb173c2a7495b81c60b2a488c4e509d6403a2b2c45108a63dcc2b2461786320e7c1ce87891d551596488965d0aca185c4bd89651336451414e829912b644524b2c99b054e0aa4150912b12ca42a24bdd65d13363cec7c1829b053e3cac4b28f5a8acb59744cd897b0aca3e0c15293731e5515962298f772cba115c2118a451f0215944888f5b07a60f542ee8957149a08d43d18be692f75974229845708462914488845126e625ec4bf83d307aa17744ab8a4d046a05dc3d18703087e21943fb88ef1a92576c399497facba46cc4bdc99b05460aa488a49658c024c141b58b9492b71804228845723764c141b58554922359744ad896512f627fc488965d12ae0f0c4cd491192b6115c8878455220627fc4bf899b130a101c4e8859512212616071937121520a8488a497f92b6437a4bdcf2b12cb59744ff899b04ae270a4adc601002e49da499c7890efe1d0a31fc7ab2cd90a0631f828092631a2cb3c49238b7251ca3eec5cf296d17762ee8029003e009400b892d146a248c4ad8933126225ec11887dc926324c401284510ba203745bd4933803e005c01480250bba24b4491895b126228e422885b70b762dec06e897a9263171c4cc492d88a61154b184923924628e42e18998924728d407189e70b7212fc82e94731116222450c88a9116a24744bd946f0562504a48ed2df0eda52ba2eec0e3060a007c00b8029004a177433e895a8bbb1774491823b01c6279c22a8457137e0324a2494270fb60acc4448a1920ba5d42441c23b0231177651a845308aa5d2a071c0e305ee038c48e85dd147226642e388828bbb17744bd85bb04625d3c51a80e30fba220c48ec2fb1479220e300860f1ad51f7633e891d1479177607182fb0c02183c22884550d0203742e8850081c7038c44187dd05f224b42ee492fa0f24182496c6010c1e173434045dd85f217742db974f12fe2614344925e92531e7c07986890ca64eaa492c391052524862c6858114ae28fc529491188aa115c50d941d148d1f7607188830bba16dc17c89210386009400b80e1045a5d3c9b98911045a5d3c22a8457018a249452a94150fba1f843ff88bb25a6178c5138a63283a0f6452f8a0708322c82492c0c52e9e249449489a09257446415396c2924b0314ba7934f124a01fc4ae8929a82a49bc9cf4925818a3bec51882eb2d2524860e182f9004a005c07087af0bba16dcba78445041a4d3c1168911018a248420c8411124a4e7c6f088bb0fc250544ae807f134124964b289ab140e289c03f95951e020edc5094921818a4f44781896500fe26aa488c6130c02183c30489c913b224fc4c680f3199a4e7a2eec5dd05f224c22eec5dd122208c4ba7892b0b6e2476344925c921b083422245ddae9e24ac2db86130052009400b82410bba2474214892512661e8438282f912621a2448688b511861d2c49489210366100c19485d11f0e03949c8490da9d22432494c45508ae1d2c3a68d87125d249617c85b70bba580c309802906525d3c495845512621a243d285d128164b6c49489211eea24ba2eec5dd1bfa24ca2eec45308ae108c496974f1256) (ReplayFast.packedGroup 6 0x94400a825922420a647a181db012d096612c825b121622ac4f181d70ff2278415c82b711da0a6c4868313062209d2486c253230123b64a081d7003a093c00a81db122e025c03f8f368e63094c126824f04a243348b8914f0e62449a3fcc9b311da0f4c4ef898f04ae23b41eb81d703b61fe2476c253049e0e7c1ce87811193083c222473185720adc189831104b6096413a41d79156278c464890d07a627841ec89f30e0a263c4a083a703ae22ac4f1824d049e09444d9892d05fa27c43cf86530e6223b442293bf07d2448c85d8f4d02465a5a496c90d07a627844a0817507b227cc382898f074e075c48b823300fe5572490cf4d07d23d4a486c253049a24344ef891d8dfa0dca486c8ab13c6103c7c38970919323244ef41d783ae1b5445589e304a6093448689df06f226cc208816912e124360eb88ab13c6232620689b2870b263c12b88ab13c6094c12683d71219075e1c289df03ae25c445589e304a609344c788c903b626cc6fe8257121b278418690be91930e144ef8253003a093c00a898f0ff20d048928299012e3d3a3fcc98f122e0074126801512821fd604b807f1e4d0e160eb89710daa094c126837782d20de20edc98f13e60934127825105fa27c43fa87fc83af1b54129824d049e09440ed89f312820ddc4ef837306f20e9c1e9814d131e27840ba838503ae0bf44f887f59366194cb50916105a6048c7fa41d7931e2504115891700fe066c3fa87f90ffe1f840eb89b2870b1ff417e838513651ff64c789f3049a27c43bac65321c50e160e1824d0046005448b80e1018a3e921bbc9410386009c1268015065e054c0b6902904a641e20edc6d51192277c0ed81531281076e0ed85b70b7627bc3a988ac83b708c436a88c91156278c0d481db0ffa214c400884913be22ac4f181a90386009c00a894102da0ddc1d383d713c205d4186877507092326129824d07b20dca1bbc253049a093c417837713c2277c1d6830d02a64142455c25304a24d92454c69905e918263298608913716d43a2871107b522461e98b9a911b1e243c0890d0805222e37885cf02d259541ea9355115a4ddc1bc4881801a3a4c06c94788e671c140ba87f7109223bc0cf93bf0e660534a5640078d72001c36e487b8f1232ea428c40307fe19cc71a4609847a1a24304484785d60c02420c63d0c420a6c32e47c3807e1f0a407c70d0c95201e01f812f0f8736bc23047bd80920262397cfed23d207448394613846216f40638e5a8c1f0bf41f146098f4e362a300c6011ec6128c8e74601893a126c7b545f78c4611822fac293255117a611d944c8bbb1e9422945b58f621cfa2d1c7a92cb1167e0428f58803f1ecc00bc24308890036006801f002e5d4c04d459b90a220522b2c78b0ed5158e25491688abf1ecc3d883048a571c44b08451b8eaa172c456450d8d12528a284c0c92829132e3c4876a884f109c3cf84ca8a0f3f9c2728fea899b08d4b2144cb8d122322239cfb91f3d115e11d93cf0192522222ac89329ed114e11b942a88a31ddc2864447847a1cba1acc7a112c10c5e92c92168393187443d88f0826f0f1c3fb88ef033e0d5439940f98f3e533a07bc4192b1d038e1e183cf00f50036006856480531a34407400d8052114400b8457001a153c2a8814d145a115c00684510aa205a407c8a3f08a6115c211800d0c2600a422883290a9e502c36a80e3074e3e1c99140e388a6115c07c8575001a57543c88455043e146c07b87890b5a05bc37f8a3f084604dc4b48a1514c201ec5158237035a0c341c2884d108e494442089f506b2101c071413788a6115c07c8575001a57543c88455043e146c07b87890b5a05bc37f84230b1a1e844a58963128e253c214874d061a39dc4238849108223141ac868d080e038c4a14135875652ca07cc00d08a2115c2a786f12ea6588207bc92112b900362e7800d0b965762012c6bf062d00369b9800d0b0215f4ba98956801b07240068029003e009400b80f70b96256207bca3f0b961634528400d826e072423984532baa1e4422a84570aea087c28d82170f1216d44e4842902de28fc2db844708a2132c115858d14c2295c25f8ffb001a22ac453888d116a517c2f189f50f52038a006c1ab04964b7c2cf8777026a53dc2cd889b01ee03e400644cb8496111c228845512d2258c4ae87a1046206ac25f94af1ff622d445387c30b3e03dc07c81350f7a53da239c4730b9e24da239c58d147e173c4c441c988e6072452d44738e3e173c4c085b70b86172c52c8509111504de48e813708e6173c4c04473826e173c2c08936826f04dc2bf8137123a072630986010c1e18242c6895e826f24742d181370b86296209bc5a308a6115c2be813711220724239855d1f520d4c1a8900b0a963e52239cfaf06a60d4480d854b1f310726012860f08a2115c0e4855d1f5e3ffca43841705a2038c1658fd083930094307845108a63fe47d4948705a2105c4ad8fca826f15f4228845308aa115c29581cf026e11cc26581c9240e15748fd44cb88a6115422b90f70aba4402239c45508ae11cc2ae910121160d4c2a5923088e7114c22a90f7210e0d4c2a5921e826f073c2be861300521144229845508ae04dc2ae84730a9626fc816907b05ae189c90e832f082a0d14194832b0bba157c83244738aba114422984570aaa11cc873920306a6)))) (q (q (ReplayFast.packedGroup 6 0xbf44de898b28ce25444344833823625bc11886131066055c41a890d929626e241ac15705ba0bfc129824f2672272c417898b127a276c14b829905361e846324833802a008c070891512de093c7de80c7121d184eb5a81568237009c0ab8023002a0acc08d861305a620cc0708fec9067094c128936510660e144ca48338246094c1289365049a093cb5089948c27046c129825126ca055c1598023002a184c05e80e11066519c50b82fd0625184e129824d04a24d944bb815705ba3e940658a1d0cfa0c04189c25304a24d94512824f049a42940ab899504e6283441787751451046e129825126ca055c15989770462105c21e82d105aa285c418894d14521e842c6811b123e513422b8a250cfa287208dc25304a24d944188a2902ae5b0417e8995074e0f4c512865310522832013c313004e055c41a82fd12de262c48a80f1121a046c41c82e70ee2184c487411b93160bf448a890d02ae03c44b782310235243e33e89c4921b185430186110c1601fc49f4835804e262c189802704a609449b2815705ba0c0c4ea82430d164d0441a843d128d20d61d3815710620f4c49e89db124e26e2189c02704a609449b28157049e26f44c5890b224209cc4dc9339122d009e129825126ca0c4c0138a17121609441299365128e2652013c25304a24d941268023049e005401380e1121a3f1c7d096971329009e129825126ca055c17e8243144a4d043d28995004e10f441883d3129a28a4506858d1361009e0ab824f04a2448413980268db315342804313906a104436c815705ba09441898301128e265ca3383f510c22694977933b133e4f149b6899d01963f1a189c83508221b6417e82432682243c013c251049a42c412791210626094412690b104a6452c013801513260f4c4c8816d067e411a487c23104a21044129914b049e44840ab8273061a269c4c8868b106224e44d7858d2cf120d636c825304a24d940ab883513061a2c4878409087a25e441896c107a624d44c383a712da25d4493c27302ea1c1441b490f928e25b241ac25304a24d94126824f05fa25e4485912121620c4c4b646d984a609449b2815700460054070895d124e25e448788351306257c21e8831130e1b6422b867d12f9257e1288fc70cfa03244be48358d161e9441a9314924f055c16e825108223f1c06280cb124e19f4181495d84a609449b2890b22b5256e0ab82dd05fd2566126824f2ddd245e006860b0c2a09343018611049e245a4abc6ff2c0925460ab842b04a6093c13982df13724ce44e593c91279253e0ab82dd0601252e139898a905f094c127882e928f0934127825122420c4c8584943848251da417c3d7105d2506126824f04a23c841688f3292430934127825105a2448a486c977018a247a476c25304a22482455c6532269218e14e90a88d5b194c3564843849a093cb50483184a609341ec88428db324d42c68986887b10f436c89bb083225da36cc40d081e25ba21ec9b513f210444b943838dee5b5215bc6f10e89075e3d28689275250520abc15703ae0adc1c1891305f6040436c898b132e269c341823d1156265420493e287070bdc48942b782ae075c21e8831056e267c4cb82f913160e0c4d34831887a055c0eb82b7049a09444cf899705f2262c4d3915b21b60b4ca08443d90c6075c0ab843d0d4610d40888308887b0f9c21a883101e6243447680f30f520934128843d28622752486c7a913161024a1f867d1339218e0ab81d711562652418c2b7133d0e0ea088381849a094416a82d721690b6e1f8838107064c1a0abc24f03ae055c17d801d049a0b6a35ec6bd049a093c418922490871bdc1b94831849a093c68746bd849a093c912829f054a429a2d6c0f327bd055e0ab873086b711942584311818a50420abc157003a093412782db802a025c95441578622075c08086d90f161e0c17b824d014e171c2d686bd121a1dac36a8157137a27ec12b90da82af075c17b890d02021b643c88253049e0b6c0ab83a7077a0ec41cf89f682af075c17b890d02021b64341815685b709344ea8983140a519c12b83bd10ca218c870884310620d6c0e882da8d7b075c08082b7003a182c00a80dd047e04a404d93db092a12c22d6c3110b8e075c08086d90f161e0c27895250b590c460eb810105ee0adc011831101ba08fc09485d10d7a2dea496c5390aa51af600e80150d790c460eb81010db21a0c4868311125924de37895ae8623075c08086d90d0650ec1888a5c925b28ec4bc8a370b7608c492e491796ba5bda486c8ab121626f44bc8411142d242e485896f081626ea485c409082e25da476c9d51476102451248ab84a609441ff840104321e2c36c47fd92565a4c77d47f9843e0bd2398c6030c221a0215bc10d0d3e1b620ebc1d706021cc44f482b703ae27943fc8917047259cca1d85bd0b7225c44f793db13d616044a047f98e6227a415b81d713ca008c308943b0b7a16e44b889ef0122137496d473183ae19f41804385849e0e147de829b1fe90e16127825105a64484189c29b22c10c4611e93e285735ba47f642b79366075c4f284091156278a13ad1f721c20d048bf42598ea61daa0edc5bd2875075e4d9898f12821fe44f081d71156278c48583b70e62076c0eb83d9070a277a0edc94103ae0074126801503b61ff417e87f5122d076e0eb801d049e) (q (ReplayFast.packedGroup 6 0x4f9a299c4650de21eac459854f0cfe19e42998618837f06fca22495b8f5e51a24acc8c110d603d24abc27102ba4d124a8d0e5068642fa4a7c2410f5e06d475c85c928c92536085802a9297268c4564949882e50ea4a3c5cb0ed5251629693fd0b8657ba4a0d1af0a2e458a49fc23b26b124f605694751c5e370a3adc5731cf21c4c19444f389e64b8497b875b015e013c74780e525ea171475785431cb124e60559612926b08c4a0b49278f221e0c3a04921848a541a48fc0311d99247632095de923705a4b2a935506f5003600693e4823b003408e469d801a1a723abc00d0ead135e00684d6837300340dc4279801a09e248cc00d1ce9245e00692f2922b0034a3c46e3801a1b8a489c00d2ca1243e0069420921b00349fb490b801a57ca476c00d1a8d23160068c4a91870034a6848ab801a52ea42fc00d294d210e00693dc907f003499544cf801a133a41ac00d16f120ce006937e8d1f00343474831801a4c32075c00d01d520be006926a900b0034936402b801a00aa30cc00d0c31200e580807a8d9b13d4a6f45a78d9a169c29c47f5825a1ae441f47e58f52508a3efc5b116f51f761988e07053e379a3bac21b13410e162ff83848c130f2c30447338f665d22398c2371b291af611b92dc82f30a740bc4613847a4b42089c61502250c6e1ea831a8c1719147584603807237e22f4c627162d0aee0be82ba887b1c2caf6443b801a0b740ab9374885308c440243858c0e58221c0c3af141d0dde1e6843a86471a24acc4313879a54ea16dc4292819044e38a8322804f0a9c7864023878e540a00ec157003a008c15982510226456a011c98b0226256200ec25304a24d940118113003a00544ca80971085008e013867d0045009e013802301ba094c1289365022626544a78313070a26ea011c73104a609449b28a1d0226009c011861101220bf426e8a1725b6288c2dc943a8227009c08983770ba2533406e8e9304a609449b2838113760b6c0da89cf0e9a1e9492981570d1610ac30a86030c22093c30594190dfe0e944dc87090e0a272c4ee861b2dfe262c70689c68703044c013837701ba0e021bbc2db0d461cc216dc113004e0b6c06e873106ee009c08982db01ba094c12893650046184404882fd09ba4b6c21e8a1f143a1f745114377804e044c16d80dd04a609449b28157004618444dd89d5138a024426e8377138d10f60ab8409145e28cc4918a3686ef4b6c1bb42db85b6262c1c0c24d04a20e043f28fce86ef248c4e742db85b6094c128936506ee243c126824f04a25bca1bbc15704a2275451282b307023f3a16dc6030c22138c340802709c6044c12680230c22093c128809105fa137496d86bd2de60e9c4de9537139d06b608188248227256c08986130f5a009c0ab801d049a093c1288015035a244c48a82b3081a24644488097123609cc8518921128106b60138f87074e184c3d682411bde044c0ab842b049a03c416d898b134a0acc20681ad132222444188939132626bc119817504161f9c41c82e70ee2163439942db804e184c3d682411bde3e1c0898157049a093c12882db087a09cc1bb89db139e06b40ab80f10856007400a80970bd224f221ec15701e20e9c2158253049e1dd44ed89cf137206b499c89cb087a24f23bac40d02ae0acc00e824d049e094400a80970eea22444a4807f1e663c8c14d88ec8eeb055c07883a70856094c12783e1140601ec4a29339035a08cc03f8a010b0e05dc66a42db804e044c00e8015106237f404b82db137210344fb42db82ae094c127827305b626d449e830d00fe3cd216dc1570566103416d89448227009c129825126ca055c00e824d049e005448f81131452256c4188dfd137626544a6809713f2283412b807f04e63c82089c25304a24d94089894c86ef11cc33e880282271e841bb825304a24d9448f86130eea044c5064377804e094c1289365074e0f347c38a168227094c1289365049e4ce4510870302ee16343d68027049a044c4fc8891142e3a9c36a837682271634119815701e2009c129825126ca10ac09b87df10ca1f9c2e781a7087e285c12081f7132a02f403f81128eeb094c1289365123e055c00e8015132a025c03f8273128226ea2f4c2331aaa0fa416d443d8b0e05dc119807f19a90fc63d285e887df1634a7482e387761ccc45c42db82ae093c128827300fe3cca08dc6f107c9009e013811b05b625bc118825304a24d944dd81a902ae10ac126843d12160fa41f789bd106224f44ed87a10b1a0fc41d383d313721c143998d5505c623121f8c253049a247216dc11b12de08c4129825126ca26ec0d4802702ae10ac126824f1066429485f82e105be0fc44ea87a505b626e44a7882f13161dd44ed43f184a609449b289bb049a42fc1f88157049e429416f82e1003a005441a89b910be26f417e891513161fd449e485f82ae10ac129824f0f52519c43488610416255c46148359296055a419c11b12de08c4129825126ca26ec0d480270c0618441278833106a44941f8885f05fa22ac89d9132915727544c5824f0b6e16ec4e78753115a22ac4ed485f92de055c12789bd28ce21a4430885f25de0ba44e38103129e56d425e890d139e498c4e285bd0b8644ca486c5bb25bd20d60ab890d04a6093c99c89cb106a27543d2894f105e262c49e89db052e0a6414d8c64906b) (ReplayFast.packedGroup 6 0x25e675e88f18fa238fa474c59507be3b746e888e9132a1f0c07d82270446175410a821d0bf252547398e031de60d34b7885d891d31f0c76e80fb044617543c9815d04e20a841d1949508b51f0e07d899e8b2b03ec3c287930b2a1d1c4784595829a165447495571dba03ec125849708ca25e47338e410c3e04b43e181d31cc525e61258465092e05342ca88e92aae00c403b8edd09c617cc3e687d10fda21dc4e5812d066a05622f9c2a9006202342f9897891e305342ca88e92aae085411180fb00623b7411385d5043a525472b8e73025a0cd40ac8d4f04ce3aa447385411de61ae46ce48e981f6092c27187850baa1e4c4ef8e7113723a942328747292a3b8a2cac14d1dba14744ef815d054223a42ca88f10b6e354c2a848f181f6092c27187850baa1e4c73589b91d3a11943a39495133923a62e98ad691a339ec6ee81911af922c6458803f006a3532458cdc9006235922dfc5bf116237041a28dc491630d2c1a88e628b7f37a46db83471bd911364748005025e1132261cdff1de236da003c62306fe001a24fc5b70a01117619b83331c1502fe44980be88b703ec1138223042a08747398e0305b71534942827d8496138c7548e570c4e0ccc4cd4213808a05b20e6cd451d2a0ce472f40fb81f6179c138815c838f0d7c1c483e081f703ec4e48dfa81f73b7422e80fb1dae127c2558d6f26ba3ada07dc5e701f611742ea85d3039a071c69185811dad071e2a085d5038e1bc4a4a41cd8bce117402f829b159d071e6a9899c81f709f40a685e700be11744e483a70b6e17542e985d7116216fc2a8818f2aae04ac00d848f01f63aa42c6821281f700f4310829b0496138c22d956910de21dc19f84c30f7220f43f88e4d0b1a055403082810faa23c495d81c7039a03ec16d48b184fa179c02f829b08ba27240a686210496138c2db855110f2555c4cd84a5098509f622e85e71ba2153413e8e1910f212a425289c51ae921e670c85d50bae3aa474c84ab2806359213ec27d0bcd176e2ed8d288b7f092c271884111a221d475680030b6e05344d98551067e263a293cedd0006092c271884111a221d47568e7f04fa0d444d9445d9c3a3b741258465139216dc2ea85d310f23744293829b08ba355ca8c85508a4f21e46e889a51dba092c23284970bce272427185b70baa174c2938df11c0a187c22d8873116211746ab95190d8e387c4d385be88bb092c232849708ba555c4f545278bce0e9c4e489a510f216dc10a821d03ea374476e849713da188400186d50496138c2ea85d308b655a4437887310e2355c1a8889311621eeca8c86c71d16197470f812f1d0a16542df8527039a4e2a4f6c24b08ca39fc0e98351167921e62f3849710f127ae12584e30b6e37c46f28e050c3e116c01f8e1693d300fc9ca49e7867e266a109cdf1042639224f2c24b08ca16dc2ea85d30bae12ec0c78069004259f222ec24b08ca125c27185b71b6e37c46ff8e05025e00fc0ad931b08b9278ea8c854e93c30bd418149dd8d6e1ae44ee8dfe93375604a17899a93bf16dc2a949ddaaae37924edcd6103263a324ecc6310d8e53ac19449c99c2227224eac6510caa2d3a4e7c12d1cbd273630f803f08c5272e6ac8d311c9127262db8ecf138f4c642ac49c5a6ba3aea4dfc99b0c4e50bcac049bd832606546ae49bb84e2368c1508d5093733b740ae81791a6126d634487a527964b9435549b3807a5aa24d8c623271e56024d3cdf70b2a37fa4d2c5b7293d26866148d11162a0f1c65f499f8f0a1e4ca5e499d9d921654771497980b617c24abc1230133010c6ad8098903b006404c479787962d12308c5812cf1179e2db85e68497092c2db878d0baa3b5c456954a8b3b05dc22944c39cae0cfc70144c18c1a17fc340444d83a63a2a125d4e11d8a139475094e11d8a13a476e859d0f2e089c2ea87930ba6175c315824b0be209c46cf8eb71dae370c71c82f50d02543c302860d092a006cb05853928de3b4c0ff8595089a0acc682857f12f111362ea85d3194a2bcc2c38ca28497538476284e9089a3b7400187850f26174c2eb8d9f1d6a125c76b881d1dc21cfc30e87250c223b4c2a195571ba2394412586b92a56238c40884c1098634da308c5d50ba6184240ec15d04fa15047698595025e157464a92ba8f3712e475a46118b2a3b922cec59d0bae174c30884d91d89196e02d805d0be116762ce84e509d23a8475a8d9e8b3b1394274844d0c221a8c2db8ea11b3e18ac027893d1c72198c4ce859d26aa37ea2cec04f0c5624f471c82491dba000c24b86210cb6232c4698811103a1e6c6b7859d05a23a223cdc6b50f361e5c3c687850baa1e4c2e984af024600746b886190a72192c76989571c3526760278edd0f1a1e1499e8dfb0536017c3b546118c0a18343088832932f003c6ad49958c3a188470549938d6e1ae4752898faaae39223eec5b926051c2671087dc88e711cc8908fbd05a642920bdc70902f522361e9888d2a820e843bf88c893171accb7249898ba6029c3d587530f3a261e33c867f1225260e1ec96c09303004496a497d80862a7a4bccd07097e340a4bbc2fd11fd25d68d78e78912f225c596857f1655225e2c0889692e7172caa54971a6120cb23adc75b02fe15d24b7c253049a09448a490af068245624b4c5872b85258e99c849492bf01c4719495d8f4a))) (q (ReplayFast.packedGroup 6 0xcbc10a821d04da07c476e83df0d5e09b4158832f12a636cc05292bf1af902960e7832f0cb600dc0528eed025e113c3f78eb30c3e139c48484a910de21dc40387b70fb203344b5444b848e001476c87691d29091e1ef8355048e364c136c32f0099091e2e985d51d9e112ca8c83df06aa3a2c09786b7089e3b7430e8003065e00dc1238e2b0492028c226880d0f82196c136444d800a3b642e985d70cc61b34742424787be0d5419782470fde39fa123c3df06aa55c474280a5006e3b7430e832f2536091c136d2bf1ac1091e76e865b10de174c2ea818f1d9e112ca8c83df06aa3a2c097844f065e1edc1238e1d07120bac136444b839a39141aa8dbe831f063c1bf8e7b1cc60d4c1aa83df1bd1112601082cc86ff00143b48ed8866b53acab641cd839a0cf419d833905b637747678e0a85b7001476c854b1ba10736185818f000a3b640e683431cc6355c74a85051ac200c476e815d0542016c74689db095602343e888771212151c73f41cd8616073213ec00f19bd09be00285491db1073613781cd07be37b2137c0fb1b89092e00792e2831f063c1978edd1d9e0f7c1a7824b02ba17c43f78eb30936164c43b87d1257e0e9c46885f31af9092e1d38793044609c41d18785042a1d1c2229256838b37fc2ae8b62831f0e9c2df80fb08ba0cbc0c7834d068a3a520c7c14d0012001476c8d831bca056e02581ef1b9503ee002854b1db1001611185d50f2603ec002815b1d9e1f0c2f3815d04e20e8c0c781c5075a0f0c1e38ced0b02116a0e2c15b0bce03ec111815d0f863b3c76e82270baa085410e8de91ce60a6cb6e418f82b6179c2a6815d1d9e3b7407d824b09c6063c6f48e670c420a6c4cd418f81f61e4c11185e702ba09c41d1815b0a9a1f0c767814d1dba175414f845b0e5a525424b85270669056e6e8800502b6065476b415b9ba23b7407d824b09c616dc2ea85d3038a399c30f85510ab2063caab815d025639040ad8de90536279a0adc0fb0f26088c0ae82710746092c2718edd038a399c4e688770fe200fc73181d302b60cbc19d89d91c810716125846501f6089c11187850baa085410e87930389001607d824b044e088c3c285d5042a08743c9826f000a11940e2c747025b5254739400581f609bc0028edd025a057414d81c5252239040a685d30baa546422541c584de03ec3c98223025a057413883a31dba001431082450006092c2718dd1001215342a292851b1e399c7388e41089256040e286bf10de1984735426f81f61e4c111812d02ba09c41d18edd000a0a6c001824b09c609bc6e887c30a9a4a1413e872d05b601ec1998e490082385216dc6fd025909be096815d1dba001414d86211c1e0d2ca7e881b0256099c23a844c825b3b7400286210496138c2db812d04de0a9416d814d06964a442ab899b131d0b6e137812d000a16dc2ea85d31ba20b6c1a6833313c6397a16dcedd000a09bc152812d0f2603ec3c287410c42092c27185d313363acc393807b02d2516a137c12d1dba001431080fb0496138c7338e7b2b0221cc46a826f1c820d0435c85f90db909be2db9578825b092c232879301f61e143a085d511c9001616d824b025a00146b2846501f605563c285d50f261d1ca4a8d74800b118c1ef8ecf025a03ec12585b70446085410e87930b2a057413883a311a602f40e8803703e600143f4883d08e2055413789e50a0109be0ae8edd01f6399c14f80471d320a041bf826f1c9105562ca815d1dba03ec09684631d9e0f7c46981d10b6e087410a80bd03e611c4733829f0f26088c13883a3006e00143f4883d26ba055474c88f11c9111c607d824b0f0a17543c985d708ca55dc3a3949515722afc55e84711d75234e07d824b0f0a17543c988d308ca1d1c472d4951dad234e2ca84630c6204b49678d968b2b118c1ef8ecf025a3b7407d85b704461e4c98c8e670aae3accaab834f0742392435c96e111c620ec452837f11a5118e0968df10496119407d87850baa1e4c3a394951c0504b6096803f066b0f7c6fd412d9dba187c12584e308c621cc46a88e5025a0cd42ca815c866b03ec6f48edd1c162774926412d9dba187c12584e308c621dc3f8845905b603ec2db82230f263b3c1ef83351c3a05742ab812d2aae35641d0936a866b3b3c22c85b704e223a42ac412d81f604b40ac8335068639ea474c0fb0f26088c1d183df1dba187c12584e308c621dc3f882db000a074c0aa8e45025a26740ac849b066a35749ae8e6882ab03ec3c9822307460d944ec400582aa0014095812d025e0cbc23a96351ca5239676e861f0496138c23188710f76116424b8dfb1d9e23a44ca899d11ca3b6c2db85512aae395a472c63105b603ec6ae88e51c8126761ef8edd0c3e03ec0968ce7066a0cec7314995849616dcaf5497986864e12478c37f050123a6767824b0b6e0574af548d3a6d638722cac0fb1bd23b7430f824b09c6118c43887bb1db6380a16dc24b0b2a0f7c474846505b637c401a897885b73b7447882a9049623a423284970b2a374400180fb04461e4c019862112f22654138805b07460234a6387d11d66234c76882da932b131c0ae805d298e3aca4bccedd11e20aa447484970006092c27189b912123274a6188770e4e25e2478c24b11d2119424b859507be3b7407d84e31cce37a44848035054e548c43b88f100ad) (q (ReplayFast.packedGroup 6 0x4b62a3805f1aea02240c78d7c81f7017c6be80891ae61adc0ac4089892e017c02b83a702a9017e02b805f1dae06641118ee100ae00fca63865b1db9017e76b80051db214f402b803f054600cc052822301f6151cab480a51d4a017c6e487cd0fda193202fcd7f259a131a01fc03f000a3b6402f8db70a9600fc02f8db71aa2380c1118057014a001476c8e0b13ba1ca42a496a71be1017e01f8d511c06088c0028ed9029a022402f853d2aae04b4705405f807e354402b8e03033202246f88031029a088c0528dff098604bc9c9805f0fd217ac0e2847a811300fc6a880311c06088c02b8199014a001476c81cd1bfe19343f487eb0f72224c3e588a31afe02242a38e0a842b12a410a412b846e1c0cac140579dae015c0954159807e35446b2804106fd04ae01f8d51014a001476c812b0daa18940ac818f1aca0104a55887311aa087429f8d6d1ae5087601f8d510daa05640c78d65008252ac43988d51a9a155428e8ca704dd063e01f8d510c4a02940028ed90a9214ec6a68d73007a1adc097818f0a5215743be8edd00061c944dd953e831f029444988e31ad905663c285d50f26125c39f94948257001476c8d7d0a8e3594136803f1aa235f40529569007e3b744dd815c80af088c73780570256113c01f80a5000a3b640c7815906da15247058eb31b4a55a20acc057089e17540ac821d166505661118057089e00fc0ac845d080608760c9845a82b302940028ed90a76151c7768e0b1bba04bc2ae8033032605620c7c2231cde015c095844f007e02940028ed9043a161c12384630a76151c7768e0b1bba04bc2ae803302b3056475e87eb0f96063a231ce6f044604ac02b844f043a161c123803f0806117637e8e0a848f00fc0028ed90a7e0db42a48eed1c161574123445b8dfa377210ec0051db2163410e85471dc108761118057089e00fc05280051db2087445884031c1614f41b08dff0986379422a87e888071bf40528eb31bba15543138ce72aae273a10ec0a50f1a175410e835f06da05a474a84031c163acc55f8b0f0822521a227c0a50baa200a16dc1ab2e6d04ae0528057025601ec3928edc825739bc227835f029a04ac111803f014a001476c854908b60b6c6f28df1006a3a1c964886f112615fca7b445b844602940198edd00061c94153953e889f00fc095844f00ae175422d8da52db9116e0528db70062064c261826711ce397476e444f8daa00fc0028ed90a7e555c1bc412d9bca36dc6f88193017d04ae111803f014a001476c85d50ba617ac35a89dd0d721adc227845b032604b422e85390a7604ac673899288bb113c22d81930066337476e82a72549116e2ea85d31ba5113e0028ed90a7e0d7c72943df8f0a1e4ca9742db800a3b646ff853f1b6d015e111803f0f0a1e4c39f82db0326001476c853d1dba029402b85471be237fc16d861f2725089e2bf807a844712ac76e4215854e55a20e6c0050a763b62096c033053249f202bc0a51dba05740e685d8807f015c227803f07be04b424b8e7b000a3b641138223042a087429f95570a7637047208e731cce26f405fc62312f1015e22783df1aba00fc11382230f0a175410a821d0f261d0c73996dd08b602fc02b82a11db902fe3c9844f0f0a00fc1ef8e710e86029403d821d044e088c10a8e731aba04b424b80051db217542ae80bf166615244de8dc088b7113c01f85f91db902fe10e8227044608547398e711cf6399c2aa80350bee0d8c43780bf1c8104b611382230f0a175410a821d0f261d0c09643df88b600fc22787930f0a1d0c76e83df055217e40c88ada88b700fc22787850baa1e4c76e87411aea116ca4a96dd0c660a7c25b846f0be1116e01f844f04461e1410a87930e8635d4967845b0742111447f445b9a96029401f8d7d0e5201ec10a821d06c635340f88d61032a073c560403f807e3b7202fc0a51afe1f343f6864d1ba100fe0028ed90a7a113c052805f07be3b3c01f8547019a399c4588d651d4a0654124864d053e196c6d5403f80be001476c853d044e088c10a821d007e196c2548909054221dc0bc87d1123e39ca01fc03f014a35746b98d751db6212c326444fa6323b5c3c2879308961754226c4bb2929112e708873e86ff02946b292c91af90cd6577802318ad09be2ea85d31ab254646b942479d6635f41238ebc84db092476e42478066091ca554249892e129443c4247a5fa063a0e6d2b5031d056e00286ba8267152c6a640a586fe0292066c0051db2151c75440a5819a02947058e9506a2073472f8ddd065e001476c800902b636ca066c0cd0265063e019805b05320232099c1cd1c8a02946f683571b8a04f419780051db200246c981ef2bd10336052818f039a0d4c1aa8de5019a37c476e8e03094a18da098c03b08c1022669f86b7000a2d8c0e2805d0b2214a423b80890e4604c409980f304763482066c35306aa09bc6db40a5839a001476c8247014a14f4aab8e5e814b091c0c781cd065e029472f85051ab23b740ae80cd0fde3922066c793044609c41d282a10006063c197861f0952242443887bb0cba1c7c1f040a58f1a08740528405048e0cbc13687ef07be00dc19a8edd019a3bb471e8d7d1d66113c09782490146196c9db8908866b0cbc95f426d8f1a08740528405048e0cbc066804d1b65033619786310669029622582471d9e) (ReplayFast.packedGroup 6 0x644dc471388f6124c38988328b2b1ecc2ca4a038006124a500c06f051927fe4e7812c93df27bc78384a9201127ee38883d50c7d27e63d5824892b320b4134800f12b127de76095e893eb1a5416e815708661ec4489812c93e7057414949f1825a05744e7829293df3fe480184a31e0927b61c8812c8eb707ec3ad49eba4d21c5c30c49e78906192a4f2c69505ba055c219867b1119278e219847b25f1272630289c893bf3e3c77c81951e15277680287272005276e7c78f0093b311ec24849cf8e321c5430c49cd837216ca436c04f10d9272e34e95ae8ce319c4096419d833a1cc24e4c60d0e39271639d873d025926f625490ee937719ac30c49b98042061a4cad0f50e4a43ca4a8c19912a1158e5c9841119e912764ca849d23f21ca48f9449d8e4e1cb48fa449ba38e47ac24d91d483bf077c24e85631e8d127624d849d1e99266e75a84f7035a266a4d3cf67134e47aa4d9c9130e81225e06580c914f1180630088972385269e25191d4934b56947f0499fa03e581c800499d904a266e8b18e22932b468c8d087252339264e3b58789131f192c075498b8e3a11724bec7890c7d21460568851058d25e605b8da892d718f4392800892bf1c7423048a59f223f9c7fb8fd9114a4d442fb49598bf60a4a492c6471249254e1a4807a92a3064483a492f9eaa418c8ce491f84e20cc41118397123b118430c48f5a7da4de2478c0ab2ba523a68cb919909ca467a449c893238d239e1498915105e03ea472c21911a708440fa41ed83da079c07d48d18fb240ba458d6b107c9228e0c380fa912f47642548f648f6f1edc8f64893a3d213948ee488d9226056243fc76504d921e602784fd01c921ce30f8ede909745dc971821d2c1520d602d863d1c0120c61bf80e4852b057414a480d9dee1d143148912900f245407d47f1827a00aa3f7c125023e03ea3f6c0632b41052e10c821f02951faeb9e807a8fd305040c347d986960d3c88646258c4a00f4a7347cda0ce15348dc47cb900a15d23e1d10724760d048c547c18afa160456747b786ae41ca3cec35723e91e4e11183288f1b1d4c09642ad855a10fa3abc7570b651e163a981c08efb06ec07d47499f820a5c7f04743991a31f42bf8c78837706ec0db802a8e4730fc65e8cc919320fd46594707816e137a36ec87f2b911b3e123960a8d9b1024b3a46c9915604a2361c95929d11afe497895120511aee18c888c80bf15fc02f4661890612c22e0c52d0b82530226ac6050bf61354340875308ed197621d82f48cb712a4b53406f80de01ac07d464d84324bd492786970a3118de2a085432d6518ce1fb80fa82fb52e40be85388c63188c9cb45f9868622922f9c1e301f517c602284708bcf1d543b545d78d26209428b95ca8bab043497545d38b1a1e84ab288f52e5516fe05a80fa8b2b1c44ad545938ca60f3c39a459184824e322b4c357290d136e26e84db0ce216c22a8c0fb122a11c2294c71b030a545cb8b802b115606ec07d451f8a3e149e29381990326409a293cf25032a3c3a28fd68b1e55000e001895e898f000c54f44c3800625f223dc003123911de001898a88eb000cb42447180064a3a231c0032e151186001972c88bb000cb9f445b80062f32227c0031b8d100e00191b0837b000c0de43df8006369a1bfc0032c3909be00186c884db000c36142498006459a123c0031c4908a600187488447000c367421d800651f20a1c003028507360018834838b000c582418f80064c920aec0032689056e001928c82b3000c418415580064a22099c003251504b6001879c81f7000c11440cd80061b249f040a58b9e1bf448d40898006078c94740578a2e282a01fc003049e1d843b28679268a1862004c61d0dba551c32e40058a3e1c1c2b440039dae002402b855d1da6002402b8003093202940028ed90a7a14fcaab8ee11ca2374435c80bf0b0e5a1a004ceb700123b742f88003094a00fcabd85fb1b3e03349678dfa80133b742f880030c3e129401f803b00121184439887111aa1eec76d80cd011255ec2fd8e6f1bf64f54282835d1dc254ac72840899dba000c25285f1019a02246fa40cd8006029414d956881133b742f88003094a187c01d846110e21eec76d8e6910e62354004803f014a1e143c985050e7e3b0c392952b00f60d74726405780ae02240028ed92afe3b1202bc0a5000a1e142ea87930bae335c02b86f70e860e9c1ec84251a2502260028ed90baa02244b98089014a001476c85d507be172c66740898baa174c25f80891a7217542e980a507be336a044c5d50ba6017e2c68b2e800700fc0028ed90f0a17543c985d30bae000c75095770d9a13e429d8edd0e7e3b8475b8ec51dae3b4c392855d1a5e34e425f8d3480af17542eb8896800717540ad803f00be3aa402b9495092e14146f880051db2152c6e4803d0a7a3a9409780a51dba05740018621053626cc13194fd1602204c2c38361112653dc724405782b6001476c854b00ae372202fc0cd02b6399c2ea805f1dba057414f96dc80bf1bdc05287850f2649c43a3807a80af056c7548edd0492000c0ae803f014a1e143c9871f0e8e26cc2828df0807f001476c805f007e04b46b2403f80be35d402b80051db2116401f8d7d0e5203ec29f821c807f00fc020805f00ae35d404480a5000a3b6429e8d73295621dc3f8864d0265)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d742048bf2996f24e41bc4c0b89aa0bec3588229288232d436582fd25da3a4cb30847708ba1d4c1fa92a9051a091c5c6971f143d0fd65f98bf9179e0fd46054cb5ad1e542c16895b68d971b2ca8282fd2a62328c3ca86b30e8e23fa651ce611c520b446f346cb89aa2cac36584b8979b32e465a94b7196d2dbe204841716dd2d767ee90cd05a6453a446c67b0cee1acc48989b3106b1d8423b46cb8d660bec17e801d0d4604448d78b5d1e7225dc365848308f65b743b088348d9719ec33b86b30d62007444680eb106604b4365826d24d2491485e8bcd17ae2f645e48b958812599a5aec67b0cee1acc37189b30ec211ea0dbc405036e1e4c2004b2da2be3fcc16990e096570bf400e890d07c52c5626a84ba8e2f273cb8e847689ab328c09081270d661ac417d82fd003a1c5c26a843116562bcca7a8b7f165a0f9433b867b1446273c303847704521d843a981c10656137c07d92a7217a56d472a8b95162a57043914b2d96562dfca7a84d50862328c09081270d661ac400e87110492118451182290ec21d4c0e0874109be03ecada81851caa0e3c4074b2b824e328c09084d50862048c35986b105f60bf400e8a0f0cee19ec51189cf192a11dc22e82290ec21d4ca208b2a941f00744864873886220bc01580fb028a0e9226ac2fb09aa53d4a3894d905fa1c5c1ed8123197a2d7226ac7170242049c35986b105f61354a389441016a283c9a144d58e2e048c66a897705f6536417e83db0d62007466686770cf613545998b2d244a5b7226ac12319461c5c66a8127012a048443984710d661ac400e84d5143a20ca66ac2fd0e2e0f6c65ec01d101b19dc40647179946048409386b1003a19dc33d87170862273c11484770ec21d4c65e94f516fe070407d81cd06f60e2c1bc4cbd8e2e10c433b867b003a273c23b87530ec21ac422e82fb045251043598a2313f6328c0908123024e0bf464a8b2ba9be10c465e91af1cf22cac666d15d199a3f4c1688fb0999b0b5416b90b69657552ca31805f971616342bf805f296e2caa65ec64b13ce12bc066854e8e2f19ec33b81230d66007438b8cbd10e7541417e897707c6363473082d51c511c5e17d94d90cf619dc09186b30e2e53d4a38887316bb25dc17e83e316024894b484b01a33a3f8c16a915490e7007465e471785fa223433d86770d661ac417d801d01260a3465e83e310e6135617e83e312ee325417d8093051a125c31a81210246049c35986a309aa12c43308bcb08f6552c3aa912b2376510438b48739666192c37e87891b0a0dea38bcb011796552c43990d289ab0f8c6d494df16ba1c5c26a4cbd8de6285a446c67b0cee1acc358801d111a03ac41983e3025a1b2c3608372994f329c65e4cbf83721c1a651c67b0cee328c09181270d661ac417d82fd003a32fc1f28ccd008a173c0fb88c52666494c6d8924f122a2bcca9c944113be01a423989772b822f2c5244ccd824633262e781f8997f05a499781f904361da4955845d06f20e341f1437187c60cb41b84cbd961e0b5c7e04ca7961e0a6c16b901699471acc35882fd003a19dc33d8913194652fc1ed8249194b1d8439f4ca3803a327633d867712265a5264ac47f1d8d210e06e823f25da59847498129048e210a646c1750fc9228e0c788a2989709cc1744c298c5612ea5fec9d117f62ff4a5b8bfe97d312e4b124be7921659825f1d1af09712f3647b9471003212525cacbdd17ae2f7c5e4892317c520d624b84b91eb646f48dd90d324ca1874019883522552e4e49c8e92949330145248ca096f334642bf8d1e96c7455c7f282d321a92c660718b15077a0f1458c4b15962a01ea5aec0b7137239cc07d95272db92cce02496d2965f1c5c3254b2da9021864590c71713cd2c5e60d94b718452c561e783cb15f12c3e5f48fac960b33fc8da4b01a2a23f7c16990ce95e718aca884abf885e03ea55ecabd157e0a848969039224a4c7489b4abfa39e47e48c0931d20ed2af67b68f631e2e4c747a747c78f8e183a52cd12714b2465a54fc6212d19298e1d183a506ba0f92530c1550286155252fd3d32e0d29761d1973b074921ce020887294b73bfc52c8fc890e70a6c4394a59806a20d252bc82f07c520d61508834849709a441685fb0495128687c910709423ca252ac4652a95294e242802a94a31634ac24a4f824a1fbc001860a949b0f3c1e48d0c949309cc6744a478b023462522c9d1197d290e5fd8c111b362f4251fc673025928f603d858d15f928ee2d18bf8941f10bc1fb8a0e947302d40154a37858e26e42274a35959e16046044a338e3606141d1835d26711236246848f0bf6357a517d4952c4a458c99c43c1958e2b341e08ada945b44541548f2a94570a3c14685fb2a9128a679c870902ba0a3a513cad1182e1b0c5fd43fd87fa1dd22d3c5a70aa92896136822306f1288e33b867b01d627fa510cd1b194234241fa8cf8943f168c68448d18b122c623ecc8d10fb20d3484a49df939e0e824edc9df13b51f063e08ad48af72a2c0408c0e8a6f3a0c29b857a8e6f1e7c39b4a1d84da09bc2aa4939809624e2421c0fd108505260a492a69437058c0154a19a34a1c9c9084a1792261cfa389c7ad0e2604b250ac0d3122d284e2e1809e9423542459b85891645283e07d8a0d82821e4a503c98128e103a61bf80e8940b19fc33c89ce9373) (ReplayFast.packedGroup 6 0xfd417e826517722b0c18987b119460e0c1df83b3176627ec5da438380ee32346d08bb486270e9c03b83f505fa09945dc8ac306260e0c24d8bbb1666162c3f28c8d02ee2ed473c8bc0862709941fa82fd17720e9c5618235086e21849778bfd10a62f1c1f1858d0f460c4c218896902de08145e0871b267229741858bb707e61d2c23b449b84ca0fd417e8bb9074e2b0c11a843710c24bbc5fe8121024e01dc3d8838316fe2eec24d858b2e625cbc3f28c8d02de2ed41d2843107aa092451083de870709941fa82fd17720e9c5618235086e21849778bfd10ca1fdc0938077003a0bec04980950a420e0c1ea83148a432b0c5e093bd292d0e0e56183a717720f6c5da8c8d07064ef2132c26507ea0bf429083cb233514863a3852104ca193c98c82fd07ea1a8c088968f18ce14a457283c918151d1e13282fb0d46044429084970a5246bc25a93190c9f193c3a390e305463daa3a3c2a505523c9a327d1a1219a0a9c7aa45299e724c64294864f1ed60a7489a464f85520a7c79b4529a342465c7aa861f14b1148613287b105f653b421c94090e1a1d1a21cc439219a429414f90e28873290c152829722690dde1fa8a0284cb327417e83e5065e0f8c2948265074e0fd460596a1263249ec519835d06d65a3c3078c79157a319c572870302ee1e8c21c83770fca21945c2864f0542212489b9039224a1ae429046378f4610e2294c26505f6335227dc04f09f623c218ac4310a51099666e8c9d07ea0bec13294ed19b639e43a191e684cb33740918c9d07ea0bf425883e307ca4c641be8e79065e183c8f996f71fe2437c1328389102645f441d83150c6e47ba66ed4ed05f646bcb774cdba9b25bba652cca50259335e572858118f1302e17e82fb07ea09c48d78ec7134e31dc5728c67181630ba55ed6a1157a4c64b474abd865e5a8498c927b06ba2af266ac4bb09724c648d796a0993b327421887110f6220d439f4c9d85fa007464e83da88b7085c3f4845b06f132e633e8bbc911b1e544464bfd87ea0bec5fe8bb099470fd477b870f2779302e11a82e925e210da5ffc70911192ff613891af05d23b1c5df4bcda1a646ec1538f5a87970f2c63983c915e10f2e1e583cf15c52e5661b82e919112e068dd90d31fc644ac31082650c7a0a6ca294a03a85a59aa4bbcbb915860ecc5da497585460a5c79d46e38dc61c3431f415d86620572113c22718892416a008c6688474ce48d784228f8f11ec501471792ea4ce2307c3f503fd12365738581190104ae0ff8c6d18e604ac57143f587ea18b4134933d00a2004c008800f26aa53b43589319049a0bec17e86b328e23a4cb3092ed170219f499793350c1e2e3471191af0e261e243b087532df656d42468a3326ee0dd4ac887c68c1f19dc5c083f529da0bf43169319049a5a3c38b89cf0c1e244c482919a8e2f0fd4a7693192d1e4d54749933d00220beca3893350cfa2e0497682fd0d6211dc22e87532df625da307cb9507ea18b499e805126aa53b433b92ed2632093438b860e972b0fd4316826906d619dc359824d142d29365268b1307962c925c2cf63054244b25c0c3f516e34c645a5d4ed09752cae3d68a23051d2c564e795929217550cb5943f58cfa0fd2092c271066204943f7890b14012a7e16b9017054e3c22521d12705364682510c3fb01f5279e00e81f703f2011448a490d837216ba440c2d31e851b2e7d982d5217113ce16b82d11fa913568ce90d305ae3f8a243c021016e228a1fac6b30d620bec17e801d09aa1b2c21883f50c56220475a8677144624344e78c95045211dc22e87610ea62f8c2798497023e0494218801d0222192c4f38487019a154c5218133065e28845c592a9156a5b74515924317f928ae2dc85bd16952886b5096dd23e644c47b48a9f21bd22061fa862b0d9610c426a86b105f60bf400e8e932cc22884963846d265e0044a388677266a273c23b845d0ec21d4cb7d95b528c62e3451589fb2d660dec5c5892b11020e9c2c48b2b17f9288626a83f50c561b2c21886b30d620bec00e86771446273c114847728821d845f18a20945728ac209840d08322e02515cbcd16de28a62088b70944324ac4f385b52dba3332440c92b07460e9c51443f58d9610c426a86b30d620bec17e801d0cee19ec51189cf045211dc22e94410ea632d45159281162a0fd45108893171a034c06c882f0fde220414592a8965716e42d18bfe94b7102420b8b849487034c06c88729457135417d86b10cee1b2c00e867b139e08a4a208cb50862117423b875305fa3a4c5158a212e3e532c5c64a2b89aa598417d86b10cee1b2c00e867b139e08a4a208cb50862117423b87530ec21acc51182fd0d46044425a8c95235e537c495847307460e9c514971f161e42cc16b82d10bd2296c7eb4a2997a22fd41598a4292ef224c510492bad421c8eb51912305aa24aa365c6cb09aa0bec00e8b2b0e463ad451592ed1e722234b48897723651c8e59586770d96135435982fb05fa00746059475024a32d499f8ca3111a2e5479c8a29051a28043b087550ea6006c49c9377298a42f43914b95a67e2fb45fc8bcf159e303c11a87a3087e219442493bf061649145ca8bf298172cac36584d50d660bec17e801d25da3a4c44689772b5a32e479c8a29051a49943c4800f00321ce46054cb997f230145e58675266a)) (q (ReplayFast.packedGroup 6 0x10c44928a592d6502460488976964f2bbc4dbc3c91789205e40b8ad9164e300240bc9b7102d2ff6a3d92828123024462783b715c5101e339840705991236232848c975f321457386c318d1174e5218c8515ce174c6294b9386b658fa5c2c5c30a711e8e00e80970f461862132c7ab04c92dbe34595c491f7472c83a917d23ea23ec8f849d593aa2ebc32b8b4c966323b428c441b9032216c20d4b2b980a347c3298d1c964f0f346124a4d949a5b7a589c62b09e2544255ec6550ca2300a55acba70ca62ea252cc6290eca11843404a579a022cc43298ab4949702e428b4a47ae1a324a521cc83177a194c6424a3394660d4419c905e9467460419f90769443288451990f109d23e9a519c4e509ce3eca510cfab21d213ac8824a0d8e76118434e49eb988a160456f44378f6236b421b403f8cfe00fa2cec5810b3909e600e827893bf277cafb49e58c8a49fa4efc41316dd25a633b89e492ab088450643858c1a0e12491c7af0bcd05fe0bf962c8c1701c430548298cf619dc00e861882bb09c40ae4739877220a2368c6d10e71245e3cf94a88b4b19a42d2490f8f3e4ec2468c0e32e1d197e154865e918b1c6ca8b481f8542207a447c01d1189217eaf2885e911b145c8d743cb879659a23ecc7d929a921864df920a903b004440e485d83524fd2429c353067a431a419c9df049e0e72403d22d202a139c906474b8c0a0064971472babca243a368ca4b0b1a16244aa460f828a03ea2e2c01d1155169e713907521be0cfc8be443fa3e6437c7b4802723ad10863689236880f0fe41bc43f5900a15da1f6c23f0b8a07da1bbd56b11a22c4a1b8c5a70ab10c4e189857d0b162c9a189ca4716350bf638794be85f719ec3d6883301d649a2174c9eb02590a2e489950e84cb244c3a38a16826f01bc971412b81a60364015409187920ec4570402985d20fd417e80291772099417d8ac301222ce42058415176e2ecc33b8136812300a41fa82fd17720bec5d8826501222efc1458bb3080e0efc5db939d28de04ac430428b87ea0bf40148bb90f5208d400e828b087e03d41d386e3178d0a2e01483f5014e02445df87ad05fa2ee411a82e908620bec5d8886910c2223c977828b02ee2f0438d812d0ea62f0c82e8cb885d300a41fa8bb5158605d417e8bb9076608d4132801d273a21a443092ef0f5a0a2c59c840b176e10bc3aa84151766029c37e82290ed619dc2db867b13d64ef44e8428b87ea0bec0148bb104ca02445df933b24a20ac41f695fc84cf078c749415fa63259da09bc319248904ae158968880fb0f242d1402985fa0fd409b807d18ce00a400e812b079631cc32b91b6826f01f409b837707ea0bf41e585a2826f00a400e812b8f621b8c44687410d5e2ffa03ec02905fa0bec1fa8a0f00fa31cc5718c2d0b1a08dc09b8b5902be485c09588b52d9a099c97782e918d5057e2de815e82570bf41fa8c6d15c608dc639858d05f630b490b812b117231ac44f8ec708de4ed209bc2fd07ea01f45718237141e31cc3d0858d05f630b4014809118d604dc13382e9289e20e20afc67d18d104de1fa82fd00fa283c0488c6b15c608dc63987a10b1a0bec6168265003a31b40bb8703025616dc462815f187a04dca4d412b95c631b40bb823718e616341e59217025622e445a87f725de068c15082e884cf09c41399233189d01f61fa82fd141e0f2c014807d0b45091e62a819e82bf036406e80d3024608fc014801d05fa0bec053974726aa00aca3a87091e7201bca378b2b1726181c145837080fb0fd417e83cb05f607fc1b396cd273a2184977807d0b1a0c4c56e407d986e31641398b9480530bf450783f50c1e31cc0148c670cae2b8c04283e308620f941d387a1046e3194636871b030a01f45ac80a70cfa31a422e85bd247901f617e83f5046e31cc3d0801d00fa069c0da81b318de316c3a6867d012231a47518c6a80fb08fc3f780fb03ee04840af402985f60fd417e860f185a2b8c5078c7307c610c41f2807d16b200a4636871b0f5a029c33e822925ce04b46348c5b18d61d4c4918c6e805308dc3d082fb07ea0bf4616842b086200740bb87030f5a029c5118719192a08a40968c6b18b61d2c0d4802880fb0bf41fa860f15c6283c639858d0f420f9419783a704ca070c1238c6d02ee108442e82670e5650d42ce807d2545183e507860f06ee203a307ca0f0c1e0bf41f1818508620f9400e87ad014e4d5c511424785fa0f8c0c2843107ca007411f816502be231408f80d3122e121425c4165847e04840498095100d057e42996611d2604a40f8824701fa057c0b2802a90a7034c06c81e714ae1fba307ca0f0c1e203e1d385a28fcb1eb451147a380ce203a3a3c761025914a611f80dd0251148637895908937335c2be858b15d510de1ea82490ec2226a189cae918962b82132c26507ea2b0c1fa82fd04ca2ee421b8bc706260f348cd4437997a0c4e1fa826515860c4c5e3858d23cd0c4e1fa826515860e9c1898bbb07ea0bf41328bb9046a10dc43488bd07071ea4398431384ca0fd417e8bb9074e2b0c11a843710c24bbc5fe83130222125c25d931907063da48f991311baa437a1c1c3f504ca4ef438796d52a6220d2189c3f504ca2b0c1898383178d0c4e189807707ea0bf41328bb9079a16343d1863712d232344308bc1176a4bbc5fe92328707) (q (ReplayFast.packedGroup 6 0xd4c8de4bd58fd6337c8dd4a5794ae5a425d7c7eb2c9201ea5d6d6c107812c6656f80e317652c560a0832a877b33b41de8ca294bb1ecc5cd4a578c9e104c1bb4a39a6324b0c4164a1f9e163da416a8f4a92ef5254b4887eb06ce24b607183c519ad242e883901305ae479a3d1cb0523491bde3f591b28dcf3c947aa82d71e01186e9d18f251eaa3d6c7b083532e81138651c8b0e88b740ac86c430191da144a17fd4ed00bd080e423959280bf017c0adc433023b116c17f405f80be027430d94f500520484180815b07c6138438d81851cf215dc0348b330406047428b96eb2e4513860ad83e507c6017c04e80290602048409194f50c360e9c37e80a70dce242c17a947b292a373433583192b261d7c2708a0515e61b746cc8a1e82b7056c388950e82b7017ca7a83db0dee02740538b7f0242049c014830102b60de430d81cd2a860bd4022802b00d251ec10b808f065e048c1d38dcd0a361d545798da9115a1b742db8bd52d8e1e8c51a8ca72ddd1e8e52b8ca714751b9e053973916324a74ac9959a8407080cb9c809d00520c0409094f52616458c3028a5d2ab5080e672820282b71eac9bb840302b604b417a870f07ee228a231cd0d0ca6342a0b2d3770ed5017e02f816508c600a417f86e707c64d2c00e8629106a0e444e7866b115212c4024843a88c71e8c1f1805f07ca118c184801d0c5219ac053839288c7017c3d1972107ca0f8c184809302420c0405382f508c625da3d1c30100be1cec39e8165096218bc16e81570f45226e8bd833f20e51e8e2308bac8dcf1cec25880490c5e025c3d186e70d8e31a23d1c09700ce4d2c21d801d107e271417a86730f45017e02f83e5113624b23dbc3532c9d16d63db90da8b53010c6c0865c80bf017c2da892d05fe1ac41f1934b130200742d480490c56025c21d806705ea19ac58a82cc900f201c330c661197122cea4790148b6b0f5402f934b003a059449687b1116612c42da93470c56012448982ff0cd610ec454493ba2da0b44885492d80be0c2221bd23d22820a6c88443b58e1e029c3d58ca480bf048c02f85cf111d017e0b2802900be007404a8093024e048409183b51b8618ac25843b588ca298401585cb27fd017e0b28baf07c639e40908165175e0f9425880a70a320254049801d024e10dc01583e302465b6c02f8379076a0e2c1c6893b08ba24b202fc465065e0d7c2a1854926fa537c02f91e723ba3fb48f484e914a9017e02f8ccd246a45ac91580252315017e02f8a54975f00a409080930b5256bc232830100520bd44928c588b530594258445b80520c021c2c35f070910de0aa814106f105960b2801d086e00a422d83db0b521cf43148c5b175b31e418045a982ca116c1ed87111975116e0b286f702ca0f5421b95af24ca0484014801d06020bd43358c7900d2048409392652b5e00a418082f50cd619fc43d802918b21eac3b5870f18de5ae42d4845b1aed1afe81286be94af34ec157443780d24d6c4c0816516660c2417f87b10d6210dc1ed86f70b4a564445985170929292e51990e29473521cb4d43b5863a594a1c9c7650ec227fa0b2c39316660c24091812102ca0ed4180830907ca0f8c16e8157140a029c5ff95932dea0bd21dac16507260c041848095024e048409183e507c62ccc034838f076a118e1c48a38876b0b740ab81550056118c280853f076928e6b599653007d224e672963682cb0e4c18082dd02ae0c2404a812702420f941f18b3300d2029c0b282f51b8617ec37d889306f24ce40aa95ff149600aa449c38b028228e407d416587c60e4c18083090242049c1f280a705ba055c04a8123166601a4492838f05d625dc22e80fb02ca5b6c0aa81b9005602dc52b8c4b1126201c5c58a2b0ca62eb252bcbaf28c6295c80b82d522d91986275900c89a311fc268861887270f9437e802900d24d6c9a583e3166622c43308393030a0dc423b466180522ccc2aa855926963a5c5c286611051341e2e7855897ab0c4c50f43b5876a46ba5c4c07b18aa01ec5ea83bb158d183e01581418282183a2b7c56f0961158e5c485632d89341659080ea8d231a443254d038e221cfa632cc2b15a10ea656483a9159931561e78c64957b2af462a4d0197b60f1c5674cff977631f43298c7a97d70f0c5f54cf58c4251541304ced987a2b7c1e48bb299cf58d43638abf828a050455f832699bf01ec66f8bdb0ca6332a66fc6572b993376329891729d12cae5958d33182a194460b4cdb8cda137a66bc3ab16152b8e07183ad17e10ef61e183bd15c52c1e1e183bd07562c1a66acbc7294a2b0a3a0c7ab0e8115a68d4906b0ad247023c6c7af0f1919c6afd826c8cdb19b433849cb8cda1a6c4e54cbd8eaa1ebc09641a182a6068265ccffd09d24812651d4c91585327619e83532185312e9078c4b245d2c66a01951b0d3606b21e0cb190782325664a83cd2bf13256b938c02991b09244f9448d891a126a63cc43d107e0992618cc7519062b9c35e8c3098df1e440d696b898db04f4b2d4315862a094c99c4c69a9e60f6a337c6730cde2712632c3b915ed316e218871108c1283639e8a0c98b31eac52c873e97fb2ff433a4abd8cae2af468a4c55957a3002629c7ab0ed527fe21889fe989f47a480a81cf2121312e2739016985b40740e79098981744e47e084e722792ffe053845c92ef) (ReplayFast.packedGroup 6 0x106419986af032e0d2c86f41498f5e0d9c38d9233254e0524ab6875505e604b20cbc19720e90cce1e08f8715b60ccc1a791f486670ccc19b909d28ae445a19bc727068e0cda199c333069a464c287909c8b3f15b407c82b7078e0f047c38b4f08321ebc00b859e8c6f16ec611459f95164f442de93d318550cde19b834d2066143c862456d81ee46ca287cdcb08d612ea07bc2b701f25b7429380f707820ebc67783671cf23304249846f05ee143c56d8ad314ce1cb473e450f8f4a08dc2c68c1b18462a2c34480f30a1e16ec7c38b4e879334f444488d72c0103de15b85272dba03e407b849307922b6c56684130c6e08f443488bd27a65c1c77787dd155e4f6c56b43c9adba08dc2c68c03273a21a445e93d32e0e3bbc3ee8b4f27b6308a07bc0f7056e149cb6e80f909263e1c37c83c9155e10649e99707126a16f4341868927a22b4c9738a6687930adc29380f90b1a2d3c20c93d32e0e1a044978669079103de15b85272dba03e42b6849301ee16345668309082608f4ac593b915a61a0c97340f7856e15b424985272dba03e456d8c0301ee08dc9ce93db10d2308c45e87dd14bd15b615b852701f2124c7c380f70b1a2abc20c849c81ef2b6c5a7823727a65c1c2de930325d203da1d7c56d15b60ebc564456d878e2b8a293c07b0b1a2b1a249d5f51849111e237856a8793152c2a688e887532fac1d443b1815a0e061779618859f16dc491424b8cd206920fdcb0703f62be41d88af683f70f241db8ca883bb25d437b41a591da06b20ced2652a66023a0cbc54d097503e607c81fb01f206740cb8bb3034a2eec561858b0e8a3d6c5dd91bb0952151c8d3419781f2065c56f8c3f0b3e1bc41de83b71266249c3d982491871065e0cb80f9236606961de86f110c61ecc4e1419781f20bf424d40f9833a16dc15b81972d2203e403d8bdb158e1e8411b85e1117623043f0886b01ea2f640d28029059d0696563823717b601ecb488be519be3e0ca5180810d162a0c17b8bc881f30adc0cb969101f206742db81a507822ebc125802918b62b6c53387a1296a22ec3f08f87155e106406281dd040e220a125c2b7034a28e40cb969101f2092c56d8ad90ca2491c1a6834f2e220d1ea2b909a84970adc07c81972d2206945d78a3907820f1c62d8ae304964c64416826905ee3dcc00785fb06ce124a125c1a5056e065cb4880f91949069615b81972d2246ca0cbc0f9056e065c3f591b300f628e432b83c10fd63e0cb5682a3053a0bdc1259710832f03e415b8197194e46ca0cbc0f9056e0674a4a81971a160f0407183c5075625dc585929f0a7614fc17c83c5166e58ac32a8349068e42820cbc2b704ae03e40cb8b2514724d2415f4197856e067412b94952692149c79c853f19d903e615b819d0b6e0694b48819700f62f6c56382372366325490b80f9117600a43f082cf95060be404092671791065e15b81a52d22067416791b3032e0f0207cd69101f10b3eb4885b71472303c56787a1046e111c90b8c0911720e0416741a58d5e0adc0ce856d034a1fac51641a581c628e435783c50756095c58581a514ae31e479541a5834a52522b6c6af056e06748d994950a7a33b479c43ad975a0eb41d583c316110b3e0d28bec833b335c0ce81fb94062c648d9419d99ae07ec3578d011a1e344468980f9005232ac0fd8cd71a1e0f043578d011a22344c0cbc0f905f2065c56d802914ce4f3c45d87e104761ed45629449018a2e6c55741978052316c7bc40f98daa03e403d8ac719be2f943d082370e62528c45c87792a9903e61e086d501f2065c56d8ad9075e19442b68ac919ca299a0cbc3c1085a0f1c571871b246639e40a492a7059e32f4ab640f98782065c56d8ad915aa19442b680f914ce0bdc562419787820f1c4688c1f0f4a05dc7c38b4f02a6067462d82f7032d344e3578a2c9a230f04a4a96910fd625dc79c80e3078a095c32782f919da2cdc1a385450caa40d2687cd0119ae46cc685d6910fd6095c65c4d0199ae340451cca3901c62c941e28afa9a0307ec3578cd71a0246ca223cacf046e303c3d08bdb0daa111c6f18bf91f0e5432680d4952d221fac12b8f3919da151428f8b25078a4342676d29f24ca15cc2ba86472a65056e216815a945b28b415182a51f05339617b836699af1bc40fd4cd586ce0a348d7828f03065a7a65cccb90956129c86a9319235132e67928f5f263212947ab4ca79632295c6534cab95062b1c0408f78832f0f1c0cb88d112622f4a653c0e3078a2ebc5928c79810629c262dc3c70af52ebe7c2834d069e3caca2b8f1c963333540718af1078a2b7a52bc0e300520f0412b83c5164a2cdc32a8f83222a0a7417b824b8496451251ccd01181d0eb656783ad17d9218e43183c307562b82431cac3075a2ed237bc8631e55186e08095ca83f728e458c8ca30dee295c58c861b194642f462d8c79292a5a4412b90d7219a0d5420c840d204e04f45d78c6f05f205b41b3805303f6153a5d7cf250606435479c82bf09560bac67e946f173d2c666518a5714722ebc5018ca516312ebe5d78ca52d22038c12b83c514e22c940418f3106923c9a5d6ccab15f60edc5ed4a57947200a46518bad17aa316c50196c114ad3296b9290df0692445a651c93318a531e662d969106ee095c20990cc98df1ed45cd4c699f0e0c2262dd0d3233a)))) (q (q (ReplayFast.packedGroup 6 0x56c00e83ab089b0d9c14386950fc90eae055816b0772499425b96911c4611341d586f6889b1f342b640ab82d603e422680ab19da150c07c816b089a02ac6768523815e15041bd40ab809e00a40578f392d2211a4232886d01ce4e0405480ab02d20dec0b4801d0dda151c347974505ea0472226c16b01f2113467686b309765a44296928112822fa429188ff04ad148e0148b9b05f25394146444d82d60ee679c84bb2d210cce51a858b0f8103e605786fd01f10c661dc8589161103e605787c906320dec1ba931901f248cc2aa85590b86546207cc0f9063202bc1bd93190ab20dd43e4839702b65b0418182f308b903e618c80af06f64c642ac83750f920e5c3a280f902b6205c2db85cf156e4974341845c86331f243a2833306323ce4919931908990c663e48745015e0c6498c83630a450c663a283330c9e1f240578373063203e42b481691622162c4468397003a056cb6087af0cae0c0c14382f3025a30a4075488d82d22e2a2b4c7290e5a15a23e4c74501f20ccc05788ff0f923ce498c888d06ea15542ac85cb2a26218c474c62d1b85223619987c91b723ce23e4c0f90e8a23fc05792650f920dec1ba9319096e525467695130f9a218e9a0820d26691f266dc926501f21d1447f80af06e604f443184b7292a33b429f87c890c703e405783730e8a23fc09e85490f911f361758e2c8f934ddc4ad47578b1616341db8cea8def2c241dc8b248dcf052479c46e1825a11ec38e406f803207040374523a54e11321cfc9cf073d133e08e830902020bd207cc4cf0a4603e419980af06f6095465c93190e8a0cbc9aa86e7164a1b6c24e906b238246a43708fe48dcf02bc0a4837a8dc3073c31189e88db72c8c3298b24833b39e40ce45239b72148a317d1571e820a8488f459f9fca3c041508fba8a47095c199450f84820c2207cc5230a1e4c6405793550c5a276c37e80f88a4736e4287c523015e0ccc0ad850f06f5148e05786fd015e0ccc5b68f390b3e193c291804b0b1a162c05781690c5e195ea4a8b9f19da105c208853f06ee248c67e462f8c5e5b049d284ba8c5f2e2c9e987550f91167e1998f39015e0dcc2b6866b1b7a0bac481801906320a322b6c64f16c61b9c1538fa305aa42ba28fc14106590eae0cc81950756147a2b4d11d05463e2229ec07f046624a207cc5590b96370c07c450f8a3e18a479c86eb0c9e00fc1688dc32089133e37e80ae892754cc2bc40f981f241121d5c2a51e3d0d1e37085eb0db50cde4469378866702bc0b596912dba124c19b86fd27a65c1c1998347155d0cce2de893501962574344868b116e2b4c1998ac4866f05ac24980af0b1a5b74b4886fd27a65c1c19b8b4f068f173c48d43378b7a24d4065895d0d121a2c45b8c1b17a60cce442847d250e065e25e84ec82d72db405740f985aa24ba071c16b143502be15b80af1632038c8d940f7952a163453440e3856e02bcb738b1901f212ec98c8256815f03dc15b80f9015e038c8d983c1097612e498c81972ced038e05780e301ee00a415b80f914ce2b6c25d833307820be4562845708ca2b42199d1b3015f03dc15b80af07820ccc17c8337078a31541b38802866f5b742938367075d0cce15b80e315b602bc1e080f701f212ec25c93191e72065e17c91ae815f038c07b8029056e03e40cb84bb09724c640578257a36e3d6415390d0815f0074b6e8a670906121423e846908ca11ac5699707019246dc7f0872501ce21b48dc8915015e151c3ab94b715ad065e07182b701f201ec56d825709764c6486840e3832e03e425d80e32c4e1534b2540e381f20adc19980e30782065c07b802915164f4c61580c9202631bc0734333a366065e07b82b7032e163407c84bb26320adc03d80f909763d6486881930f9a0b0e1a9919a832f0f0407196dd0a4e0ebc17c836681ef03e40a482b701ee2c640cb8ac315e22bbc32991bb01ee065c5778ac3056e2bc43298b1901f2125c0ff8f3921aa33b42968aed27a658fc2dc91bf0a7a14fc29d8568832f0adc07b8b19032e291c5e68bc4832f0adc07b8b1923660adc07b8b1901f207fc8a38f3919da14b411b858d0586065c03d42c399da14b4648827127a632143ee85b9116a10949778c7305ee0d9cb7192e71729065e6488a95061201fc7c38b6702a616ec78a853f1eb903de07c8149056e065c03d80f705862c0c32980f906660f045c48337100644541518f82866f0d9c6778e7905ee2bfc2378e7d14d50cce15b819700f603dc1618b030ca646da161c2b7032e01ec07b80e30b1a46ca0cbc0f7056e0b0c0cb80e3078a2cda161c0f902920adc07b8197078a038c1e080f91f0e2b0416182f715ea1a2c49a93d316510b0e1e28ac108320eac585896714e24f442de85bb16522cd42328cc1099e547c79c419781f2052407b825721a104ce08f813282934c6425d40f7856e03e407b8ed50ada0f04b8c819700f626445638b89046e1ebc7c38b3d066605245f0870302ee0cdc208844517ae08341218755266a0c0c177856b058611bc4ff862f096d0cde3578ac721be125cab48f69239615344a8433387823e1c59e87af17122b1c4c8807b2e323b541998411088a2f5c10682430eaa248c99a8a83060616dc17780c51c12378409687270322281481089f721390cce24e807a832f0adc2b683c101ee03e42cf8f87155e) (q (ReplayFast.packedGroup 6 0xe7a327c6750a0118ce2d28b45018a2a1a317d4ff147e349230bcb4f07762cfa0f9c211123207ca2ecc0b301f5167e43f876108f620a22cdc0c9019629fc1e78a64878b30ac6328afd078a2ca22ccc7a10b3115b63f48632800705840f18003005515a611d823114c90ebe1d7892d171114f68d28eeb21a112de37486f90c31124e2dd842487a30dcc6f9837a875f0ebc5c443a99cf2124a0fdc1fb075237aa037c01b00dd0ee632a8c928757320c29e8c7e86cf0f442cd826286432a140628b4285b7050419442c5850a0472157c48500e90a763d282da8293192425c40f7858a0bd2057c46508d23a02045c0af16da022c07b832101ee0abc0458149178a2f1c14e8bbb0ca23e0cb6093a2853b5b040458ac3055e03dc5e28a81115e22e444f88b511120a7425c43198d3e4a1c086959a853b11bc9da8d3d178211f45df414981ee0abc04583ab053a4c6418c83b9029212dc7c193a305ee0d9a25bc65519fd0ee67ad91bb234e12a467f431981ee0c620a4caef079e324a07bc0af16da03dc0458a032dce052404583cb04ad03de0578b6d0116280c0a4808b055e291cb7381ff140602bc79c8cd519da0bdc07b8569077212dc2a0854306f50ee6237847d0772194c1e78e7d15d115a604582572dcd0ee65788c8900fe08cc66c42af815e2db4157431982920eaa157c08b055e0c64190c3cb23650c66157802901160be418c93a31eb60c841d5829d26320d9e8d78f7315ca0f3c63e4321a7462b0c5408237178e2ec4a7480f126990c660a484970f6a02bc5cd82f9055e00a4351808b065e0eac5618a81046e2f1c5d88b39085603c425d84b908de46bc9d28b8128ba1aec1b38bb7178206a40bb957d27690abe0578b6d02b6022c50196e7055e047434a86b306421b9a157c08b14064f4cb1f802901ee5b9c0ff87b505f22e6c66a80e70ad2031c5b3858d156105ae9bc89e3115102ae63f94e9275e243a045c16b0156022c98c83b9121509de4e783a2811702acb1480af01160b1c1dc80ab199a287c99e8051160209dc15482af09762b3a157cb01055e287a13bd01f23e60b548b7408b815658a404540f9a8e23332045c08b015e02ac07c83b90ada0a7413b80a72d82133a13bc3190cd60bdc16484bb0d760772045c0f906060b7418480af01560ee42b6829d065e09dc99e862d005a01447c39341042205e4b14808a82f3370caee82f48117138c0bc859f01163c747b481cf09762d0a045c5d900b6231c045882321061f3caaf45d9a6c641040c88aae8b3f3e0c8f9909b0322384a0bccf0b203e40047e1861f02f10abe4ed895103220b5482642778b3e09dc4cf968f05ae26f479542778b3e333414e82af09c6370c7c386290b4a3ec47e1902104ee1c9cb5545a581960324539459f8b3e47ca157c2af0b3e56f416b8f2b21de022c854459fa22a0b5c80f456d9eb646ec7f1912b234e022c16e844d86065b0408e408b918e022c41180c927110ee605783b9058e02ac9aa910723ce0b448b543b981f20ee4027862b09fa577449e84cf1f0e5b0407343b9815646cc1dc80af065e02ac07c91b306060b74b1484bb26aa0eac05e844d159e2a1460781dd181a22bc9199411227e3de445c8c0910125ca2226d1151f06451490c91f300b6189c77582d11c62138c8b7909b00964e0218cc4bb149905e60bc88fc853b575c14e83191e750ee625d962906e35b0452643658d3e148a07cc16b015602bc07c931907721acc316933d097658a4007801300a246cc52682f919aa4b8c146860502ba0d94464883286cb0d941b843b981f24c64055933d00a258a41dc429d853e0a747c143b989763de48d983192c4e2b3a18cc2a9053a45120eec1dd159d03e605580af01f20b1c18c8ccc875728b45e64321803a113218cc0ab07560c6475a8320875703e4014801d0ada047434a86b3097618ac43c83b9075515b617c8be281f302ac07c890a88770b5c80940f981f23ad421d4523821a0bd221dc31901f202ac190d1b32c52293218cc0290f6a2e6ca2541dd97da0eec60740f9815e0cbc05580f9063223fc08e86950976077425c852305ea047434a88ff003a3b5430b86b30c5619ac99889ff139e145c2328c5f106a11743a9964b162d0c660578319097602ac25c862b0d620be43da801d199a1114a20866b041a0c8430c864504510c6625d80ab015e0cbc07c8029009e0c6408e88ff0d2a0aec21d82f5015a21e218cc0290f6a2e6c18c4523a466087c97c871907450c6623280e681f3125c3518f5b21a644acb4e91bb0c42176431e9452815702bc07c80ab02b60c640b5856d26321bf4359933d001e004402885a512825894b8e89f2863305ac07c80290a4615b4b4894950ad248cc2cf88ff0f6a2e6c3ab8319264d167e291816b0ada5a442b4949502b602ac98c80f9267a01442cf862f05aa58f22cfc6b10d6618b400e866b2e3a0ba22b6c149015515a62cf8efd05520a747e24523a6aa02ae0b580f9003a056c05596dd292a3ce435886b3089b12e43248a2324c90b1e17587cd023a1aec164874b058d0eae00c84b92b7623d2055c0ab075633b42a18522877312e42419265123e4a9a1d5cf3902d65a440ad80f9003a1ac459082fa815702ac0ad816b01f200741dc8ced075611340b587cd24ca12dcb4885451c4615b42b4875716490eae07c816b0772) (ReplayFast.packedGroup 6 0xac240947a88371cbc627440783ea06bc0da853887f719ac9c141cb9d7e00740e58abf07f61ebc18443f98b7e2aca193c2d721660b442728fcc863f19ac922944085db031c5de41cb96e20c9c0e584c106f20c7ca828dc30c560c2425d84b10f5e0f4c4c08a0708820bbc17684071b9a0fe437083f70ae203ea18fc4c103960de4193830907a611243d7842d065e3afc00e830309aa0b7415c841b0c561a04aee80eb0cd211843b588eb0dfe1c742db963f148e11ac4de853b19da05e432e8109063e4d2c2fa8bbf178e2f0c2138bb68837112401b82b9086a125c25d86f713024d2c9a38da9065a299447583e72c7e1074587885b08362064a6944d5885a3afc260830308821d5c086814112e2148a224cd7101ce51bc19643f987f204b2193c1cb06f60dd4316933d00260c246e195dd1d7e007421687af10c64d042018211123e0c0a0e5c01d1d7e0c9c18487af07f6072c9cd84ba87f718ac2a488c6878b17644dc96fa875f2cf45d9841117ad0e7615c92a917650c9e514807b064e0f84535832707c20ebc514807b2692072c07384d507f50c9e514807b06121ebc21693490396039c75f801d064e18ac3408dc301d611843b5871b0b6e200c562432786120e742208303145201ec21693490396039c24b8327147a200c293855919821c6c0c285d908ba0bcc17782b909c10c9e22083a706061ebc216934901ce13041e283fb05720bac17782ed267226f46c480cd0aae16dc4738517064e59fc443865317bd0fee56f8bb319ba31221e2c38b071a277c56082b905de0bb41fd439d860628a403d83090f5e4d240e58ebf003a4d041088449073a0f1431595dd123f247c0bc439da682083c18180e707420e7426582eb1591239e54e8be519a62c0c06488e6889329ac03d43c586124d041078303145201ec9a481cb01ce2b3417583a3099616dc53b89a50c66489422483c4959b08349a493352572155c564c5b7158b0ae453bcbb32db23122514d3490b69277e34f810d07f515a633594412b960b6c9224327846e15a20a2c329064e051499a42b9958a2b2415c490393be32c45148c3c9063031462046f5819229da2ecc7070bb25bea0e5c6f50396012c9c081ef0aca07a475f83091ae210b47c3883112060c0a0e5c6f503960c22473c7a124e9072e1208d0710f206c40e546f586123e1c1f0824102b60c0c66484c1003a173c925925309961bd40fb83a503620a1c142816711cd13ce2798b2c95930b5c1688fce958b3eb485a82d521b52b0656f8c4910da310a291d4df2df61a7c291801905251f263c087c885870b0cba18349069a436a55fc4b1097601a49ad4a71ac9629ae534964c85875d0c16190d094d31ca43969240943328649074a6782820c924bfc07f28691e763ce897f2ba240ca479c65311e5286e8479235025e286a532d03f205e424c53296aa9437441c8098a1b2471299684790950e4a424a112c2110449297e23f869b0a25296e0d880ba949b2934193475d8cce10bc3ae81b7149b10c41c684608aef2934668422189d60884a8a85768f3b41d43ce90de94af15fc6674a4d8b7216f45bb47bd80ce1ef251fd1e723d61c948f64a39a47e1c9491e410b8a2e46bc0854037947200dc01e8fac947340bc01c8f968e5f27a43974a35820e1462516c42f064921864309106944716242c58b28943f1914a3f49bf937e471a50dc6211ad1182668e8d1f1a1230143048d1680df01bc97149e38a9e278c29c49f7a0fe424c2548f1a800707a400149e983a607547cb49e3ac8e1562469c5190c9a234a44dc89b06a20ce482c433b867641cc8f6834322f50fbe11b83ee93b7473427391e289d713ac17449c38f3e1aaa4dec42d0f1a170c265499f87260f8a0bec6072a3205f24c8cbff0ece1f2219ec04b2bd2372c09d83fe82171454289810b2d5d0cee19d905906aa463a19dc33b067a42523e2c7c5192d25de10c821103e125d60598da892cf58a44b384a509563dc24b3d20f094e3df24a8c38b071a0fee1fd877501f5253686f872521c9002631e800892830cec817493d8672464248dc91b0259041e083894c926753bc1a3492f8b6a3b2c404492d8a32041cb7d45658f061592325c7830c95132e3c084ca8913122459745778f9215da404c8092c7107ae0f581e501f5246e0ae86a0922f1a2c329870511e71e7c4798736920745dc32e48f581762012464c7252d550a46932829113fd231e075876a87f703ec1fd8b14911b20bc1d244eb8f163412274c4e909d647123f4c7810fd121f632986a890db08dc44348538ca6245a3f4c7890f220ba237ac1f926663b2a13ac7e904e917a621586f4826317a4098445b8e4a3ed220dd4871f7e116c86c903b0836180a41ad3af27f5017e1ec805e906700ec7d64809993a58ea3f4c85322360ce48ca47c98f121e443ca82e88e0f19a438347c1957e0ca23dbd47b24ca0d923c2c3d305fd1d5e1b29265250d1be623d86188b6b1be42da474bab5e1e4c35f46f98f6e44341aa902e8def471c86d85b5290d1bb66d488068ce7499425845a5851e05743aa827106620a3c1468a0102ba006400d87848b37310464283c715cd11262cd85a487f319cc1fc84490805089610c82250f8d16fe52d8cf1171d0c861908bba816302c42df46e7827a0f7a32bc65726511a3e93c811c8caf225c43e431d863a))) (q (ReplayFast.packedGroup 6 0x5984022804b04864c04259804500960bdc0288053002a0044007872301c60f4c73c893d038e28bea38892a838f012c17b80510022003c0e38d91145e333249ec02907721d0cb3b91f3222a3dcc0e3893d187d1c8e259804500960bdc0288011001e0f5c047828d2cee5a84391849a8967011402984b281c7038c1f046bd80521af2592c3d705fd02ae0148c8519062b9c0558bbc886310b421888fe96471d4c5bd4b21a4660cb214ecbc517860a7459c419b846e066c92c93029633117428046bd95be2ecc61f8c270d7a312258bc0871b1a379ca308e288b9b0cbc3ec90bd1b961734a664a63809603740b64117a4de045a518c09d0115144e2898519043e176250bc0332a69175e33585d686870d0c97f47b1803a18b4335934906d628c453187b1142d298e316866b267a00446e68a310d2a007417c8229139e0f8a518d33d00224d241b5862d14624d2499e80111b9a0d7431693430432085c10687551b860daca7682f72ce20bac2658c5314c60f8a518cdcd1b860c242e5892282cb0f4c087c16506f1018e031810e8913122417d48dd8a762372440c391051d0fbe5678c0f17da1e841f745579462155c16b888096230b1cb3b4b0bacc62e7a584cbb5178e0fbc5614b0797722f1c3618ac28c031524315860096031e845804b03803a059a227d2532666113a0e8c1d11f3630b20e8d0751fe207448f84b018f4a324a57fc7792799261e00e8851930e32ea125c24b0d011d6653387c103661d644288404941702b45054a39947248da013d02f2112424c0138f1a95fb037457cc23f1d2607c20c3c04f11e21fba038c071030d2b562519006957b0e2c56a80fa88171c3c65d440988162af45c3840917212af6208841719e5171658a83a483d717140f5446388c62af451d498b89823afc4c5439d90120e7255fd5cb2d7a113a391d4710e451dd655f8bda8c6f18dc5a745ab816e16ac3ba4abd8b462af257bc9d516862e7c3298b9c845f2d0c6038c0d17f25b2c1174af5a47a3dec91180272211214671a88510c1a1f02535c7610eca1b824dfc9bf21b5149e127807300550ebe1d78a6b0a4e2ce2576d0db23d63d9c01391d495c70bdc38e44dd816e13722d5c5ab09bd102e6358b5f08163182300c01d01d6314a0efc1df0c0127be00789f283bf077c16a89ee95af04145bd49ed85e627b256ac0b507ee390c58a42db82820b6a55fcbbb08322d0a527c2311261292e01a8e9a85b70b6cafd85768edf292c60243b9957e33fc3b783b894972f3c5a18a4f181928ce519961514952b4e6208bdd193632b41398472959b4a7417a83652c451efe31187be870b1bf41bc83850ab12b260ad80fa88c7168c23148c79d7e231a562cac50251118e55e8462958b040408e4ac1924a05e255fcbc70ede2eea52bc62b1b85293e3458934945b21ec45649419136430c4a090da845f08bcac549c98fee227ca0393ef27691fe60d8924f1392336a3c9ca5700f51d6e302828729720b343fc42a185423fd239ec03b1df114c6010853107e916be73c875a88b7116c7db43579f5a40641ab8f968aef28b43c9443d8aee310c6208c27188e51cc61d422189b616ba0b5c16b003a0884314873d0e761d8421e84b1143b056c38bc4610df1088611094e302d612ec9a582ff157e56bc3d98555143a56444de8538844305ac1ec82ff097505ae110830302b61c5c31487610eca007456083e1037a12c40b5860d04da1c5436386c505221a7c527416b837a18a441f948b0c3225c409685170e3605aa560c6fd0e2f088439745238b961562110c6b10442056c359859f0961088635884bb044212c455f846f02b601dc9a4867d0cf619dc00e82ff13024d2c1f082f9255a51c44e7871708ba148a53bc15b05d1088625d87850ce653b455f867b0cee1eb400e837914ee1ac41104a77957e12ec3c284b100d21eb4add815b14ed0a8678182a11f791c5e35f871700f6200c6668adf188a4ac45d94ab38c3a207a4afc42d07a6257a54ec0a9021d2a6e1399200870b15542e1838518da14e20dec719037929de50e971d0dc129ae20c840d16811156437855b08a9246e230891a94d313642b84a3d947a01ea532c571011d295634e89130379120692584808c971e043254a4fa53e573a51ec57f153528a653882c300f5286e3d2859c93bf286c8f3429f853e442a12bc25713be3df41528f2893bf0aa4151910a82970bd40a5865c9377266c36590bd085e088a059c0b3166123762b885748fcb237431094528d9f10c43f2421b8d9e265a044c21b01112676534964893374f643ec478d80521a021f6c1b507d9122634d8488820b10b43c640f7820a03da3f8c2530fe125c612889ba8a6f17fc29b491f892e267247cc497133508b611693a6824b093c0924611846e1842044c20d011114ce2e385328feb0d0c3fa48f594aa52523cac795149d1b8e00e86e291d7248c1d748118d0a1a1c408472f8396119439781cb157e57aa473d45903ee06c46e6472f8b96072a38ec92328811bde396872920460b5c88e46cb8fb24f0485e46178f5e264a2fac931110e30ca279c4f30d962cb22dfc617155d15c610b821f11e9155eb5f8f268a4f103c5db4523885a159449187af07bd138648a81f6884f109c28044d58022375a240ca5b02cf059c0b0802a889323e4af44427a66202e433a94c12b12) (q (ReplayFast.packedGroup 6 0x4b45aa8433066209cc5a8417f82ee1614b40416388de39e209dc13b15610586232816a8277058c0bf8a75027605820bfc2370d0600a449b8b6516ce2ce42c686532785058e49b8b6682c32ac41198b5f0d3e2d443498b650f3e53a4a238b38827708ec0b092c102762ac20b0c7e1117653a4558413f813a3c2209dc07f167104c628e929e81c719a481b405181c60054121842d00a2223c0f2847080a30224028801502da04ec216824308e2040c09f84d5013e5622028c015048610b40448471020249ec1108015011205b409f842d048611c40808dcb00a2038c93d849b0d7a14042a687c281c70054121842d01c603e6044847081c7005407f80fd0fe20074455813f2496040402880e3121a040c10c814d048610b41d3927b2e0208841ff843d030220242a6880681c7007400a80e3043203f408180f881c7005400e80e30262090c0944131848610b40908b7f29ea026c23881cd00d2193207cc8ab027e136a071c015111e05b409f82f71b96014426a842d048611c4081827d003a00a4221812101f2153407140f9805204c425a408f805230c2044c015003a090c04480190b9e1382044c161011249ec22182f7003a0054121842d0052023c0b180f902fe063c35e81c728b2153c1ef826707ae0ee488a9191067247ca133c6f107c1071e0b0801d03d6152c41789550f85063e01580930d9106060148c8315ce286c640417f82c210b42a4854d28b20f7c3e1888f0d79058e03281630a921534516888f2929058e047801d002a0584015806524f6110c17b8009085a058c3a3873b07c207fca4a8391012628ba0b1c08912c9023e00e801502c200ac04482f7085a1e443c596192866058c04786e90da6153c9d6818103d5023e032808f02c61e2c3c8801d0112110c21689650de218a4a4a87170961023e17b801d002a0584015927b01f2023c0b1c5490a9a1592047c06524f60bdc004808f2cee46bcb71937b07ae24f2047c0670a2102260328443003a0054121842d027e1514455853f07da1594066406582d2058c091824300ca14844f3406582c60bdc121842d031e019403481b3011e02220b1c015003a0584121816301a61b220b1c015003a05844558243085a201413380fa811323141f0405182fe108c1f0400982c601440e38009048610b404482f724f62eec110c2b9089e1354a38408980a2071c00e8163002a0e9c08f8029181a1e94567814d048610b40aa8471011204ac3f781830b3a30220e3c01d02c6002400a8243085a071c00a801d115604fc07e80ff0fe2040c080821902c600240a6802908aa088408f924b24f65c041ff82b9075e0a7222ac009023e07962328015003a22ac09f810301fa08643ef87610a9d071e238888f01a6000c09184b882c700541e983d906d2058c00481e52d22110c1b6835f038e04e417b839d863e0ae20f2c01502c600241b482f706da0d7c1ec83d300a205341d38443096604e40f281c78246071a0f2c31f1999071e00e802909760e7427e80e388d2231a004c0e302d2002209cc02901d22c22098c1c70929002607183d900520024074c7a52b5100260718131002a00740b18009073a085c4558243085a59c407440098b6e038c1e983d906d2079400a816300120bdc1af814d074e04e45e98b4f0d1624d42e58c168273090c216801d115603ec0b785b7062e4d0c09c43178b1a08dc18b819e83cb00a456c8c2517de163411b819b85c6485a09ccaaf1596104456141318012038c1b4836d06be0f641e9832f0b6e01440a683a700ee048c2a4853f0336441c09896dd0ab604e44ca872508b600ec2fb90c909924442098d11721ea3edc88990cb2dba1154098419baad2066c802921b05ae5b9a0cdc19b2dba484c80080390bd9066e2ad819b2426461c80094f71132180a0cdc1390e4a483a09cc029184a2b6c5f8817503350026071836906da0f64197805103ca04e42a4853f19da0024ab4912d239247448e786b712d5002686e90e5214a438c35b894d001104e602880e3065e0da409c41e5adba04e686f85492ad2472a071c015048610b429080e307ae04e40f7811f08e1038e21680e303de04ca071c54904860bdc00e8521002a10b40f2847109aa048407184bb0665079600a8243085a05840f288ab11460e72290c53f253e0f843d9870f0a961cfa09cd6dd0272173c26a413985ee038e0a683a7005249ec2904051892e00540a683a7005249ec02885430a9a04e4071809b29ea048c59982f700ca15d4290c0f917822b0c5e281770bb9038e0288497002a038c0b08eb5073b090c00e86c882735a4419987b32b21038e0288497002a090c071801d1d6a1b22071c0510a9a49ec121842d02aa04e409d813d02c60bdc121842d023e2afc1ff83af134e46bc1ce4051802a259c24b809b00d21b7200ac0110096014417b864101f2038c00a84432d221484199464181c6005417b814d074e00a45618bc517622eec345858b046e1774a518175178e0f5c5da44b380522b3c6068bed02ea17720e3c42d0c8a190475f845d15ad038e029804509750056022804b05ee014400881c7235e28bc00a804505ee071c8d7805100a659dc25d849a802b0054008800f09661c3c38d80e28967014c02284bb008a0bdc0e391af00a212cc50196768967110c25995730a8a1cfa259c04b008a59820e3c04b008a) (ReplayFast.packedGroup 6 0x44c6664261805206e20fdc46514850606091806105fe4c64599844305ee10b40938121005206e42a396310ce2021c089818106da0142089c029024606e498c8b33003a025415c80af891a29945c94087863e0d84124406183f6044c0308b332359018605794ed00c207ec09184971fc246dc8ba90d1234a00e404391b304c20af48dc427f80720b4caac42618ed22c12043c0af00c207ec088849700720a6cb41808722e6535c16b9170810f02bc14d94ed00c207ec09181270242024c04a8497010e469c77583390682056c13f91bc810f02bc14d806103f6125c130808722a2094433582bd235618a418f82810ec21d94b6e82ef05d10af61a088c884c302bc14d863d29da01840fd8123024e04840498095092e09847758e15065e0ce419f871f02b609fc836896f0be21544b8396dd0ade25ea13fc32f0ed2279c238960e815f02bc0fd912884c31ae41a087251361044e0fd81231fc201840fd917508de53b403080af03f6048c09381210126025401484970226056c13080a304fd0a06b89826484ff2f2c91292490a7909863358251017219d49988bfd005651ec27a81431c7506e63348448822707ec8a981fb233653b405781fb07d2489416a8061015e049c014811308022eda030c1b900c2094c0578123024e0484049809502b605040158261037602ec16086e284c3094c0908127028200ac599812300520a0433580b10592145c177860b08ba140475f84c1057906e613f94ed00c22ccc12980af03f6048c09381210126025408882610372050401580b70052044c2028281a6820a0215ecb2109290a060a08029099e224c91980a7064909fe0308b3304a602bc0fd8123024e048404980950052138c7368bcb04c209fc2ff9341099e0e640538b1484ff00a496b426184a6553c05c860e80c3018401484b1014718ac2328dc280c3125c09181fb015e0c2ca7690d1225248948d68fe1236e454c310803900c2028c169826104fe204c40a82e10f7220f43dd92bb050221049b49255109e270a0dcc709162d044e3bf878b088a133a057d4db024e024c01480af108e0bac1638d9101621f342229409072a0e6c3bf860525663132057c0af056e07ec0918093012a125ca768113166639e48d982b903fd044e09386e3050e048c17b82dd29da5a94a6d8121049e04440dc89e70f460af41cc83f90cf219fc28083930c32044cab080b70b9a240a15ecb5d057906e612785b70ed2117438d8a0507360e5c07d8373217a06e438388031796291215ecfdd229e0af48cb439983764cd2057c67301260a4c01480ae863b0a4c303851e8577134459841fb83f60e9cb6041fb824607ec1e082bb058e0f2ca7682b8857707ec1e08029014e0aec12884ce857707ec1e088ff074e0aec30685ff06390aee0fd83c1014e00a4267811d03f60f040538095074e23fc15d8093005603dca768399073e1bec1b94399824607ec04a83a711fe0f0415d8093005602e40538127086202c41cc83b50efe07ec1e086fd014e048c3b18427166611a44c944278a0218fa1dac0b9016a0e9c47f923307820aec218812d0ece16cca8c83b5084e18fe4038c5e876b2ccc234864b12e107ee1d381270242024c014801d02b61eacb8d95b903f618fc053870b0dfe0ed426781410ada0cb237fc3a70f565c6c646897d03f50ed60ad81270242024c04a8029014e1bcc1da84cf0da600ac0aa83748dc74d0408e46d3937202c2364c70d0e320f82320c7890f02057444046398f020e342bb45df897e4f2c972890e8bbb173c3d7824102d21bf444896552e8e4d54087456181e21e842c480830ac1172636e930b12cd171649694de8b0b1fa42b9456986a2479a29fc35d07122562290c3a70115112631584f10d010a0e0338282826704cc22444e18e221d0226dd4ed0115132600887b128e103e617f832f01f21afa22fc45f11fa1cf2259c82b10b109e611f8095012609e222dd4e90b1a578a22ac68b2785113e46992e0887b0f94aca83e2886700a4518442381022a1a20ac65518910ffe0fb81b116050e1e3c8879914b215920b3d31702cd0afe2e487530f5e1daa14ec44101f50606666818084fb0afc39687292239099eb5087fd12563cb40ea807c849315a4110cabd063d0876216801508e107961f28d0307b5074620a841300f9071e4a887c0831f17fc2fd8d78830307e40e8807c82ff08742e2417b8c72022a0afc6d50e8901f603e8ab08277283c184407d846e2ce409d8b5b010a057c0148a7500fa2d9c3d083cf29d2208445d8209278d01f60af87ad0de201f4ac88b6080fb057c0c0813b167201f45ac86f10b2a2d540bd8b5b046e05fc3f987f7108a22e42ef85b712462d5cb0b8b5307b21b8a0bdcb3907860edc5a989fb16a9057e59c813b16b6060411b8b65106a563209dc13b16ce2ce41e787a1030208dc2f288b911de057c5b286530e6e1de49e1415f82762d9c3d08181046e179445d87e116720f3c0148a7500fe4984a1a413b83022ce409d87ab1346092476a8b55025a05d41db86ff0e1e2d840c7884d070e09c409d87ab03023b54096870f16c22ce41248b55076e05d43788c530b6e071c45c87f7113e571ca4e817b029a01dc28e815f0aa9071e0c082370bbd063e0ba88a10ff6506ca4e846f00ee12e20c0cb39027616342c08b6716c21eac4d1870f0492))))) (q (q (q (ReplayFast.packedGroup 6 0x1e843d48d0c85c30b84885861f21d50b863108627241d0b4e34d81ad14be0272021c04302465ada163c6b1003a19243679264858306641518a16857b21d4a7c42bb9e122b5480b429b8c7a1f92146c01d09110a06ab780ad0a0109fe4f481f900f901b694e836500da2b3213ccab7171610245c6850d0ac509be0f7935e84c3092c5cd8c6f0f061974181424b8612047434a82f4842b12ac2f785eb0552359a07cc061031e3a4c10a806f00c24f4c014801d00c230a446387af0982024c6e1856501f24de4267421580de1594265801d031e018401492e7128a4f4c61494df1b86021c23585710a6222ac2bc80bb14a507ee6dc89c6837748f47bd9109042a48320c7c095030301bc3c38a2d0aca132c014935503021ebc1f183e5030e3afc0c79177116224e43f7418f899e564cb0f418780c24f4a0c0c06100de4f4c00e8061005230a4463411382b609ba049c029049501be04a80930ec6173c2e585c300c201bcad789f905b101be13883310ec61d9c0ae802901f611845ff868107ca063c12182f7256601ba07dc3910c820bdc1f14093812603e603084b88127024c04ac0610115024e04980a70b96025404380f9014e00a452b84ce81f311ac5ff85cb00520f4c1ec8a57267a07ec4f28187014202de15c8138814301849544095805210b4a8284ce81271d9c049824303c9024e3b1876729c611ec2e58029012603fc0818101092a5b24b82812c8127538c2e587630ece00a40fd801d00c2021c31581b908d604a40d2871711e21e52043c4bb00c300a4090812700c20bfc21682f70142021c07c84b1235e024c1308a610ab215540fd8b8481270284258806105fe10b4221808701f25c7423d82f7235e00740938121012602543148a0d0dd21da40c0897107c206ec4b1408780c20bfc37e80a7137a0bdc049878507b2021ca7680a10886048c21681270242025401480fb016e0d7c1ce40fb819a153c2e5898a816f00742aa83790ade1df4a89408780c2021c07c836d05fe0f643c28095003a024c093842d0242055401580a1024601dc0148279016e044c1c3895b100e26f4a9483c508fa144a05bc501090e02dc1ad8e4f01f509e6014812300c20bfc0fd80a1010e12c417b809301f21e1414683d9001253b4216812700ee172c2e18bff022627942ec8c4b161e0a6c60541fb8b96130207cc1c700c1021e03082ff088600a40fd808709821d3c4a3408783f6021ca768061003a0bfc21681270242024c04a839901f21e1428f837881f307ec04380290246018417f827900fa53b422182f7085a049c0908093012a06ec07c8adf045609fc75f940900c20bfc17b8c270052312413089eb126109fe0fd80a10a4506ee00e81410656033c0dd944284c3018417f844305ee049c04980952b220c541f041fb824609e403e876908350606314801d024200a40c082bb01c50606050801d024600a428084c1034902be00e836102820e64ab6408780c20bfc17b842d024e0484057831f0d8e021a057c12700c20bfc21682f728e202c40508121012602540c0838b015e07ea0c0c2ff05ee0c7a089c0290ba502be2b785548143018417f8123024e048405084e3015e044c1309319088600a431595dd14ae33340c0851107b204e2130c061014202bc08984e302460bfc98c8443024e048401487850c56577452b8ccd0301071e17f8123024e0484044c0890439060621680cf0a22441c004889b1765044e27182ff05ee00a475f9408815f018417f82f7012602bc3c2828d00c20bfc05783d90142138c599801d0886048c04a802904c218ac0dc80a70d023afc260895f0dfa237430b40af8142138c03082ff02464c64599844305ee10b40938121005202bc1eb8e7903fe11a41ce95dd019d02be03082ff02464c64599844305ee10b40938121012602541f081c703f602bcad780cf01f20ae44f540af80c20bfc21680a109c60f84014873b18b102ae20d807c8143018417f8b330886028405580af02260f840c081c78e1e3504372418180c20bfc17b80931666025405080ab015e044c14681232632110c2168127024200a40fd81b92c620b6c0c084f90a8e03e4569418180c20bfc59980a1015602bc089894b07c1044e1eb8e7911e902be98c91068157028403082ff26322ccc1ec80ab1726441a055c0a12632441c03082ff07b223d4234812326320ae403082ff05ee024c3c2828d003a110c216866b014e13aa050c06105fe2ccc09182f7085a049c0908093012a125c05780a10f0a0f6414680ab172647cc9149145203e044c3018181248d044e088881310361ee43eb92bb04fe156c0fd916e8157048403082ff014211a43c2801d05ee10b40938093012a060408981fb0e3a19ac4c840a18142018417f844305ee10b40938121019e02ac18f81128157048c03082ff263210b42218121024e060404a80a1019e03e405540cf8446071a055c46518810286057806105fe2ccc00e8123024e048404980950222125c3c896a505020f5c73c887311ea02848f99229228a407c01c82d7019e1f4c3dc84790a0611940554281814e01841f081812b5d02be0578261966600a41ad84691b8507ee00e8a370da606ec2b6970083c32ccc1309630815f0984089806105fe048c98c8b33003a0bdc0498095022202bc0fd83d7051a07820fdc113005207ea089c1232632) (ReplayFast.packedGroup 6 0x1f43448f3d0d562b8446c83d307ae23bc56f8af10ca623cc39a87030daa2bac03285b4887b0bdc0148aef087a0f641e9842f885e324a21ec029189204cc0b68330814302841dc416d803a110c17b8243005210b409e8015115605b4044839d05b504ce00e82f7048610b44048941002a10f4091813303c60e7450092a8887b110c2a58426886353a445c88ef0b1a1e8490087051cca5232217cbc5186a2a6c62b408984860222213c051002d10766038acf2d2221b2204ca0300522b9463d8c2f077208dc22a440180522b9463d8b6f185d0fde2c58ac2878b280c387849a876b00a45618bb116de2f121d4c02917a22b4460a858b16dd0e7e0478bbc873b034c0f1882f0fdd0e6e3cf86ac87334c7c259841c85d318341744397816a281a037c76900dd0e5638a964487271e4431c417b9c2205ea1c2c06b21fd0d7e05a938081ef1a6407b40b5805202d2070c04b01c207a40ad85f28267056c0994327865e1d2a12ac255064d0d6e12088e6868319943ae40038096000a148c24f05210cfe197892e836f10bc0db42ed847e2852174c6150a6d0b2e3068a4c85931eb42cf42798c520e4a117c029016a4d92110c7550b9e22b2109c2310b7a032cad893028407019c4f341e581620b2a0e6c07f24c2520a0c1c63300fa0bb454040b389be02cc26c4143911a0f82093c6c502861864015853908f6060cb1740e58ea6376c2d9876b139a1b1410b86f92c5d02d607280b504061d140309505039a5b04a7a8b7f29da049c6e6933703ca084c1e087d917a9080e11780b483cb0184a8282ff29ea2dfc093837b0426373205ac1cd0cfe0884335861b039a039412880a70116261c05a87630ece27fc0f283e2816b073407284cb040602d4a6681cd27a619ac07281cd130e022c265820315c602d421e82c907c6088405380b9035a0a341749691292a09e4b50828722c60ea2101c0e5039a261c045820304410ba607284cb011607344c3822123ce09e4101d4711b9a0bdc10183e284f303940e689870116088405380b9016a2b8c0d6843d04f10a36264933c84430a3417b8221052b0f6c045428d8cd6186c0e680e5023a090cb38871c844354143359383051a5b0412182f704410a360e682510cfe28145f3811d2a0a19ac12882ef05d609dc1d283e50f5627e43aa8dcd00420f7a0f2c2f7048651d409441cd83ca0734117c2ff0cd6018417b94fa839b5b0407281e50e8a370c316822f039a0fdc1b98a28845f0184a7a8dcc839b03940f287451b8618b4a82806104a2049c42394f516fe07341bd83c123665a443f583771406104c21c41e5811619ac9c1828d0252090c11f8e931b8618ac4b3862d18525414072811d108e0bbc0f29331035a4aa411741e5887a1eac62c81e50e1e0a52146cdc30c5a0394a3a961f05ee022c17483e5051a10f2174cdc30c5a022cb0f947505ee18aca8280e50f5631640f2870f051a0a569a1835f07090a361fb8cb68503118c8db421384a2084c1b983f7039908966068bcf149e2d0a0becbc9167a2b1c5f2868b045659e2072c0e500c218a433582511b864e0ca7681232a0a1bc43b487610eca05f44b8847b1662089417782f7037a0bfc17488ff2c81089612882cb19c20a042a685410b0a52544ef417daa0a21fc36382ef063d0396314866b04a21bc404580e505de0bdc4cf40e58cd6022c31486f10eca1d843b48dc32a0a0944a3a831f059651043638361002200846709337096e00fc9a4816d065211ec73c8be902fa277a04cc249013a092404c8341044a03946028d1d255236e418188e9052a0d943448d16844b1ebc5cd86570519039604c87af1d7e10b452080e50c5a4d2499e80eb07a627ba072c09918ea09241a0830305d60ae204cc249154a039468b82f9180a32843468225017a4d5404c9415255224043ed422584920be465080e51a2e2a9411d8225067e4cec41c87e32cbe499a19fcc7505620acc15c8cf91b721642112caa518ea2e5c32b8fed284e104420c82b119f2330c15c936506ba218a072c2f911ee31d41248a4101ca089415c865729da0a36b2f8f08844b19ec33b86930f6a10b41208def05f2144c8d7828d067e11dc4ff87c7044a244c3fc8824867f1e243b1924b03ee16ac41240e58d2610b4073899727da03941208def00964a0428996f90e261d8c47242959a3a2a9411d925d0b6e07e420d8b968493090c014842d18ea130475f96c105ee0a541ad8cc3067e51c407e8248867f0cfc20c840d172e51bc67c435b8052347417b8ca10d165b041d38b1b13060f4c68f8b2b19d22924147870502ea42b489a82d1106d0a5601482f71942301421696c10f5e3afc58d8d1d14820954316934929da4cf46dc80eb13060f4c00782951a3e2cac6748a490f3e1ce479f819320850cfe19f9355085a1ebc316868108c20d6ca7682692cbe3dac7818b2b2c06195a1add6c105ee4d2432083d907a62cac5249134867f10b475f833f0682090cb6082f702463014b50813711020a3c49c8a5907a60e2435f8cc2868302f468e80e7154a09046f7941107e24a0468b851719410cfe19f809d2cbe155a19fcebf2d820bdc8978b2b067e0f5c1478472834b18ac0dc81a4867f29241eb8b2a86731994350429d82b64e0c1758dbd0f9a047405a838f053900f6019803d1e350cc68478569220d0cae75a9012862b)) (q (ReplayFast.packedGroup 6 0x36e316824d0cd20a2a057d33d00aa2d2c9aa94ed06d202bc57c836929da3c6c1b49355267a0154146835d29da27dc0579073131a03f482c904b05aa5552057c36906ba53b43169355267a015414689f706d6093406d80ff0cfa02bc9d1936520e603942088af7212502be78b8f1f1df202bc78840ffa12a0cbc117811f171a414c78b906f011e41da06dc15b01b64d9407f8029014e2ffc07d84cf023f1104980802681ff195c77c8f9101fb3e347c583e901cb2c3455140dba12a0cbc05b86571f263be47c68f9d011f187c35c808e816f00a40538681118e19a422181ad100e1822057c2d5077102866c4875f2661002e415883b0d72002a047c6df270e2422044c061013501d61c78a00807b00f481780311e51009e05780b700ea009c98c934907b2259c0724027816a009c15c80af016e2eec561858b087901d6057808f011202dc01380b5024253b405082b900ea0fdc5dd40af811e022405b8027016a110c17b8243005210b406d812129da028405783d705720b6c4a086bc81b703fc07e80db0acd03fe04780fd0cfe009c749801d05ee090c21693491c220f4c0538a010b96185a07ec08f0486009c09480fd01fe02dc22182f7085a46bc4ec92a90ec61d4c98c8b7a81b7036c04786790486009c09480ff1d26022405b801d05ee10b4711931901424aa42508a012d4a0e2454f82790d7e1af206dc0b5004e3a4c99a808915f202dc17b802901b601f463d8c5d18ee08c44438409081e260cba040db816a009c7499335048604a4076808915f202dc17b802901b62da455c8b9d17322e0c1598237110e3d240c9904a81b710642088cb3193e33ec1e987a51e7a338a047c089016e009c05a82f7048600a475f808f26323a7c9a4835d29da25d41c2961b12ee0f641e993651c46092462583b915ee032c06d82a10822338c64f82731815036e5f984111fd9023e01482f71d7e022405b8027016a090c04781291d262be41c2961b266a047c954876f075e269a047c0b701b60bdc2218027016e022401496c915e653d46d4808f024e0484121842d019e0492093c02903f2201c1d4876e811f02dca7a8da915e6048401482f72d92009c05a8443048610b408f80cf024a201c15c808e824b0bdc04480b7004e02d43b486bf05721af208fc0b701b5022605b8027001249ec08f81250242036c044412580523afc1218129070a4aa208fd27b0012009c22182f7085a02842138089024203fc95486412d4a117205bc0270886047c93d8125014202dc2134125823e49ec0048243004e018474982f7005210b475f81372551047e08f9319010d047e030802715f202d415c807d00de106a05bc4f9010d028601380b507b20f4c08f80a1016d047e1ec84f9010e02ba072c029083a303206dc3d9015d02861e983d9004e02d417b8243085a0284057c027016a0ae4501843c814301844478e931402099a013c0af01ba047c1218027043a13f49aa812305ee028406d8075235e190409284b5042e15e41994027815e4d54091811f05ee044419780db235e009c57640af80520bdc05783d3085a13049aa8123023e02d422182430142002437e83790282147c0879377266a50cc27d896709761dba057c02905ee5b249aa811f0886090c21680cf014200244a08123023e02d422182f7048600a421680a1015e2eca06dc0a100123764091844305ee090c21684e309fe035406e84fd01b604cc03a80e50b6a23ac4df40e5803a00a433887610c5219e407286190976049c364847b0ae60cca099c4fd01ba028409180b505ee00a41ec83d3027232d404396910449028609192a91bb2048c22182f7048600a421691af0c82246c230878b0ec2159c01384c11d7e212c3c6828f067e18ac1e983d7123e12d457d8cdf198a332cb128322804f00a421682f70886190448d87610f1646bc091824309fe037427e88f9096a009c1e985a4804f090c088816d043a2bd401381d316e501d605080b50572048c099844305ee090c014842d015e037403a8641123605f43b0816c815f5b24067894126ca2f7c5638bc917ae0acc7a4915b26764534825818d03120faca784075814202d415c81230266007422182f7048600a421680dd01b605f40b68941067a19c43b08629015e0e341c5871700e904ce050844305ee090c014842d026602d415c8123040259dc0c080dd02f9060605a82b9003a00a426081a5196a2f6c04986290301080622182f7005210b48d7864102165bb423084f725b2038cb5782bf2c1504ce00e85b512821b1c067862911d90286014842f040231245778bc5087a040c22183a7048610b409980cf0d2e0ed41eb838b0712324c6bb84490b6a1b54050845a8893090c04481e304390ed6121842d028200a46248ce70f8216d42ff808914c61a02100c2f708920ed43d2845515ba2bc449883d704023cf4570433d99ce299c3ac833d0b69115617b842f087a040c22a83b50886090c2168237026659e434180ce88ab2b7c5b78c26889310bc224800906622eca224c42f0e3e0f8421e8103074e090c216887d0ca6214c46c88ef0e6a1b5422488090b6a0e2c044821d03c635da224d4e915bd10be1d382f707b20f4c01483b5089210bc577444988922b74578891715c1112666e8b6f186d05b6404816d0b6910f61d382f7076a10f43d285f5040208dc1188ae915ba) (q (ReplayFast.packedGroup 6 0x1da447280af009e1b043c8801d0c521d9433c8a05007e037406f87c9019a080c95e841d1a4a052c181420381ba0904a4940cd8a1e0332057c6c10f2200743b492db1d72522c33486450a8a07e427b844e815b1b04378801d015a18a433c87c90ec21174271949511ea12c2056c04f0d82007431487690de2370ca3780ad0c8a522c05781f92496296c1b7854d037e080c24281f10789080e0ff803b2a9506fe0fc801d090102ce0b58c68815f1bf400e86c10c8a522c314804f1b861e44378804d015e1c6cb8292651f0e133a057d6dd066e00c495440ad8dfa013c07186290de2013c6e187910ed202b418484cf047e0f940458475040502b6378804f0eca4d243148dc30ed2090422283e10e3607fcaa580ad03f2153401d40ad80622fa2027c6c10f22007431487610eca1da437880290cfa19dc41482c9139e1f240ae86fd009e02bc05684b1292902be96d894f037e4cc434740ad8ed200a433e801d0f220b243b287610d8220a40ae86290cee013c37e8635016611da027c54d03f223946b888791d6a013c0d880ad097202bc130447785924d2435187690dba48dc91c82e10a22482c91584e51dcd11d6091808a88e70b740ab883e88e30f6c14384ce88d31bac37d88ec88c70f541f144618f1200a46b880e704ce08a4b0f865d05ea012c472445f819e1afa22ec6290eca19e4147861888b7032403e44558c4617dc96488710bde2332224c18f1d69035606a8e9301750abe05a84ce83e3373415c41a3810208cc45c88bb0fee1f840d1820903e1068614282ae810b02141e181a0887b103c42e442f93fe15da1f9c1a907e510b60a990728757168c601429fa44a0a5e14f8297054a450a14fc29f214d0e765738c8507562a4212cc80701c60964b7d415b82b60e7203ac15b00e9109e0ad891c815f056c057441d82b6147a18ec15b063910260ad959e8163056c058417f82b605fa201c15b0b090fae0ad8abc819f056c06741eb82b607aa1efc15b14d50f560ad89ec8007056c001432782b60c9a1dac15b09d50ea60ad86e68593056c16441ed82b607b21cac15b0dc10dfe0ad8cda85db056c176437982b619ba1bac15b0cd90dae0ad8a5885f7056c17d436982b62832132c15b04c90d7e0ad8a2486bb056c389434382b6276219ec15b13e50c8e0ad89c485b7056c43f421b82b6086a16ac15b0fdd03360ad80cc807f056c01f42a182b6130a147c15b08f50a360ad847684fb056c23a426d82b61182133c15b08b909560ad8402849b056c1ef424982b60dfa123c15b04d9088e0ad8222838b056c0e2415582b60552096c15b025908be53d8ba90b322e82112c15b13e1080658e829083f7515c005844483e308cca1e41e5850e04720efc4a52e29073e115952c830331046248c4717662a342ef8c4282fb126c482416da946194457f41598dd61bec30c41418ff6091a09cca232cc904de27e835e82670de40058374824f08a4317412580c212bc0b5412182b6079201dca2109e6095401d850681ff2d340628bc481fb002c9a440e584fa5c4486940dba9422c2a068cedb094a36ea05bc0672a8601849ad40af85fe1104263409780164afa041d65f01060214537409380522b62047c57f242d015612081f080634ab40918980805b011c03493f9004b018404b400b804a002c1ae836b29da0a3498c803106d60d74005802526aa53b498c933d005a0cbc02a81cf1e1101567b68f4f0d723db47b1968f00d900c67a88f711efe3d9c7a483e9117e4c3c1a14025804a0da49aa8cc8804b4c64012816b051a00a4018862d049a13040498027267a003c053836b02b6133c4928bff03f500ee27489da804b02bc0189355263218b41b5824d051a009499e800f00763afcaee807702b6047c267892517fe056405b403b8c5a4c6401280310d0219a41ae828d26ca4d5400583030612145c1ec83d300764e8a012c28d00624d5498c835d06d60cbc01493650cae015407293a30822009202acfe71fee3f640478ff4806319f498c8055010e00c2036c7bf0bed00c698c862d00aa029c126835d26aa0a349b2933d0022003c005803100ee0dac1b480af023e133c08e8b8d01a2145c3db947b0cd21d6c0368619163a14bc1ca40d1823e029c267892525da0cbc8b180d106fa0f545f488a508ba23ea068c3e301fe2624ac440afa63201dc4b3405586ba4d5498c828d26ca4cf4008800f00ee002c0b583030612056c1ec83d308861edc9d1803b03be27643b18b22807705ac1d380fd004a10440178a6d15522a145558aa1154e064c382868911e500be0628fec804b59ec53c400b86ba0dac1b4832f212a02bc1ec82ff26aa0a3401d90771f3a417c78f904f005e036c16a908d004a198c84b800b0fa621bc068909f00aa14ec8424055805e188caba403b815e4d541ec82ff0e3e0dac1b4909506ba0cbc02a8f131df21ae498c8f19007627dc9644055815e4d541b58369212a0d7402a8f8d0d724c6438f9095065e196c7c940fd82d6039202ac36b06d2425430e80af051a4d541ec82ff07aa1c7c06d80fd267a003c02a811d05ba1d5c4fb80ff02d60c249d186a3103e048409284e72742117a092c6350c760a4c248903c824341bc16a904881ff056c01480a7099e0a4c4928b191d7d036e06d80ae81fb0da41b5835d015e4c6484a871f065e41f482b84a92621) (ReplayFast.packedGroup 6 0xbcc27c87af099604b2043c0b5010e119c27c84f10972035426582e9066d0dee3c2800b00be01dc1d3837b07fa01845018ae518a231f411b8b0107724a4a1fec16b01390dee24b809d016a125c005805f0246101c15c83b924710dde13693830162373417783fd15910956063845a844f36e499e8133002609520edc5cb08ba173c11381db0cae117a0edc2270b9e1da43a291b32d82280c09c837701b6105c0ed42278ed21d14113806f0395089e23484610cee19ec00e8763051a1f244e78769101a19f43b3822709b60dec1b98549143e12c2113c6b1005246cc11393491375089e51e87930192089a239c09f0dea01f2234c5cf0052117a230c6770cf600743b1828d0f92203433e802908ba46cc3a181430b9e225c22fd35f1fc1117624b842309f2112e31595110115108ea8091b2880f125c05a82b91405100617587b687ff1c441b584e0878358cc2b543b78de2328a041d65f0106108c56843a3846e160c3d085e51172227c9da87f70e06501c25193cc8543048c150439b865e117c3ec438daa2217eca8d43618ec21d94123845c867315e426b8a68858b1b3c4b483e284e71da40e5425380c2047a119c1931f2d07ce10c81f2845f1d843b2812c84131da428041fd816a0ae20ebc4f71b9e24e416a40af815e0e9c37887410b9e132a057c3a71f0e075c05783c10ba23e1caf0804f03ca217c06b9654815f173c0fe801d03ae0e9c7c3811d0612013c3d68695025a3e1c36780af050e1184929404f809e132a0f3c1e701b2034c41782d483fb075c1d380ad0b9e3e1c265812b03cb003c00c82c50e5504ae11f946d003a04ac1ff81f883af0e9c7c388fe837f02b439741bd8de2063a09ac7ad0ea64dbc027812c81db1a543d681bd0d9d027e55d8135037e2e8c2c38253005229ec5a2807f03ae08cca0387f3113a52c428e87f71172567423781770e3e08bc90b92eb0baa16dc076821916d610ac3f38597013e2e920ebcabb03ae04d20dfc135037e2e3c3cb813503fa2e5c0df9451171d06fe0fe8b97026a06fc53d8029174e07941018aba837f04d40f281fd172e04d411d816d037e2e9a0fec253041229ec09a871f168a2aec2c6807f045e11f435292eb16d6087c0fe8b7d0e364b120fec3cf0e0a5cac0ba827303f9094e55d8ba7041229ec09a871f168a2ad408d4209826a00a45d38abb0e3e0824a7488b911de2d14129839a84132aec09a88df117a53a209acba9026a2aec2c08379174504d655d8361074e04d42d18b8e826b0ce45d3836117520f5c5be8175074e2d141ec8b75046e082453d87a52b1a114c45c814d10920e345d1813505ee2daa1c6c36117520f645ba870f0f661bc4225879c86f31c3ca87420986c20e9c19c8ba70f4a2ea43098209171d0d8619c8ba715760d845be8379171e0ecc2668869117a0e8c457838d14f50e8e55d8ba90b020bf45d1438d86f22e3c55d836116fa0ecc19c8ba7099a21a445e8383012a2e5a1bccba9003e2ea43d98abb14f60de42c095b917450de619c8ba715760d845be81750f4a2d141db897e86c35c6c5d44339941e2ea2182c6770cf61ac4130c91304cd094e3bc86a3156a2ea41e7858d0e6d08261d383d715762df45a2807f2b2d080e11b816c83cb2aec0ebc3cf168906fe11d82f9168a15845b5418b910e2d1a0a2c23b0ca6075c494807722160b5c2b34117822e4f3a089c54f0226278a035c06b1539050e5bc857d0b1234ba090cae518fa4804628411b84761e8403f858d079e4f0ca4192af0ef60824102818a819b033422082f702360e343d786c704a618a43b0802711da04b208dc3610d8e4d9c0a283e106f20482066c361023502ce0ae92e2815f07941d140ad815e1d843b2804f025a1da4056801d118607e411f812d014e04740288444815f1d84027828d06061d843b2804f025a007446140ad8ec21d94027812d051a18a4aee801d01ba13f405980cd015a05ac05740cd8d8e11cc18140b38ec21d94027812d051a18a4aee80dd003a1da43628545143a109c239974d060a0904b4f8406815b1d843b2804f025a0a3431495dd01be035c27e84f7003a1da437881c301661bac2348473015902ce3b08765009e04b414686292bba037c06b80dd003a1bc41848303048211141798142815f3e1c4618304815b04b419c828f0da2080a027c629009e10046e18769019a07e42a680af0a8a02b4378836f01c609840df8ebf1b86494c2ba8911199a02cc24585c918e910060578769019a492c0fc804f0d821e4400e8a05007e4a14a05840126622782200c769019a07e42a68769019a1402057c769019a07e405786c10f2200743b0823f03ee100433c845d2dda5ccc36c4401819a1da411f81f7036207e41b7924b02aa02d42a29253015a013c31486f101c615340df8261001e3afc05a8575199a149c242848b02f2172420042618a9a038c1b7814d0ed21b546668911190a320c6408ae70f3e08dc6f186fd0b350336066854d015e151494080ad003a1da40e18261140a4a141014261819a15340578545250202b402786290ed2070c6e1946f04f6080e91a92372456482c44a918a819b02bc94087910eca080c11f81ad019a009c22240cd8f2218a402780cd1b861d843b286f104c2113e26784630239098623a8203809e0334314876911ca1d941848997048211145608302819b)))) (q (q (ReplayFast.packedGroup 6 0x554013810305ee01941e9809b831259da032ca0300520ee40aa83e10d7a28cc1c4967680bf00a45dd8ac3178e080c5e24051801a0554013810305ee015c1eb83d903121af4028805f17762b0c2c5833080bf59dc1e2950e80a3009c08182f707ae06241ec800d02aa015c121821d0012019424d9676801b047c028805f164a026c5bf80270206007417b844300ae090c35e81c7064e056c39d849b06ea5bac006415b80be2c940e385a719ce0c9a028c02702060bdc08f94f516fe015c01483b91406056c1e980510d7a47cc88a83512135056e01483e103c20dea04dc11f004e0bdc2218057005206b4b1882d30fda1a5c599951b013601140c083b902b6312c1e98a03073e1af428087690f39060600e800c82b7009c0d680a707c1015e0ad82f7004e19d40818a0b00ae53d408f415b83760bdc013810302b606249548027031a00240c9811f1d6a32d40c0878b28662fcc053840d17b5064e08f82f7004e040c0ad8189048600a4b50800903261e443c58eb5196a069c57e943309820dac20e80a70d7e2f6a0d3c0090303029c0c0419385ee009c081815b03125a840c6c1ad023e0bdc0148eb5250213dc65a80e3057e1dba0c4d1af2dc614620adc02702060bdc01483d307ae06ec08f8eb5196a00540c48cdf02b62bdc0c08419085a1b6a0adc01d00522bf406981e71d5e06d4b7d8387035900561e9801d048600540ad821c83133ad40c48a33071206340e0903506aa033488e418d82223dac8e796a121c644d43138e4a831300a41d3807b19322bec4fe8ccb17b61a2c3cf86a711b2237c46b882711de4bbcaf88cc7030a0b540d3818904b6072c7b596a120e645840c98389056a0acc479859323021c043fa418988563cbc85d9035055606240c682df0415072e1688f4d05320b920e0c2d106a2413a0ddc123057101461e9801d0486005410e8051105e07aa0c0cbdb0eea543483941558246027208dcbdb19be01ec6658afb02362a5a0a4c1250961051601382fe820b14544e58518817700dc589804901761fb404d40bb806e02ec17f8027013902ee01b804929da026c0338439056e5a448f340378c56012400e806108ca12bc8f38037028a04142a3854d0a8202ec8ea91e50aba052405693a4829307e420d8fed013e01f40648a7c8177007426b85750f96100ca6f8217043e5d3433580e7017505163498144820b00dc35184af092e47ac8ea8a3f23da18ec30e8659119e235408294ed0b6a0d1a082c54323ca1adc36b403780c212bc2328ebf23d6475431d814902aa039c03e81050396180498c8037030104162a381048303436c8f580611d7e125c51f81cb19ea1d1459293472ddd055605685cf009e32ec0e5414988ca18ac6e194ed00620ae20a2c46528525d2c51a86690b8a32fc29a8a1282431d144a940d5869a1c9cac340998e4e1152044c7c512110096012809a808f011c9a980670111021e9a082110f5e007404383030d3e0adc39786290ec20b6c04c827914ee0f7ca3d40998cd619a408588a8810f3e1c079803f010e17ec314867f0c5618b4073829f0586060c4d290171f5a3ff47e08e9100825aac80384972616568a043c0f3146200fc9a080f3003a084418181790cf21ebc04388c30f5e4d04108830302f219e4043801d041e09dc10682f505b60d84a0794ed269626046e69343250a34b41944087803a26cc397403f81e6093c3d7830305e600fc03380990cf219fc112808701d5026601f830329da0bac75f934701320ffc7c380e7013a02dc15c8273015502663d783d507ae1d8406a403f86061ebc090803f0bfa199c33c826d01160f54492809924ca003c25c846c8243021c181403f807e1a04314862b0c5a0264090926522c60ffc0e5412186063e1c07382eb04ae0ae425a95be813305ac8b180991c4630145dd8a85181a301c0649410807f093c33f80eb0f5e0c0c1798947048e00fa082c54d083503ce01396c0810f190c3238267020a0a1c17b8ebf010e03cc40e82830f7a2dea079c4650ce50356397809c810f3afc27187af0c86191c117815d0eaa0a1c07982f705d6181c19f8087120e0f44397844101aa03a4b488b09057213f443040878c86191c11787af02ba1d54303828701e60cfc17b82eb010e2f7c5d98a8317ca238415c4087850e191c3028643045e1ebc0ae875501e60bdc12b8441010e0352079c2272691035675f828905e20bac14386430c8e099c3d7815d0eaa0414117916304e20074222831d01fa20242b380d51c4632ec09080f3199504862b38809026604840aa82b9009600ac06b81bb0bb6349c49d40f380f630fc6628145152d0356404843509fa13c415c80d50772241c20a8c3e81ab45b4917918d07d20e6204cc30322c61ebc17580fd01aa17f433386690cf209b41ea8925268e003c4cb846d1c4602645878c4b0cc203ca06ac2f305d611048bb838515921ebc00e80d50cfe03ac30c812d044a0b6c11184cb0032006c9b285c70ba2070206ac0fd05d611048bb83851592458c34084dd0c5218ac06a8391124a132c9a389970b6e388c04c8b0f189603ce1538557151e31ec63b80f3127d035626080fd05e60bac8b187af04ce0414491833f01aa4d1c1498e230032265c12c809881ab0f5c1e9809d00f6337c2b3893b0301021e0a48385003a30a407586190d02021c181816b2926) (q (ReplayFast.packedGroup 6 0x2a62013c02708e500be12a8a95019629fa013c25501962a32004cbc7006a00bc6128009169e08c401385b70b7a18dc60b85c127d6306cb6e8886804f00bc6128009169e009c54593d1018a10646f0807b15b615ec37e872e804f00d40178c2500122d3c01388c112b9009e4358ef518061ebc1218017001a009c17b806102064c045059365019a01bc491403597ee00bc6128009169e2f1c01a8213182d00d60048b4f17ee2f1c20881a9006a300ca3380d710d22a2c45e8adb0706303c0308521030d00d62e58009169e2fdc5e38411005e309406c86370ea6338406e8a8b1ac62f4c01a802f184a00245a78311178d03765e38bf705ee32bc5e940d980122d3c5e38411035200bc0748c2512ba10a445b814d0ffe4b4c05e841a81af10d401780e900122d3c7b793bb28ce18dc60b8111184a219c1838035a7e6306a017c009169e2f1c33e8c170b7a25246018035184600bc20c807b014b1d4c2e1895a805f00a4545867d178e00245a780e7005d00d60148a8b0cfa305c5e38009169e16f44a48c03018a06ac01a822d01e2050a01ac009169e06ac0148a8b0cfa305c5e385bd1292300c06282310832104403d8bf70d762b6c5f881750bd2050a004c009184a052c087400980121a8c18480091806043c057811d05fe0f8c1d5842502025a44b6e85b7025606140d04009935e09040a28c251f0e002417b8027001a040c56d8bd300c208dc49881292dba0364069880527d100260048c17178e05146128241135a2a2c6f7823b01920294611925d2606378470487770d0e1a1445a88b71176229c44287e109de13b444184a9265a187c01a84c5040e03bc465830f0b4100260048145184900267c380d701ba0024af340d78ba2013c7c387af0f4a1a8c12089af0606035c0d881b301be579c0c0867f015a1dac0b380ea83030bbc16687510259037e18185d1009e26bc06f81e3122a06041798289025a19fc07540d7935e07dc0fa80df01ae24640a683a7135e2b244028adb0b3a307a0c3c3ab030e5a42087cf87180608f43d48bc7031206345458309021e179436688bb17ee1f84a37867d1b12175c60b85091835043e7c3811d031a2a2c601808b00ee1ea405796912dba16b4087418d9f0e02bc1d580952d2106267c380af15b60eac9ed95a6826b0c2434a8134814b04442de85b9169e308c4a793db18060624052807b178e104cb6e96748313253c184814b874e19f460b814518060eac21285b918464f6cb6e414580522a2c33e8c170476090417c8bc717a6032407894490fb61f8497788bb1bde308c2dc85e30ee20b9c15882b328de2fda0a1c2f917a504de45c88b70fee1ffc0cf820503b1043e3528c1a82132b645448081181903de3878944814700440b540558c9246bc93280eb07a90086358898f0519004602a86770d6618ac0518011052203da008c0550d6218ac359801d0cee028c4ff826500420f843158055002212e401886b10d6619dc00e80a314ee099498c86fd0ed6152429d897313bd03de02a86b10c561acc00e8677014627fc53b828d04ca4c6401496cf05920e5450f92a90ed620245ee854906bd028e02a801d0c5619dc358826500224c6401486b30f1203ac3aa874f0ec20cfc05183b50d225b3c9548bbd182e304c5fa8bdd147e15fc366951d0bba2fea051c7610e9e1d8c3a9878900aa19dc01093190022007435986b10c560a7410084b90b8a0c040188049016e154c19c80a32a3204ca076c41b03f20ae403e40b3932e00c449292a880434c6402a801d101a00842a6808b14e2305c05b829e8043015400e880d263200a40108d2d0146039c0568a28814702cc3b480a28043004402a846b263218ac09b801d101a19dc35986b11a5a008417c82eb13420a7c8688fe123360b5c5de40a3815a028a059c2b90b6a3102008c01108660152008c0110c5611b4007825d252e544402a86b301da0be407b80b301f70ae49548bbc81ef18ac94b92c700aa1ac407b40ed802218ac236800f04ba4a5c963951100aa1ac407680f78f12099c0fc80a281db04743598029051a24941258365043225dc1a1840507f25a844d38c0480230e9c315846d0026004412e92c72a22015400e86b30d6219aca388dcd05f21d540768a7713ea0f7437e810f0b6e050c588943880ab015400e84c1034a03cc31595dd14ae133c07d80f726320514084808a828b01845794109828a3a4c5629335047e0fe42b340fb9d6a112423a81bd01f60daa07bc055003a13040d280f3263230545de8bfb18222b44344823503fa4ee41d3847480ab18ac0dc86812632295c18183090a2e00fc07b887900aa0ae45de405586060c240dc8517007e4c64954862b0d020c243d783030372145c01f81790432295c99a821126824c6407b88790212062416595dd038a012402a814b013e14ec20d418987b20e74495804900490086a209471063e1d54010842e83030c243d780ad09961594ba688e506ee0bd20adc6fd02d204ca068c61f01a105563778a548073055402080391ff9055641990ea823f003417f40a38836027a04dc1d5013d01962c581a32a89015e649833518910136051816a801b003400592bf009a047a028c15302ea1c1418693f1039d00560d493b2801b01440068155004e040c17b8057074e280c02f8065002a026a032c3a700ae014402f8a03001a) (ReplayFast.packedGroup 6 0x324c06b807d009a322c5778581003a03dc62481070b76323c2998c7b010a1fdc45c8730810b2bbc0268c8b0b0202145e24107846e1784974843c81ef324c04080f187b2172c1db40d781ae0204b018c490f66013464580af0ba21bc47c3894f0bce0f5c6478c632596315a06bc0812c0631243d9804d19162bbc2c0823714ba37f41d38c570ba21bc49a485e70aca318c13e9617204a21340a68140810331c45778081136e1092040c5b71295015e638804d19162bbc2c08cf701021092026caef009a2a4c1bc8c93046e53a445d87e1178a0f3c0e64051879e2f12026c04d00ae31c4028837901ae315c64984311789035e030805718e20de4649804d003a0614a7488b5111203dc06b8c8701e230d408081a105d903de03082f7186a03c4b7e8c8681e3058ca0f40d780c22eac723847d0c9a102202bc3790d86324a028c00d1f0d013603e804d189201443d586f300ae31c41ec8f4480af312437987ab01ee3d1464783a7092501466498051009a312403e8b0100ae315c06b88b51182229c43580f518e21aec0528c63191e06a43a685bb0262168206bc58d06b2330464740cb8b1a219445c80f506b231c40528c8e80af0eec2c6822b128a46cc647800b05c60d62028c70f192601443618c7080a31c6c62b870f0f121e040268c4900fa324c1dd822b1602163437e895b015216dc005819a809b01f40a980cb00fe013402880572a1e291a02bc945191e46cc00683790b76324c18b816f258a03ca028c15304561c6c3878c5719262c0452381751b6a014418b86d5059e318a026c07f01961ebc197807d1526015c2078c630eaa0de45808a4700ca31ec8d980d70f221c6c02681b681af2a4c03f80cb0f5e01f41bc8b0100ca31ec5238c9302a608ac00e8945191e16ec1ac8317026e05bc01a9357293219fc213407f87862f1202bca93065e01fc64780f70a5a4a7c02b407f8b7647a403f85cb1905032e03e8c71077e074421285bb191e03dca128c928153076c3b5408198e2074462485630102085c57783cd0766324c18d8c568103565462b83b315dd01fe5e28aef00fe045201ac255018a320a013c473004e00d2029c4e301ce201a00bc10f002d013e0b58086807716dc271808101963e1c3d78241009e02a406b80f1000607eca2c81f703620dfc0298dcd0075014e1208f87000607dc0d887af03f6013c00e854d00a61dac1ad854307ea333443d96dc81e3020406582410b6e07d40d781f911ca3e1c05487af015a4d542b2839b02ca5cd206bc5b70102032c7c380a90b722f0a065c081023a032c11f802909c616dc095838728da035c0788285055d03c61ed888b07c5035e06584750b6e032c040812b009e079411f80f103f2595499994572e6a02b44cd40cb810204742db80f106121eb434a80d7009e07e4b2a9253025a08a4a2b83a90e9e5cd408383db015a032a083c1190749035e2718d71023a0c2434a804f024e16a406b8d71023a0c2434a804f04521eb49aa8127020e09342d4974d11ca092c14a81198d2a0b740ab83a1050e0b12083c11d06121a543d6804f025a1d3c114815b02d234b419688e50712092a078c11d026a06d41f68eaf0246035e001808a815309040da8943000607d2040c5b70b7a28ac3a980a9155e00a453984e30306039c040807d0cf619dc351823712da0a3480b828b139e1f240049709167e16fc5a4811708ae4804559938a810300a424b8081027d02a655782370ea6138c5a680f101ae162cac688ad1176236c05440d78ea62d0c06b8b490a5a25142d88ddb0f224b9c4bc40d796862d3411b896d0b0205dc0c580610982035cb3c84b50ef2111a078cb4d155e08dc2718a7301e22d0c0c1941107e22d1c59d8107169216040bb86110ef20f02083c52d19da11f4a60831881e329cc5578081092e027407381831e1102a64ea86a9169900ae9a589810092019c01540918b8601f411885b7178606ac0548a81158600a45e287a50b962ef43ee88c110d60244b6080f117660f641e9800b161103c60a99295017a03c2048cbb9084a1e3c1d383bd079602442958bb681e3043cb6040a9822201f45e182310b96060c08387730f521e843d28bb900122f1437881ab0b2a2ed4054880b02ea2b0a054c0f10151041e2e58bbd046216dc2f188b7117622143f08119282a03c45df8bb101a7065c28b40a985f22ec2038c6f110a101ae28e8eb88097013ca87400382d2000c025813b07c9012e00181ef02d200740f1804b299a04ac069821b105e0f6a001c1e903de51b40b4801d03c6012c15080ad00e24d540548919020e22ac001806b09724aa40b38ac717b6162c9104167901204142d78332820b48ec883835323cd01c605681e903c60a840b4814d074e2b240b7807107c206141c7838b26aa4aa440496dd00122b1c3d0845280e307a40f18ac9015a0a840f7946d1bfa1ecc082959100e21e6a082c7b31bfa07a40f18ac9015a0414ac889b8820b1ecc0f481e3159202b400e804b000620140f7801d2b5e21ec08281131bb250120aac57f29224d84047414b83020bd20a2c33b29ba25020a1ca710011049e3d6812682531eac0aa4015881e0052087c2530019040e15281de80eb085c03a40ef8cd60a7206fc4af07190376006809c81b3161c4e440d780520692066c5b704fd032e19786ca80df19ac1a040359062))) (q (ReplayFast.packedGroup 6 0xec33e8a2680e70034b48403d81fa0e9c01e82ff160e01ccb48910723ce28ec16b832b12cd01ce17f86b1059212e201ec05d06da013c07e800305f200f404e814913020e5c43c80ec80c707e4055403d80ba0f4c1b6832f009e03f43518003007a017c24b804d05b21194051803b221248f414d914080bf5a441f791071ef2479c4b393a31d6a10ea02ec04f0006017404e8a0f2d2248dc7bc803b0cfa020a02ec05d009a1ac435980fd0006007409282ff13024d2c0248a3505f2110443c806328e2033c15c8bb3028a1534404405d809a18ac02786b10d66000c00e84b90cfa19dc100826501460ed401d96dd246d013e001805d0a92013404e804f27463de424d8a030a965b52027c05d00061524026809d04de03f415c80ef2552017c17c947100e6013cb48890a80e713544b383d907a60fba02fc5b7074e259c95b405d8d6603f43518003003a19f433b867b0ec61da42da86b1051a01744ff8a7707c60f8417c835f0c820e5402f809d029200c41cb853b057207fc4ef405f807a4aa4b6e92a92472441c910829b227d006e86d91c72e3e5a3c2b394d6801b1194026400380be01e41338029016a007c0068079099e017c00180fd05fe0e9c3c08789124a0e442278323001e006400d807307b61c2c38789ab1d26101419681330a921b745c681f102f9017e00f800d00060bfc03c8029016a133c04083e3010a458c55b838f00fe007407e83a7035a19a413c88b103ae5b6c15c808f0ace017a042c029003e003404083e300fe0cbc00180fd05fe044404283a7156e589421f808f8ac62e340b68b8a810b02d4b6d408180f20204629807910f602063b0832280ff00a405a801f001a01e408e801d07ca11c41b48029003e02d40068079099e0f6c1c88cbb07c9000e00f800d023a040417f8529047e007c006811d020200a405a8079099e3afc8bb80ad05fe2b1475a800303da156203cc01f001a0474080801d05fe00a403c823f0a520e1c0538ac503ce0f6a03cc0fd003e003408e82f305fe4aa400f800d0d0603f417f80b500520e9c03c8ab700fe020401193b91771020665a84fd057101feb5d8387196a024203cc0290046007c5fc90ab168501c627a866909a601ae33f83610402132c491814a80cb08e43d392fa8097012c634804b06120c0c1eb8065080200fa032c04b06120c0c06e960301fa007495486f100e2102c032833312ce04145ed40659d6a18ac2e781f302f1012e00e83050095017633d867704c1013e2e7804a8047013c4a58022809f01742e785cb01ce008c5a68a89182a031c56c83792dae404a011cad900120174544858d009e305401d93cf11721fdc03288d10046303404e81092cae3dec2e7970280470174027800900ca2f940118bef151216349e788b5111230540358c1d198239e46778c2108de306425f850a80d70194468805d01d216740df970280cb017454480090b1a013c60a803b065e1bf403283a7001601ac24b807f00f248dc91d91072ad217b4905853b246901fe2c6948d17de1e147bc406b80ba2a24004858d279e22e43fb8c15007603a44d48c0d013a042471b943724e63ca40b981710182030c4904065801216348d9805d151200242c6804f279e22dc3ff8c15007608ec0578817169a02940638c21022e06ac0c881d8809f0174032846500d6013c40b406b801216348d9805d02c201960748c0d00ba2a2403292a1015e03fa02ec05d00ae300202ec05d00d65b44b3a406b886a0074057805d13a200ec60a884305fe46ca02ec0930b1a0024049806b00ba46cc2c082fd183901ae21a8093074e0efca90899917c9017600f8c0d0126162c4074057ad82007c006405189c61bb2026c01f02d500d61528008803f025407c87610ed21d9403080b5005212e425d828f0372007c1c38323035a03cc227401f803a19e427e869d02b2043c1f240178052284200ac6d50e520482002c017038600540028a93006a2bbc0268c8b0386039c2c09012800b0014577801f00a2324a00fc0151906005c2de81c300ae00141d3801e800b01ac62480170386005464185bd00ae01346458aef0b0208ac0bb89d713a6029464781ab00fe324c580870302aa023c18b80cb14a222d40a8814f0fee227c30e888928d64ed400286df00ba128c0e488e3097e3a8cab1845080ff01ac62486fd002e070c00a8c830b7a015c3d783d9134602a2035c017002a320c2de804d19162bbc2c0817702a64e6200bc015190601f400b8c9300d631c4120960318921bc415f8f87191e0f5c2dc85cf044251b49a4832504e901ae5938aef009a322c2c085a2802f01f40268c8b0e061c7c00a8c8315de08dc3d080af002e31c44a78c8f0b7229440aa83b90daa03e40df4017815e00546418aef009a322c07a842510ca16e444f8c8f00d652c200ac01515de01440408c7100fe323c00a8aef009a322c00b83a318f5005e23287af0f421c7c2c0823701b222e44b0807d015a1cbc0c78016810300545778237009a322c94c83cd01ea31ec432846501b101fe00a87a1009a322c577894f014a01f46248153078e167200acc93002a146c63140159926020400a80f11891005664980d700fa01346458aef0b0208dc0bb8153002a1fdc03f819e802b324c06b807d081e2bbc0a980850eda02044008857163e00541f98c8f18ae0c2c3a98732810b) (q (ReplayFast.packedGroup 6 0xc40039019032a3e5c1b781991e1206547cb800108b20052003c00108b2000c7f0819503323e5c7848007002b00e405b8fc101a2405a003c0031fc2066478481951f2e011c7e08fe1000200b48038fed09320d240038fdb06c60052000c0011f2e404c0109019003200dc7d6862506ae206446a80031fc21ca41a340219ffa4c647d680011f2e000c7f0834b004200aa01bd3191ff900860108ffc805700640159013032a00c60018fe0805753f43109016804304bc2a09010803b02bc5c64011800610cc010800300561d843d6867d0d620b6c414815d053e00a405680e70ed2003c00e84b10062004401b8063007622ca015c0030e8a29c400e802b007e12c2015c00f005619f44ab402b80061d145388021005600740148041096200e463e8aab0cfa347c0648fe1202e3eb4152803c8083000c3a28a71007f116400c8008807b3f8480390171f5a035480c402b803a1b7424b803c804f00ac80b401d800619f402186b1004e1eb4164801d01164dbc03480df092a19141338112803b009c35882c90f5a19ec01f801d000611fc07580af0151009e01f867d0052039c3588043092e0074001867b0f5a2034164804908fe20a407586b5044602a400780df29da0dcc85e807b004e127407289dd290e010403686f72041012635882c90f5a010c33e8003011601a406f84950c8a0a3c13387530225010e01f801d09061ac417d403f800600a4045953d008a5cbc5998069003a5c741ae403d800619f422540358ca2195400440338cfa007c00180872925000600c8001006315340018745028500ae7f082a91e110066007800100064c6414f804900ce0092000d20f000646940158031000600048b2803326420062019c0030f220e0435883b1124e0dac05c82088033483c01090eb00064694152800122ca0fec33580b504a200cc2af947528e219d409680390032209448996b90c5247f436e80d5242100ce00091650cd609440198129242100ce001815e800300048e340318006469401090eb006a483a000c003234a008487582d1068a0004908920f14320a94499825e80571cb49054001804243ac16880011ffa00ac01090eb000646941a2920f054a097c40c885b0ed2107c0ea920c8057000401083e707d2461413d82b10ed203b2000c02121d60b4400191a5068a02f4015802121d63dc40198003234a483c152825f102a1eec40d87cf10260b84122920b0976259c3968199042a197c4e082c100020d9c408805900c900ae01090eb000646941a2920f054a0b4412f88131056048c02192050a4a4c7c8c283e704f641fc056807d26be074c90640218006136a00dd4750c9d003e001808a801b02b407340038006003c006801b0042013200dc003013a003407780fd003600ac15c803080570034007800306060bc427f935f1d7e45dc0f6401b80560034007800306060bc4184844101de03f400d8031196a00f41e9838f07120f5c12480e11282046a01ec00f001a03bc0018309007a0c0a018c00d001e000c181830901de4e8c7be83b907ae00f200dc02b001a003c00180ef01fa0ae400d93a31efa00c41dc804b00f900f63db803e80633c240ea8f7a8057000c006800f00430c240dc810b007d0036007800300420c0c015804d001a295cb5d804926961972015c003013a008600780fd00064aa4010802b0c52370c18180e30ec205e43b480ad0432039c0c185b301f628ac80a402b801e03f495480210062000c18484410886008c18184c10056013c5ee8bb31506032401e404f8006003c1848441088603f419f880900de1d54491925b027a0e4c504826f07d60e2c0bf82b9012100f65ee8a830076504492f8bdf0d06145c0868365019e0282018c003001e008c07e85b5060600ac5ee8bb3150600ec064939f282222dc5ef888501a500ae001800f0612008c07e83d907a603a40048b090e5e0fbc328910b23d6177416b80e7202d008607e92a9001a008401584f909fa003c01180fd00060c24181947b006248844d384a105760b5c1fb4031950a2eec60382b928220d6c190402b801e008c0018967150a0c0ca3d8c070d1250444da925f017a12f424f40218006003c954802308de0084015800d255200c4278800f00064f5a018c96717750086006800f0006007407e83092552110c18180210d3e145c08680708043003c011846f000600c44b38a850042301a018c00f00060c0c1848441088603f400e862b09f213f415c866b05de4e0c1ad826506c201ac0048a3f1246006405883af091e061402f402b95022efc010c7a50791003e33e803d0d6603f401092a9005600c402a800f023a190422080750af20172007c0fd007a008402a80310d664aa4015804f0d62000c17c947b00e604b40ae846307aa0cf4059819d001e0064189966f00a101ce07e803d0042015401886b3255200ac3c4805d1cf20f6cb4a83e280bb283ca4a4055ad3248e2018c021007a03f416392a88057007461480550971008602e803d009e1acc07e8003003a0274092814905fe260405d80310c5600ac17c94712de60084066878910a9017601e804f01fa000c00e9109247a10dc1538f7b013a00ac0a4403d941e017402780fd001200f451c803b00f20f4c03f80732e0d01fe0048a3f147200ec1979239220e48ec430872100222c2427e843a80f3013c004803d1472) (ReplayFast.packedGroup 5 0x40198003002900060028011000e004c000800300221d140048f8714e2006404f8c85018a002a002c003001e3e1c0088008800318a400b86f1015a1da40028001258e09742a0841b01b6277a000c769015a1bc40068017015a1da400086f102710006000842123ce026c91b40178022000c00b8008801b003c00187a30022000400d801901c62672002c0050019006e0028052803300140174017800a021a00ac0051461003e00280e680170014556400986120016001808b00c2047c00287450de20016a7681230012003c03096c1000a0c54004807700522eec5728c670772489411b827105590016004800508450026002806100ee00a4057800b06e2008c00486dd08de5b0455b84ac80170014030812306e21b74005802d235e0bac17b82b90795002e36e802d052d0016005845900c2001400c80352d2248e2005c45900ee006400f80030016005c00a8f58802f0184091811f17760054a76800e802b0eb40ee8983267d003e05a8d2a8017002c0308123177653b40fe400b8016003c1d38f67003e02d4b6096db0039003e0018f588017003c0308123257e07f45dd400580060adc02b8004800f000c22640058006007c00b8029102e004414040018022001480c800b1f5a00041a98fec8003404c0058fad0002000c80b8fe1054a377a002c00108b2001427180e30ed2201a002c0130606006c00280150002002c7d6800700c22b9480b86551309006e009800b0002116431482b91b861da400d40159e12404c00a80130042016c8d78fc080430004253802500163eb431384590072001c525808c802b3c240128014802700c40098f972026000401090070932002c7d69715054a405a009c02b0042005416e8021200e004c0008459004d00ae16e8021200e004c0008459004a3c24013c045028d00960058fad054600c2009d01300163eb47e0801300061d22009c0010932002c0098fac8043000c04580031fc2404c0058fad000201a480b81031f2e011401240158002116436e900700163eb401c80071e1238fc3e8887729f1004e3ea82bd1045002e00084590016125cad193f90db9002e005826b0025002e00594ed004d004e0bd90190026002c7f0901701320002009c00b1fc20cbc1a794571f2d002e0059017000e000422c927b0d5e025c134882d1f2e406478495a30bfe004c01080bf06fa0ca47ed4007a02e001c80980150e4a1cb480c8fe10a0a3c241b7823280430004318808910de3f0441d853f0bf23f6a00ac001000e3eb431384590072000c7f083cf078e098c40d88752026163ca7c4007a026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39652 : (runProg 6 (evenMask 217) (s39652,get4 s39652 0) p39652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h94 h104 h106 h108 h116 h118 h126
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R Z6996 u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4398,(R Z7736 u108 108),(R u15 Z728 15)⟩,⟨(R Z1495 u94 94),(R Z5265 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6214 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z159,Z3661,Z7131,Z159⟩,⟨Z941,(R (R Z4768 u84 84) u86 86),Z941,Z941⟩,⟨Z1798,(R Z5384 u86 86),Z1798,Z1798⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6498 u94 94),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,Z7266,(R u79 Z334 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4973 u76 76),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z1972 u104 104),Z5678,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3023 63),Z6719,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R (R Z7585 u94 94) u116 116),(R u79 Z555 79)⟩,⟨Z1355,Z5127,Z1355,Z1355⟩,⟨(R u48 Z2249 48),Z6032,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3249 127),(R Z6869 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7030 u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),Z4490,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 Z752 79)⟩,⟨(R Z1526 u62 62),(R Z5304 u84 84),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u49 Z2545 49),(R Z6276 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3722,(R Z7171 u116 116),Z194⟩,⟨Z980,Z4828,Z980,Z980⟩,⟨Z1827,Z5464,Z1827,Z1827⟩,⟨Z2855,(R (R Z6544 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u88 Z385 88),Z4004,(R Z7296 u94 94),(R u88 Z385 88)⟩,⟨Z1268,(R Z5016 u76 76),Z1268,Z1268⟩,⟨Z2096,Z5766,Z2096,Z2096⟩,⟨Z3082,Z6748,Z3082,Z3082⟩⟩,⟨⟨Z589,(R Z4224 u84 84),(R (R Z7640 u94 94) u116 116),Z589⟩,⟨Z1390,Z5157,Z1390,Z1390⟩,⟨(R Z2318 u47 47),Z6078,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6902,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R Z7063 u108 108),(R u1 Z45 1)⟩,⟨(R u79 Z787 79),Z4554,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u79 Z787 79)⟩,⟨(R u88 Z1649 88),(R Z5331 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),Z6404,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z251,Z3764,Z7219,Z251⟩,⟨Z1063,(R Z4919 u76 76),Z1063,Z1063⟩,⟨Z1874,Z5540,Z1874,Z1874⟩,⟨(R u113 Z2940 113),Z6598,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4062 u76 76),(R (R Z7379 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1297,(R Z5061 u84 84),Z1297,Z1297⟩,⟨(R u106 Z2170 106),Z5890,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3119 u116 116),Z6781,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z669,(R Z4275 u86 86),(R Z7686 u116 116),Z669⟩,⟨Z1407,(R (R Z5202 u84 84) u86 86),Z1407,Z1407⟩,⟨(R u106 Z2379 106),Z6124,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3325,(R (R Z6925 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7106,(R u1 Z104 1)⟩,⟨Z887,Z4704,Z887,Z887⟩,⟨(R Z1736 u42 42),(R Z5355 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2700,(R Z6450 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R Z294 u86 86),Z3832,(R Z7244 u94 94),(R Z294 u86 86)⟩,⟨Z1142,(R (R Z4939 u76 76) u86 86),Z1142,Z1142⟩,⟨Z1923,Z5584,Z1923,Z1923⟩,⟨(R (R Z2991 u42 42) u62 62),(R (R Z6652 u40 40) u104 104),(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4100 u76 76),(R (R Z7441 u94 94) u116 116),(R u106 Z492 106)⟩,⟨Z1318,(R Z5082 u86 86),Z1318,Z1318⟩,⟨Z2197,(R Z5988 u94 94),Z2197,Z2197⟩,⟨(R u126 (R u118 Z3208 118) 126),Z6828,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z697,Z4318,(R (R Z7707 u94 94) u108 108),Z697⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5229 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6176,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3395,(R (R Z6975 u40 40) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7006 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z735 15),Z4414,(R Z7743 u108 108),(R u15 Z735 15)⟩,⟨Z1502,(R Z5271 u84 84),Z1502,Z1502⟩,⟨(R u113 Z2532 113),Z6230,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z163,Z3680,(R (R Z7138 u40 40) u104 104),Z163⟩,⟨Z962,(R Z4781 u84 84),Z962,Z962⟩,⟨Z1808,(R Z5395 u86 86),Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R (R Z7274 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4981 u76 76),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5708,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u63 Z3037 63),(R (R Z6724 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z567,Z4184,Z7611,Z567⟩,⟨Z1369,Z5135,Z1369,Z1369⟩,⟨(R u48 Z2259 48),Z6050,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3253 127),(R Z6882 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,(R Z7042 u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z757 79),Z4506,(R (R Z7788 u108 108) u116 116),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5314 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6302,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R Z7183 u108 108),(R u65 Z221 65)⟩,⟨Z990,Z4865,Z990,Z990⟩,⟨Z1834,Z5510,Z1834,Z1834⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6552 u108 108),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R Z401 u104 104),Z4016,(R (R Z7336 u40 40) u104 104),(R Z401 u104 104)⟩,⟨Z1285,(R Z5027 u76 76),Z1285,Z1285⟩,⟨(R Z2107 u42 42),Z5781,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R (R Z6757 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z621 15),(R Z4243 u84 84),(R Z7649 u116 116),(R u15 Z621 15)⟩,⟨Z1395,Z5163,Z1395,Z1395⟩,⟨Z2330,Z6086,Z2330,Z2330⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6908,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7072,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4580,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5337 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6412,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z263,Z3774,(R Z7224 u116 116),Z263⟩,⟨(R Z1071 u86 86),(R (R Z4924 u76 76) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1886,Z5546,Z1886,Z1886⟩,⟨(R u113 Z2952 113),(R Z6612 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4070 u76 76),Z7411,(R u65 Z452 65)⟩,⟨Z1301,(R Z5067 u84 84),Z1301,Z1301⟩,⟨(R u106 Z2180 106),(R Z5934 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6786 u40 40) u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z679,(R Z4284 u86 86),(R Z7691 u94 94),Z679⟩,⟨Z1411,(R Z5208 u84 84),Z1411,Z1411⟩,⟨(R u126 Z2384 126),Z6132,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3351,Z6936,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7112,(R u65 Z118 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4735 u76 76) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u106 Z1752 106),(R Z5364 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6460,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z298 u86 86),Z3849,Z7249,(R Z298 u86 86)⟩,⟨(R Z1154 u24 24),(R (R Z4944 u76 76) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1933,Z5608,Z1933,Z1933⟩,⟨(R u126 (R u106 Z2997 106) 126),Z6669,(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4116 u76 76),(R Z7458 u116 116),(R u106 Z504 106)⟩,⟨Z1328,Z5092,Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z5996,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 (R u118 Z3220 118) 126),(R (R Z6834 u94 94) u108 108),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z708,Z4334,(R (R (R Z7714 u40 40) u94 94) u104 104),Z708⟩,⟨Z1452,(R Z5235 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6188,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,(R Z6983 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R Z7016 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4448,(R (R Z7753 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1508,(R Z5277 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2536 113),Z6248,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z167,Z3688,(R (R Z7154 u40 40) u104 104),Z167⟩,⟨(R Z966 u84 84),(R Z4790 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1814,(R Z5410 u86 86),Z1814,Z1814⟩,⟨(R u127 Z2837 127),(R (R Z6522 u94 94) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3980,(R Z7280 u116 116),Z353⟩,⟨Z1247,(R Z5000 u76 76),Z1247,Z1247⟩,⟨Z2015,Z5723,Z2015,Z2015⟩,⟨(R u127 Z3051 127),Z6733,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,(R Z4198 u84 84),(R (R Z7624 u108 108) u116 116),Z579⟩,⟨Z1376,Z5140,Z1376,Z1376⟩,⟨(R Z2266 u42 42),(R Z6058 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3257 127),(R Z6890 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,Z7047,(R u1 Z37 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4520,Z7807,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5318 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),Z6314,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,(R Z7191 u94 94),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z4905 u76 76) u86 86),Z1023,Z1023⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5521,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6566,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4040,(R (R Z7348 u94 94) u108 108),(R u1 Z421 1)⟩,⟨Z1289,(R Z5044 u76 76),Z1289,Z1289⟩,⟨(R u106 Z2113 106),Z5809,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,Z6763,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z646 79),(R Z4248 u84 84),(R (R Z7660 u40 40) u104 104),(R u79 Z646 79)⟩,⟨Z1399,(R (R Z5193 u84 84) u86 86),Z1399,Z1399⟩,⟨Z2344,Z6098,Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R Z6912 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,Z7095,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4616,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5342 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,(R (R Z6424 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z272,Z3799,(R (R Z7231 u40 40) u104 104),Z272⟩,⟨Z1081,(R (R Z4928 u76 76) u84 84),Z1081,Z1081⟩,⟨Z1900,Z5554,Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z470,(R Z4080 u76 76),Z7424,Z470⟩,⟨Z1305,(R Z5073 u86 86),Z1305,Z1305⟩,⟨(R (R u106 Z2184 106) u108 108),Z5964,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6811 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z689,(R Z4296 u86 86),(R Z7696 u94 94),Z689⟩,⟨Z1420,(R Z5213 u84 84),Z1420,Z1420⟩,⟨(R u126 Z2394 126),(R (R Z6144 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z6940,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z7119 u94 94),(R u65 Z129 65)⟩,⟨Z917,(R Z4749 u76 76),Z917,Z917⟩,⟨Z1770,(R Z5370 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2743 113),Z6472,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,Z7253,(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R (R Z4950 u76 76) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1956 118),Z5654,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u126 (R u106 Z3003 106) 126),(R (R Z6678 u108 108) u116 116),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u15 Z513 15),Z4130,(R Z7567 u94 94),(R u15 Z513 15)⟩,⟨(R Z1335 u94 94),Z5104,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u63 Z3234 63),(R (R Z6841 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4358,(R (R Z7723 u94 94) u108 108),(R Z718 u94 94)⟩,⟨Z1465,(R Z5245 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2516 49),Z6196,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,(R (R Z6987 u94 94) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7021 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4472,(R (R Z7760 u108 108) u116 116),(R u79 Z748 79)⟩,⟨Z1517,(R Z5289 u84 84),Z1517,Z1517⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3704,(R Z7163 u108 108),(R Z190 u84 84)⟩,⟨Z973,Z4817,Z973,Z973⟩,⟨Z1820,Z5421,Z1820,Z1820⟩,⟨(R u127 Z2847 127),Z6536,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3994,(R Z7287 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1262,(R Z5010 u76 76),Z1262,Z1262⟩,⟨(R Z2028 u104 104),Z5755,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z585,(R Z4212 u84 84),(R Z7635 u94 94),Z585⟩,⟨Z1383,Z5149,Z1383,Z1383⟩,⟨Z2303,Z6068,Z2303,Z2303⟩,⟨(R u127 Z3261 127),Z6895,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R Z7057 u94 94),(R u1 Z41 1)⟩,⟨(R u15 Z766 15),Z4536,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),(R u15 Z766 15)⟩,⟨(R Z1628 u24 24),(R Z5327 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7198,(R u65 Z239 65)⟩,⟨Z1032,(R Z4911 u76 76),Z1032,Z1032⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5527,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),Z6580,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4054 u76 76) u84 84),(R (R Z7355 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1293,(R (R Z5057 u84 84) u86 86),Z1293,Z1293⟩,⟨Z2135,Z5855,Z2135,Z2135⟩,⟨Z3097,(R (R Z6772 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z657 79),(R Z4262 u86 86),(R (R Z7672 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1403,(R (R Z5197 u84 84) u86 86),Z1403,Z1403⟩,⟨(R u48 Z2350 48),Z6108,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,Z6917,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R (R Z7100 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z876,Z4676,Z876,Z876⟩,⟨Z1712,(R Z5350 u86 86),Z1712,Z1712⟩,⟨Z2668,Z6436,Z2668,Z2668⟩⟩,⟨⟨Z284,Z3828,(R Z7238 u94 94),Z284⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z4934 u76 76) u84 84),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1918,Z5564,Z1918,Z1918⟩,⟨(R Z2987 u62 62),(R (R Z6640 u40 40) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4086 u76 76),Z7433,(R Z483 u42 42)⟩,⟨Z1311,(R Z5077 u86 86),Z1311,Z1311⟩,⟨(R (R u106 Z2188 106) u108 108),Z5980,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z6822 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,(R Z4304 u86 86),(R (R Z7702 u94 94) u116 116),Z693⟩,⟨Z1433,(R Z5224 u84 84),Z1433,Z1433⟩,⟨(R u48 Z2466 48),(R Z6158 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3380,(R Z6960 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z152,Z3642,(R Z7127 u94 94),Z152⟩,⟨Z934,Z4758,Z934,Z934⟩,⟨Z1788,(R Z5376 u86 86),Z1788,Z1788⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z6482 u116 116),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u15 Z318 15),Z3866,(R (R Z7258 u40 40) u104 104),(R u15 Z318 15)⟩,⟨(R u88 Z1217 88),(R Z4968 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u118 Z1967 118),Z5663,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u126 (R u106 Z3008 106) 126),Z6713,(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R u15 Z530 15),Z4146,(R Z7580 u94 94),(R u15 Z530 15)⟩,⟨(R Z1339 u94 94),Z5113,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2240 u108 108),(R Z6018 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3241 63),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4374,(R (R Z7731 u94 94) u116 116),(R Z722 u94 94)⟩,⟨Z1491,(R Z5258 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R (R Z6206 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,Z6992,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R Z6998 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z729 15),Z4402,Z7740,(R u15 Z729 15)⟩,⟨(R Z1496 u94 94),(R Z5266 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6216 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z160,Z3671,(R Z7132 u108 108),Z160⟩,⟨Z943,(R Z4770 u84 84),Z943,Z943⟩,⟨Z1799,(R Z5387 u86 86),Z1799,Z1799⟩,⟨Z2806,(R Z6500 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R Z7267 u108 108),(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4976 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1977,Z5685,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R Z6720 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R Z7587 u94 94),(R u79 Z556 79)⟩,⟨Z1356,Z5128,Z1356,Z1356⟩,⟨Z2250,Z6036,Z2250,Z2250⟩,⟨(R u127 Z3250 127),(R (R Z6875 u108 108) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7035 u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4494,(R (R Z7778 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1553,(R Z5305 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2549 49),Z6280,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3726,Z7173,(R u1 Z200 1)⟩,⟨Z984,Z4839,Z984,Z984⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2859,Z6546,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z391 88),Z4008,(R Z7304 u116 116),(R u88 Z391 88)⟩,⟨Z1277,(R Z5018 u76 76),Z1277,Z1277⟩,⟨Z2102,Z5774,Z2102,Z2102⟩,⟨Z3083,Z6749,Z3083,Z3083⟩⟩,⟨⟨Z590,(R Z4230 u84 84),(R Z7642 u94 94),Z590⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨(R Z2319 u47 47),Z6080,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3271 63),Z6905,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R Z7065 u116 116),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4560,(R (R Z7843 u108 108) u116 116),(R u79 Z792 79)⟩,⟨(R u88 Z1650 88),(R Z5332 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2633 113),(R Z6406 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z260,Z3765,(R (R Z7220 u40 40) u104 104),Z260⟩,⟨Z1064,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1064,Z1064⟩,⟨Z1879,Z5542,Z1879,Z1879⟩,⟨(R u113 Z2943 113),Z6600,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4064 u76 76),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u65 Z447 65)⟩,⟨Z1298,(R Z5063 u84 84),Z1298,Z1298⟩,⟨(R u106 Z2171 106),(R Z5910 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3120 u108 108),(R Z6782 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z671,(R Z4276 u86 86),(R Z7688 u94 94),Z671⟩,⟨Z1408,(R (R Z5203 u84 84) u86 86),Z1408,Z1408⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6126 u94 94),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3327,(R Z6927 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7107 u94 94),(R u65 Z115 65)⟩,⟨Z888,Z4724,Z888,Z888⟩,⟨(R Z1737 u42 42),(R Z5360 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2719 49),(R Z6452 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z295,Z3842,(R (R Z7245 u94 94) u116 116),Z295⟩,⟨Z1145,(R (R Z4941 u76 76) u86 86),Z1145,Z1145⟩,⟨Z1924,Z5588,Z1924,Z1924⟩,⟨(R u126 Z2992 126),(R Z6656 u108 108),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4104 u76 76),Z7444,(R u106 Z495 106)⟩,⟨Z1322,(R Z5083 u86 86),Z1322,Z1322⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z6829 u94 94),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z702,Z4322,(R Z7708 u94 94),Z702⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5230 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6182,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3397,(R Z6977 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7008,(R u1 Z12 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4416,(R (R (R Z7749 u40 40) u104 104) u108 108),(R (R u15 Z741 15) u47 47)⟩,⟨Z1503,(R Z5272 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6232,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z164,Z3682,Z7146,Z164⟩,⟨Z963,(R Z4782 u84 84),Z963,Z963⟩,⟨Z1809,(R Z5405 u86 86),Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z6512 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3915,(R (R (R Z7275 u40 40) u104 104) u116 116),(R u79 Z344 79)⟩,⟨Z1235,(R Z4989 u76 76),Z1235,Z1235⟩,⟨(R (R Z1999 u40 40) u47 47),Z5714,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u127 Z3045 127),(R Z6726 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z569,(R (R Z4190 u84 84) u86 86),(R (R (R Z7613 u40 40) u104 104) u108 108),Z569⟩,⟨Z1370,Z5136,Z1370,Z1370⟩,⟨(R u48 Z2260 48),Z6052,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3254 127),Z6886,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7043,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),Z4508,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5315 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6308 u94 94),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3738,Z7184,(R u65 Z225 65)⟩,⟨(R Z992 u24 24),Z4866,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1838,Z5511,Z1838,Z1838⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6554,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z406,Z4020,(R Z7338 u108 108),Z406⟩,⟨Z1286,(R Z5030 u76 76),Z1286,Z1286⟩,⟨(R Z2108 u42 42),Z5786,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3088,(R Z6759 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z622 15),(R Z4244 u84 84),Z7651,(R u15 Z622 15)⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨Z2341,Z6088,Z2341,Z2341⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6909,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R (R Z7075 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4582,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5338 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),Z6414,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z267,Z3793,Z7226,Z267⟩,⟨(R Z1072 u86 86),(R (R Z4925 u76 76) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1893,Z5548,Z1893,Z1893⟩,⟨(R u113 Z2953 113),Z6616,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,(R Z4072 u76 76),(R Z7412 u94 94),Z455⟩,⟨Z1302,(R Z5068 u84 84),Z1302,Z1302⟩,⟨(R u106 Z2181 106),Z5956,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3124,(R Z6788 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z683,(R Z4290 u86 86),(R (R Z7692 u94 94) u108 108),Z683⟩,⟨Z1412,(R Z5210 u84 84),Z1412,Z1412⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6136,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3352,Z6937,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7115 u116 116),(R u65 Z126 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4737 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u106 Z1753 106),(R Z5365 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6464,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z299 u86 86),Z3854,(R (R Z7250 u40 40) u104 104),(R Z299 u86 86)⟩,⟨(R u88 Z1156 88),(R (R Z4946 u76 76) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1942,Z5615,Z1942,Z1942⟩,⟨(R u126 Z2998 126),Z6670,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4121 u84 84),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u106 Z505 106)⟩,⟨Z1329,Z5093,Z1329,Z1329⟩,⟨(R Z2214 u47 47),Z5998,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u126 (R Z3226 u94 94) 126),(R (R Z6836 u94 94) u116 116),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨Z710,Z4346,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z710⟩,⟨Z1453,(R Z5236 u84 84),Z1453,Z1453⟩,⟨(R u49 Z2511 49),(R Z6190 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,(R Z6984 u94 94),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R (R Z7017 u40 40) u104 104) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z4460,(R Z7754 u108 108),(R u79 Z745 79)⟩,⟨Z1511,(R Z5279 u84 84),Z1511,Z1511⟩,⟨(R u113 Z2537 113),(R Z6252 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z174,Z3697,(R (R (R Z7155 u40 40) u104 104) u116 116),Z174⟩,⟨(R Z967 u84 84),(R Z4796 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1815,(R Z5415 u86 86),Z1815,Z1815⟩,⟨(R u127 Z2840 127),(R Z6530 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3982 u84 84),Z7282,(R Z374 u24 24)⟩,⟨Z1248,(R Z5002 u76 76),Z1248,Z1248⟩,⟨(R Z2024 u104 104),Z5726,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3056 127),Z6735,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z580,(R Z4202 u84 84),(R Z7626 u108 108),Z580⟩,⟨Z1377,Z5145,Z1377,Z1377⟩,⟨Z2295,(R Z6060 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3258 127),Z6891,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7048 u108 108),(R u1 Z38 1)⟩,⟨(R u15 Z763 15),Z4522,(R Z7808 u108 108),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5319 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),Z6316,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7192,(R u65 Z233 65)⟩,⟨Z1025,(R Z4906 u76 76),Z1025,Z1025⟩,⟨(R (R Z1866 u104 104) u108 108),Z5522,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6568,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z4044,(R Z7349 u94 94),(R u1 Z424 1)⟩,⟨Z1290,(R Z5045 u76 76),Z1290,Z1290⟩,⟨(R u106 Z2115 106),Z5814,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,Z6764,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z647 79),(R Z4254 u86 86),(R (R (R Z7668 u40 40) u104 104) u108 108),(R u79 Z647 79)⟩,⟨Z1400,(R (R Z5194 u84 84) u86 86),Z1400,Z1400⟩,⟨Z2345,Z6100,Z2345,Z2345⟩,⟨(R u127 Z3297 127),Z6913,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7096 u94 94),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5343 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6428,Z2665,Z2665⟩⟩,⟨⟨Z275,Z3800,(R Z7233 u108 108),Z275⟩,⟨Z1082,(R (R Z4929 u76 76) u84 84),Z1082,Z1082⟩,⟨Z1901,Z5556,Z1901,Z1901⟩,⟨Z2961,(R (R Z6632 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨Z471,(R Z4081 u76 76),(R (R Z7427 u40 40) u104 104),Z471⟩,⟨Z1306,(R Z5074 u86 86),Z1306,Z1306⟩,⟨(R (R u106 Z2185 106) u108 108),Z5968,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6815 u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z690,(R Z4301 u86 86),(R Z7697 u94 94),Z690⟩,⟨Z1421,(R Z5220 u84 84),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R Z6941 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u65 Z130 65)⟩,⟨Z922,(R Z4751 u84 84),Z922,Z922⟩,⟨Z1783,(R Z5371 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R Z6474 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3862,(R Z7254 u116 116),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R Z4961 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1957,Z5655,Z1957,Z1957⟩,⟨(R u126 Z3004 126),(R Z6688 u108 108),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u15 Z517 15),Z4134,Z7568,(R u15 Z517 15)⟩,⟨(R Z1336 u94 94),Z5105,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2236 u108 108),Z6008,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3236 63),(R Z6843 u108 108),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z719,Z4362,(R (R (R Z7724 u94 94) u108 108) u116 116),Z719⟩,⟨Z1470,(R Z5248 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2517 49),Z6198,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3432,(R Z6988 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7026,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4476,(R Z7762 u108 108),(R u79 Z749 79)⟩,⟨Z1521,(R Z5290 u84 84),Z1521,Z1521⟩,⟨Z2541,(R (R Z6266 u40 40) u104 104),Z2541,Z2541⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3706,(R (R Z7164 u108 108) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z974,Z4820,Z974,Z974⟩,⟨Z1821,Z5422,Z1821,Z1821⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3998,Z7289,(R (R Z378 u24 24) u40 40)⟩,⟨Z1264,(R Z5012 u76 76),Z1264,Z1264⟩,⟨Z2029,Z5756,Z2029,Z2029⟩,⟨(R u127 Z3063 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,(R Z4216 u84 84),(R (R (R Z7636 u40 40) u94 94) u104 104),Z586⟩,⟨Z1387,Z5151,Z1387,Z1387⟩,⟨Z2304,Z6072,Z2304,Z2304⟩,⟨(R u127 Z3262 127),(R Z6896 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,Z7058,(R u1 Z42 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4542,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1629,(R Z5328 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6346,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z244,Z3761,(R Z7199 u116 116),Z244⟩,⟨Z1038,(R Z4912 u76 76),Z1038,Z1038⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5530,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2926 49),(R Z6584 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4056 u76 76) u84 84),Z7361,(R u65 Z437 65)⟩,⟨Z1294,(R Z5058 u84 84),Z1294,Z1294⟩,⟨(R u106 Z2167 106),Z5860,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3101,(R Z6774 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),(R Z4266 u86 86),(R (R Z7679 u108 108) u116 116),(R u79 Z658 79)⟩,⟨Z1404,(R (R Z5198 u84 84) u86 86),Z1404,Z1404⟩,⟨(R u48 Z2352 48),Z6112,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,Z7101,(R u1 Z91 1)⟩,⟨Z877,Z4688,Z877,Z877⟩,⟨(R Z1733 u42 42),(R Z5352 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2670,(R Z6438 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z286,Z3829,(R (R (R Z7241 u40 40) u94 94) u104 104),Z286⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z4935 u76 76) u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1919,Z5572,Z1919,Z1919⟩,⟨(R (R Z2988 u42 42) u62 62),(R (R (R Z6642 u40 40) u104 104) u116 116),(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4088 u76 76),(R (R (R Z7437 u40 40) u94 94) u104 104),(R Z484 u42 42)⟩,⟨Z1314,(R Z5078 u86 86),Z1314,Z1314⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6824 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R Z4306 u86 86),(R Z7704 u94 94),Z694⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5225 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u48 Z2467 48),Z6166,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3392,(R (R Z6964 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z153,Z3647,Z7128,Z153⟩,⟨Z935,Z4759,Z935,Z935⟩,⟨Z1789,(R Z5379 u86 86),Z1789,Z1789⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6492,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,Z7259,(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),(R Z4969 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1968,Z5669,Z1968,Z1968⟩,⟨(R u126 Z3009 126),Z6714,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4148,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u15 Z531 15)⟩,⟨(R Z1340 u94 94),Z5115,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨(R u63 Z3245 63),(R (R Z6865 u40 40) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4378,Z7733,(R Z723 u94 94)⟩,⟨Z1492,(R Z5259 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R (R Z6208 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z6993,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7000,(R u1 Z5 1)⟩,⟨(R u15 Z731 15),Z4410,(R (R Z7741 u40 40) u104 104),(R u15 Z731 15)⟩,⟨(R Z1497 u94 94),(R Z5268 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),Z6220,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z161,Z3672,(R Z7134 u116 116),Z161⟩,⟨Z960,(R Z4774 u84 84),Z960,Z960⟩,⟨Z1800,(R Z5388 u86 86),Z1800,Z1800⟩,⟨(R u63 Z2808 63),(R Z6504 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7268,(R u79 Z340 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4977 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1989,Z5693,Z1989,Z1989⟩,⟨(R u63 Z3025 63),Z6721,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4180,(R (R Z7590 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1364,Z5129,Z1364,Z1364⟩,⟨Z2251,Z6040,Z2251,Z2251⟩,⟨(R u127 Z3251 127),(R Z6877 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z7040,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4502,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6292,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3729,(R Z7177 u94 94),(R u1 Z201 1)⟩,⟨Z985,Z4859,Z985,Z985⟩,⟨Z1832,Z5501,Z1832,Z1832⟩,⟨(R (R Z2880 u40 40) u54 54),Z6548,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u88 Z393 88),Z4012,(R Z7321 u94 94),(R u88 Z393 88)⟩,⟨Z1282,(R Z5019 u76 76),Z1282,Z1282⟩,⟨(R Z2104 u42 42),Z5777,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,Z6752,Z3085,Z3085⟩⟩,⟨⟨Z591,(R Z4234 u84 84),(R (R Z7645 u40 40) u104 104),Z591⟩,⟨Z1393,Z5160,Z1393,Z1393⟩,⟨Z2326,(R Z6082 u108 108),Z2326,Z2326⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6906 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7070,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4568,(R Z7845 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1655 u94 94),(R Z5334 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6408 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3767,(R Z7222 u108 108),Z261⟩,⟨Z1065,(R (R Z4922 u76 76) u84 84),Z1065,Z1065⟩,⟨Z1880,Z5543,Z1880,Z1880⟩,⟨(R u113 Z2946 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4066 u76 76),(R (R Z7389 u108 108) u116 116),(R u65 Z449 65)⟩,⟨Z1299,(R Z5064 u84 84),Z1299,Z1299⟩,⟨(R u106 Z2172 106),Z5914,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6783,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z677,(R Z4278 u86 86),(R Z7689 u94 94),Z677⟩,⟨Z1409,(R (R Z5205 u84 84) u86 86),Z1409,Z1409⟩,⟨(R u106 Z2381 106),(R Z6128 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3328,(R Z6929 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7109,(R u65 Z116 65)⟩,⟨Z889,(R Z4733 u76 76),Z889,Z889⟩,⟨(R u106 Z1749 106),(R Z5361 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6454,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z296 u86 86),Z3847,(R Z7247 u94 94),(R Z296 u86 86)⟩,⟨(R Z1151 u24 24),(R (R Z4942 u76 76) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1929,Z5598,Z1929,Z1929⟩,⟨(R u106 Z2994 106),Z6660,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z502,(R Z4112 u76 76),(R (R Z7446 u40 40) u104 104),Z502⟩,⟨Z1323,(R Z5085 u86 86),Z1323,Z1323⟩,⟨Z2204,Z5992,Z2204,Z2204⟩,⟨(R u126 (R u118 Z3214 118) 126),(R Z6830 u94 94),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z704,Z4326,(R (R (R Z7712 u40 40) u94 94) u104 104),Z704⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5232 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6184,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3399,(R Z6979 u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R Z7009 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4422,(R (R Z7750 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1505,(R Z5274 u84 84),Z1505,Z1505⟩,⟨(R u113 Z2534 113),Z6236,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z165,Z3684,(R Z7149 u116 116),Z165⟩,⟨(R Z964 u84 84),(R Z4785 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1812,(R Z5406 u86 86),Z1812,Z1812⟩,⟨(R u63 Z2826 63),(R (R Z6516 u94 94) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3976 u76 76),(R (R Z7277 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1236,(R Z4992 u76 76),Z1236,Z1236⟩,⟨(R (R Z2001 u40 40) u47 47),Z5715,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z3049 127),(R Z6728 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z576,(R (R Z4192 u84 84) u86 86),(R (R (R Z7615 u40 40) u104 104) u116 116),Z576⟩,⟨Z1371,Z5138,Z1371,Z1371⟩,⟨(R u48 Z2261 48),Z6054,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3255 127),Z6888,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7044,Z35⟩,⟨(R u15 Z760 15),Z4516,(R (R Z7799 u40 40) u104 104),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5316 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6310,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R Z7185 u116 116),(R u65 Z226 65)⟩,⟨(R Z995 u24 24),Z4874,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1843 u40 40),Z5512,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6556,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z4028,(R Z7343 u94 94),(R u1 Z414 1)⟩,⟨Z1287,(R Z5034 u76 76),Z1287,Z1287⟩,⟨(R u106 Z2110 106),Z5802,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,Z6760,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z634 15),(R Z4245 u84 84),(R (R Z7653 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1397,Z5184,Z1397,Z1397⟩,⟨Z2342,(R Z6090 u116 116),Z2342,Z2342⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z6910 u40 40) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R Z7077 u108 108),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4584,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,Z6416,Z2656,Z2656⟩⟩,⟨⟨Z269,Z3794,(R Z7227 u94 94),Z269⟩,⟨(R Z1074 u86 86),(R (R Z4926 u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1896,Z5549,Z1896,Z1896⟩,⟨(R u113 Z2955 113),Z6626,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,(R Z4074 u76 76),(R (R Z7416 u40 40) u104 104),Z459⟩,⟨Z1303,(R Z5070 u84 84),Z1303,Z1303⟩,⟨(R u106 Z2182 106),Z5960,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3140 63),(R Z6790 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z684,(R Z4292 u86 86),(R Z7693 u94 94),Z684⟩,⟨Z1413,(R Z5211 u84 84),Z1413,Z1413⟩,⟨(R u106 Z2392 106),Z6140,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3355,Z6938,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7117,(R u65 Z127 65)⟩,⟨(R Z914 u84 84),(R Z4741 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1761,(R Z5367 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2738 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3858,Z7251,Z300⟩,⟨(R u88 Z1158 88),(R (R Z4947 u76 76) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z1948 u40 40) u54 54),Z5641,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u106 Z3001 106),Z6672,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4122 u84 84),(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z506 u76 76)⟩,⟨Z1330,Z5102,Z1330,Z1330⟩,⟨(R Z2215 u47 47),(R (R Z6002 u40 40) u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 Z3232 63),(R Z6838 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z712,Z4348,(R (R (R Z7717 u40 40) u94 94) u104 104),Z712⟩,⟨Z1455,(R Z5237 u84 84),Z1455,Z1455⟩,⟨(R u49 Z2514 49),(R Z6192 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R Z7018 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),Z4464,Z7758,(R u79 Z746 79)⟩,⟨Z1512,(R Z5282 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2538 113),Z6256,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z180,Z3701,(R (R Z7157 u40 40) u104 104),Z180⟩,⟨Z969,(R Z4797 u86 86),Z969,Z969⟩,⟨Z1817,Z5419,Z1817,Z1817⟩,⟨(R u127 Z2841 127),(R Z6532 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3986 u86 86),(R (R Z7284 u108 108) u116 116),(R Z375 u40 40)⟩,⟨Z1259,(R Z5003 u76 76),Z1259,Z1259⟩,⟨(R Z2025 u104 104),Z5750,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z581,(R Z4206 u84 84),Z7629,Z581⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨Z2300,Z6062,Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z6892,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z7050 u116 116),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4524,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u15 Z764 15)⟩,⟨Z1606,(R Z5324 u86 86),Z1606,Z1606⟩,⟨Z2594,Z6320,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R (R Z7195 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1027,(R Z4908 u76 76),Z1027,Z1027⟩,⟨(R (R Z1867 u104 104) u116 116),Z5523,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2912,Z6572,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),(R Z4050 u76 76),(R (R Z7350 u94 94) u116 116),(R u1 Z426 1)⟩,⟨Z1291,(R Z5049 u76 76),Z1291,Z1291⟩,⟨(R u106 Z2116 106),Z5826,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3095,Z6766,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z648 79),(R Z4258 u86 86),(R (R Z7669 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1401,(R (R Z5195 u84 84) u86 86),Z1401,Z1401⟩,⟨Z2347,Z6102,Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R Z6914 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7098,(R u65 Z71 65)⟩,⟨Z864,Z4640,Z864,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5346 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,(R Z6430 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z277,Z3823,(R Z7235 u116 116),Z277⟩,⟨Z1084,(R (R Z4931 u76 76) u84 84),Z1084,Z1084⟩,⟨Z1906,Z5557,Z1906,Z1906⟩,⟨Z2965,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z481 u42 42),(R Z4082 u76 76),(R Z7429 u108 108),(R Z481 u42 42)⟩,⟨Z1307,(R Z5075 u86 86),Z1307,Z1307⟩,⟨(R (R u106 Z2186 106) u108 108),Z5970,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6818 u94 94),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z691,(R Z4302 u86 86),(R (R (R Z7698 u40 40) u94 94) u104 104),Z691⟩,⟨Z1424,(R Z5222 u84 84),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,Z6942,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R (R Z7123 u94 94) u108 108),Z139⟩,⟨Z925,(R Z4752 u86 86),Z925,Z925⟩,⟨Z1786,(R Z5373 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2745 113),(R Z6476 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,Z7256,(R u15 Z314 15)⟩,⟨Z1181,(R Z4964 u76 76),Z1181,Z1181⟩,⟨(R u118 Z1958 118),Z5660,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u106 Z3005 106),Z6700,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4138,(R (R Z7571 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R Z1337 u94 94),Z5106,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2237 u108 108),(R Z6012 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4364,(R (R Z7726 u94 94) u108 108),(R Z720 u94 94)⟩,⟨Z1471,(R Z5249 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6200,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,(R (R Z6989 u94 94) u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7027 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),Z4478,(R Z7767 u116 116),(R u79 Z750 79)⟩,⟨(R Z1522 u62 62),(R Z5300 u84 84),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u49 Z2543 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3716,(R Z7166 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨Z978,Z4823,Z978,Z978⟩,⟨Z1822,Z5429,Z1822,Z1822⟩,⟨(R u127 Z2850 127),Z6540,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4000,(R Z7291 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1265,(R Z5013 u76 76),Z1265,Z1265⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨Z3068,(R Z6743 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z587,(R Z4218 u84 84),(R (R Z7638 u94 94) u108 108),Z587⟩,⟨Z1388,Z5154,Z1388,Z1388⟩,⟨Z2313,(R (R Z6074 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u127 Z3263 127),(R Z6898 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,Z7059,(R u1 Z43 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4544,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1630 u24 24),(R Z5329 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6348,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3762,Z7215,Z247⟩,⟨Z1046,(R Z4913 u76 76),Z1046,Z1046⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨(R u49 Z2929 49),Z6588,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4058 u76 76) u86 86),(R (R Z7370 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1295,(R Z5059 u84 84),Z1295,Z1295⟩,⟨(R u106 Z2168 106),Z5874,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3110,Z6775,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),(R Z4270 u86 86),(R Z7681 u108 108),(R u79 Z659 79)⟩,⟨Z1405,(R (R Z5199 u84 84) u86 86),Z1405,Z1405⟩,⟨(R u48 Z2363 48),Z6118,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,(R Z6921 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R Z7102 u108 108),(R u1 Z92 1)⟩,⟨Z885,Z4698,Z885,Z885⟩,⟨(R Z1734 u42 42),(R Z5353 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2671,Z6446,Z2671,Z2671⟩⟩,⟨⟨Z288,Z3830,(R Z7242 u94 94),Z288⟩,⟨Z1129,(R (R Z4937 u76 76) u86 86),Z1129,Z1129⟩,⟨Z1920,Z5575,Z1920,Z1920⟩,⟨(R Z2989 u42 42),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4092 u76 76),(R (R Z7439 u94 94) u108 108),(R Z485 u42 42)⟩,⟨Z1316,(R Z5079 u86 86),Z1316,Z1316⟩,⟨Z2191,Z5984,Z2191,Z2191⟩,⟨(R u127 Z3165 127),Z6825,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R Z4308 u86 86),(R (R (R Z7705 u40 40) u94 94) u104 104),Z695⟩,⟨(R Z1442 u84 84),(R Z5226 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6168,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3393,(R Z6971 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z155,Z3649,Z7129,Z155⟩,⟨Z939,Z4762,Z939,Z939⟩,⟨Z1796,(R Z5380 u86 86),Z1796,Z1796⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6494 u94 94),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,Z7264,(R u79 Z328 79)⟩,⟨(R u88 Z1228 88),(R Z4970 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u118 Z1969 118),Z5670,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u126 (R u106 Z3010 106) 126),Z6715,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4154,(R (R Z7583 u94 94) u108 108),(R u79 Z550 79)⟩,⟨Z1341,Z5118,Z1341,Z1341⟩,⟨(R u48 Z2247 48),Z6028,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4383,(R (R Z7734 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1493,(R Z5260 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6210,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R (R Z6994 u40 40) u104 104),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R (R Z7002 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z732 15),Z4412,Z7742,(R u15 Z732 15)⟩,⟨Z1501,(R Z5269 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R Z6222 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z162,Z3675,Z7137,Z162⟩,⟨Z961,(R Z4775 u84 84),Z961,Z961⟩,⟨Z1801,(R Z5394 u86 86),Z1801,Z1801⟩,⟨(R u63 Z2811 63),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R (R (R Z7273 u40 40) u104 104) u108 108),(R u79 Z341 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4980 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1990,Z5700,Z1990,Z1990⟩,⟨(R u63 Z3030 63),Z6722,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4182,(R Z7592 u108 108),(R Z562 u76 76)⟩,⟨Z1366,Z5130,Z1366,Z1366⟩,⟨Z2252,Z6042,Z2252,Z2252⟩,⟨(R u127 Z3252 127),(R Z6878 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,Z7041,(R u65 Z31 65)⟩,⟨(R u79 Z755 79),Z4504,Z7786,(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5313 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6298,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R (R Z7181 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z986,Z4860,Z986,Z986⟩,⟨Z1833,Z5509,Z1833,Z1833⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6550 u108 108),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z396 88),Z4014,(R Z7332 u94 94),(R u88 Z396 88)⟩,⟨Z1283,(R Z5023 u76 76),Z1283,Z1283⟩,⟨(R Z2105 u42 42),Z5780,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R Z6753 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z618,(R Z4242 u84 84),(R Z7647 u108 108),Z618⟩,⟨Z1394,Z5162,Z1394,Z1394⟩,⟨Z2327,(R Z6084 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3273 63),Z6907,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R Z7071 u94 94),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4572,(R (R Z7847 u108 108) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,(R Z5335 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3773,Z7223,Z262⟩,⟨(R Z1070 u86 86),(R (R Z4923 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1885,Z5545,Z1885,Z1885⟩,⟨(R u113 Z2947 113),Z6608,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4068 u76 76),(R Z7392 u116 116),(R u65 Z450 65)⟩,⟨Z1300,(R Z5065 u84 84),Z1300,Z1300⟩,⟨(R u106 Z2179 106),Z5930,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6784,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z678,(R Z4282 u86 86),(R (R (R Z7690 u40 40) u94 94) u104 104),Z678⟩,⟨Z1410,(R (R Z5206 u84 84) u86 86),Z1410,Z1410⟩,⟨(R u126 Z2382 126),Z6130,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,(R Z6935 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R (R Z7111 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4734 u76 76) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1751,(R Z5363 u86 86),Z1751,Z1751⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6456,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z297 u86 86),Z3848,Z7248,(R Z297 u86 86)⟩,⟨(R Z1153 u24 24),(R (R Z4943 u76 76) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,Z5606,Z1931,Z1931⟩,⟨Z2995,(R Z6662 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u106 Z503 106),(R Z4114 u76 76),(R Z7450 u116 116),(R u106 Z503 106)⟩,⟨Z1324,(R Z5086 u86 86),Z1324,Z1324⟩,⟨(R Z2211 u47 47),Z5994,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u126 (R u118 Z3217 118) 126),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z706,Z4328,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),Z706⟩,⟨Z1447,(R Z5233 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6186,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3403,(R Z6982 u94 94),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7011 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4428,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u79 Z743 79)⟩,⟨Z1506,(R Z5275 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2535 113),Z6244,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z166,Z3686,(R (R (R Z7153 u40 40) u104 104) u108 108),Z166⟩,⟨(R Z965 u84 84),(R Z4789 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1813,(R Z5409 u86 86),Z1813,Z1813⟩,⟨(R u127 Z2834 127),(R Z6520 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3978,(R Z7278 u108 108),Z349⟩,⟨Z1238,(R Z4996 u76 76),Z1238,Z1238⟩,⟨(R (R Z2002 u40 40) u47 47),Z5722,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z3050 127),Z6731,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z578,(R Z4194 u84 84),(R (R Z7617 u40 40) u104 104),Z578⟩,⟨Z1375,Z5139,Z1375,Z1375⟩,⟨Z2262,Z6056,Z2262,Z2262⟩,⟨(R u127 Z3256 127),Z6889,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R (R Z7046 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z761 15),Z4518,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5317 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6312,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,Z7190,(R u65 Z227 65)⟩,⟨(R Z996 u24 24),(R (R Z4904 u76 76) u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1848,Z5519,Z1848,Z1848⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z6558 u116 116),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z4032,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1288,(R Z5042 u76 76),Z1288,Z1288⟩,⟨(R u106 Z2112 106),Z5805,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3092,(R Z6761 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z645 79),(R Z4246 u84 84),(R Z7655 u108 108),(R u79 Z645 79)⟩,⟨Z1398,Z5190,Z1398,Z1398⟩,⟨Z2343,(R Z6092 u116 116),Z2343,Z2343⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6911,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7079 u116 116),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4600,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,Z6420,Z2662,Z2662⟩⟩,⟨⟨Z270,Z3797,Z7228,Z270⟩,⟨Z1075,(R (R Z4927 u76 76) u84 84),Z1075,Z1075⟩,⟨Z1899,Z5553,Z1899,Z1899⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z460,(R Z4076 u76 76),(R Z7423 u94 94),Z460⟩,⟨Z1304,(R Z5071 u84 84),Z1304,Z1304⟩,⟨(R (R u106 Z2183 106) u108 108),Z5962,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6807 u94 94),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z688,(R Z4294 u86 86),(R (R Z7694 u94 94) u116 116),Z688⟩,⟨Z1414,(R Z5212 u84 84),Z1414,Z1414⟩,⟨(R u126 (R u106 Z2393 106) 126),(R (R Z6142 u40 40) u104 104),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3357,(R (R Z6939 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7118 u94 94),(R u65 Z128 65)⟩,⟨(R Z915 u86 86),(R Z4742 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1765,(R Z5368 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R Z7252 u108 108),(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),(R (R Z4949 u76 76) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1950 u40 40) u54 54),Z5653,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u126 Z3002 126),(R Z6676 u108 108),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z512,(R Z4126 u86 86),(R (R Z7480 u108 108) u116 116),Z512⟩,⟨Z1334,Z5103,Z1334,Z1334⟩,⟨Z2230,(R (R Z6004 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u63 Z3233 63),Z6839,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,Z4350,(R (R Z7718 u94 94) u108 108),Z715⟩,⟨Z1456,(R Z5244 u84 84),Z1456,Z1456⟩,⟨(R u49 Z2515 49),Z6194,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R Z6986 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R (R Z7019 u40 40) u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4470,(R Z7759 u108 108),(R u79 Z747 79)⟩,⟨Z1514,(R Z5283 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2539 113),Z6260,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3703,(R Z7160 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z972,Z4816,Z972,Z972⟩,⟨Z1818,Z5420,Z1818,Z1818⟩,⟨(R u127 Z2846 127),Z6534,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3990,(R Z7286 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1260,(R Z5009 u76 76),Z1260,Z1260⟩,⟨(R Z2027 u104 104),Z5753,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6737 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z582,(R Z4210 u84 84),(R Z7633 u94 94),Z582⟩,⟨Z1382,Z5148,Z1382,Z1382⟩,⟨Z2302,Z6064,Z2302,Z2302⟩,⟨(R u127 Z3260 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7052,(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4534,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1627 u24 24),(R Z5325 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,(R Z7197 u108 108),(R u65 Z238 65)⟩,⟨Z1031,(R Z4910 u76 76),Z1031,Z1031⟩,⟨(R (R Z1868 u108 108) u116 116),Z5524,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u49 Z2920 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z429,(R Z4052 u76 76),(R Z7352 u94 94),Z429⟩,⟨Z1292,(R Z5054 u76 76),Z1292,Z1292⟩,⟨Z2125,Z5830,Z2125,Z2125⟩,⟨Z3096,(R Z6768 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),(R Z4259 u86 86),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u79 Z656 79)⟩,⟨Z1402,(R (R Z5196 u84 84) u86 86),Z1402,Z1402⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨Z3317,Z6916,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7099,Z88⟩,⟨Z875,Z4644,Z875,Z875⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5349 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R Z6432 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z282,Z3826,Z7237,Z282⟩,⟨Z1093,(R (R Z4932 u76 76) u84 84),Z1093,Z1093⟩,⟨Z1917,Z5560,Z1917,Z1917⟩,⟨(R (R Z2986 u42 42) u62 62),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4084 u76 76),(R Z7431 u116 116),(R Z482 u42 42)⟩,⟨Z1308,(R Z5076 u86 86),Z1308,Z1308⟩,⟨(R u106 Z2187 106),Z5978,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3162 127),Z6819,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,(R Z4303 u86 86),(R (R Z7700 u94 94) u108 108),Z692⟩,⟨Z1427,(R Z5223 u84 84),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,(R Z6943 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R (R Z7125 u94 94) u116 116),Z141⟩,⟨Z926,Z4754,Z926,Z926⟩,⟨Z1787,(R Z5374 u86 86),Z1787,Z1787⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6480,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7257,(R u15 Z315 15)⟩,⟨(R u88 Z1216 88),(R Z4966 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u118 Z1960 118),Z5661,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u106 Z3007 106),(R Z6706 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4142,Z7577,(R u15 Z519 15)⟩,⟨Z1338,Z5110,Z1338,Z1338⟩,⟨(R Z2238 u108 108),Z6016,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),(R Z6851 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4370,(R Z7729 u94 94),(R Z721 u94 94)⟩,⟨Z1490,(R Z5256 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2520 49),Z6204,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3434,(R Z6991 u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7028 u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),Z4482,Z7775,(R u79 Z751 79)⟩,⟨(R Z1525 u62 62),(R Z5301 u84 84),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u49 Z2544 49),Z6272,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3719,(R Z7167 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z979,Z4824,Z979,Z979⟩,⟨Z1826,Z5444,Z1826,Z1826⟩,⟨(R u127 Z2852 127),(R (R Z6542 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4002,Z7295,(R u88 Z382 88)⟩,⟨Z1267,(R Z5015 u76 76),Z1267,Z1267⟩,⟨Z2095,Z5759,Z2095,Z2095⟩,⟨Z3071,(R Z6745 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z588,(R Z4222 u84 84),(R Z7639 u94 94),Z588⟩,⟨Z1389,Z5155,Z1389,Z1389⟩,⟨(R Z2317 u47 47),(R (R Z6076 u40 40) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3269 63),Z6901,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R Z7061 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4548,(R (R Z7829 u40 40) u104 104),(R u79 Z786 79)⟩,⟨(R Z1631 u24 24),(R Z5330 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z6402,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z249,Z3763,(R Z7216 u94 94),Z249⟩,⟨Z1048,(R Z4915 u76 76),Z1048,Z1048⟩,⟨Z1873,Z5533,Z1873,Z1873⟩,⟨(R u49 Z2932 49),(R Z6590 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4060 u76 76) u86 86),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z441 65)⟩,⟨Z1296,(R Z5060 u84 84),Z1296,Z1296⟩,⟨(R u106 Z2169 106),Z5886,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6776 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4272 u86 86),(R Z7682 u116 116),(R u79 Z660 79)⟩,⟨Z1406,(R (R Z5200 u84 84) u86 86),Z1406,Z1406⟩,⟨(R (R Z2373 u42 42) u62 62),Z6120,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3324,Z6922,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R Z7104 u116 116),(R u1 Z101 1)⟩,⟨Z886,Z4700,Z886,Z886⟩,⟨Z1735,(R Z5354 u86 86),Z1735,Z1735⟩,⟨Z2673,Z6448,Z2673,Z2673⟩⟩,⟨⟨Z291,Z3831,(R (R Z7243 u94 94) u108 108),Z291⟩,⟨Z1141,(R (R Z4938 u76 76) u86 86),Z1141,Z1141⟩,⟨Z1922,Z5579,Z1922,Z1922⟩,⟨(R (R Z2990 u42 42) u62 62),(R (R Z6650 u40 40) u104 104),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨Z491,(R Z4098 u76 76),(R Z7440 u94 94),Z491⟩,⟨Z1317,(R Z5080 u86 86),Z1317,Z1317⟩,⟨Z2193,(R Z5986 u94 94),Z2193,Z2193⟩,⟨(R u127 Z3166 127),(R Z6826 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z696,Z4314,(R Z7706 u94 94),Z696⟩,⟨(R Z1443 u76 76),(R Z5227 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6172,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3394,Z6972,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3656,(R (R Z7130 u40 40) u104 104),Z158⟩,⟨Z940,Z4766,Z940,Z940⟩,⟨Z1797,(R Z5382 u86 86),Z1797,Z1797⟩,⟨(R u126 (R u118 Z2796 118) 126),(R Z6496 u94 94),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R (R Z7265 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4971 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u118 Z1970 118),Z5677,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3018,Z6716,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R Z7584 u94 94),(R u79 Z551 79)⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨(R u48 Z2248 48),Z6030,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3248 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4384,Z7735,(R u15 Z727 15)⟩,⟨(R Z1494 u94 94),(R Z5263 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z6212,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z6995,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39652 ok39652)
