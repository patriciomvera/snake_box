import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s31087 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522841) (lf 972875381953134642) (lf 90117)) (node (lf 59926672416811) (lf 927841584031383568) (lf 59926672416811) (lf 59926672416811)) (node (lf 12175328519692063694914) (lf 8855392020763685584954) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 7305739392490930634764) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3260747) (lf 7969885255928744820796) (lf 9887580933094851559428)) (node (lf 3691405331) (lf 927837185984806936) (lf 3691405331) (lf 3691405331)) (node (lf 64327403610195) (lf 909804096918732812) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663541484) (lf 97861903990820) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429905047) (lf 3416479) (lf 8560280160873489334360) (lf 14429905047)) (node (lf 66524816023577) (lf 8855256896282189807644) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278219) (lf 129755190755376) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 9002812839971183280166) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 303139) (lf 1080971125838446656) (lf 303139) (lf 303139)) (node (lf 516151) (lf 8855274919476792344620) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 134153237332048) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345000124) (lf 882808885621522480) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204363) (lf 3227943) (lf 8560136028093227171896) (lf 1204363)) (node (lf 59927477723149) (lf 954876376337989648) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906463885) (lf 8855401031261475225664) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314407980) (lf 882782498147827724) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 3154255887) (lf 3359063) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 4094058533) (lf 963875879145439256) (lf 4094058533) (lf 4094058533)) (node (lf 121510599237843) (lf 105015977410596) (lf 121510599237843) (lf 121510599237843)) (node (lf 9224480056519836713138) (lf 882808885621522468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698373275) (lf 94568939094032) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 9150512887853136592924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567320846287716436) (lf 101161445752888) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445854497302812360888) (lf 1062940778772955174) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 96218610196615) (lf 113254932348944) (lf 96218610196615) (lf 96218610196615)) (node (lf 869299194305118368) (lf 8855419034664868462636) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906709733) (lf 1098999263142862940) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 1098986069003108400) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 8560181064089500958776) (lf 4765048839)) (node (lf 131403384971431) (lf 1117024657037197328) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 8855419053356566134862) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484269) (lf 9003074034455920082956) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 3162467) (lf 9003002007648207601732) (lf 1204243)) (node (lf 11363716799950966112292) (lf 1080981565829988376) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 48934106587207) (lf 129755190755364) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 1098986069003108388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8117414157133615939724) (lf 105564055535640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026781) (lf 6862972514117985091624) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810589) (lf 107758515519556) (lf 1810589) (lf 1810589)) (node (lf 16846250203) (lf 7969822195638356869162) (lf 16846250203) (lf 16846250203))) (node (node (lf 57728185999399) (lf 1080949679992307728) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369674949) (lf 7822284274044454305838) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 1098955282677268492) (lf 16040911015) (lf 16040911015)) (node (lf 17249050817) (lf 134148203872304) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2885787659) (lf 3522881) (lf 8117540271112959230008) (lf 2885787659)) (node (lf 62125695688721) (lf 1080956277062172696) (lf 62125695688721) (lf 62125695688721)) (node (lf 102157552558725185994768402) (lf 9150566962934502342742) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 101158828245028) (lf 1974385) (lf 1974385))) (node (node (lf 696345) (lf 3457393) (lf 9003056051943247773766) (lf 696345)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1098983323848310826) (lf 5973401685) (lf 5973401685)) (node (lf 16577880247) (lf 129749620490276) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269911) (lf 1080958476085461027) (lf 1269911) (lf 1269911)) (node (lf 106115557187757) (lf 6715398563727063498796) (lf 106115557187757) (lf 106115557187757)) (node (lf 17181638816) (lf 1044943972181205062) (lf 17181638816) (lf 17181638816)) (node (lf 139105067245757) (lf 846774590507466800) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 90068884532266470469812234) (lf 954857684640038928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436399685) (lf 9298276001523035996206) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803301) (lf 828739301008605196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 8560118010396182773810) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 9002956961756329164850) (lf 90119)) (node (lf 33538124898317) (lf 1116992771199516688) (lf 33538124898317) (lf 33538124898317)) (node (lf 99740291233317385788735498) (lf 7822347334334842257472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 8560117989505461846028) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605188) (lf 3440975) (lf 909830484191166524) (lf 9887652997286160605188)) (node (lf 133603213631667) (lf 1116988373152940056) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 972854491702034444) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255348851) (lf 1098976173398310948) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330573028833030774806) (lf 3539325) (lf 9003074085033454960744) (lf 10330573028833030774806)) (node (lf 136901614297257) (lf 9150422815860589019164) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825607806998102042) (lf 860288695843356722) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775325369) (lf 8117396146029278461990) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1400995) (lf 1135012667535679552) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 7896071249239915102252) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 990907373118521426) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056887) (lf 972880879511109680) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 882806687403638840) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 1117005965339246608) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611341) (lf 9298140903429819285568) (lf 15906611341) (lf 15906611341)) (node (lf 16175177963) (lf 891789697402585100) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3539287) (lf 1062957271447371844) (lf 13892706443)) (node (lf 7852154917) (lf 1135012667535654936) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206611) (lf 108858027065380) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 972880879511109668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6241361933) (lf 100066497314832) (lf 6241361933) (lf 6241361933)) (node (lf 103916399583387) (lf 9150539909450900865052) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810651) (lf 909832140706365500) (lf 1810651) (lf 1810651)) (node (lf 9445854496202495295672) (lf 9003074048749571244070) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100617059360903) (lf 131948911722512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119008) (lf 7084369475098456277038) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 1099008059235991647) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 972886377069330480) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1630343) (lf 3522871) (lf 7969903268128231079992) (lf 1630343)) (node (lf 1071961176664260750) (lf 783712100156669976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 113813011087502) (lf 9298239990318203011150) (lf 113813011087502) (lf 113813011087502)) (node (lf 7584210991) (lf 1044926379994693668) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422773267) (lf 3342691) (lf 972886377069412422) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 1117024657037197336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 860285396503117862) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982748884) (lf 990900775847247908) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 270359) (lf 131954482479128) (lf 270359) (lf 270359)) (node (lf 8389107771) (lf 7084369471799921393704) (lf 8389107771) (lf 8389107771)) (node (lf 139103053717661) (lf 990899676537126980) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 846770193803214890) (lf 2072701) (lf 2072701))) (node (node (lf 57728186064937) (lf 783718697226534928) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 9298023799943902789678) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8707610877302113878028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2105585) (lf 1044953867785797680) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597722763) (lf 3260741) (lf 8560280143281303289912) (lf 9597722763)) (node (lf 35737416605713) (lf 819749693805658136) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410953392339) (lf 9298239996915272777818) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695729) (lf 111055640854564) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910035) (lf 3252619) (lf 990907372917112912) (lf 1677910035)) (node (lf 8120639543) (lf 9297933718055750565916) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882073) (lf 105015977410608) (lf 66526426882073) (lf 66526426882073)) (node (lf 9150697582724241866934) (lf 1098993765584617508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564823) (lf 819750800632234030) (lf 1564823) (lf 1564823)) (node (lf 139100906021037) (lf 7895990184446622285868) (lf 139100906021037) (lf 139100906021037)) (node (lf 876647) (lf 972888583004946506) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 1044932977064558640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 102815948431499) (lf 1135001672419213328) (lf 102815948431499) (lf 102815948431499)) (node (lf 7047094343) (lf 8855301946572114755638) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621465828) (lf 909804095509233676) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 846774591849726002) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 8560280139982768406578) (lf 1138821)) (node (lf 26941055082509) (lf 1135009369000722448) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772377291) (lf 9150512907644345892928) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 7305757406889440149516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 3211601) (lf 1062952873400860732) (lf 95118293049477)) (node (lf 1089973376620322978) (lf 981884780365135896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241853525) (lf 1098983321835044876) (lf 6241853525) (lf 6241853525)) (node (lf 16846332147) (lf 909828284765110308) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959644179) (lf 3441023) (lf 3959644179) (lf 3959644179)) (node (lf 136352328261814) (lf 7896071240443822080028) (lf 136352328261814) (lf 136352328261814)) (node (lf 990912328639266970) (lf 990896933328093234) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 136905641238745) (lf 7969876236634862157862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1368103) (lf 1135039055815114787) (lf 1368103) (lf 1368103)) (node (lf 96716463925156082222497824) (lf 8855364991469339918380) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258181) (lf 990910678095855704) (lf 7047258181) (lf 7047258181)) (node (lf 974959) (lf 1098981670956531760) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 8560172056890246201400) (lf 4630618117)) (node (lf 1062952877763674252) (lf 1117009263874179088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129757137682572) (lf 7896161339924160348238) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104396091621) (lf 990868890010124300) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837190347636870) (lf 3539291) (lf 8560235113882099269700) (lf 927837190347636870)) (node (lf 7852236857) (lf 1080977167783411736) (lf 7852236857) (lf 7852236857)) (node (lf 134704738771141) (lf 115461539381284) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028083) (lf 1098981670956531748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506572230797) (lf 131952334995472) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109979) (lf 9150566931048665137180) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766869) (lf 1044940129527726140) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 891806189405732906) (lf 8389615675) (lf 8389615675))) (node (node (lf 8486322021408760414342) (lf 774704900767711248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 8855256906177794457646) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 846753699786424332) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 1098987168514752560) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 990893079265935416) (lf 13356032135)) (node (lf 35737416622125) (lf 954848888546885656) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583965263) (lf 9150548947436481200212) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 882798990016725028) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 3342697) (lf 8117540278809540624454) (lf 12013756563)) (node (lf 101717107957911) (lf 6862945485923151052828) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1098969576328650790) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 111056043720740) (lf 8121147479) (lf 8121147479))) (node (node (lf 221199) (lf 783715955829489692) (lf 221199) (lf 221199)) (node (lf 8389140541) (lf 9150449844055423057960) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 1062957271447494724) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 8707746001783609655338) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 128105521160359) (lf 1080956277062172688) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821735768159698950) (lf 8043735274921919152174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 7231889365801174908940) (lf 8121098345) (lf 8121098345)) (node (lf 3187075) (lf 1062970465587003440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3211591) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 62126769446953) (lf 954857684640038936) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361377491) (lf 765688908842614796) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 120952453464100) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691175955) (lf 3449251) (lf 1062977062656868432) (lf 3691175955)) (node (lf 4362543145) (lf 7600842270470639566876) (lf 4362543145) (lf 4362543145)) (node (lf 8120901657) (lf 111063492804656) (lf 8120901657) (lf 8120901657)) (node (lf 66528305946681) (lf 1044956066809085988) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214830097) (lf 1116988373152940067) (lf 2214830097) (lf 2214830097)) (node (lf 864795044787617948) (lf 7084369473998944649260) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892581) (lf 1098989372571549770) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 882806686598234160) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8633913991695816810658) (lf 927837185984806928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7047159877) (lf 8855392018564662329398) (lf 7047159877) (lf 7047159877)) (node (lf 1117024664621465768) (lf 1044912086343614476) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522833) (lf 882803388868755506) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 7231970454783723536440) (lf 1138823)) (node (lf 59926672416781) (lf 981890277923356688) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906463941) (lf 8855392024062220468288) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930605) (lf 8560136003903971360780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 3227987) (lf 8707908141265799938108) (lf 774704907278172292)) (node (lf 4094107699) (lf 954865381221548056) (lf 4094107699) (lf 4094107699)) (node (lf 64327672045637) (lf 12818186276) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 990893079265738788) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550643867) (lf 2349006864) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 7822347314543632957468) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 882810542673657912) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 891803991053746214) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88859811120685952419553314) (lf 95660598820880) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 96718788228421268019740704) (lf 9150539918246993887276) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693605) (lf 1098997069152944216) (lf 7315693605) (lf 7315693605)) (node (lf 2105591) (lf 972885277557686320) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1155205) (lf 3211569) (lf 891813886658396216) (lf 1155205)) (node (lf 91277957943850287122169870) (lf 1117010363385823248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 8043744299713359953998) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091565) (lf 8560262104693537964044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389090457605750796) (lf 3277149) (lf 8560262135479863541828) (lf 10035389090457605750796)) (node (lf 499749) (lf 1080980466318344216) (lf 499749) (lf 499749)) (node (lf 1098997070630109380) (lf 120959097602084) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104933028053) (lf 972885277557686308) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719730829) (lf 94568939094040) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150619963546) (lf 7084324435803647606824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810645) (lf 891820484734795844) (lf 1810645) (lf 1810645)) (node (lf 16980599003) (lf 7453286339975785627690) (lf 16980599003) (lf 16980599003))) (node (node (lf 31338833174565) (lf 864776894657298448) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 7822257252446690033710) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 972854491231846412) (lf 16577798375) (lf 16577798375)) (node (lf 8657969217) (lf 118753162035248) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11275387012) (lf 3408193) (lf 7969939296925250109496) (lf 11275387012)) (node (lf 26941189333009) (lf 774711497837576216) (lf 26941189333009) (lf 26941189333009)) (node (lf 1513271052884099088) (lf 9150666041026793046100) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911055) (lf 1044928579017981988) (lf 16040911055) (lf 16040911055))) (node (node (lf 204819) (lf 3342701) (lf 8560280150977884684358) (lf 204819)) (node (lf 9076653869361651925158) (lf 6862963500321660567580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 882810541734133802) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130791) (lf 115454224498724) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 783720904101576748) (lf 1319067) (lf 1319067)) (node (lf 4094009373) (lf 9298113868637915480104) (lf 4094009373) (lf 4094009373)) (node (lf 17181671640) (lf 108858027147334) (lf 17181671640) (lf 17181671640)) (node (lf 114852675792889672121417788) (lf 1044928579018293290) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1400875) (lf 819749693805658128) (lf 1400875) (lf 1400875)) (node (lf 963883583311200390) (lf 8855401021365870575662) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 8560054939110678544396) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3285391) (lf 1099008059235991600) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624500363) (lf 3424585) (lf 8560172059089269456956) (lf 13624500363)) (node (lf 91882494582086001678942224) (lf 1135001672419213336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8929188018558074372242) (lf 846753702135431180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 828760191729549348) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282159251) (lf 3187075) (lf 8707836095766389784658) (lf 12282159251)) (node (lf 8120639529) (lf 9150368772665060474908) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 118760074313776) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 1099005860212703268) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4362346513) (lf 864791194952532022) (lf 4362346513) (lf 4362346513)) (node (lf 1135011022429847708) (lf 8855256905078282829868) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876131) (lf 118753631862864) (lf 1876131) (lf 1876131)) (node (lf 139104664395965) (lf 990893079265738800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1417261) (lf 1080959575597105168) (lf 1417261) (lf 1417261)) (node (lf 1477237858288402500) (lf 7822284280641524072506) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 7315742795) (lf 8707664920497642422284) (lf 7315742795) (lf 7315742795)) (node (lf 3408153) (lf 9002893911361545863218) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 1044932977064804402) (lf 155653)) (node (lf 33538124898341) (lf 954863182198259728) (lf 33538124898341) (lf 33538124898341)) (node (lf 12175256455500754599946) (lf 9298113878533520130106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 828739302619283468) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652990688889487364) (lf 3293515) (lf 8560181066288524214332) (lf 9887652990688889487364)) (node (lf 3959840787) (lf 954858784151683096) (lf 3959840787) (lf 3959840787)) (node (lf 5973385299) (lf 76972189941772) (lf 5973385299) (lf 5973385299)) (node (lf 140753663541480) (lf 972875381952888868) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 963870385950048390) (lf 3441021) (lf 9003002018643323879512) (lf 963870385950048390)) (node (lf 66524279021593) (lf 7084387479601361141788) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357961290) (lf 129749620613168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554745) (lf 7231952430489609371686) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 319523) (lf 1116998271643877440) (lf 319523) (lf 319523)) (node (lf 516143) (lf 9297996777246626889772) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 134148203995216) (lf 1990891) (lf 1990891)) (node (lf 9445872513899808129212) (lf 891816085010481200) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3424553) (lf 8707709980683172020280) (lf 1597579)) (node (lf 103915460059277) (lf 963883575726948368) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906611397) (lf 9150548936441364922432) (lf 15906611397) (lf 15906611397)) (node (lf 13429788191944845590572) (lf 7969876222341210996748) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301739535) (lf 3424599) (lf 9002902928456405270596) (lf 5301739535)) (node (lf 499763) (lf 981890277923356696) (lf 499763) (lf 499763)) (node (lf 119311307530437) (lf 107764957872164) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 891816085010481188) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 107213926793232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 9298086840443081441308) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567303803656110108) (lf 1098983324787834936) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9445854497302812229816) (lf 1098969576328790054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 127005338443943) (lf 116553869885456) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 9150666019036560490540) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1062977062656868447) (lf 16443580645) (lf 16443580645)) (node (lf 2056383) (lf 909835981346619440) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1171591) (lf 3408183) (lf 8707755016679445807160) (lf 1171591)) (node (lf 131403384971407) (lf 1135039055815114768) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 9150566958536455831630) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 91262686642212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 188435) (lf 3228003) (lf 8707908145663846449220) (lf 188435)) (node (lf 1499191) (lf 1117010363385823256) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 129749620613156) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982863572) (lf 909835981346619428) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 990895282651873420) (lf 107215269134360) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311931) (lf 7084333443002902364200) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 945863686705791044) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 8560118005998136262698) (lf 16846250171) (lf 16846250171))) (node (node (lf 31339370061861) (lf 1116978477548142608) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295801989) (lf 7896071250339426730030) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 6936723446222775697420) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 990907372917112880) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033271307) (lf 3547567) (lf 8560262128882793775160) (lf 5033271307)) (node (lf 35737416605737) (lf 1116985074618007576) (lf 35737416605737) (lf 35737416605737)) (node (lf 102158438002440724053245970) (lf 9298140915524447191126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946225) (lf 103358119936036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 696349) (lf 3482023) (lf 9003074066341757288518) (lf 696349)) (node (lf 4362543159) (lf 8043555121041219354652) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882133) (lf 105015306240048) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 134148203872292) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269903) (lf 1080958479508570156) (lf 1269903) (lf 1269903)) (node (lf 106115557187741) (lf 6862972516317008347180) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 1098987168514957382) (lf 843877) (lf 843877)) (node (lf 139105067180253) (lf 882803388063301680) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102816082665643) (lf 963864884028997648) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973270597) (lf 7822284278442500816950) (lf 5973270597) (lf 5973270597)) (node (lf 132506789388457) (lf 846753699786522636) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244301) (lf 8707691962986127622194) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 8560262125584258891826) (lf 155659)) (node (lf 59927477723179) (lf 1135007169977434128) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698537163) (lf 7896134310629814681664) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 8707691942095406694412) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049483) (lf 3457359) (lf 972880879511273532) (lf 95118293049483)) (node (lf 133602945163411) (lf 1135002771930857496) (lf 133602945163411) (lf 133602945163411)) (node (lf 5704933445) (lf 990868890211549196) (lf 5704933445) (lf 5704933445)) (node (lf 7852679251) (lf 846777889042399268) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 136902151184553) (lf 9297996768450533867548) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439179) (lf 860290894866645042) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 8560118003799113007142) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1466531) (lf 963883580894396494) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 8855301941074556616748) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1044950569250971730) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 990895278289027120) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1089541) (lf 3195179) (lf 7748515317645549535288) (lf 1089541)) (node (lf 103365704237196) (lf 1135020364117164048) (lf 103365704237196) (lf 103365704237196)) (node (lf 129757137682628) (lf 9150666030031676768320) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507057873069) (lf 7969885229540465754124) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 3277145) (lf 1098986069003206724) (lf 11745222791)) (node (lf 958515) (lf 954876376337989656) (lf 958515) (lf 958515)) (node (lf 134704470319301) (lf 111063492804644) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389599349) (lf 990895278289027108) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241624093) (lf 105564055535632) (lf 6241624093) (lf 6241624093)) (node (lf 138001394393259) (lf 9298113862040845713436) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 105015977574460) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 801734195516145706) (lf 2056315) (lf 2056315))) (node (node (lf 6715398561535624495238) (lf 136347495104528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 7600878309163263246382) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 765688905285795852) (lf 16443547845) (lf 16443547845)) (node (lf 1153058960071049406) (lf 990900775847247920) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9002920936257845018680) (lf 11208351879)) (node (lf 1071961176664227982) (lf 819740897712504856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855776895118) (lf 9298276019115222040654) (lf 130855776895118) (lf 130855776895118)) (node (lf 7449731119) (lf 93461709930532) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 3211625) (lf 1044943972181082182) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1135039055815114776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 882796792805621798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1044943972181000228) (lf 2023543) (lf 2023543))) (node (node (lf 270351) (lf 774708756574732316) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 7600923341861002149928) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353181) (lf 1044942878508122180) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 8560136020396645777450) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10920940896786848227366) (lf 864783491727163408) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5839118407) (lf 7822347324439237607470) (lf 5839118407) (lf 5839118407)) (node (lf 1908841) (lf 765688905688498188) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 1062968266563715120) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10403029131) (lf 3293509) (lf 8707854095871248138296) (lf 10403029131)) (node (lf 62126769446957) (lf 837764092583575576) (lf 62126769446957) (lf 62126769446957)) (node (lf 133605092925651) (lf 9298276037806919712880) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926084186161) (lf 5369102372) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1677910023) (lf 3375481) (lf 1098993765584617552) (lf 1677910023)) (node (lf 35737953558553) (lf 6715398554930970476572) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 107764957872176) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 1044953867785797668) (lf 2039929) (lf 2039929))) (node (node (lf 1564815) (lf 864786796906020910) (lf 1564815) (lf 1564815)) (node (lf 106115557073053) (lf 8855220876281263800364) (lf 106115557073053) (lf 106115557073053)) (node (lf 942187) (lf 972888576562495562) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 1062947375842476080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 129205167038635) (lf 819750793317302288) (lf 129205167038635) (lf 129205167038635)) (node (lf 7047159879) (lf 9150449851752004452406) (lf 7047159879) (lf 7047159879)) (node (lf 9150666052579048063144) (lf 76971183046668) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440913) (lf 8560136024794692288562) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 8707908135768241799218) (lf 1204357)) (node (lf 59926672416805) (lf 927847081589604368) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698504331) (lf 9298086860234290741312) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 7453331359479384997900) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 3260753) (lf 1098981670956695612) (lf 10537246853)) (node (lf 1089971177395601554) (lf 1080963973643681816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610181) (lf 1098955282677751820) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 101160438923300) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107389979) (lf 3473791) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475176) (lf 8855301932278463594524) (lf 136351858475176) (lf 136351858475176)) (node (lf 1126020867820241050) (lf 1044940128856637490) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905641238713) (lf 8560172046994641551398) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 85763786211344) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788228421268288241712) (lf 9150512896649229615148) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258149) (lf 990910671653404760) (lf 7047258149) (lf 7047258149)) (node (lf 974943) (lf 891820483057057840) (lf 974943) (lf 974943)))) (node (node (node (lf 303109) (lf 3408175) (lf 8707746009480191049784) (lf 303109)) (node (lf 129754989961356) (lf 1135023662652096528) (lf 129754989961356) (lf 129754989961356)) (node (lf 1062970471896088716) (lf 8043735292514105196622) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177957) (lf 1044912086343876620) (lf 16175177957) (lf 16175177957))) (node (node (lf 44533509398541) (lf 3178845) (lf 8707809066472044118084) (lf 44533509398541)) (node (lf 466981) (lf 1135020364117164056) (lf 466981) (lf 466981)) (node (lf 134705007206597) (lf 115455096930340) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 891820483057057828) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121508719730843) (lf 131954482479120) (lf 121508719730843) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 9150666010240467468316) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 1062954528037240892) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 93463857463338) (lf 8255135803) (lf 8255135803))) (node (node (lf 8486322024707295297670) (lf 783712100156669968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 9150404811357684154414) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 882782497342259212) (lf 7047274535) (lf 7047274535)) (node (lf 8658067521) (lf 111056043720752) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11275387012) (lf 3506491) (lf 1044936275599687736) (lf 11275387012)) (node (lf 26941189365777) (lf 981870486713761816) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436465169) (lf 8855419056655101018196) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 891806189405683748) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 3178861) (lf 8560262136579375169606) (lf 14161240211)) (node (lf 135802102669491) (lf 8855193845887406506012) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 1098983323579875366) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 1044946171204288548) (lf 8121147447) (lf 8121147447))) (node (node (lf 188431) (lf 783712101566103580) (lf 188431) (lf 188431)) (node (lf 35738221912093) (lf 9298023796645367906344) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248788697) (lf 1098986074036666436) (lf 17248788697) (lf 17248788697)) (node (lf 68726792364093) (lf 891806190077001770) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15637749927) (lf 1116985074618007568) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 8855392014166615818286) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 7305676342096147333132) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195139) (lf 1098999263142838320) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3227975) (lf 7305793462074738245692) (lf 13624270987)) (node (lf 62125695639569) (lf 963864884028997656) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410953375891) (lf 105012756086796) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991998988336) (lf 127550328537124) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3691175943) (lf 3473785) (lf 1099005860212703312) (lf 3691175943)) (node (lf 4362543129) (lf 7822203199355556839452) (lf 4362543129) (lf 4362543129)) (node (lf 12691900403601495457816) (lf 111057050353712) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 113643749955258445950943320) (lf 1062970465587003428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4362346525) (lf 1116988376039227438) (lf 4362346525) (lf 4362346525)) (node (lf 1135012671898730668) (lf 7600878308063751618604) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925349) (lf 1098989367538212938) (lf 1925349) (lf 1925349)) (node (lf 141304224522429) (lf 891813885987192880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8633859947400709554314) (lf 954858784151683088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047159889) (lf 8855401025763917086774) (lf 7047159889) (lf 7047159889)) (node (lf 1117024664621449384) (lf 1062926485121531916) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293461) (lf 7969876243231931924530) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 7305757431078695960632) (lf 1204359)) (node (lf 33538124849165) (lf 1080969471201902608) (lf 33538124849165) (lf 33538124849165)) (node (lf 13624713357) (lf 9150539929242110165056) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 8707709956493916209164) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3277139) (lf 9003056046445689634876) (lf 1171471)) (node (lf 3825623077) (lf 1080966172666970136) (lf 3825623077) (lf 3825623077)) (node (lf 6241820741) (lf 105015306240036) (lf 6241820741) (lf 6241820741)) (node (lf 16846315731) (lf 1044936275599491108) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 10938941456) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 7896134290838605381660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 891817741928415288) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956054201) (lf 9002920926362240368678) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88859811084653856798556166) (lf 100059182202896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557171361) (lf 9298113870836938735660) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 1098997064119607384) (lf 7852564549) (lf 7852564549)) (node (lf 2105583) (lf 990899676335603760) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1613957) (lf 3244337) (lf 7748524324844804292664) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 1135024762163740688) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 8855401038958056620110) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 8707836057283482812428) (lf 16175177901) (lf 16175177901))) (node (node (lf 82209907429036952849072140) (lf 3293533) (lf 8707836088069808390212) (lf 82209907429036952849072140)) (node (lf 7852236837) (lf 1117009263874179096) (lf 7852236837) (lf 7852236837)) (node (lf 1098999269653364932) (lf 120952655151140) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 990899676335603748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 846764701413228684) (lf 107213926793240) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9224227823600260169882) (lf 8855211866882985787432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 909834889686761540) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 6936804527508742930474) (lf 16980598971) (lf 16980598971))) (node (node (lf 57727112241189) (lf 954848888546885648) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 990868890009763852) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 120952453726256) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1376390) (lf 3440961) (lf 8117513249515194957880) (lf 1376390)) (node (lf 62125695688745) (lf 819747494782369816) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 9298239993616737894484) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1062942977795899428) (lf 16040911023) (lf 16040911023))) (node (node (lf 237593) (lf 3285391) (lf 8707854103567829532742) (lf 237593)) (node (lf 9076653869361651925142) (lf 7084324429206577840156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270018969750) (lf 93464864358442) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130775) (lf 118753162035236) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319063) (lf 878297596391964716) (lf 1319063) (lf 1319063)) (node (lf 8389107757) (lf 9150666016837537234984) (lf 8389107757) (lf 8389107757)) (node (lf 14765719712) (lf 945864779774967878) (lf 14765719712) (lf 14765719712)) (node (lf 114852675792886373586534460) (lf 1062942977796210730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32438747504683) (lf 837764092583575568) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035941177349128326) (lf 9150548926545760272430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 8707628891700623392780) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293443) (lf 6936804531906789441586) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155085) (lf 3457353) (lf 8707746011679214305340) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 819750793317302296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8929206032956583854226) (lf 882810539720867852) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 846774590507466788) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 3219847) (lf 9002984000946279481426) (lf 14429642899)) (node (lf 8120639513) (lf 9297942725255005323292) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 118753631862832) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445145505848) (lf 1099008059235991588) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12953329821) (lf 1080969471201902627) (lf 12953329821) (lf 12953329821)) (node (lf 1135012671898615964) (lf 9150404810258172526636) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1925351) (lf 120952655151184) (lf 1925351) (lf 1925351)) (node (lf 139104127525053) (lf 1044936275599491120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 26941055131685) (lf 1116988373152940048) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9150449853951027707962) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 9002812825677532119052) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 8560181060790966075442) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 1062947375842721842) (lf 286725)) (node (lf 24741897609229) (lf 963870381587218448) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328513094792527882) (lf 8043744288718243676218) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 7969822179145682452492) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997286160605194) (lf 3342667) (lf 8707755018878469062716) (lf 9887652997286160605194)) (node (lf 7718002739) (lf 963865983540641816) (lf 7718002739) (lf 7718002739)) (node (lf 64327672045651) (lf 945832893937762316) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663525096) (lf 1044932977064558628) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5972893719) (lf 3473789) (lf 8707908158857985982556) (lf 5972893719)) (node (lf 106115288719529) (lf 7822257242551085383708) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 134153237332016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456473) (lf 828753596270444582) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 352291) (lf 1116999922857476160) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 7600923344060025405484) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 972892981051457618) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 103359462211632) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3457321) (lf 9002857885863061717048) (lf 1335443)) (node (lf 130304812884139) (lf 981897974504865808) (lf 130304812884139) (lf 130304812884139)) (node (lf 14832672909) (lf 9298122889031309770816) (lf 14832672909) (lf 14832672909)) (node (lf 13429788193594314358828) (lf 8560172032700990390284) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301985295) (lf 3473751) (lf 972885277557784644) (lf 5301985295)) (node (lf 7852236851) (lf 1080969471201902616) (lf 7852236851) (lf 7852236851)) (node (lf 134704738771155) (lf 107758515421220) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867123) (lf 909830483788398628) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1286173) (lf 95668450738192) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 8043735265026314502172) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287667228) (lf 1098979471933562936) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 9187586568371679461560) (lf 8707908129171172032550) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 100616656707719) (lf 117653515730960) (lf 100616656707719) (lf 100616656707719)) (node (lf 9445602264933595545760) (lf 9298239971626505338924) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241477) (lf 1099005865245966440) (lf 15638241477) (lf 15638241477)) (node (lf 2023663) (lf 108857020432432) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1237127) (lf 3424567) (lf 9002902921859335503928) (lf 1237127)) (node (lf 855780147877691534) (lf 1135043453861691408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532717199) (lf 9298140911126400680014) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 828753594659684388) (lf 1957999) (lf 1957999))) (node (node (lf 417811) (lf 3260771) (lf 9003056050843736145988) (lf 417811)) (node (lf 31339772796967) (lf 1080983764853276696) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 134153237332004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1117027414004498644) (lf 108857020432420) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 990895282853224588) (lf 113260637044760) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4094124077) (lf 7822203205952626606120) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 945863680263340100) (lf 16980353237) (lf 16980353237)) (node (lf 16846119099) (lf 7231970447087142141994) (lf 16846119099) (lf 16846119099))) (node (node (lf 57727649128485) (lf 1134992876326060048) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369543813) (lf 8855301942174068244526) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 747674509326467084) (lf 16577781927) (lf 16577781927)) (node (lf 2105593) (lf 1098993765584617520) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033385995) (lf 3178821) (lf 8707836081472738623544) (lf 5033385995)) (node (lf 26941055115281) (lf 1134999473395925016) (lf 26941055115281) (lf 26941055115281)) (node (lf 102158438020455122562727954) (lf 9298239994716249522262) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856913457) (lf 107756703318052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981046451145162756) (lf 3506545) (lf 1098989367538090058) (lf 10182981046451145162756)) (node (lf 3825655849) (lf 8855211860285916020764) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 105015708942384) (lf 8120901719) (lf 8120901719)) (node (lf 16577781943) (lf 972892974139195428) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564827) (lf 1080958476085649452) (lf 1564827) (lf 1564827)) (node (lf 139101174472891) (lf 7084333445201925619756) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 111057050402890) (lf 876645) (lf 876645)) (node (lf 139105067180221) (lf 97861903990832) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 96218878664843) (lf 1080958476085461008) (lf 96218878664843) (lf 96218878664843)) (node (lf 7047012421) (lf 7896071254737473241142) (lf 7047012421) (lf 7047012421)) (node (lf 136904835899561) (lf 882782497342357516) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293453) (lf 9002839868166017318962) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 8707836078174203740210) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1080966172666970128) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 8043708263219759530048) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 9002839847275296391180) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 3490127) (lf 990895278289190972) (lf 10537246859)) (node (lf 133603213598867) (lf 864791188308672536) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433491) (lf 1044912086343999500) (lf 7852433491) (lf 7852433491)) (node (lf 7718199347) (lf 882806686598234148) (lf 7718199347) (lf 7718199347))) (node (node (lf 3959660571) (lf 3383707) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897448) (lf 7600923335263932383260) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139091) (lf 882810542271004722) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283609) (lf 846767994779959334) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3020234789) (lf 981901277938794580) (lf 3020234789) (lf 3020234789)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1098993770618060882) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 1044938474622779440) (lf 1007735) (lf 1007735)))) (node (node (node (lf 106501) (lf 3309867) (lf 7969876246530466807864) (lf 106501)) (node (lf 129754989961386) (lf 981901273039798288) (lf 129754989961386) (lf 129754989961386)) (node (lf 120959836651660) (lf 9298239982621621616704) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980484331) (lf 8560181039900245147660) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3473755) (lf 7969939303522319876164) (lf 13892706439)) (node (lf 4094107685) (lf 963883575726948376) (lf 4094107685) (lf 4094107685)) (node (lf 121510599237829) (lf 12818448420) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121131093) (lf 1044938474622779428) (lf 8121131093) (lf 8121131093))) (node (node (lf 85837127663781805736280076) (lf 107215269134352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 8043744272225569259548) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 103360469008444) (lf 14832853149) (lf 14832853149)) (node (lf 8389615731) (lf 828755793683021866) (lf 8389615731) (lf 8389615731))) (node (node (lf 8486322024707362447522) (lf 138546786795536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 7822239238048180518958) (lf 581699) (lf 581699)) (node (lf 1099008067021611204) (lf 76969035464716) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105473) (lf 1044943972181000240) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 945857082321141816) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 837755296490422296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855776862350) (lf 8043744303011894837332) (lf 130855776862350) (lf 130855776862350)) (node (lf 16175194347) (lf 828755793682972708) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3228009) (lf 1062958370958999622) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1135043453861691416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 91265841102886) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 1062958370958917668) (lf 8121147507) (lf 8121147507))) (node (node (lf 778273) (lf 878296495806578716) (lf 778273) (lf 778273)) (node (lf 4362575917) (lf 7822284270745919422504) (lf 4362575917) (lf 4362575917)) (node (lf 778331) (lf 1044942872669577284) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 8707709972986590625834) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10920940896786848227364) (lf 927833887449874448) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6912860231) (lf 9150512897748741242926) (lf 6912860231) (lf 6912860231)) (node (lf 8121032807) (lf 6789167508031340363788) (lf 8121032807) (lf 8121032807)) (node (lf 2105537) (lf 1098997064119550000) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11476770955) (lf 3342661) (lf 9003002001051137835064) (lf 11476770955)) (node (lf 62125695672337) (lf 864785690750451736) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211795902611) (lf 105012755988492) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722499121) (lf 115454224236580) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691192343) (lf 3408249) (lf 1044953867785797712) (lf 3691192343)) (node (lf 66524816023607) (lf 6862972507520915324956) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 107758515421232) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 1062968266563715108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 855771900466610318) (lf 878307492130979886) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 139101174472877) (lf 9150368781461153497132) (lf 139101174472877) (lf 139101174472877)) (node (lf 876611) (lf 990902975072010314) (lf 876611) (lf 876611)) (node (lf 141304224719037) (lf 1098976173398310960) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 102816082649227) (lf 837765192095219728) (lf 102816082649227) (lf 102816082649227)) (node (lf 5973352517) (lf 9298023804341949300790) (lf 5973352517) (lf 5973352517)) (node (lf 1080992019110461608) (lf 972854491231944716) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457297) (lf 9002857882564526833714) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 9003056040948131495986) (lf 1335429)) (node (lf 33538393350157) (lf 954868679756480528) (lf 33538393350157) (lf 33538393350157)) (node (lf 8634058124478159274122) (lf 7896161332227578953792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 846753701128798220) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11610988677) (lf 3162451) (lf 8560262131081817030716) (lf 11610988677)) (node (lf 1089973376418857106) (lf 1116992771199516696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385285) (lf 105014500835364) (lf 5973385285) (lf 5973385285)) (node (lf 16443662515) (lf 945857082320945188) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361555) (lf 3506559) (lf 10537361555) (lf 10537361555)) (node (lf 136352328261800) (lf 9150449837458353291292) (lf 136352328261800) (lf 136352328261800)) (node (lf 1126020867820175514) (lf 1062954527366152242) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 136905641107641) (lf 8707745999584586399782) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 56628003266567) (lf 92361661284368) (lf 56628003266567) (lf 56628003266567)) (node (lf 96718788228421268288241696) (lf 8043735273822407524396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1044953867785855064) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 107757508788272) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 565253) (lf 3457327) (lf 9002893914660080746552) (lf 565253)) (node (lf 1433647) (lf 981902372551442448) (lf 1433647) (lf 1433647)) (node (lf 129757137633420) (lf 8855392031758801862734) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507057823917) (lf 1062926485121794060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035244966473436872716) (lf 3195229) (lf 9002956971651933814852) (lf 10035244966473436872716)) (node (lf 7852204069) (lf 963886874261880856) (lf 7852204069) (lf 7852204069)) (node (lf 990910679573217476) (lf 118760074313764) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139104664576213) (lf 107757508788260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914654638221) (lf 136350381572112) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 9298239962830412316700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1098983325056270396) (lf 14832853149) (lf 14832853149)) (node (lf 16980599027) (lf 972870983906361386) (lf 16980599027) (lf 16980599027))) (node (node (lf 1384489) (lf 819740897712504848) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 9297978763947629002798) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 891789696731217932) (lf 6912794663) (lf 6912794663)) (node (lf 8658034801) (lf 972888576092618800) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1097860) (lf 3350935) (lf 1062950674377605176) (lf 1097860)) (node (lf 62125695688749) (lf 1080949679992307736) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 9150566961834990714964) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 93463857414180) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 3244397) (lf 8707836089169320017990) (lf 14161436819)) (node (lf 135801968418983) (lf 6420241642551826022428) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068102) (lf 105014769352746) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986667575) (lf 1062960569982205988) (lf 7986667575) (lf 7986667575))) (node (node (lf 778263) (lf 878297595318222876) (lf 778263) (lf 778263)) (node (lf 68723839311917) (lf 8855364989270316662824) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832836769) (lf 1098986069003329604) (lf 14832836769) (lf 14832836769)) (node (lf 114852675792889672658419772) (lf 8707755008982864412714) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15637881001) (lf 1134999473395925008) (lf 15637881001) (lf 15637881001)) (node (lf 127007486173319) (lf 9150539919346505515054) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584161833) (lf 765688907835981836) (lf 7584161833) (lf 7584161833)) (node (lf 3219847) (lf 1062977062656868400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476885643) (lf 3342663) (lf 882808886426894396) (lf 11476885643)) (node (lf 62126769446929) (lf 1080958476085461016) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056162730178) (lf 860285394758287372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991730552880) (lf 129749620228132) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5838659591) (lf 3506553) (lf 1099008059235991632) (lf 5838659591)) (node (lf 8120705081) (lf 7895990175650529263644) (lf 8120705081) (lf 8120705081)) (node (lf 14564384981) (lf 6375997488) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950943288) (lf 1098999263142838308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214797329) (lf 1116988373153112110) (lf 2214797329) (lf 2214797329)) (node (lf 1135012671898730652) (lf 7822239236948668891180) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 115455096930384) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 101160438923312) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8633913990596238000266) (lf 963865983540641808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1477237858288320580) (lf 9150666024534118629430) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1925227) (lf 1098955282677366796) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 8560172053591711318066) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 846777890384609336) (lf 1335431)) (node (lf 59927477723173) (lf 1116998268757737488) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611403) (lf 9298113881832055013440) (lf 15906611403) (lf 15906611403)) (node (lf 110016824881924623630630956) (lf 9002857861673805905932) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973579) (lf 3293523) (lf 891820483728162884) (lf 1140973579)) (node (lf 466995) (lf 927847081589604376) (lf 466995) (lf 466995)) (node (lf 7852499029) (lf 105015708942372) (lf 7852499029) (lf 7852499029)) (node (lf 16846315699) (lf 1062950674377408548) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 4496490512) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 891813887665029176) (lf 68725718605853) (lf 68725718605853)) (node (lf 136904835801273) (lf 972868784883367974) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811120682653817520134) (lf 102258473893904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 8855401020266358947884) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 1044956066809110620) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 1044942872669356080) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 7969885253729721565240) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 1117012562409111568) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 9150548944137946316878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 8707908114877520871436) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035389090458612408334) (lf 3318163) (lf 9002983993249698086980) (lf 10035389090458612408334)) (node (lf 958525) (lf 1135023662652096536) (lf 958525) (lf 958525)) (node (lf 1098999269854716100) (lf 127556167467044) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104664461525) (lf 1044942872669356068) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990879889489084556) (lf 95668450738200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548349) (lf 9150359772062875484200) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 909834883244310596) (lf 14832803997) (lf 14832803997)) (node (lf 16846315739) (lf 7231952432688632627242) (lf 16846315739) (lf 16846315739))) (node (node (lf 31339370061863) (lf 963856087935844368) (lf 31339370061863) (lf 31339370061863)) (node (lf 6778691653) (lf 9150422825756193669166) (lf 6778691653) (lf 6778691653)) (node (lf 15638257831) (lf 1044912086343516172) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 127550328799280) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1376388) (lf 3473729) (lf 8560235107285029503032) (lf 1376388)) (node (lf 35737416622097) (lf 864783491727163416) (lf 35737416622097) (lf 35737416622097)) (node (lf 50033618231379) (lf 9298276022413756923988) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 1098971775351734308) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704491033) (lf 3375473) (lf 9003002008747719229510) (lf 5704491033)) (node (lf 9076653869361651826838) (lf 7600833263271384809500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 972882534281707562) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130743) (lf 120952453726244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319055) (lf 864785697394393132) (lf 1319055) (lf 1319055)) (node (lf 8389107741) (lf 9298239969427482083368) (lf 8389107741) (lf 8389107741)) (node (lf 140752254075040) (lf 972886377539240006) (lf 140752254075040) (lf 140752254075040)) (node (lf 139105067245805) (lf 8707908131370195288106) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 90067113590792198824411146) (lf 864785690750451728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035945575395639430) (lf 9150666020136072118318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 9002776796880513089548) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 828760193340211250) (lf 3318163) (lf 3318163)))) (node (node (node (lf 24740152582149) (lf 3162443) (lf 9002893916859104002108) (lf 24740152582149)) (node (lf 1466419) (lf 837765192095219736) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 882782499154460684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 882803388063301668) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159239) (lf 3375485) (lf 8560280157574954451026) (lf 12282159239)) (node (lf 35737953443865) (lf 7084369465202851627036) (lf 35737953443865) (lf 35737953443865)) (node (lf 136354006221012) (lf 120952655151152) (lf 136354006221012) (lf 136354006221012)) (node (lf 113643749955257345633878072) (lf 828753594659766310) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319069) (lf 1080969474624847936) (lf 1319069) (lf 1319069)) (node (lf 532543) (lf 9297978762848117375020) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 127550328922192) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 1062950674377408560) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33538393350187) (lf 1135002771930857488) (lf 33538393350187) (lf 33538393350187)) (node (lf 58829979639883) (lf 9298023806540972556346) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 6936804511016068513804) (lf 7181262891) (lf 7181262891)) (node (lf 3473689) (lf 9002902918560800620594) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 1098976173398556722) (lf 548869)) (node (lf 59926403964965) (lf 1080963973643681808) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175328519691862294538) (lf 9298239979323086733370) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 8117396131735627300876) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 3359055) (lf 9002902924058358759484) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 1080959575597105176) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820755) (lf 972882532268441612) (lf 6241820755) (lf 6241820755)) (node (lf 1990771) (lf 1062947375842476068) (lf 1990771) (lf 1990771))) (node (node (lf 5973155865) (lf 3506557) (lf 9003056064037875679324) (lf 5973155865)) (node (lf 136902151184567) (lf 8855274910680699322396) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 134148203995184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 7969822193439333613606) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368227) (lf 1135012667535654947) (lf 1368227) (lf 1368227)) (node (lf 1564859) (lf 7822284272944942678060) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 972892974609006674) (lf 1990819) (lf 1990819)) (node (lf 9445872510601273245884) (lf 945859281344233520) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597587) (lf 3522857) (lf 7305793459875714990136) (lf 1597587)) (node (lf 130303739125901) (lf 1080977167783411728) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906414733) (lf 9150566950839874437184) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091627) (lf 8707745985290935238668) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3490135) (lf 1044942872669454404) (lf 11745222795)) (node (lf 417829) (lf 1116998268757737496) (lf 417829) (lf 417829)) (node (lf 121510330785989) (lf 108864469516324) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306159701) (lf 103359462211620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 4093878285) (lf 107214061027344) (lf 4093878285) (lf 4093878285)) (node (lf 138001394393267) (lf 8855392004271011168284) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 882810542942093372) (lf 14832853205) (lf 14832853205)) (node (lf 9445854497302006923448) (lf 9003056034351061729318) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 127005875314855) (lf 119852807421968) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151776) (lf 9298276000423524368428) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 1099005860212703327) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 945864778902454320) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1368199) (lf 3506487) (lf 909828285167910968) (lf 1368199)) (node (lf 1071961176664260774) (lf 774704900767711256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855776895174) (lf 9150666037728258162766) (lf 130855776895174) (lf 130855776895174)) (node (lf 7584211023) (lf 846767993437601828) (lf 7584211023) (lf 7584211023))) (node (node (lf 679955) (lf 3309923) (lf 9003074065242245660740) (lf 679955)) (node (lf 93694038668630720082395158) (lf 1117012562409111576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 134148203995172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 972886377069330468) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 270363) (lf 131952334995480) (lf 270363) (lf 270363)) (node (lf 4094124061) (lf 8855220874082240544808) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 972885278027612228) (lf 14832803997) (lf 14832803997)) (node (lf 9298289549712696230074) (lf 7305757423382114566186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 57728185999397) (lf 774711497837576208) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276495052932) (lf 9150449847353957941294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 8560036924712169029644) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 990910671452045360) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033517067) (lf 3227973) (lf 9002983986652628320312) (lf 5033517067)) (node (lf 62125695672361) (lf 783720896249823256) (lf 62125695672361) (lf 62125695672361)) (node (lf 102158438020456222074355730) (lf 9150666044325327929434) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695761) (lf 108856349163556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 3539313) (lf 8560280153176907939914) (lf 1237015)) (node (lf 3825655833) (lf 9150359765465805717532) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 101161445556272) (lf 5973401625) (lf 5973401625)) (node (lf 16577650871) (lf 990907372917112868) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237135) (lf 1080971124496269356) (lf 1237135) (lf 1237135)) (node (lf 103916399599773) (lf 7822203208151649861676) (lf 103916399599773) (lf 103916399599773)) (node (lf 942181) (lf 945866978798223434) (lf 942181) (lf 942181)) (node (lf 139105067049149) (lf 972875381952888880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 129204361732267) (lf 1116987273641295888) (lf 129204361732267) (lf 129204361732267)) (node (lf 5973352519) (lf 8043645207327418089526) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803241) (lf 891789696731316236) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326221) (lf 7231970451485188653106) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 9002983983354093436978) (lf 1106053)) (node (lf 33538393350181) (lf 1116994970222805008) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 8855365002464456196160) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 7231970430594467725324) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 3539279) (lf 1044938474622943292) (lf 11610988683)) (node (lf 837769598262853778) (lf 954863182198259736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672078421) (lf 1062954524816015372) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896691) (lf 891813885987192868) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107144219) (lf 3408255) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780456) (lf 7822284264148849655836) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1126020867820241098) (lf 972882534818578482) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141303956283577) (lf 882796791798988838) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88255274378863047984037892) (lf 1080980466318344227) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 9298023798844391161900) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 1098993765584724050) (lf 7852597349) (lf 7852597349)) (node (lf 1007711) (lf 1062952873400696880) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 8117450199120411656248) (lf 2483134469)) (node (lf 129753983303820) (lf 1080980466318344208) (lf 129753983303820) (lf 129753983303820)) (node (lf 129755929673868) (lf 9298276011418640646208) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906726061) (lf 8707754992490189996044) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892968591) (lf 3490139) (lf 8117513256112264724548) (lf 13892968591)) (node (lf 499769) (lf 981897974504865816) (lf 499769) (lf 499769)) (node (lf 134705007239381) (lf 6375997476) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566549) (lf 1062952873400696868) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386186381) (lf 119857706909712) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109995) (lf 8855401011470265925660) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853205) (lf 972882535489667132) (lf 14832853205) (lf 14832853205)) (node (lf 8389615707) (lf 846770192460939306) (lf 8389615707) (lf 8389615707))) (node (node (lf 8486285992611741450374) (lf 756690501989793808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 7896026214343152943150) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 828739301008506892) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 1062958370958917680) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 972878680488017976) (lf 13355901063)) (node (lf 26941189365801) (lf 864776894657298456) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071970524325265550) (lf 8855401042256591503444) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194343) (lf 846770192460890148) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3309929) (lf 1098987168514834502) (lf 14161207443)) (node (lf 101717107957927) (lf 6346436651858344083484) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 972868785353195558) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 1098987168514752548) (lf 8121147495) (lf 8121147495))) (node (node (lf 221207) (lf 783712100156727324) (lf 221207) (lf 221207)) (node (lf 4362575901) (lf 8855301938875533361192) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 1062957277017636932) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 882798990822244394) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416524455) (lf 954855485616750608) (lf 12416524455) (lf 12416524455)) (node (lf 5302181895) (lf 7896161322331974303790) (lf 5302181895) (lf 5302181895)) (node (lf 8121032805) (lf 6936741460621285212172) (lf 8121032805) (lf 8121032805)) (node (lf 3162371) (lf 1044956066809086000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3162439) (lf 9003056044246666379320) (lf 13624254603)) (node (lf 35737416572945) (lf 927836086473162776) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605361361107) (lf 860280996711710732) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129454063665) (lf 118753161773092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838675991) (lf 3424633) (lf 1098999263142838352) (lf 5838675991)) (node (lf 66524279136281) (lf 7084333436405832597532) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865689) (lf 108864469516336) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528306077753) (lf 1098997064119549988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214830105) (lf 954858784151683107) (lf 2214830105) (lf 2214830105)) (node (lf 139101174472861) (lf 9297942734051098345516) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 1062960575552520266) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 846777889042399280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6862972516324592599178) (lf 864786790262095888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047094341) (lf 8855364996966898057270) (lf 7047094341) (lf 7047094341)) (node (lf 1117020816129425576) (lf 990868890009862156) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490065) (lf 7305793456577180106802) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 9003074055346641010738) (lf 1597573)) (node (lf 59927477755949) (lf 963875879145439248) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832722117) (lf 8043735284817523802176) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930661) (lf 7969840193544191967244) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11611119757) (lf 3195219) (lf 8560280145480326545468) (lf 11611119757)) (node (lf 8929061901273685835922) (lf 864793387331960856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852466261) (lf 105014769303588) (lf 7852466261) (lf 7852466261)) (node (lf 16577880275) (lf 972878680487821348) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361547) (lf 3539327) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 1098983324385181746) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956185305) (lf 9002893904764476096550) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88858040197222780681601030) (lf 94560952975376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 96718788228421268288176160) (lf 8855392013067104190508) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 1062968272133914712) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 945863679390810160) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 7453376419664914595896) (lf 4630814725)) (node (lf 26941189349415) (lf 1080981565829988368) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 9150539936938691559502) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1098955282677628940) (lf 16980517101) (lf 16980517101))) (node (node (lf 10035389081661512728588) (lf 3244381) (lf 8117540277710028996676) (lf 10035389081661512728588)) (node (lf 958521) (lf 981901273039798296) (lf 958521) (lf 958521)) (node (lf 1098999269854716114) (lf 118753631862820) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104933028069) (lf 945863679390810148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121508719763613) (lf 136352529055760) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 6420241649148895789096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 891820491177246788) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 1062942977795948586) (lf 16980599019) (lf 16980599019))) (node (node (lf 26940786663461) (lf 837755296490422288) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 7084387489496965791790) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 76971182948364) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 115454224498736) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11275387012) (lf 3375425) (lf 1098979471933440056) (lf 11275387012)) (node (lf 35737416622121) (lf 1116978477548142616) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965201) (lf 9298140914424935563348) (lf 7583965201) (lf 7583965201)) (node (lf 16040943791) (lf 972870983906312228) (lf 16040943791) (lf 16040943791))) (node (node (lf 945853788618670227) (lf 3309933) (lf 9002983994349209714758) (lf 945853788618670227)) (node (lf 7010591510958326464662) (lf 6715389547731715719196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 860285396771553322) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130803) (lf 1098989367538040868) (lf 16712130803) (lf 16712130803))) (node (node (lf 86441664369572614215221262) (lf 878307490923020316) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 9150539916047970631720) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248788641) (lf 909835982755938374) (lf 17248788641) (lf 17248788641)) (node (lf 114852675792889672658288700) (lf 9002920928561263624234) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127555698237606) (lf 783720896249823248) (lf 127555698237606) (lf 127555698237606)) (node (lf 1035945575865442498) (lf 9298113871936450363438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032745) (lf 7969759128750899150860) (lf 8121032745) (lf 8121032745)) (node (lf 3227907) (lf 1099005860212703280) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13624369291) (lf 3375433) (lf 7969876248729490063420) (lf 13624369291)) (node (lf 91882494649641645491191848) (lf 1116987273641295896) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8043744303020015894674) (lf 860290892316508172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 134148203610148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 3539321) (lf 8117540285406610391122) (lf 5838921751)) (node (lf 3825541145) (lf 8855220867485170778140) (lf 3825541145) (lf 3825541145)) (node (lf 136903762043093) (lf 115461539381296) (lf 136903762043093) (lf 136903762043093)) (node (lf 113643749955258445950812216) (lf 1062977062656868388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4362346521) (lf 1116999921649516590) (lf 4362346521) (lf 4362346521)) (node (lf 9298023808194401632412) (lf 7896026213243641315372) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876163) (lf 118760074313808) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 972878680487821360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8633913991695749628042) (lf 981880382318559248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1477237858288402502) (lf 9298239977124063477814) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 8255283307) (lf 8560090967907697573900) (lf 8255283307) (lf 8255283307)) (node (lf 3375385) (lf 8707746006181656166450) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 8117414170323392626744) (lf 1597575)) (node (lf 59926403915789) (lf 1135012667535654928) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832722061) (lf 8043744292016778559552) (lf 14832722061) (lf 14832722061)) (node (lf 13429734148749317144620) (lf 7305793435686459179020) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1140973575) (lf 3342675) (lf 7969885260326791331908) (lf 1140973575)) (node (lf 7852204083) (lf 954868679756480536) (lf 7852204083) (lf 7852204083)) (node (lf 7852433477) (lf 101161445556260) (lf 7852433477) (lf 7852433477)) (node (lf 16309182643) (lf 1098979471933243428) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111123) (lf 13086425104) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 8855364982673246896156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 105015709139000) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360920) (lf 1044926379995037734) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 100617059377319) (lf 105557411430416) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197728417) (lf 9150548925446248644652) (lf 141300197728417) (lf 141300197728417)) (node (lf 6778560549) (lf 1098999268176199772) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 1062957271447273520) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3424565) (lf 8117459206319666413624) (lf 1105927)) (node (lf 96218744414351) (lf 1135026961187029008) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 9298122896727891165262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 9003056020057410568204) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090458612408332) (lf 3514795) (lf 8560280149878373056580) (lf 10035389090458612408332)) (node (lf 958501) (lf 981902372551442456) (lf 958501) (lf 958501)) (node (lf 1761367) (lf 127550328922148) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 1062957271447273508) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 990895282853224602) (lf 107214061027352) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575931) (lf 6715398561528040243240) (lf 4362575931) (lf 4362575931)) (node (lf 2072797) (lf 107764957970500) (lf 2072797) (lf 2072797)) (node (lf 16846315707) (lf 828755795293700138) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727649128487) (lf 981870486713761808) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940565910645915652) (lf 7600923345159537033262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1062926485121433612) (lf 16040911047) (lf 16040911047)) (node (lf 2105597) (lf 129749620490288) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1138699) (lf 3506497) (lf 9002956965054864048184) (lf 1138699)) (node (lf 62126769446959) (lf 954855485616750616) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020456222141603906) (lf 8855419057754612645974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 97859890708516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 204805) (lf 3441009) (lf 8707908146763358076998) (lf 204805)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 990885382885965866) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 127550328799268) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564833) (lf 878307491996762156) (lf 1564833) (lf 1564833)) (node (lf 68723570745373) (lf 9298275998224501112872) (lf 68723570745373) (lf 68723570745373)) (node (lf 17181671584) (lf 990900776048754758) (lf 17181671584) (lf 17181671584)) (node (lf 139105067245789) (lf 828760191729549360) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 90068884478223274941366282) (lf 927836086473162768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489704943750) (lf 9298239972726016966702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 801717702841729036) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326211) (lf 7969822200036403380274) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 891816085681651772) (lf 24740957921293)) (node (lf 3959873587) (lf 864786790262095896) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 891789698409218060) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 891810587452260388) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429642887) (lf 3391869) (lf 9003002015344788996178) (lf 14429642887)) (node (lf 66524816023593) (lf 7822239228152575868956) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 127556167467056) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 1044926379994775590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581217) (lf 1080969471201927232) (lf 1581217) (lf 1581217)) (node (lf 516155) (lf 7084387488397454164012) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 129749620613200) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131196) (lf 1098979471933243440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 26941055131661) (lf 864791188308672528) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081278475) (lf 8043735281518988918842) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040960235) (lf 7231952416195958210572) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 9002920932959310135346) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p31087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23042b7480d919215ba405c8c70add055e40681569013203c0ab47df9016055a3edc80902ad00363ef800c8faf1f6c00647d38fae00323e7c7d3001914263e7800c86430dfc190431d86fe0c7218fc37f063d14162a685088997153428244c78a9e131a264c54f099513162a784c488cb153c264443b8aa210ea21fc551087d100e1d78402880f0ebc2034401875e10021e3c3b108c90ece1d983c6875305fc1d451d3830e474a8dac18923ad46662d29198a31717f48da517b8d3e462a8bac17d22e9459e0249166a24b0dfc8bd468587161a1229bc5372249091e1c58246849b0e2c12641ef831207ba0f9c18903e507c60c481f0882b0edc20a42d987120b6216ec38905b90b7e1c482de88eb0ee423a433b870e0cea199c387066506c60c381b08367061c0d941f5831207d2147c18b051d0a4e0c5829288fb0ee423e4477877211da0d5c18703550f761da83dc85af0e2416b42db87120b6a364c3870d910a5e0c582968523062c148429583160a520fbc18903ed0f7e1da83de87b70ed41ed43d7876a0f5a1ecc3b507b111ee1dc847a87470e141d151c5831247128cec17b2339458e0c59162a2970e248a551f18b461b023fdc8f10ff547be2be86c0904723c441148a7917e229a422c8f1108947b6329867ca3d705ec1d351e98c4e18c42c451e78156029c0144f8b9f16049c6f751e584ca099c50d50ad892e123424f90ac88f30ee423c51e3891a42ba8f0c5a10bdd201e43188069dcf044c399845d0a093aee7738eb7090e3aea1e3c03b078d477e2de85eea3bb193c326858891df23c447750bda17a120c85a50c1a182122c87f51db8f321e7c3be44798d3e11e28ecc117011604ea7e2cfa109163f1223cc0d508f1475e1db860f0b110cde1c38336a3ab011c029482f90aa20ba8e9c047036117162e285c10f550cd60f18334a3a309845e351cf842e08846d64ee78936122c77351778f7a45da8e6c3b908f1472e1da85bb07b506b60c385bd03594726050823a86730e1c19c51c7870e1cec19c4141823205028e2c60f00f207d28e1c7af0d561d5a125c38b04950e861c2817b074107760c2806103b9470612391bf8cb6195c2c441e1830a01840f043a98f9a0ea28dec79f0f2e1c9a8ddc7b10ead46e61c386910d2a0cea8dbc031236146d60c2806703c146ce3618693096946c62cb83be90d722f443547f3917a1fca8d7c5a70eee1b028d6c779235712bc36147f590da21543fa51a982fa1e5c8d3c5410abd46962bd857d0e8d0e961c287cd02fe0e928d1c7cd0abd46863e6817f074d467e324838304c2028411c519d86de1f041d3519b8f660e528ccc5a11d7d465e732866d1d6946568c287bb0f551c663e6918e8e0f1c1c38c87aaa327019c0ef519184b609c44f7518f82fe15828c6d18d0b3a1664863518d9d7e1654760518b81aa11f2165c381059546261da804d015e0f7a8c3c029224e0a2c16d447388da11cc6194831921a20c28c2c7370e6a16228c1c6070cbd06be0c381aea3030e143e38307075145fe1c283a88f0f02bc3c3517d8e7a11bc289517b8e66044c18e5179870e1d0c8bbc64d0f5545d629e855ca2e70e1c3a287aaa2e305fc1d451638d3e035414941458d1e162436c86c48287050c0ac8144a2a315bc8b18622a29f194c3404729a2a2418c2d1914e8e4b1ca43cc8724a2df1ef43be516d91aa20528b5c8a1121a1fda8b4c1c503f6063a8b3c5770ae20f6a8b2c56f22c7234c47c88c0a2c319a430f515f843e4576333915b8bf2187a8a8ce9722a245328acc32902d9455e40e88d2a2ab219c46ac8e911a9454e09a8098a2a316ac81683ef209d453e74b914d857e419a8a5c6e702020b6a8a4c3ef20c5450e1d5914290fb21f447c8864a28f063c0da8056a28b00640088054a287166c01a849f077d4506373810109b144fe37f870b0f5544f60948088a27703bc3689139821244de37d87ff117e23d289ac6510d0144ce0ae815b04961e9416e46858ca6092a312c38101da1b4c16686fb10822434475405d8e72144a02dc05d001e016a310c6250aca188233fc67f0f361a12465c5f90c451e1e32e844a84930e2c12447858f0a1e5c3c34007800e0004899486f91f221f23e8c7d110dd226e2138ee0905323e44144005800a00042fd81de8fb31f6444d47d58faa232a438c7d510e144ce2fc8404a26321fc4748898a25f1f74416488390fa23e4469481f91f6207a122c38b04891f763ee88829057207c47d882aa25b36cc2d28dbc903b23e440e512b87660f1a3f6c8e30fd944a607d80ff0051449e07e80f900510e9e1c283a6a24b1ce4891c11b0a254486050825d0179447e34085a10d054476205844a8d930d8c0bd83a6872f0df41cb46c38d9215d43614a95952a447417d82e91519447654a8beb05ce2a9a54ac2f505c60bcc54a511b9bb6372c10f8f369bb7084c10881fb1bb544666d68e75041a392a88bceed1cde08646dc51139df639dc10c8dc09beb087c1098df4a22305740b18140a21f0b3c18842ad87e641e20c7c181031d0a6614c910f22263ac414d8fec853344441588299055a3a2288ac79d0f2e046419b5113853e0ad473d510fa21e444688882a5057639e2888ce9f05423f92887ce8b1fb60aa4812510da21a19b43338f8ca21b3e3c3379098a217097c13a89fa8417082c10b821d1c95) (ReplayFast.packedGroup 6 0x3dfc2d18588a377025c2a38983130a09cc1308b51178e381e0cf929d03ca0a7c16e87a50496058c09e429f8a8e058491e9126832f025c553817517f6151c3d881971ef233f417b8b511c0e2f1c0508649053e042c09e429f8e620dfc14f831d10a621444268157106a2324073823b0322241e36582dc853f1cc41bf827d053e452c3ab8c23120e407e07781569c0f381c94e41978586025c2a3812504e609845a88bc7253a067c0cb8e0783b2025c5fd85471c0e3c269638c269c0f1cc4089831f109623f415b91ba832f07e480f8e071e12089474c906b005e185c0c78811103220743f281970012021a963c11b02794b1613f9124a58709fc18e52bd81ee4af28d3c7cd234d4b0608084daa57f09cc1368b3ca57b153c1bf86d504fe0b2c424890aa577028c0508bcca50311f425d4313910e2284940843e8353092c0d081a906254ae68f3824a8827104c234879f0a254ade1dc83b70a214ad6057824aa5631b54165441388d2144426c841322514aa63c391c523e52ca69548b152382295e59480e114ad4aa695492b0a56702ac02a52b181b62a9a955c40b255549069208888a55f202444752ada3ea02f2955c7970f3614540b1844aa553470407180db15754a7e182917f0f321e6c94f4807900e04b291cd239016d4a9e0d782dca54b079412452a384fa0b6a950c07b045d4a760cf8247048a1e9494e47dd887e10f42d887dd080d4a7e0cf824b253b059c16e529b8b8e01441ee525786c2495a94cc1e323e702bc8f95297883a1a02929c17d24a54a5603c81f2a4e30e1c93852938c1e112a948c45b09714a3e31c8680a2231504888528d8ae6160c362528b8f9a05fc944c4290abd4a1e1cb812d100a217a942cf851bd6086c735525d8a82050292bd25d03c60e9c0ac815d24ad489e3d09226a4ab043492a4117822a045c014525586964952941c0ed02114a063c88464a4ff17548e7527d822a04fa93dc7990f3e1e0a93cc7e711b149de3df873b0f0549d636f87aaa4e7192c21e52718e7e0cdc937c6990f5549b60bd926b8f960e9a11cc64b047149a61f88f8090171e6c12547dd8fba202a933c031010d49960248054a4c718340fb52618e7214ac3c1525f86ae1ecc1cb525d83c61e5c3cd833902c6489a92dc53f0f0549660f1822ca4af489c3d08338a4ab1cc418f52538f92157a928c60503e1493e2d5912aa49b08446ea524b8f961a0a924c7c92421491e1cb92458eb2490e46d8858a483228c232454b8f7e152a91fc54102fa468a91ec093027948ee122824b0cae07d291cc7fb0fd5485629f87bf242948de1ca91fda3fa042291ad12705b948ce052843ea46318d42c4522f87961b5407b8464a45b18ec33f52078c8e481a915cdb71baa07ec6f552298e7e0474146833a9213192412f8908a44f078c1244909a41a47fc3394807900e2422912c1130e660c7a401c12d100602ea911c1f7045d488602381aea43f16f40d7521d8a7e157a90dc5bb088d141e087851d0e5e141a90cc855120d485e8b68622a42b05fc2af521388161e1a908c17d234d483e09087450a2948360b9920b8f720e5a2a5c54b23f548263f7885ea40f028c21e52058b4617ba901c8e10ce9480632383cb087d47fe43088e6a3fb1ffc42f51fb82fa157a8fcc3cb07ed47de8bb80bca3eb221c3f451f38cba09228f2c4f507b9475e309822e904f209c47351cf817a45dc33a48038fda200a8e4c5190abd470629c91a2905f20bc40651b1814202f28cdc17b22fd464e021804502d91f5e3eb880aa32316842f5518782ae231a8bbc7f111cd014e00c805287530e141d45171814602f28b4c653048d454e425831ca27b035434f8294a277236c3ad51338eae16543ac51218712461a85ec38b23813b9e274913a922f42b485e4915805a44f2312c2ef0c49244e13191e492231534773490f8e6e45da486c21d239d24061c191c8866b0e2c19a48ff84e6464247dc37d233523e61d591b091e317f48c948e98f961a02471c15f226522fe3e49170917b00e48a948af8b2645a21ccc37d073108e61c1823883bf06140ef4409875e1022431c17922410b361c082cc833b060c0ce4199830606620cdc1830335065e0c1819684770e0c11d4405875e1012164c38105910b1e1c082c686370dfc18d423d870608f21cac37d07290e4e1be839287230df41c843bf87560efa231c3b108c50f461d683d088bf0ec422f44678762119a230c3b108c1141e2a68506887b154421e45038a9a140a404c8631011218643188609093218c424482790c6209a400c86310011fc643187f082af22fc0ab4805917e2012446c8bf1119215645f88ae8fdf22fc3f747ff917e1ffa006c8550019206e42a881a8fcf21543f347d7917a1f5a45dc8bd11751f9645e87e4913b22f444e48e191c62382445c8e3111521ee471887a906b238c41a482591c6209241fc8f1107d228e47888a290f323c443c48db920223fa426c9011099230e48688c28fb724343ed48a1921a2282443c90d110d212e486884a9083243442048b991b622e2455c8db115522de47488b690ff23a443f483b91d220ea3f1c8e90fc5224647d8890907323ec41c480f91f2203a284c8f90a11225647c88948f2b244c3ca490b922e1e52464c90f0f29231e48a8794918b24443ca48c392161e522b7c8c50add2306461856e901f)) (q (ReplayFast.packedGroup 6 0x160c34a81f7198a325c6c281db06ea0dcc09c8229267632e43a68cc083b733146588ca309161e8c1c3879d07160e143a4933b06e204e429b8cb909761df42108cab0a022ffc5e881db17294cee0fc8229198217ec6cfd38111ae188a6c2ccc5057a328269ac81d0335348e4349142992322bc648859b19453246457838707124cc466248af84fa22bc2cf859d26b122be45793791a460afc6484d239a460afc9be8da49a47348c15f8037266a06ac6c283bf10da21a440d88b926fa34d40db8d049b1b17ec30f4d35870e0e140c782b903f234d41b88373024a04e43a485251b3d361624a848b1b0a1c446c64d23a66a348c245849f26fa3632691d33b057e0e1c1c482b31a4545561df91550c3d4cee1c48385057e0c3c9be8037036a341499d818f03f207ec9928ce099234df4648538190d6450a9bfd33b031d348e9988d22a6fb0e1c1c49330a6f7008414748afa6f200dc99a838707120e2c15f828f052200842c1869503ee33846c6848b267622bc682533ba67620629bcc27d057e4d629bbc21f031d4d6e0318501080d32568b6861e835b0f9467741ab835a32540d5935a994f094c1348bc4835b06b465e8c952696329c1f48caca6eb1f844378404905b20b43f28cd2a6e7098413a8a7e835b32541c4838b03a606b29add35b05660a9c68453718d2647329b7c5a3096244aa9b6c4b722554dae17589d8a6d31c442f4518b80c2018c66c93531a7520be2fe882f23154d9e59b825d16714d963ea85d8a6c709d41308bc0a6c3169c3ba86bea6bf142c23a535d8b061b020d5c1cf03554d6e1c3838907160a44147857d003606ca9acc3870712354c9988d0ca6af01b40fb535580c2020a9a9c38707164d46307807903ed4d3e4cd82ed133d227644e8818a69b157c2568560a6970e241c593498b8e01440d953479022206440a886f0fca2354202808308aa187a99cc06326714d16333861ea68713349a0c04907b94cfe03385fd080d4cf60318086a67721ac1df533990321f9404353378d261afa99ac38707120a5e06a869f052d4cce61582ef17d14c961c3838b264933261c3838b24a132566648c94a2c316348b053318d2a0a42669c061010d332666982a719914cbe3f18814a65b0e241c2932b8e2a0c42994c5a522554c9e2d186c4a64b01b40f7532390261f5440a88d50b26084c334861f264315a42ec531f8b760f7298ec5ab09620eca669c38707120a4434a82bf19a54c6e2d583b2a6331ddc1b953178b4a0eca0d5c3890716011c0d5531586a223ea989c37f0e62230a988c84110ad4c3e0c48187048d4c363e185e70cf949be34e926ea617415c984c2bf1d254a9601491e725494c1e35a86bd237d079e124824b03ce068c2c453058f32136a981c6d109ca1bca980c64908ae098433a52ff8f92158297ec15d089549ce05292728e8b04843a28512a5f71f1439152f98a7a4bde3e292eca43b1efc90e5209a4120e6297ac10d25e71cc418e52f18a7e4bc28d1c17f23454bc63df864106d21e0a977c6e505bd4bb60be855ca5d71f1429c855ca5d30dac1d352e78daa03dc16652e186164b82972c35f06962e02096c51d02594b8e42688c8a5c31f1c8bf52df96f24b7617780ed0da60b326f8cdf1043e08647394df19be2084c6de52dba5b637841098daea5b7087c10c8e60a5b3382c1088e9ca5af3bdc7ea82111c79445e4868ef7041e3f5271dd1171c76087c1098dec9c773f2c1088e3aa5ab18643ad52d382021372968c6d10ded4b3e07680ef16ed034e06980cf02d94b3601d8058a597086477940538022014a964c17706a21ecc1798394a58f0e2418288bea56b0e1c08c816ca56314b42af4c47a562114c22b8c46a56329042288a28a5471f2c89a52938f2e1cfc3a1911f0b1148f62a3923d106600a28ebc19f049946ee0f986552525469e32e80af0899467e1028c98a30f398c6f182051e5d407e07b92b09e1301b4703c60503e5339e34a86c48be705e48cf87b91062215c1cc45f18be215c42f94c278072026211dc46909b1047e11d811f051d2fee2d386c09653197495a423ba2c608ec14849078c1a07d23acc72f0eb120de084829f8ffe211a08acb29234e0454615423b8d3a144a08ac1151836038455341158a8e045408c923d070e065e8c980548283025c1b38140822b1d2408a8a1d08ae2fec5538197062a0c4411d817508ae1cc43d88097053e2f1c05082610c9202f43f487ef106223948cf867303b2475a14fc17506fe151c4c18985033e0a7c08581630236092c1228c270f3619740ec854d0aba304418f84f50146214c80f8c22853f0e242a3923d23ce05b412281e5224d065e3a48115032e0a7a08ac547022a20cc09f809706e50a7e5fd8beb04fe2a5450e8457051e3f720cbca1d08ae1d240cb823b971a0dcc1368f84832f2a9c50e817508ae1ec44c189852376065c17b8b51053e2f1c0508649017a1fa43f7883111ca08ec33a81910b96075a14fc547012e381a0cbca1d032e2a9c14f805a9067045409e429fa376025c0ba8bfb0e62151c3d88983130a339c7b7829f178e02843248f0906fe044c419823b032220dc13e912510a621340ab88c901ce241a41bc2d705b2039c365918690670dfc41b8833106a055c426879501ce0c7436592a2853f067c94e81e503ce089414f81d71efa0b743a686e50dc2) (ReplayFast.packedGroup 6 0x237aa22d445288f0bd41798ac8a88b30ac17d8aa4a88730b43558c2aa68b0d449a28ba4a87f09745b5543d8d560bd481254358cde3b825c1d43506a20cfc5c1543596fe0d245c75433971a0bcc53b4b3d967a2cea972c84128653bce35786ad174d3b563d0879b286a19bc76a8ef32872085c1f78ea10b560f04212877f1d623aac3a6849d18b53bce33787a10f363bcc2d583c507821dfc5cb8ba507d21abc9328ece9de719bc972943c9dab19bc2b985710f421e6c757943f03fa50e472d806d03e619741f78ebf0b56109420d877f1df63bcc76a8751189210e4766944180920f6aa1fc66f0f421e6ca1f85ab07821dfc77d8b970d5e2e92a1fc3ef1d7d4b969a292e4a87b0fbc750543b88fe1b0aa1cd439042e08546df54399b6208647574b3d8ba22cf2a1bc00b010d50d67539435042e3b82a1ac7a10f36496c77086691d4e4b963cd8ba525ca0d441ae8b8b0d922b92a19c8eb0ded4b965d28b8125ca0d0c8f58b8aa8631d3c5d2542f803207ca9f3c24103e14d163d0879b24b54b9657292e517494bae22b93e6a54b13ec975482f875e20ba949d30f2549079e8df81e6a2431e8494941a9815606a22c2c5852241457e2cc915ea3fb13948fe53238b1a4d1296bc1c5264537c66f892d6a5ab1ec496a528382ea4a0a484c7b912114dde01793769923121c648542d80620efa465c597119545762c6915c8be709d42f9520188a24802a10c20d2841507e0e9941ea8571f2c8bf53ff81fa4ffa969c6e725a54e5e2d59396a5eb0d2c97a52f18e764bc2958c17d2561497e0b9925ea38305fc8e051b7875646da478c18511e122fe1c288be9e13089c78452f989f64be2a14c5b10b663c62a13c20f03f63d22a12c3e907de3acaa11c3f307d23b1aa10c0610bf6077a960c6e72581507e2d1871123bd50762db85b90f554ba60bd92e8a8371b4c165406980da01a4124541982fa156aa0bc16902b605848c9941580760152a09c7a50f421a848ee457f8afe15dc2f454118e7a502aa07c04f07b150360b0815b0279502e08d84710a6a144aa04c6070829501e0ea805aa80b16fc1ed54038f521e9407f84db280301340b653ff834a0b729fec2b905463a0a9fdc3e507de3b129fcd3f907ca0f8487953f9a1c20fbc86753f78b66066a9fac2a7057e401a9f9c2a7057e3ff29f8c2a7057e40529f7d26f05294b4e9698101094a136a9f6c17302f205dc4c953eb916e22629f4d3e901c6036c54f53e9949e038458753e78146217c3f780bca7cb3b7415f90eea7c719542c453e18a52102c9efd2ab0abe05640ae85150f42112a9eec0a308aa191c21f53db82fe1f342ae53d980da07d29ebc79b0f421df29eac7bb0e3d32460638c90a7a7011c02a53d18d2a1b029e7c32305b54f369689391914223aa9adc50127224d6a9dbc03b276d4f2e0e791d2a79301b40f952cd808e4b329e3c6ad18b54f1631b837aa787049404353c1805e164c10881c5031d4efe4378404a77b164c0c753bb8c0a07d2957d2af08794ee63fb88a108c94ede0e791d4a76b16a489553b38c0a190a065c5010195207e34a881ea76323bc46247d38fa621fc20253af86063b9a9d6c5f90a0210029d5c4a307654ea603c860f08291fd634a8294876300b406383b109161fd48db53a7803202629d2d2430ea94e8e1918372a743006420a537f806e4dfa9cfc2df062108e605282388feb1fd40725203a4060e623f1c7e30fa54b8e39992e325894e763dc8392a407480c42e539ba4861d5a8bdc3b922f54e6602483d8a3fb03bc3db830123fa0e62923c7b30e5e491a8aac59722a94e5e25583b2a72b01040cd5393909a0c729c8c56b078d4d1e03185f9268d4e3e06381290a02334c1e388950fc10b3e00980110c1e0c8c20a81f7051e197405782cf04954e3619191c4a717226445b8522a7130c8c0fa53878e9218829c2c06301054c86310861f0d524c8240fc3230529101603185f9080907862fd820d03c11f3e40f87cea6f3018c2fc87d6a6331b9c969482190762082943c1b7031d345e01b859f077d34561ca8d0b91ae1bda63ac387070a4c62187c53703b60c3c1538d0c861f342c29b81db061e0a9c63a4d11a4be1f6c42b4d098e2a46b2187c30f054e126c24f8d1126f2345a66bc173250d0c3e187868d054e335a5ffc8ef109d1a361119324861f0a9c18782bf1a2d0c3e18782a7070e0e145ff8d148197032c346430f840e0a9c2cf803703560e241c283bf10da206c0c782b3036a06ec684830f0e26344a9bcc387070a04e43bc83748d1b1a341e34d0b8a6e076c9bc82a71a154e0e3ba93818b4e1b1a9bcc2b90a6d4d660ed933b85423432996c5fb0c45331638a86c499731c5436148d790c223da29bc1db0a6e235c64e8c9b19420a94662932d196a328c1c4838506221c4c1f88cbc98db1edc1cc48d783b6326c6518c6d19724cec46b82ab1989235e46b8387070a4d649928373192e1d243bb8cc10b2e17ec311820119314d6646b8387070a07e411482231982325c2cb85fb012e0dd43a48622a67700d46368387070a21ac1558cc526b20dcc114933aa6b31ddc99dc8f9198132e61c38385093632e409c83750ef2361624f8cc49963160c35f4c918a020f1a5ffc77704520dca457c5bb268514de14e8c9a83b722bc6488c6d266a328c1c3838907160e1414782910042))) (q (q (ReplayFast.packedGroup 6 0x29fa55ac4e509d62ad26dfd40729692086a598dbe84330864896427b904209ea91bc177246d532e02093f6a993470427e4ecf9db6508c7754e7f9d9e0aac73f412f97be094c521406b80d604baa5ac05b056252d42e654c7948209a461554b5839e15cc2b894c7296a53146f883e907de52f40248055007652fea5f8ebea98b451401c812f2989531e04286890cba531c6f894bb07d25104a5e54c7a8e653168a287a9298700e445e8196a983011426e54bf843236caa5ecdb504323b32a01d40304da095413389c8a2cb4594489826b04da272aa5ad4b1296a52ec0368363184d52ee77082191b6d52e6299877ca96f01440d751378da644dc9414dbf9cb607fc6df54b59dc252c410c93d91b6d520e0539482a96708641008daaa92f1edc0bb9496a9633b841008e54a95f05dca52c39511ae1beaa47c26908a6303aa45c7a10f361512a3cc0ef01da2fcaa3bc6ab25a14f1e35593c6a8e7058ca478244822b045463554718dee51be47a87ff02115156090811b06f1500ea0189d1049e27e2a01c25304ca2d1a8c4c9a904a62a1a653c04f09a60f724b2c32505291a266538a1b04a227e230ec6890c3a25928b2d455122627424b0c84511de258264fc73125792ce6879866921e9259632e87a907be462400c94a492c3506c15586f6907f19a4854474b84fe506a376c7a10f3651ba344c65d2805187632e87a909a6501400c80ab28f117361588b3928e252b402d833d0f4a522c5d185cd03a629d43db8177060213c41ca885b0ff651da2e6c05b29162e8c0eb804714ea06443db837d12c2259419e858b0ae219143d28177060213c41ca8e9d193e3a6c42d88570b9a1fec41f88451062042496f815316d606cc11e94730bf652bc74f86ed11861d2c34491650c39522e3cd87a50bca522c39054af84fa0cf435182c0a917522c53a54ad87522e2aa38cb3905620b8402d9471060a0c2c53a8b8196f22e8c278836f81da1e6c32294ad021205bc0708ae5172e0dbc1b19175174a2e0427a87af0e624af45ce54ad8da61fdc3ff884111ea0b2c13f8b8106ca2e94a4ec7af0d561bdaa38c33d171651c45d181cf14ea1edc17087a10f361e940bb84f1072a216c3fd883f0212039c0768b7905be09f407080db05822e5c57286a30d562e942a4877ca8e3075417087a10f361e941848b7914ea522c07681770e3e137c08487fb10b64c54a38549b8e2a16b2a29cb3b28a62e2aa4ac047008a0b7a9d3c00f274d522e35d919781c22e5a59cc2b1232e0ea404285750f4a2ce42f281d329365254a43929d05ba0b6419180f905292ce6a458b392935521ea438b7b05c62e3259cc2f705e62ce2a4ad49d05f65252a55ceab28f6067c17382f316e152a619193d8a94f223447a412f825e0262a1ad43504b609cc4eb5197a32e02140ea85f10e3a1c62a52c04f28f348ec8ac8244a80750141eb80190156500c91d8329048920ae415819aa86b271c1308b36a32f02140ea85a528f217c432e871d286a19b4a2b91971db652461f18ec4a86b4664a488eec810b50d40428ef6a86b19a4a1a54a38e2a0c52a50c99704c2299aa4fcb6104c22762a4eca6d04be299aa4dce9d0cda3a4a8fcc3cb23f21194a4cc8a110ed5256a4a8b8ca92f4b749888394a92b097c5b65493971a2dc4a26c7b5289952461f68ee090f721ec479548f865201d491d548d932e09cc52c548b94b209c4536548985f651eaa43c2e905ea2dc2a42c53927b5520e0368244a90303bc07684f916ed51fe36a947d87961192a3dca6d04ea265a95fd2bf13cd51e6a3c825f04e22cdaa3ccb3904b62d92a3bc10901ce03b416e8b78a5bf06440cf92dea8eb175c59d547385b6452c0738b9d09d20422a38cba528df14fc3be546d85f629d2a35c9e104ea2e1aa2fcb8d28b309d44f35451a0aa1bbc87a544393ce50f61308b6ca8630e3419e8a7728620dbc06d8ae6a86304545d3534597361aac5cc4ed5804202622a2c5450ef93aae755826104be2772755cb6504ea275a752cb8f1c8f09d44f44b5596aa09d435789e096ab1abc5c342b18ae61e843cd8ed505624d14a188217040250e47568e8b1c9e168c036877f1d6207cc1208e47037a50f4a218b550bca511a5aac2170402393c2b9943900da07cc1208e47037a19742d18eb10f421e6c3bf8b5d16aa1d34755841f28b23a92a21c79b07462d3c2f29442a87b085ca2854318f363b54158934507461e84a2f8b8b287a0e3c74d85a30efe50c474f543d8f360e8c5c587a11d5a168c3bf8ba528d62cec2f2943d174551ae745879b07460bc45c5545f8f364d141d187a10cda514404285a30efe517c5c7838f1d25517e2d1866d28bd518646288ef07c61bcaa2ec2fb14d94d163cd945d0b463ab410b9461268a2e2c8f58ae506ba2e9435e946981c62e5a9a2c5a3268a3ab2a33c0e115bd51963f29384a8c35184a2e546384e626c2a30c5a3010951763d0879b0efe517410b805b28c22e943a781d51df1518602d81d50109022636986fa810b19b476f400181120004042545f8e9e3b8aa2ed4071d59516e8f58c26a8b33a9c21c8ea328af01248e5545584d209945a7545384de2792a28c66d1d4d513ea2789dd04e2271aa27c27304ea2ce2158ced51d5e5144a278e9d05623beaa28c5a31ded513e76a805b03aa3bdaa26c6d3289719c437d944991de) (ReplayFast.packedGroup 6 0x17e42fb843d11161e5436986d116f22e7415ac10105b907760518dc5016e1fa4443843d087e17e49ca91570c3d066e0da8645033600bc0c78811103220744358f15272a1bc421f888710ed066ea368e0a833313e439341818432016c311818101e227945c884530ae615c432f8235036a162ca20819b03ae0b8415a9377102220544098829103a23543ea81dd0b16279422994290bb219143d28a7509e206641f283cb29963c3c5ce8f1d0b56505c79184dd09464c845cb419988a6028c78c8199087d0ad67148e3307ca38842d582bf1c6d066e2b894410ae6197c11a81b50b1609040cf81cf16f20ad49bb8811102a204c414881d10761f54a1081dd04ee3cfc0cd8f52856b1e6c3d28e291c66380c1f28e210b561c8471b86ef1745060607889e51722114c2b985710cbe08d40da81808333066444487fb2505066e17685b10bb106062c5857121e238d49e094411022204c866881d0faa16c41f294cb0bb242a479085ab276e5142078c1810b4603c49f393ce8303514c078c0f1030207541d44181836a162c0c0819b005e4ddc4088819105220743f286690cda45142b981dd0cba07cc7ac80612842098404141dd8ae615c432f9441046a432ca108f5904824e5478f419b8cd219b47194181a28a06d42b9858b030238f4017818f10321f9487894e9016619749aa81f31eb9060607885d123420ea40bf830b286103ce3da862481e303c4344865d04d609b45098211042615c4a208e2f0796285c0798df10b46075472082b51c1503ce2e883eb29aa13e471d40f19d561974a628551046a06d40c0858b0ae21914a2080f10cd619a407985a30b4a07542f281d328be066c01793771022206440d8829103a21aca1083c1079a07746e483ad0c2a2034352872d0d9a3c5c668946087833aac32e94e91d5619742178435213a3d4c8678079281223e429994ee83373aac32e94e9298a08d41e083cf079a37140cd881d1022063ca4480371bfd0f06a448e0081e703c42b88eab0cba51040da858b01e615b46e39377102220742d586691d561974a7494c5046a06d41e090cb03ba3c9c5aa8dc89b8f19a4755865d29d238ca2b6c03b27a503ce07886690ae23aac32e944129d2531411a81b50b163d0c4088819103a21ac2b68dc7005e075c3348eab046a06d47a881dd1e2603cc47c4f5185c216b435186690cd6428447c8f5128be13ac1fb887b0df93d46a4d947b09da434a6e3cdc703ba38b22b6c58b036a19a47a18811039e15b27a1c18f26ee00dc712456d8cd23d0c7558235105250842b64f439d560904a558f428adb19a4a558e0881e315c4755865d288253a40da858b0c8a03c42e585a30b4a07542f281d328be1ed433888df10f21bc42b6881d1022063ca44802f1c1515b6755865d298a08d42b6802f031e206443581dd1ea11bc682190e30de20fda7a8cf151b931bb4752456d9b92077471740f181e20f042b64d359a6a2042792c01b00a915b6a3580f381c251ea078c5711d561974a2094e9298a08d40da858b0b5a38d4017818f102203c440e81d701e6437c79281dd879e0f340cd40f38ba2517ca4d86bb28f651ac27690bb07ca4352078ceab0cba53a4a628235036a1914023819f04825014a73944f005e063c07980f1102103ce7ae8f5107ca3d52078c829005e063c40c87e5070215440c088f100c2077466994e103be04340b880a30ada4abc07880f30a11513e71e944f1c4d3ca627586a90df93c5678a8f290d520efaa62cb8504ea277aa2dc275170a53d45c446238c4653b21b7c3a914ea0b84182830b16f22e8c278836f2341188e3cd94c5228a516a002c0050c4553d61e593dca9e717ec30f800591a62364414881b000a063aa77c6a91d4953b6a77868929da016aa78c2e10d561bf2a77c05b29de2e2c4f2825d16d653b6a7694f0a9df016c75594ef29e14e562da9394a9e300e42ba87a10f4a531402a91450036010c0d093ff184e48ec08c8293066d53be75594ed839e00e402a914500860114613923b02fa4ad2a75c15b0ac153a622b845113bd539e5b8827513b109ee13d819aa0170a9c805496581a22592a72c8391026063aa71c17306ae23eaa70c02f29ba4d52a6fc02f00025376997818ea9b30f2c2e890dea9371c74a4d5455a8aa1452a66c71d0be152f6019818ea8c713d48ba5453842608446f8866f1c69513e1f28e2ea86b1b4407785d123f14f9e1098ddb04224f9c1918e41055237e29f3c5750ae6084c6ed821103ea390401082a9052a37e29e7c20f0426084470d519991d6210415382c89b7f36fc13394629b7f26bc1368ace9677500ca1a8b3b13ca09645b545cda2ca513ca2942b187b602ac12242198f361e9415885cd1b7e016c10c917f02b6531441094cd2332075c16e85e516b546662b985710f4a011c12093e7279e06ca5adcb5b04da52ca10cc5cd29b236fc02d88210d12197412081d728ae52f410c83e1297508662e582192331536ea6d9447299d536e135826d29aa0ba44ff54d9a98a0ac2a6bc26b04da2852a6ac26b04da2872724c2ab1cf107260e481bd1c91534e3db9236a9a32f741298a4096b72d6c17d82e913352d6e50482e71355274e4e9826d16b5533e61582e917d1533696d8e9ca96b26cc06d8998a96752cc17d82e9152552ce5fa82e715911a26344826b04da09544f7512d85f6)) (q (ReplayFast.packedGroup 6 0xfec562851928a9099e7a8826d04aa03c42d385a100fa099c73f879b04f6184c32289ab133219744e989a116b6266c2288f129ea31e6c03e826704f603c42d385a11cfe29dc3098645132e098422b8a6713a629a41748f139e26137c8c74f3f81ee131a133c27b04ce3cfa7a1c4df08a23c4a79fc27b29193c8e3bd91a295a75234133c26704da265243bc87715a53c8606d80e1164d3c7e06d94669e3b0e049714b81a9a22e8a4e9c3051323067c0eb48a59cba07fc6e0487795ca09944e047f9a57e099c4e947cfa7e2229477c461da7ea3b8c1558e8084f701f407885a10b4e1e6c30e83a923420b8402d8e7f060a2e0413d87ce8e971fe41298bb10e962eea3fcca07141a1d2e076874a8f9f4844140c0db1e3109ee078807d2342197431e85a70b42016c73f83a9071a0cf40bf861d022a1e6c2b08235060a06d417086130aea15c43d48645039e5104a39919300aa004c015829309be1cb41d6827b02ea1fe43fb87fd1082221c3f683cd17ee31244c880ed25ba506c0518453079e10f49ca8281016e018c3e743cd8d560f323fcc4df250621dc07084f517e10f363d787f90ffe236c47a82cd8eaa1e3437b427b944e281c52183cf079a03b436987af0d5609ec97282cc9b9b3c746d781fb1b993c7610881ff1c993c664e0825315ed3c5e06d8ae49e2b07fc6d94f138ba2513230ec61d00b538f633894490df928a60248448914b0aac15f8e848c3b01f407885a10b4e1e6c30e8e3d1cfe237c32e83a902fe46842b082e109be50c41368a091452229451c84f51d4b03845184e7f8f361e9418587209c7b1e6c3d2830503ae1c840cf88dfa8861d6612a826d13f5187603e857101e2184c2d085a907520c140e782e1234205fc2d385750f521e6c32285d10eb21874a39856123260154009829311be1cb49f88bf387c23af246fc4f10ba21ed43388bf311be1b4c368887911de0fe437e849f1c7a09b450284f5140538f65ba84f516ed1d6627885d100fa468419e83a905c21ed407886130ae615c43cd86450cbe38f407686d301122fcc47a88ed08ae1ffc46d91a3021214643bd816f27c248444df8759138938f6a4f8e3784aa09b44f54e338e5e4ec2717c7ff1c5323d40444a5781b6295a03ec07d0b99371629485588de30564289407d8de201f46e2897b92f62a926e3d241087d25ee13489a880fb1bc46e280f10b42169c3cd87a500fa09a40bb897b0e420c2438f82e109be13e4a3c81090fee22846e3865d144e281ca3f8a369b8f1a24378497b8de237144bd84f1298d2fd627884ed18b125ee03e81770de209a46e280f10b4e15c43d28689298e1974a239441144e382c51b897b29a6039c26d84f512ff0384517497b86aa150c52141dd86020bac5fa40c9841e08546dc407d9b8a03c42d085a70f361e9403e84df09e21c7c615407d9b8a1bc407885a10b4e15c43cd87a50d12286c32e9441181e01f4a63872106121c7c27c82e117d251e46e38c2080fb1a2432e8c0f143605d4a478235036a19147148e0b1842019496084f501c23062032ca1b014615440ba897f12f62fa40ee838101da4a0c3fb87fd1082221c3ed87ed283610f421f80c900ca02dc1e7939500fa1f3a714c2e105de075c0cf8be896d72d5476f46f19b8a2e2c07885a10b4e15c44f2825d16d61974a208a750f361e9437884df09e21c7c5d146f18cba2e443cd87a50de21c84184871f09f20b845bc9481173a371e94183cb0daa4ee2378c65d17222e2c0bc8ba306021bc40eb83111c162e746e392c09c1703bc41b916b0211371e27a91969b8b173407885a10b4e1e6c3d28cd10cba371c1358275298a3714a2f872106121c7c27c82e129ce137c4f188a528f537166e38cd11b8a03c26fcc5390ab137163dc86130c8a197413594e90ba219c4473886111be23bca3d8dc502ee13c437e82bd0729371e668865d01e216842d3879b0f4a371c39083090e3e13e417084df1bf209b4509899f13fe229450b4df9a8f65314a7388a51711371e2b88cd10cba5104078863d1b8e51ec6e4c26d133d371e32e85a10c2619146e3826d29aa284c50f87b50ba213c4228867111be23bca7881d70322067c07989fe9b8f184c32294e913ba517c75287b50ba213c433888df11ca23bc446945b1b8a524c79492c109ea51aa6e2c5a105c252ac0eb4cd18d123aaa5f9c7b52895229607683cb0daa119445288a911162004900814b02112fbe9fc90aa96ab4fec75a483789e203bc41b488981da506a2a1c7a10f360cf41a987810a86270243bcbef10ee2fca0eeca1b17d22a9407692dd02ea077243bc3cb0e5920de1e5880d8da21192396d3f31cfd1bc60cf8b7925be13c442387ff25051a960a9843e81e7174427880f28cd71a2475589e50c4750fc5c545f781a205b22d8d13b10b10f062738b9e86df0bcc1718a68843308dc79f41818b6a0f42078c21900b6188c2b981810cba03c41098ddb04224f3c0f88323054e37e2078c0f113ca19745b5825d06de2e2a0eec4f1106d066e14f92dc830308643118181042608442b8819b0b4a389c71a944107c238ba0cdc5711be2510471783e91c6906062b985710cbe08d410c805b0c4603c40da858b0c8a1e944f28b910aa2028c22981810b96168c2d285e517461bb45d287af03aa074ca2083a917160df40bc819b03ba4ddc40a88d50c3e) (q (ReplayFast.packedGroup 6 0x1b24133826d0c8a1fe45228a0f11c61ec43988a09257a28e4a318ea4a1db099c136875b1bb7036c4e1475b8eb62bfe3cd92108eb74704329875b1e41280606d80e115fd11be293846f0e891d6e3cd921104ce1d6c0bf879b1bb625f629d855e8eb725f48d083a905c20cf40bf87b504ce09b432e879b1bb6521426f84f514021b4c87686190d561bdc47688db23921d6a876c7b5145643b451d4a018f6a280450290ed8ba248026edc26d1b7f03844c0c0db137525f647180db1b7d25861008e4e92674b6c96c49318f421e6c3bf84290f01248623885330a2521de07686d312c11f8e3f1893104d225f23f1c26b04da24aa311c623130209a4499462384d609b449642a99b7e21da133c2a904ce188c02d8f510bce1e6c3d2913b12410aa6154826700b63d443f180e11e2d2fbe3d293ff22960404a02929f09b925761738b709243188c327864d00fa24844ae4a6fa85e0f6a4b1c7770d8d25362db85ec8c47258c13382a9167627947a88622927705cc1a783949273376c5f742678552253453b90ed0fc6258c53a865114de01f449d893923ba193c15486450f4a11ac53984e514ce02944cb826708a64b1c6e38a68a82f05cc1ab88fb11ae4ee2876c94d12c629d492490ed129b25344b18ba301b6492457353f981c22e624a6c94d27f247ee3cd853d23f54fe64a6924912c6465a851c8db238525364a682a901b64fe24adc5cb0cfd256607784f121452486327864d055201f4490895b04ba25624adc64f0c9a0aa403e892123ba09744ad53f9a7f226c29c8c1cf05bd3c5e5c38b6704ba27824a6cf1f129a14ec8d1494d9e3e0ea4170896300fa1e9478b86510c9e036c56e894d12962ba427891dd0f5e1aac2358ae125a24e4441b53fb82b6136256cc34f067e2b620d7c2db05b203f40d745458d6a1e843cd86370a89342e18092c90d56342a3f1c7e3132d437e86f8b8ca7f32b6c12e8ad494b318dc3be426784ce29629fac4f925814fce35a877ca7c717fc32153cf8a8e050a9d8c18703160b62972c609279147e62db85e892cf174437c496392c60aa43308cd12942036c4b3853d2345277e32c93e292cf2b5413089b092c70aa44b180e12941258e5b3826113c10aa632982a900fa016c9728a750ca627944b18967237e19745c8865b0f361e944ef8ba309f61acc9d892fb0e3e2e7418485cb01de2de436a845309ce47e24efc65313ca19745c8896312ce46fc4ef93cf173a4f9e27481751c154f3e32e865b0f4a11ae27a846aa7631e949d852e58ca60aa49728b96a7731ebc35486f6a5cb194c15480e114e94b3e2298dc6a1af14fc3c0501fa8de4b424efc2e1060252b24afc10127724c62154c9df279e13ec02d8f510cae196c32e807d0f4a53144af86b325f60b8418493b128f6539c96783d725ca1b5427383cb28fa3b1c86b88a90552212480f53cf80b6277c7a8947b0f36484478f531186ba2b6a7a8c17f25c1278e4f18a7709da2e624f1c4f11ea1277e4ef947b13be278ca2f4e29a622506a4efc9df09be194c0bf91a1286238a4a428f5189d629c2714c653234205fca1889e389e2277e4ef947b13be517c3da85d100fa196c32b895f0cba531432985e900b61e947ac80e128d648047148f5113c538a627a8e290622418a900d201106d3d4613a81751ea138a627a93ce93bf194c32e94e900b6191447183a902fe468417094310ba21ed44ef8a6f132e29a42a880a30da602246e388eb14e638a487684f5290938a63cd86450d924674535931314f1277e1d482e127ce521427a8e2913be278c4ec883727220222714d2cf02ea042477387ff1c522dda9f3d3e701c227829f3d13716eb03845ba53cf833e04048a093b98d3e0b7a9d8c4f708d54d9e2e892dea643067c18482b4a5cb2e2413a89e292bf248413a895d92ba257c2c4446b88d603fe26c84d501fe0f6a971c3b9076a135294fc18b07721a7c2c448e3860a4a7c0cf88e2a5bf0bb404452bf8a52157a920c03900b13a0e1558e82a4031b4445088eb0df5463e2cc818ea2d7114c0518dc6a2af1744a3a513b89f61acc38f50f19e3e43b653880e3148d1bf689484da8df31bf43c486f892471de43614921924624842c450df93ce09745b64f5b9eb652c286ac6a90ead2d6635686ab16b103c60788acea19301c40f950a5a1da42941f290c89eb7084c7ad4dc781ee371a867c0ef246d433635586af17a93c4e78988fc9eb73d6c0fd8ee0a18b0d5418088faa15723bc46d82cd8d560b326e3c3cb0daa371a851c35729a516c63d792c906a21aac2d84f5da0a640e41f290289eb30bd4a2e4ddba7f243141f490a280fb01f402d89d38bc6274a410cddb10413d5635e948a9ea72664128899e9ea3382c5c447e394ce097453640878fc6021a789c6d3262539fe17083050dee1b4c4cd4b5b81b6038457949d38c6619fa163c84110960b1c11b831a938f0c2c45f426393a6271c5ad8263049e27ba5adc9dd04ae275a4e3c9d3138e272412889ca93a7274c132826f04b22d924e9d36704d2094c5a1427b82020b7a133c99704b2299a078c9b104b22b5203ec27b04ce29d403e80f10b42169c30987a10f3619144d4918904ca19745308ab11cfe274c2a880a3159252cc54983810da605fc8d0833d0ac218f426f8acb08a61ebc35586f711ea23ac476888d1186236c21e872f0eb6) (ReplayFast.packedGroup 6 0x2f728e8d10b23a1488e9118a4095932b24544826113554a5694a9373133e097c4cc5295954a26a412e8a86a4770d3c5f55223a21628728f5c6d317d512d689e84b4a39345fc89dc15b05b943b63d0879b27e5431606d89c0a023178c31a867ea017413c81683e120793d4e18881d69e871ea42fbc0cd0bed3c7677882a720213c6636886ab262623ac9814f13a7220b6a752c075161538f630e87cf07d21cb2719c7b7072937262e887b51c79371e362877c87bf16fc1ef4cd1a12219a48474c518d2a0a4a5f5c7b729492ebe3d08223066e2c2a0eec1dd26652eae3db94ae88db11b426c4b81a0163baa561c1d1273d2ad655a84e709e213b46284ab5956a2aec2708ac2961718240fb4ac1852a4e7a537c5a323f1283e2d291f88023004491149f78b7e0f5a4d7ca4f06ba2aa22c2d3ff0b091bf697186fc92ff0cfc1a78351161525e60c4822e92db16848fc4955925a097c4aa496b984630446e38bea92ab0d3c1a88afa925b0d3c1a88b3492570cec1ba4927807a0262492c0d1064a0a3a489c04d07b51a9636883cb0d4a1192454c60903e51d2e03a816c8d1309f48924027804e009491491dc8a8b509c75381fd1ca9093e9d8897882430c044ac406580ca099c0908251242a1514090826704a609544d4865113421544127899513560e0c03282510c8a26b43d783a9258e0b844cd86d32382268c38c91a309be14a49dc8e33134d1516032812104ce09444cc826d150e15149248a488a8b47040718a8284a33d4c129826914fd048603281210a8a09443a58b812492470452b425184ce01f434487e30ca2193c489838304a60944509892d125602948ee92491372283c0b78a130aa21e6c3d2853908d6157c50b8159106e03bc8be88a91012043c50c491384ce1a243f1807d1226249c4f7892513fa47740bb90c510b6228c92489b312aa03744f949558d1219444f8864f0f4a11ac41b89f49227099c344864f0ca21f8c03e879b0f4a09a40ba8bbf12d625b48ee924915de244c29c846b0ab22f0c26f82fb1c15244e06e8bc08a8b019413392150d12151448982692492254606d8aee922715141338065242a1f8c34489ef060205dc3db834d072a216c477863711be19fc35184f10b961be22a2c26700ca4854344807d04a609442a248df8c6e1bb22a2c92b125a47742a29249137115162a281250c9e1e943d4890f0ca21e843cd853f0c6e15649eb8783243a13f434a869306e205640ad833b14de13723f1c7e313f609a45e347e384a6094450e474b84ce1f8c129874b249247046df474b8752237c18282670fc6094c170812100ca1e6c5218a070da613c406d949d1e3223ac36488410e95237e13387e304a6093c03294032492036c4d747e382420194133807d0f3619143f188df2492244a4a4c9eb17564f9c5d749138c9e19441d482e10f4a036c4aa895113662bc48ee80e115e611ac9f38af491bf0ea41708bdf17621ebc0708bd301b63c6436494631776327c5ec47e387521d6e182805a8c47056c16d412180ca099c13682550cc2334446f8121233a150e06d89b28243099c12a826d0cc2334459d83a9060a27ac07686d305c246843da89fd0d56048437b84df09de4f6c29c89f2824327f430c833d0f4223ac476884111b60b2c96a875504fa09fc28c872f13da27dc090833b28aa182494a406584ce194c3ad806512f601943ad826704d63722032c97f12921d6c329865b0cba099c03e87a5298e188c3f191bf05f6019413481770f6e289c560930708d6150c51b8395106e229c42f40658ca6099c27887a50b9a01f43f18623237e0bec489865b0cba08d43228c0f1436523c9f380651842067c080895f05be0f6c1448ad3803202ac91d497f80fa194c4a4875b0cb6197413387a5298e188c3f191bf15a609a40bb8a271486431442d88a3106e28dc235897e95a71e9413386530eb62524a63807d0fc6188c8df82fb0cb619746078a1b158211ac9f38c2095831e6c90886531e422526133826d04d61d6c329865b0cba01f43d294d50c461f8c50987b5237e0bec4a4846b09e217449008a1692931d6c133826b04da2524560854b13712b06133826b04da283e06e8a149293252403e865327c6099c136826b0eb6196c32e879b29aa284c50f8619141e518c8fc8a1707ae5362507c2670eb609ac1368949143e01f432987e30c4646fc9f1826b04da285430c94d50f3615048fc92ed0ba213f488294110a3628624a4c26704da09ac3ad894781b626e23adca0f0eb6099c03e8ad30f3605ec8bf82e123d60cf4364919d0ca619743d086451292251c5648ab113522b2c54d91bf0aa209943d7873114c2238c54986d31e3a4af4562940b15812b4e3cd8a0f23d60cf4364919d0eb61974133864504da2b4c4d589a1135a267447187b50aa21864355873113363c4c3aa4a0f8ca6283c3ad82671352099453088e31526197455880a300fa251c4a491bf0cb619143d28b33290a11ac26f92cf15812cce52a80e31571283e3ad865d04ce1e6c322826d15a626ac4d088e30f6a46840bf83a90aa2266c19e82e10da6283c1b2899d1e3a269c295855e941f19744d089ab0c8a26b430c8a0f1e865212507c9930ff3038c4d1475b871a194c3ad87f9234205fc19e8a0f233a0452507c6530eb61fe406d8b328ff31d6c876879b02f645fc1708653233a))))) (q (q (q (ReplayFast.packedGroup 6 0x25e40748957161a0bec9f38b1113a6162423593e881d305d4180825d0f6e2bec4a7895315e2028c3558351259213c4229885b10be216468594d311de1fbc44688db0d9a1b3c07480eb0df202dc21e82cd01be173c9bc45b18f3626e44e189c502624aec96487b710b6216447788db12b6184c2d882cd0a32137c2ac495ba592216c47786ab09e2256c37c4b3380ca02241194b15831208aa4e9c9d302292c061ae8a1e95ff1cc43d786d304fe232442692f495eb529c919419d80820672575c0ef203d045657f8114959305f492e4a9b860a0ea251cc4572869287606d8aea90874e4c4214a198a761e024dbc0ed05de534a045c08b269d02c6147801b016126d61a38349162d25de545825d15511bb629d8f5521da4772044c6ed011248b4032496b9e422cca4a4c0e3132524de337866d22111bb60328097022b019408a893703bb4a5437681dc928f4d8c4a48c18858f05dc0b789b8822b019408a894712d60b1c1d491a105c20c1419e83610e32137c4bb8261153525de5248a8b14fa3c6453d42c792d6019408a894712da0ea48d08719060a0cf41b084df12ee327c06d8b35160e2c0413f87310da603b416389af91d652724bbc6450f6a098406d8af509ea2d6a4b6c2e1075125ae4a392950ddb1bb406d8bb292b3281412e8bde929309745e9494780ca04540ee83a923420c141b0871909be251c4d48993133626b44ce87b50d5609fc97a8bff1cfd251e03291a106c219148628dbf0a7217449ed84f5136d250e4a18a1483bb077494a4943945e097c4f9493786da468208ad1d11592376c1d48115234124d67ed82a71d1524a69f98a1e8ddb09d412e8c9e8117022c13a93728a87075c275c03927a5093e58a825d15f102260ea83a9011102c60588f428433097c4d941dda57a150a044c1d50f4a02249ff94268273035423d41318262287417d899e82630bcc17a89aa8117502c5f440898b6e1e6c0ee85e30112137c0458559128204e429f8130827319443d2813909e213aa09cc4df0ca21e94911894309ce451401c94410dfa308a098c25d026213c449e4131936a488a045c6510f4a022c278891f12364e448ee408b8ca21e944d58937126a139c27691dd147211ac518408983ba19442f1867700ca1e843cd80890a7e15642af877d02b2023c04a936f0856502402e8693094a1b12044c6ed0b6e075454a81dd0bc604c409c86510c9a19dc2e580650f361e94717808b1c5e194403d824f14fe2aa454e89af151a1ebc22986d301123a4c80e919904460862376c5b703aa2a540ee85e3026204e40ee86510c9a19dc2db80650f361e94717808b0bc616dc2e58949140504e632886450f4a250c4bb896b23ba11ac361813904ba30446178c1b08a61abc82b41398d862f345f090cd08a6415a098c1dd0ca22a54032879b0c8a1bb409889ff133e287c50983810da61ebc06d8551293a26e447592b111861cbc50c41318f3601940ee86510dda19342f186770b6e172c3d28e2f1252022e048808b02fa2504929853d027204c427e822d03124d5c5d7912922c6137448992b492534aec9f6892912b11bb64d580db012e270a0eeca950b96019494a8a6f12da1bb499991d103ba2f6c50d89ef012e251a5edd2d522a52ece5898aef84c22bba502cc2d04c22f22501c5b70b9609740bc893d149229ec545835712d31b4c1768bea849f05d432887a512d21ebc7739137049e2bf45f291dd08d603745f1496982ea2fb45e4923918252526278825d14060c0432887a525aa25244b48aeb23ba0d5c2358bda94070c0496a8bb4936b097457c8bb317c20bac07687b306ae48dc273939e92b3267c50491eb133524a6a0884f10ca21e9496a8929141626d48ee895906ae28142358a02a5ab05dc3db80ed28de4b7a717c01f284d07760ee84f128524b541308e2ea85313c413a825d0f6e44dc5d841dd86020bbca0581dc830301040c05427807201525f7c5b70bc619343288beea69f27fc8a9d153140d2826504934f28230c0417789fe941328744d582eb1411502e1308ba8a4734a0c050845324714b3e35586ad14654aee1a8834f13892f6e0bc87b704ba38cc5f5885b0da623bc5da8f291759280e5ed87b702ee38cc5f5885b0da623bc5018f291415261612e81791c6629241ab8a8a92ef261412e897697b7285406e89b8930714e425d496ba576260c12e896b08a630424c1d2bb17662f349678bda92e705642af4943930609744b9493f9286097449f4115871a0cf41b6839b02294dce12e8bb0a2a7097c4f54a9b94aa2a4c5658a9b1e331b4ca4e810d0e6209fc8a988ea993f036c57b4af595d62bb457d8c9f15e90456564811504c2036c57c4e2f985a38bc5f449b7a6e626dc4d489a5135a26743da8f18936f43143da80db138a26f44db8f198a9e3c6296ad2d517894fce4fe825f148525060be856089d7250c4a091dd09d6139454f8a8588d62a8249ec6510f4a24fc49e91dd09d61394541846b15094e7e32887a512e625dc5ed91dd09da11ac5ea539189d613944d1846b134938be94187af1c5d4dce6ed8ac8a66747442789294a5b344f48a052d584ea1ed489b8ba8a47705cc91d52bda18a251e12f8946a53f19dc4b649f5a57a4a7c4fa52bda57a098412e8c20a57b2f0c13a8bd8a53f285c12f8a36a4472a9c12e8a88a3a3488c8e88c2b04ba) (ReplayFast.packedGroup 6 0x1a6c34b87aaa3d71b7c3d5869b09b920ee32987cb23321a0a13bc2112782071440a883b04ed473e05381f4a333501c1d45183a39616ec48980510d0945dea728276a2a71a4434787aaa253073c02d511b83a2477a88cc73b067543fe137817908a602f2876c5a10bd1432e36c86d70b11431622b87b910c645dc98050bf8732054c42d87fb166542c61e48464a03f05e480f509d867a4682829c17901461ee43238455239d410629d8558a04f059c226501fa41202f2721c2750c692d3e3288b478f921a0a406c0ef09d22032599c17502112c563c8867493a31b6c26d49cb807a4ca24a1c9cb168e274412e8b4e838f251c4a141c1962a2ccc0e381c11c853f6e30184149fa7170c3d54f0ba83a17a26e3c5730b06371a5acc7cd25d12d5e5ac8b56968710c49da842c9397272c13a825f1391272e5a18261139527de94d824b0cba27da6e3c7371b8d2d7e987802923ce011c1254b5796ae1abc5af41c3836e070c7854fc586920d445fc4fc382f20e5a7d6d32f19a53e5e0bc87b925d60e5a31cc7b50c713d7685f848721613d562be86c49963169c65886429e931a4c23a4f438afa17a2588c54b0d8527864f08b11185709d41348b9693c3278450a4a41948209a45d149e1945e09ac4f04b11970e535c60c4953971a5354615494f9622254c4a74f378afa244a501ca031f36127c7e94f2f89363e5a78cc5710af6190a02bc057008601242264b159ef62c547304cff87ae01361ee804d089506b667581ad19fd0b2e7cd848b1f8508f632087848293180432141478292051c11e40e990b6215c422884b01d20b2a77fc09702853bf68868f849cff39fc33e4ea58f421e5c3404e7f8bc2176c8c24e358bba178c8c24e2f8f8a1582704c5e71bd71f0c3414ddb8bf2084c8b04dbf8b6e4da264fce731cd6308e1f48e66982340a41f890528ce73d74339903107c241024e9c82113a525662cf895892fb1efc4be48438c26210a163c175058d2ffe36e932091130bbc4444bef8c9648ca5f2c59926ed0ad637382b497b7171ca5b4bcd8aa24aba209d2b708252ece22b927e975f382470083e51bfd2d6e02494c096673bfc0dc8e72923f19dc48f4b1583763bf24e9d11913a6446c1028df280b3012402c4b11892a253a586cb0d213a0fac8534b0d87e20f8c865412380ea0cb40688122961742541f7907695ff0124a024afb87c60fc41f690ca95eb125448b4af19d5a38641028f4a958747142164aa187c20fbc8414a9d9f9e0fa47d54a978b7e1104a204a8582c2144a540c3bf0a42219e45b8866940b08147a4497792ee080c10d8dd09407127424d8fa093a74464103911a8b9f173c905498582ee47f22e7d1ff0b9d25e6241849121fd25de72882091b651f5e02087d692bf3b5c4788e5c92b7164c88449598b2e164477b49578b2616642cf90c292ab255424f848b20bd255681a848d2055254e24f8fcc929f3e8424b8f98927f3f14246849f1f2d24f67df82071e65247e2db891b8b4217b2464c241115121462209182909b087c90b41398d3e04e2421c597231920d6a5d82131c6a0844a5d46ed9cd6087c6f546cd84161b32367c82104cd16c636785b11f3a0f847d646cf9f2a3e941f28fbc8417082c79b82031ce91b367978f8f040e398a339cf5d07de0fa4813464f9c32087c756464d85da0c0454946398ba219d231ac7b90731173e3dc86728b630fa41f78f928a6347fc90544cb840a5382235c1e302320d9c19c443d8e5e043c28e84ca8707169c9e8424f816225541ae8bb2847b210ca0d42318f5218240fb8ea500e205b208ad41b01d3053c18e40b192b209d450240898a621df2008c11524920042011c6ab0d9a4b22008c089022a008c03286390c9a02c400889d312f208c4044811500ca18e4326801101d108c6376801f00a903a6895853f086902c60328115004618e41b48b3280470454032863b022a03a48d0806506c202241188065011225e408a8651258e46841b0817f01621ea438c91a3235608bc7528b0b00e20064010802302da504c2678102846318d412740e9870603a408a86510c9e19340448065244624fc2e78375162a1b3c2c4823d0c7608c211ec977087a1cc41bf846b014615443d785b10c8a1e940ec8b0b24aa0064428884b109a501441a885711921b44369891b14fe2a84546823d0322257a48dc2f513091b3e31a82328b9f0454032863b13a603a41c1922312ee1ebc49f81150ca211ac327864d0112019432289790b1219fc2e585cf05121b3c12e84530d56246c55083cb15ea4c0a48dc7a517de040456146cf92ee193c53f893d05ea261435586cd91ae1be22e7d22312ee1ebc328846b0c9e19143d28311152a280c2e784530d56415c3668a850d851b361e584e515ea4b422e7c9770c9e29fc53d893d130a1b4c46b949c8b63293c12e8a4888d72a0412e8a9c887b2a5c12e8a7c870703a408a865100ca19144c98999135626b44d083830aa210f496391a113360d8457f899c887b03a44c989ad133e0d5c9f689ab0f5e246c48f81150ca2193c32687a502624c54355885b10b223bc46d89d30b124e44a4e92d10f1a26948e1846b0a3e268a166c4f1250502c61478021016103a608a80650c76019407491a106c20224127c22f228a2c2a074c11500ca18ec06d81150b62093c328864f0c9a022403286450f4a)) (q (ReplayFast.packedGroup 6 0x3212644c0c10942468c27a8c7f09be017c02c854d18fa321662a8ab7088a305a640cd6107c23532242c05f00b212146b98da30fb2106421088691a9a32342cd942c98ff030427c84a098fb12746ce4c798f8618dc73f877c946b3674267c5e700b5128602f854d0a9e468c60f84a118be494c5968abf099e318427d889181ba3132442d1fd08e9133e26f844586021112250c54d0a9e133a060c54d0a9e030420e85290aa6128443acc5f099f115c51a44a18a9a153c2a891351871030620b80c1083a354420f8c7d0942017c6a6802b0aa2153c27c85e90be216bc2dd85bd036a34e4665804107a221d4652881b17c91286060805f082e353401584f9094217bc2678653002233b2267c553252d12862ee805a88b347e42f485bb08990306294845900be00ac2aa80c102c601dc20a84f907c212842268c711ac112862a680590a5213d427c84590aaa030403b841d082a137c02f802b099a0f4c24f8ab718aa224422285e906024a8c60b44458f2605340aa878b2271030629480590aa2153444284a10182127c61940c1910a1334060816b0f521132060c529110a133c0b68445015a12842a991fd018211ea638c65123f1221602c88851926016245ac5510a9a13d4619489180be01646c58885891235cc3ec8d22902f16e436f858888b3104402c85510a9a103427a84f90a7e30cc204cc430d52311202fc05f00b20fbc683405f80be0f1601d926480bf10241e2805900be0fbc01583e91a72357c2428817076510261e283ef00560fa469c84ad07650f1602c805f07de0f144428459081212141f98d86910b0fcc6a34459878a017c015805907e6361c1d9841708fe35ac6b99131080110261f98d92878b0fcc1f78d47078a322420484251b25102602c805f07de351c333858f0e9a186c20d8d6a878b016402f83ef1a8e199c0158551076611fc2538d93198e22d4448840908b1017e02f83c507de35421e2c05f078a0fbc1f48d631a710f1602f83c507de31f469e889318f222122c5c3e91a710f161f7805900be0f142c58c7d07d234e46388d451ae6227c63cc81b1b1e3292638c049099a4d0c9cc857d0816030423e458b883a0fbc24e8d48878b017c1f983c4881302cc67d43c587de351a02fc02b0a9a0fcc1e284270846106402f8c891b2635ac449888111720ecc23f92e880bf00ac2c5802b00b20ecc2a684a300be22646b98c851b12359c4498129110222e4291405f8aa215342a7887f116e31fc6458c810a46100c204812b00be31c463c82251c0e4eec3c3920f09ea30e263fc8b710fe153444992e91ad90f161e280588bfb00f4895458b88fe0eca2bcc7c50ab115de3018588881f172c34144098aa2153403385fd0811030600980548057016401580c10b520f1615f8cc28183169406082bf197d03062c583e907e6199c060840f078a15dc9328d568aef100430d88810fb21abc6b9440f8cce15cc2c585710aee15e465984010c3621bc3a688d3081e457c2128c7f26863222659cd6b2686355a30dc5f90802220c30d440f9abe103c9a045798cce359c6ad85f908025104437878711a6457c8ae861b190a07e4103874d084a4f2466f40c187e60fa40608578902f128c6ad45798ae20afc2bbcca9196e4d0c659440f9b1213346c940c188360fa42bc85770b1615c42a6854f0d160f142428417191632ec6af821f005e0124a208817081e1f64060802888cf1b6c38f40c18182119a6cdc4431225363e9e08cec805700ac02c48938aa215344494cc78a9a331a6b9c54d0a9e1a2c22f4521836a016a242c54d0a9e1a2c242852127d6117a290c54d0e9a1214290402b8056341a6b1c049284d355603780289a4b01b40144d07857e3292015c3ed07c200ac15f8cb6805700ac15f8ca8998f1d34290402b8ae24d04266802b19270afc659402b8092162c2a6854f09121a2c22f87d910d20efc0158054880315442a685f90801224e031840280b301646aa803507de0fb41f08da71b36358c2dd9341099a363c24592df0fb221a41df859f198d016601d92d51b52224c64980591b3634942b8858b0b4a369c66383e90066358c0249341099a363c6d087d9102e084c6834d25a5aa36a42a8854d2256106c23f84a31ae6363c2fc840122624b7a02cc03b07e60f9c6d38d6300b2075469282b3198d368696f8487084a3682449c03b25aa36a42a8854d0a9e00b444993172256369c2b8858b198e0fa41f9821f1ac6366c0249341099a363c06388170fb24b7c23384870ad63684991841711a64efc6b94817902e451a449d2fd11264aba980c12927164b7a957c03b25aa36a42a892aea5fb11fc2a687d911724b7c6c784a71b424ba60948522a5bf15342a780c708c14b562a8854d0b52109c8958c930846106423f8da11ae604a40318523080621bc45952d1889a30e295ec7c90ab14abe95e92af08b14af63368d06a55f02cc68352878f820e8a203c5f9080d49fe2cf9286a4bb1ac435b89dea4630e2436e87aa8c5718ac918513789e244da91cc175275d48ce02892329cfb4bf42ad45e18bc2176c2c44e398f9219442af815d08992296452821103f63772715c2bf1cf9388e7118e2b07ca38e2919c5c707b5488e3e783eb0e59485e37184da920f0cac4834e7d855639f2905c6530d0a473e8e78246a41349bc14851ff848e092405581b0a3fb) (ReplayFast.packedGroup 6 0x136423d8013249e194402c85e700ad145e2d385a30cf512de1cc88d70de91266361802a892745fc1ba43b9a7c20ee2240c5a30d7d11c632c83d30899104e64083ef0b150ee6070854d2422038c52943b7876e169c2bb40c1a2a61a4c347816909b1017e01585ab0b46016602c8d4707e6353202cc3ef07da3652015c0c100be371402f85290056030402f84710f32124c24087c90f2e01642a8855b02b214542098c3508ae2882015c0c100be11c43cc8493090200ac8958529001e00542ad815b09b60ee41ed44938a4e08ec247c15b0ab511c602f85510a9e11c424787c527c230f2247c0c11b8a017a238c05f018201642a8854f08e2123c35484930ab21584295815d223a30fa249c059091e1aa402f85510a9e1efc2bf448f8182017c2a8854f090230c429385590f9230ec22b8a2289034f8402f447180be03043cd8dc48827104c249848f090235242858d448827351c24484991b0e142c6c940ff88e21b7c07f43b980be030401586e30b760ee41d9803b0a5e08ec0b08412894312846a383e11ab912861f383ed1a7111163cd8651129a47e40ea87228823058c221851681a70bbc89b405f818215342a7805f01a6318471787c502fa37e455f88911659034e2a7854d137e017c63180c101a601643548c4d081314e425b405f937e034c060805f00560164250847f0aae237c20483d3145a10442f487c90ca2156422584170889237e71786db27f5128625088de931b49141ca48df8182034c26c815b0ac21f243cd8e2f0ab6059c26a89bf0056016429c88df07a6112c2f484170771128606085510a9a1e643d285590ac20574250844b0a7230ca250c0c101a61e642b0815b09ae0ed42ac86e30db61b7c4df802b00b214e42a688df131a12824dfc0c113171efc29f85588c371efc82045578aa215342ab815b02ba05f426d87a5089a186a4a2caaf0e83037458e45579c5e15843cc879b0f7e136c81388de81a7030401585510a9a153c51680d30a7215642ad879b0f8a1f240ad85570bd216ec90b92d08aaf030402f8d9507720f9c1e192651ac10ee6060805f1b2a0fb46a640d3818201642a680d30ab21f143e487bf1315034e51680c1005615442a6854101a615840af85570772186e5578b1d01ba30ca1dcc6510771155e2ab80c101a615042a6854f0e7a186c62f86db25f6501c38f461b8a9a115c4df80dd134d155e06080d30ac2057c29f8a2d005601642a688df0e82115c1dc865112890ee61dc91fd089a112c23a847b07a61034012858881a714fc51680c100be00ac02c854d0f361e743e285570f92237c3a080d3089a112c22b847707a6314c2f4861a945b030402c854d02ba156c71785610f921efc29c898b8e82115c4a2cc5318ce1aa463448df8aa215342048c328e8328b451e86a9147d186e63e8d95082e124c6a644a1881a1622222c48d093e3512208c48d1b1503062a8854f0822111427d84a101824f84618457fa7c230fa060c4450f8a12849588411018215442a7857f02b205742aa85150f42112c55680dd163515fe25084450f8a4afa250c44509f6104402c854d0a9e3134250853f0d5e318a222c41100b21114294854d0a9e318429c853f189a1aa463144458822128406093df2346104426f805f0aa2153c61e898b1815104606084df00be00ac02c855109f21044222861b11be31f451a84090e8215fc2f4857b128a324a3a0c05909f21044015805f09be030427a84450c36237c63e8a350812154492987c90abe056495b85150a221d0426689451642312c28f83b31a920f846af4a358896111c0ae83d30abe1f242f448df89f2104429485411916153456380dd1661186e02c802b00be137c06084f9082211142a6861b18fa14a4204865119163232204c5510a9a102230dc5510a9a47e494f85b70cc2194432985ef002233cc68185950c361aa43a68c430a5233f2222c53f243a468c63e815d14b21114638844a888b15442a68c43155e11146064411882213e427a80590a9a14a429f8c550d56315a39eca2d08ae314a242c73d0e821622208c4f909ea017c2a891a3190a10449f08c368823017c26f84f509f2468c642855127c23222060c0c100be01642a8854f18fe102c208848511be30f427d8c7d1861237e060805f18fe102c2a784110aa228d2242c5510a9e104463f840b00be030424288df187a28d68d18c0b09be262e2228aac91bf153c2a88a2308ae28d461d44858a9e154463f840b0822262c06083b700be00ac02c848509f61f1461892b114462c6c22b851f187630fc46f8c78890b153c2a891a31816137c3c9814d187a29645568c3f06021d445f5441198fe102c060802b00b21544208848509ea13e452c8c3719271abc6254485882231fc20580c100be01646ce84850aa213e463e8c36882331fc20580c109be017c02c85510822367424291a318fa3222242c05f08fe11a42428d8a882331fc205841101820edc26f805f0aa213d48d18945191330242228aaa928b00ac3758a592346017c02c85510d5225142228c1294b348743df873902be296478549458aa22acc4a2921d0f7e1ce440b815f0f56237c7854c7f8182017c02c854d094231fc8d18c89190a324c3568ac6992700ac2a8854d1916310c64983d30bd2494c06d8b30992738e4646cc6708ae28f2645c6ad00b1321627a84df0a9a))) (q (q (ReplayFast.packedGroup 6 0x2eec13f8bb084b7096c67581930dee0e1c1c5829b03aa15245a0429b99460a5c0ed8d0d053634622a4c193052e076c6868ceb0dee0e241c5827f167d0a5e0c9829702224a820c9cca319d6152463d825b03260e2c1c393511a7604446a785f9052e07e40d58be50efe2044334881d10de352c9ca84051a6e10dca2b425b99d606ac0db8ca28327044467581ab0f521e741c483850e82095c12d81930d022fa23a0c38b070e4d4469d81111a9e152463d85f9052e07e4675874104c2328c3bfc599192a2f923a0c54918f60e2c1c393511a760a5c0fc81111a9e328c5f2802f28ca20622a4cca30d1a1d04693429782220e1c14b91c5264a10ba14bc1111a9e33ac66c86f704021dfc693838907162d841c38b63052e09fc68642978f460e1c3ce838907160e1414b937d1a86354c1b98371091a1df42a48b668eff0e2c1c38b63070a2d943d1879d067a0d0c18c8b6f1a1a4df43bf411199d60e1c1c5838502221e3c6648cd90dee07f45b2833f16c51e3e6518111070e0e2c3c78cd90c0a07dc010933b070e0e24147478f99460cf40ec822b0e8301ec9ac411199d6349c3c586f719b206ac1c4838b070a1e3c0888ca3036e07ec59b8b6516c2075468c82eb14cd04463c581ab0f5205ac0fc822918f6328c3a0918b005e04440208d370896515a3c7cceb1a4e352c3c781f9045231ec651802f278220643f2864118f6462c1c3838527860dd23c7cd27194631d415f8d528f1708946644741a6a6328c0d5838b19d61bdc0db87411a3234fc0ea80b31391044666c81ab0dee06dc0884741a6a61bdc1c4838b1a7e1d043c580b313d60bac4cc478b884231ea3a0c1ab07120e2c1c28ba913de0b1405981db1a191cf63d4816b08951bde0d5823719b115fe38892048ac7158c85d848b21f1158e24a84832165155e094812b1bc51266173808a8827060c3eb43c783a64b3218dc7b305ea23ec42d90ab10b10b2635c93d485831a2c1e34147893e122c8044111822215942b181159056077a088c18f022220442b4882903bd044669a818e81d30ba413f86d30e621ebc3558115107a23ac47e82c1293a1bd43ab875509221634074884f25ea0c7418d8111040e175c019818f10321fcc27880e481d31aac39887af04fe0ba408a88fd0eae146436988eb0dea20f4a4e84df058203a40a388fb05861bac42282c9111206ec20981910b964f6c7a94413a7b629720a3c2e904fe051a08ac841109604520aac11b02fa14b409f414d8d761acc2c4405f8716196c3d54059a3ba1a0a015c54f0a9a154402f8059029a30e445a8aaf0e8215440a6805f0a9a01642a78c3909f213d4588802a829b0554209852900b213e48d1814d0931104e02c815509f214a48d1814d00561ce490e81591242128426686c5264e16ac209452f88ae2c7a0aac5292346053402c805f0aa2153c27e87c524222ab406d8b1a829b016426f805f00561a8c3c98551029a05543c5854f09ea13ec61e8c0b137e2ab225bc5bb07ad01660158059096e14a428bc52f0b56156c2ac81590f8a145c34984ab0d7d12de015805900be15442a684b7096630cc2a08944896f154402f854d0e32303401586a30f1e05343c594190ab22abc58e87c50f921efc5128c431882311413a830106ae0e6425b93a48a5f1efc29585588a2f144c3cb8558894314ac02e44118072355202cc05f00b2515c25043b990ce148a176c8070ead017e28b805f07720bb4208802b25561dac29786c68a2f0bb41dc802b0e1a4aac3b591aa85db0ee43cc802b0a9a145c375855705c21f243e6857f0e7a224437b82ed00b20ad443ac1d30be11cf627a88908aff0ee43df85170dd612622abc3b90a9a153c3e488750aae0ee43df87c90a2e1bac2088799005615fc35f84f50dee128402c83d30bd11bde27a84ab0966123c26c457f80561a8c3c9854d029a05543c5805f09be51c4562455787721f343df85170dd6104401586a30f2615340a681550f16155c26f84f50dee1afc47b85a70b4621842bf9471154515fe0a6878b096e0e643378da2896f00ac3518793029a1e2c333866d096d155e1dc879925c61efc28b86eb08221e6c015854d00be115c35f85391cfa156c206815d08e224bc2c4451787721f142a687c919190bb628b830105da2a4228bcaa305de2f9a208c3b90f7e1f1401585170d461a5420887cd09be155c27a86c28aaf1e4c2a6814d0f16153c6318c1f18c215fc4488d148a2f0ee43e487c50822145c2ab457f8a9a153c19e835706862cb488a8c048aaf153c2a685750afa2afc2a7854d18be31842f484f10ba2365228bc3b90f921f1401586930aea15f43cd879909b217a40ad81670ab6112c20b8058882300ac34983b90f361e5c20584470822112a1dcca230a72145c1dc854d0a9e4f84626451794460ee4015854d0a2e12bc27c93e10a7e1cf451683850afd145e9f08a230ac214e40ad83b90056153439e86510a7e030428b85570d7d28b62a684f918aa2adc26f802b0d461e4c0a681550f1626fc60b4a239446156427c84f509be468c1dc802b0d461e4c2a6814d02aa1e2c9f08c17156e26fc62a4a238ab2137c8d183b900561a8c3c9854d029a05543c5854f27c2307c55f8c4d09f631844dfc30128e122462a6854f183e0c0455f458b85da505a2bfc65122a6145c35f45778b764d022abc6db0056) (ReplayFast.packedGroup 6 0x328e36a8ca2882716d40638412996f1e843c04cb586fa043c6884cb38dba0b72652c79f0f01034e3da85d101a5328e22e8f3e976737347968e61040a3782139c273176532563e4868099271f142ae49bf8f8226fa646c483215d0c66323831899170fcc8504c8987962fba643c233045e0d840fb4c858f72097c33a47578e5e1ecc3ab4c819902375c1088f34990307ec1028dec98ff1b7416c4c7da1020f9484a4c7ba14a0f841f790d298f3167c9bf4c758bf2084c2cc8c95031d0e8e3e383a298e3167c0c7419d8b6a06720e1c48b21f507060e181c095eb137c57a4c6785361cb41f287ce93ab0afc4ea4c6182f64b8262bc7a5048d31563da85d32471313624590fc80bb1fd489e80d100b9311618386dd05b6056c8c044758d3611d247dc5d102ee0c0437c8dc911ee1d4c43088fa98871aac452426f95b609bc4d842ff86060bfc5544c41a5362ca49cc42c98e720b2423d4c3d8c3a1f3c1f7829a987330e415d89d498730a8c15e8e8898672c2c845476f8ede1d8c3d54c31883a112a58ec22506f521ee2d38b1c87ef21ec1fb4c1f8d021a0c2dd91e0981b170c3739340981701dc20a4a9f8b861b6c9a041c98c1a0cac0fb41c38386072454f4c058a1a1d1a14dce2b05352d2617982e716912f9e2ff86010f55265655683a684e326541398271133d2dbe31f862f0b112d06521826f18592c768df85890c0a092252acf2101c62952530cb1d14c12cfe3dd8726966f3aa41088e16966315cc9ae4b2d920e0e743d54a419382097457b40d581aa45024a0c7c512810ed61da82e714812c8675c848b1dc92c764d4826f154926564ca8a5d04ea298255fc0fb157d2c6e349847a88db1b6c23649598f4a1e6c393495792ae256475f858d1d792c5635886b70b1120fe58a866f107d2c56853866d218529061718aa492a7254c52094d528b12c461ae8bfc958f44346684a93a05202cc6ff43b595260bcc5f44009840200220efc18900920ed401c8d24801308dc2fd93f70012077a24cc49925292b162bd8414957f1b6c26c4257957e096412b8a14957f2f0413789f2954707fc5514ab784961a14557c07d27c52a8e0188aa294a718145294aa381664d524fcc2251c0d23fe47f8aa313f12ab60ae824a9547096412b8a1a93f327e41378bc4953f070c72281bf1d35070e0e281c29523194c0084a5f81d22a7a52cc7990f4a1a0a529d3bb03e201c41254a51a27a452a1efc65107bd28f631b8680844f181411393d8946b18dc3de91ec921b0cf4486820f287124364868e75043637ca516c2670cf909ee373827a905b0a9c7b6429b85363b020f0c82d03c1289629d87bf0ab9142e254850a93d715f42ba85e88a171a4c285847a93ab0a9c15c8fec8d1b067c1254195832a275413a8b52832b09c41398a1e80c346cc360400580c2365c65a81951a5e0014643868d19ba06ac6bb8cf9101f081c2cc81b7046e19b4a794005800a33e21d5c4b3124500160308d97196a087c017800503560e1c1c581b717ca204440c88290fca272466e9351267a35a2030c79d02be01842ae4005832a34bc1c38385024a0dd41b880050c82365a002c385032a34bc1c3812506e207e41ba87490356203c65a85990756321c3468cdd19f208dc0db800487570eac0948d9087570e140ca8d2f070e04941ba87790755272611b9420901f0e1c1c585fb0bf233749a88d68832b0654151937d1a1d0a864bf89b51605065615e8d9880c30184211811080c30eec18780611b2e06543c58cdd07561ddc65a803703560e1c1c2820506ea049467c8fad24fd065665a81951a1e0a8469743ab939236620cad37d057e3662030c387071227246cc80612662343a030c06100f60eec187406193d633742fd8597075606ac6438031041a0184407812519a606543f0480f93d633746438cb5054234bc030820d006217ec2cb83ab035628940cac82903c250840c182850506203c0ca8508944b0e1c1c288d3265a1d241ba49eb93d634bc1508cb493d70e2c1c393511392366430983bb0d1a28944f5877908652896346815f02ca288e2a0813c93d70e1c1c2837493930afc65a49bf86da0e9a4a2c6e10f5524be2be85750bdd173e3e4863b0d010c6613a84550b9d052e08086e722960b7c0cf8314817f3cb47af83191edd02e605c814b017d21763da885b10ba23bc4708921962a1bea1c0c38101da202245ac7b3021e147466b418d82f209d405192ad27b903a60748abb02fe14849708a5e81d3485455e91a301d214a455b40e9a34614640c68a5101d229c41af87af134601fc0b8810f0e5e1aac17647cb8f960e8a074c05b07520c1454791a1067a0db41b080e91579224691992c090cf0aac73b484f9e324642074c0e9153121161b091a0831b063455d87c7242109962b8857d0d8d06365ac8a710dd6467455e86c30d560d6c0c68a8f107a2a641b1926d15723e4413689a2831b0ea45ac8a71233a2af435586eb0d860c1452f818d1cee09944d1483d869203a2415c1ef0e9701c43a548078dba1c9a3ebc50d08e91e4e2e981ca8f1f179c33f4741a0f241d41f490728def177c2f285888a9310b47ed8434853738ac1538ff8852f167c2c9903084b740b4245905883b715ec2b985e883271504a0c411184b60a5c0ed8d0d19d6064c37b81111a9e0e1c3d4879d07120e2c6a5867d0cd2)) (q (ReplayFast.packedGroup 6 0xec0418f731efe4dbc1f38f768107515c01d8083209640dc9b783e72091020e98b847f28ae00ec4418c7526de12ac2b28e8f207640fc70080330422031c03180b3010639f43f045658872422c2b290a098eb411474f90a51c19220ea2b93170776109c821843918ea3e2c25884a31d3e41c482f866d042616644414f8b87ce41649cb906698eb3e2c63a906aa0873a3c8218c75806619b463a505988720f9c82c9065275a19b44378e9704261664469915aa14b10e42b250a187ce3a5a845c3e71c0915961088564a10308448404565a10215948454883a2b6220c9d65095a2da35b2840c0b3005e5374840508b8166018c9ba9081805e4e1282dc539262d3cfe0a68f3ea0a700540e98d0723f2015400d8da2a083311c50484570c9a533a813c58515293d6e68385f09a6f3d6c69b4d75a45601ec6ba8e6b040a3cca808d26f052506163458184a013182c20a4515890a14526a1c02d1a8517861c385e10f553d9e73782a71ecd104e1d6841299231a2c64848c189ce2b822b7d13d241e45ea005c5950bf20ebc280868b118215bc43f87d90015104e345859500c600b42fc8412a0031eac3be838706e93fb615f82a7201d3f7615982a71fb93f7e6d781291d313f4e15382b31fbd253676d82a720011cb639683e70c39015e2d2894d0076015a4a6c65112990fd61e5922f29320fd27d6c55b0ab2056c9824b0d961a42926e5caff0b6127564ea8dca9f2f46d4302842e9b130c8c89e4ceb8f7e14fc2ae4bdb97b64d24184914a928b16f467586791b1225142c442738146191c1394f439e861afa7c5ce99084a3a327a9c7af21a93cfe6ce87229e6b061c3ae87690c5a17142c444678f8a13e423346978afa1a5c16f8f1324413ca602381d3243d3b968b6915a8bdb15f42ba85ec9d7f12cc98d4ea98b4e0b02743d29501c2071a73fc99b05c6267a73ec86f112a4d6a203c5bd0bd90b063028777044a190a005c40700160b02721c591006a0efa315c3870f7e1cec43d402385f6008a02cd0111b06016434085dd0c5539063de928e9c6b18a431985889c5b18b431e8d9c89af075c02d44d589aa03ec26b4e2b8e7252e2713c4e9219d385e0ad8e2e9c171f14225844702ba158427c83dc8f1f13a436882fb2939173e31d878f0b9d37fe68386c69be70f8c71649638b4e258a6eec5a30d8d375e2d08642809f013ca004dcf8f621aac17a875524864e7208bc1170279373603c860f03e519ee3cb87a10bc219ea6e5ceb1055639ea36fc0ad0051135626a92c10dbe0a4a6e4c7a50f361c826e2c589121e17a26dfc52709ea15740ad823a9b5305d48fb86389b4f1c2c89f91530c1a162265dc5bd197521ee2df8fd2802f005c43d4b15802e2c525b7c01716dd368e00b92b88def005c37b414d802e0532208c0170821121600b8484902f005c40b4059802e01625afc01716bd045e00b81169b43005c71a4d9d802e432a6ccc0172469365e00b925c8c57005c31549df802e277a6c9c017260d364600b929283cf005c0f34d8f802e48f26c5c017237d362600b91209b0f005c8f44d83802e47726bfc017217935f600b9194828b005c0a24d7b802e46126bcc017224d00a600b80288b13005c2c44d778ba24c0a379c6710f221bca3acc75929a135d66ba81fb249935d672a81ff1b6d35a66b491129ae70afc6ee4d6d8e9a1882367c241045e1b3a6b5c2110426389a6b4c21104263902433c8671cbd14d629a842e8a27144c2a44d6782ca1eaa697c1791a5d007e13a801e9acb09d47cb4d038f66340a189c357062532163248c8498730cf461c418d88aa063245ac357116903fe2be80fe81131ce40444d5f806e49fa6aec27520a5356e05190fe8b0f168c6df45858b0e1612683c7c51a0d31c601b8c7088db13dc23647d78d361f5a6acc6530d1933d60bc8e4291bf13e446f4cbf80da32fa015c02b19e935060158d409aaf00ac6be4d55805635ea666c02b199934860158d2099b700ac66d4caf805632ba641c02b1905354e0158d7e9aa300ac6b24d4f805635d26a5c02b1b0535260158d589a8f00ac6bc4d45802e00548f34d43890e4e3a352c4e50d4934fe273920090ef0ba443b4d3d89ce382a5d5c301175534ee17a923a8b0b1b842c24d0b8f66342a5aad42516a925e63d78f28905f0c04a694185830a20ba24bc49712f126d619f89b4859b0bbc1664d3985d6525a29ac4350a6a105269bc93d1cd534d66e582031b5934be12e83989a5b14fc3c24d278f7e49824b9c79712e534960158d2c9a470c2c1d14d19853a3a1a68ad11906e13446740829d1d25007e0bc801e9a1f09ec27e4a3989e228e2686c6a92125341e29c84fb0ab10c660bc83189a070d0c7e14cfd82ba1e6c2af4a05940a38524b0c9611d5d33ee6d881ff1c9d33e60fd82111b9d1e3e3c78a9099e71ce43c043138a3a1d5a00ec3cb0625005600a801d00a933b6185805a99d716f40e991d299bf133494d4cdd866e0ccc30693c899b313c49b34cd78e021c343d54af58936122c82d49178f4a1e6c38f41c3a15a245c57a81c299a305740b1813d027e02441b943938f664e6c1c945e1802e1cfc3a185e08aaf155c7c54cc79c2a04a4846494391fe250a661d3ed072129863dc920284e309c453046bb802e1acc35d81e6803f4bac7214017803e005c02a4cbf8446241a65dc1d30bd9) (q (ReplayFast.packedGroup 6 0x190a107c0c9042e00041078b291d4e515c6fa8ea307c23a8210bc0c90f963ab2107c0c910ce50e4000838b002a07e4120820f00a6084e2d086050c55083e0648ead01923a9c1f78047282a3a8202bc0571be9032610b8213041e03241088e1b000227345948b4b1bea41ea5a5cb2928ae42141f09090939b00e40e991d4842f083c06482130422386c84c909107d2358c84241ed9a72281a064c0010192085c0f68dab0cf22734342815d2511273633c85a1044e194c30280150b7a162493881592511251615f902483db000410b865301921814108820f002a07e44a2920b0d0a2ca46e181ed02c605740db926b1b56168433c8cdd24e216242dc85bb22e63f6c70989cd04d22d2a4a2c001042e03246d58653071600540fc80538b4218140e9894500a607d26d5c001042e33e63298b468c57190c1c582410b7a18aa146c28d0b11151615f9092842f00040fc82170a8a24c24cac15d243924c600a8995156e092c31e80651b161ac449849958156509a315c5e91b3a35f22a2c4eb042f0324302800103f2151431585a10c862654107821103aa085a4cac91f22ca1f044ca462b8002151459480c90c0a084410781f91c3218ac70785a90c86385490e815d07d2092c57f8e108c57083c1088e190002151459480c90c0a07e41f291451c224eec8b394410c56190a2a2c00100b6068c0cf8211041e4f2c10bc2b31bf9080625d89e083fb1da48a940c9841e07ec67c40018192501c00040c981921514a1c81f9040207f410b8e5b198201b40f78e1d1b5508060648545287207e46508eaf0402393c03681ef1b62387601c81f9184e05ec08c81969b6315146d5c1f90cfe19aa67dc1fd042e396a59bc1cf2441219e67d81fd042a36aa2a2c0c910ce3c242138545166e0fbc75681fd1cb12cde75081fd1ca1219e06488671d5a08546de4867819207e443381fd042a3dcc6d5486781921f2e75383ef07d23a841e28ea281934684064800103f2075413140c9a34203240fd820f03f219ac33f8f091e95032610782111c323854107821107de0fcc70780c9263a0afc70e400183f236c4000806d184e1f2c924866a800307e40008db11ee650e23e5c0011b6207e41d091451c0e309ca1c40018f9607e46d88dcd10ce084c1088f470cd63d3478492e5261a2cdc0eb82132122358c223908500020f8483d4b378072011c59b4f4d83f2219c6d8821304223dcc70d4f47874245147038c271c35384e7098e1108723852758c2b71d612cde9e4806d0af62cdc0f74db19e8e219c72781ff1b62080475784271d423a9c6b183e11d453d1e109886703f63d3467cccf9084e3d142a28d6307c23d1a7a5cf4b084e3d141f785449ee745147034f3ba35610b266ec0150bba168433c92710b112cde00a8029036604741438cdc945349246134867855e219a3e5c1f904c61f2ca01486790ce083c0fe8217042a393474e8f091b5d03260648b3690cf3a2c0fd821304223cec8118f091bf90bb6087872f05d9002e00588669303010c5144949930203844a449819302268a782c11902793a463fa829101f20032701cd7b0ef9380615982b71ced37d698b8d07000136ee1598e6a99671f2ca1591451179227e2c1829080034c5c8e08000810339dc6fa8fd880030f1c000808105c2169401d9145105a2a52376c8350dda3efa201cdbb259639c2040c00105c2100c31b889f21da02041c287c1250e31d63b2941c8103227c01d85a5078e000417084030c6e1f44316842700b6020498b9053228a521c82081f31ae9227e68393168807020498b85a508063c6468385e88807000402d8403002a00ec2f3808f05c24514813488382ca057c09e4403a3824c5a047c5dd1c69020682d8403010201e6047843100f208ba040c03b0b4a0f1c00082e1080620b40409316905b00546bc82dd0fa21f9e3cc87a50d011f460068045808a0152260d1d109ca27d2253c6950dee0e0a209c2b3056e3b8a201c63b00020b841e393170b4a00ec1d48d070bd216042dc91451b322a52040c3a91a0e2a52006ccb305ba16e42f44001a80e0002005c2bf10590006290800d0d46002c20d84170832031415f930b01023a647308daf1fbe3a74000866d0fce23646b643d184ce092c64a866a875b13d47d640c59266220a040c6a3057e4c2c73080b31b5d002e0069309082600341e3931728ae227c00582bf1d21002e00582bf1c89002e04084270b6a060c1f382bf08fe3a7474c8e970016128c74a408188720eb415f8e451b5e3f7c7308183008216d40168063016602043f087d110de14241e88403018e031425f84ff1d2a45ec73c4413801a0f1c98b94570846129c21284ad0826130444fc2bf1d1d145e15f8e9c89830afc85044139e0a411c701903920aa104c826400d878e4c5c2d2803b001a106c20b841909824dbc28b8d07257a17a22b2c1892752183c8da8745029a45f49a885e902c61a1228bc03b0af6145c20a801900a9145e01d936f082e145a260ce9f20ae41b47bf8e0d1ad241c4041c0b302521664a6f400da62e11fca2b803b0106159482b936f09563dd478290391d26411c828904f209a060c02083ad0066140426080c708c2227c40d800d00c6380c21390550426463a441d2db1ef91596259905681074c5c04184b30846109474f90711c1a412c0198599043e4d1c5f24083a8ae) (ReplayFast.packedGroup 6 0x7e404681ef002e1f2c1084017811a18dc0fc81ef0002023400b802700ca1a0c3ce8211807201ac8a294c2804f00e403580150f861a0c0138ced1965009e3d4803906e60dec09a9193004d07fe6ce871e83df023400b81f903de208433e81fba28a22a20f7c01703f23dcc6ba826d03de0fbc0249415165507ce0fc8cc903e607ec0ff853683e7325c1088c6e83df09b45aa83e91ae9023604681f9002e19ac630828083db0b9c503419797ce190a046c197011a07e40328017000219ac8a2838507520c140f78821165a07b40f941ef83f2005c3358385228a1d640cb808d00ca00041ce88210dde07cc0f792750ae60d943608d6b025d1bbe3068aae8a870d9418841978072005c00081f90cd601ac8a29427070a22f48c9408d802e07e43358197233a02320cbc1f9002e00048a289f90a86065c3ac8d730ddd150e00b812f032e07e433583850eb20194000839d1762310a0cbc1f9002e0004335803900d6150c1c2839b032d2d5665d81fb0422374a319cb5516d62fcc765408d802e0a02013c6331e120234013802880a7094402987e29b5717242c44d738b4e2cc43214cdd8c7a18b40344bb1a2a62fea33ec7c90cf9229692582628ddf229413686ef17652cae66e81fb04223742557c32b03e128368fe91cc84db2cac0fd82111bb1095641e8255141a094c5dd425584da09544f64a079c6e281a097c12f04da09544fe4a51a31209b412a89988f8329448a042818f820a048c44a07940e094c5d847c184da0954a5a4767a2a61b142b886e88b171b4c2c5465b8ece196a0d8c0690f55012e00081f9155e1f043b2838b048e092402581b0955f3c6455791fe9ad71aac6b44017802e016a69cce491d3d13ae2758e9c99f7194c00a838b0f8636743d541b18b8a06c226ad16309a9337678a8e50997736d40ff8e529903127c8604ad38c0228d639f8588802f005c51a801710762b4a5f4d2750dc616223e7c2a71fed0a6e3e7829b07e22ebe7f68e831ddd2b4e00b800103f249241bd4ab78b0607d2504ca091c3e0fac7124aad9d6a0fcc75e4a0987e237ca4ffc9ff1d660fac75e49ff87e20f8c76549cd9e260c4241ac32b06e51dce8fe84ba8e1348a419d87430b1107b62bd81ec8a674ea429984348cb71dcc3d540d7a3fa035a0d4c1a90936127481a41a9a05e127c83640698dca1b842c4401780d20ea4034801703f20c2c03281a9284e015401d88351be1195e27a89cc80fb1b0c5048d6880d3005c4ff806903ae24cc0cf835280d3005c4ff882100d207e40e780c900fa38ec27689e10cb62ab4952407d800207e48a28907165200541c587090e2a1c6c03e865715fe362c0fa83230d424eac633465b802a196c32b814d122d27fe4ff81d70342509a305c60b0f5527fe0fc8001007201ac1c581cf2906530a034c01700d227fc0eb8933033e536a4ffc01700d237c40fc8065039e092c05589fe944738ec27880c893ff015401d88358e060fbc41a406983f20194034803912633c945af47039ad652fa27bc7c50abd13ae1538fe2847f11fc27e41ed8b061ba2079c7030e1e1eaa00bc0170752005c00081f9039e0c2c5948065035201541238b4b00760d9478c93b32882169c49c91c11411005e0f681d70342505407981ed03ae06840cf81a3002e083ea138be8802f07e400a820f0c0a08fc27580170e4a07e41a989ff1882133427b893093ff27fc1088bae93ff3a3474d83e51d1d03ce0f681d7033e06440fc89530192536c07942699dd63ae41f28ec683db07e40f685a9076609a4683806484d300ec0e78201a566092a0f6c1cf000207e40f6830913fe1d943b8877b0eee0804021804915a609141918c6684032ca400081f900aa509c0098a2315fe319c8b1828f04020c8c1344a238716092c38d815d0ab927fe00081f928e62adc1bd815d0156509c51141ed839e07e4032824700022d2c191832b071607b43b887770f560c446068c6683db073c0fc8065049602ac0649427014e05740009473002a0dec0708d8f13c103ce27881ed13fe03cc96e80ed1436211c3ff8b3297d30d4c5d94b4b94a6091a595ce5903fe36f2550cc811b7207fc72b49ff93fe09b45f4426b8ef60dea134c1fb042235ca0f6c001067a09a413581ec941328245508a3104da3162550d2cf04da4f1a504c6af0d5a29141368c6a86530ca403a93ba939b25241368f2114aa03a24bdc7650ee21eaa4b0c3110e371c2438d87aa926325544f04867895a10c2405c3ef20311f2e3ce87a90cf91d063a0907907d641ca3a0c3e307e2420a315c7411542423c1f2907e878f0574405420f8cb6083a1a9c3b5019209ac13682ef85ce27fa064c0c904d625ea064c99f04da2a92029ca0906020bbc1298ba88003014c1a980c900da00040fc8c27007248443cd942700362d7a1afc4f725350d4e029800103f20d4c498413f82c6057409f43558b4232ea1a9c047284e014a10bc79f0f2e1c82064c0c919f6258210ac21506aa0d4c5954215983a0d7c58742019d760802107c7a50f3601f403285ff27c62c543904053842e083c10a80c90002014c6d982139bea0f1c59440538192083c10a8db7042e50e44338001071600540fc82130ca6014c3154213802a084c315cb2928ae0f846da40178716005a10bc0c9041e08546de8db707de0fa46d983c51b69005e2d3801703fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292611783230465288e16b82dd031601a250bd3b11b31281e17d8c1a93ef0bd41798aba904347f426c480b904240fa391c80b20410ce658a8722851b00541468338936b406480e83e1203506f69c2927922b506e60d581b9037a32621fac3f5035526367bd83ef1ee124f60b987b3131924ce9118bae851b07ac1468336923f26d45884891a18232048f148678db62cfa427cf59286518c631887bd1b0e35ec93a482187ca41a23f1c7c306c91dce5f487aa8ddf1bbc9888b8e8e5b05dc18dc35106351c8641e8a6a8b9b0e2433c86291c6a01a493782de87eb33940db8c9c864f0c9c14840658b9a0fd403245458a8a3a9a1a5c34b16fd1c0e3d087828ddf0d441a78ae88dd334541bd45c583561712371c47903851afe8a986be8dc32c343708c7b213e0fa485c46e195f60f9c64542f985ee0bc417c8aa68caf0fb48a445db8dc617222e6cfa51f2a0f8c7dc446f870e05b21fac3ed07ce3e4a1b2c721263a1c9a1a9c4b10d850ca62b8857d0d7d0b06433912a8503000449e41ef83de0f9c1f68eb284db524475a4253800231cc680821f19310946448827a8427297417a8a6284230afc7c8420f9f96087473741f59f1a0fa47c141f3800233541018c9883db0d341ac835b162d04d60009284820700040818135043608247254135800234d2097cfc907de3e62025c1f91992012a081c001230d035e000890d1cc6378c10f8f8e81933ee4032cf9907c23ea2025c00119aa467c639401987e63e7200bc2db00fa1e643d2911e800307e4000801700ca0064064940322ca173406b8103060e247c025410381ae032400c81f90002005c03285cd22ca500c3e3917f02ba247c12440d7819200640fc8001002e01942e691650f8e500c1c585a1002a18149d98d9d16a9032600b81f90002019400c80c901ae074c0ea8103253a09140558f51041d040e0fc800101920e2c00b80650032035c10891450bbe074c594821303aa168400a860527660b049dd85891b3a1dec1b2832305b20d4c2a4846f03522782064c01703aa07e400c866b070a000403285a10192074c528810325c208440ad8bb3001a07b2081c019002e07e43358385000227e403240d7871627e2064d3b324a20d94335401980b600641c28065002e19dc33c85a1002a00040fc85e70bba03248d1877b026a47042a084fd04da0de2064c017019201940008019073619e42b040c98752006203ec06905b5006600c8017042601f2046c15d0abd01f600c807d00ca005c00081f90192023430280d70eca20d206bc38b0cf2168467d941d23c1032600c807d002e0324046d1f323060232064c0170bba179c00c838b00ca19dc33c85a1002a00040fc86050b12035c06481030ee613f42af815b23d503260fc8017002a019400c85dd0b4218142c480d70cf20e2c33b915324de032206bc38b0cee19e42d09183015e4aa413689f681931cb45d740539b9a10b200cc1f900fa0194000801902ca057c1c38053084604f406b405380fa07cc0324019803207e4131801700ca19dc33c801500020324211805324de494c2af8a4902b20cec06bc63706ed03260fc8263002e09442f387e309e2032403286770cf20054000805302061dcc27e925301ad040e2f386770cf2150429c8a4924ea13f206bca4924e9014e0fc813504c500660fc8263002e09442f387e309e203242ee80650cee19e42d080150b96000419e8cc906521814703925121921bbc6e68589003200843e5844b22a647f493a86cb0dc213f45d58053020605b42aa84bb077618dc06b825317522efc1fa8bc281af285c5098a1f0f5e34fa064c07d00ca07e47b98aa080fb019494580d7025e005c03286790b42000403e91e123be16e4064805e80fb07e400b80650cee04bc1c5807d000210a433c85a1002a1c1492985da81af07e40008065002e04bc1c584290cf2494c2af80d70c6e2c7209ac065002e023e00a808e825f01949458065084e01ec18781f9002e098c0328679000210a4784855f01af177433b8679002a056409a8a490c6e38d41bb926f0675032665f9168814f49bc06b407d80ca10a495e406580b6005c0ea83a903f2213c032807d002e0a0427d89e10e2235a40978213093e1c0a03ec3a9050238ec499884f020e0322032ca070f9a005c097838b000207e4140882100ca0ea40e8824b014e241ca0e8b2d11c601f442781db1e1607d42ba83630cae1ba2503c01703aa0a0441081f900ca04bc4278017000224cca6d819f049645140b381db27120b5a3acc42f086a14a49d4407d8502213c3ac93db0a7e14e403e4759850207e44278a2312a50a060fc8001176204ba12ac06905bd04be42781f90cd63d441d48759060a281c14081f90cd600048ce836304aa04ba5d8c38b04211dce8a98772823304641b94b6b801e472a524c5e30bba1e7c6d087cb06ed213e00b85e703f2019464a45cd909e1dc42e683851492213a5aac765123e1eaa595c5a1032d292663a91908bb7176c2f08d7d06ed1bee3da86fa908703840718a488b37166c2cf88431df52abe2d187611e1528d62d191530d8127e62d090ed1e321dc43b28f0a91531e943cd87228e7f1cfc3a186f681ab03548a5482b8b76485a3e5c3870f5645e451a467d9c6a09b6569927483df3ae41f08ec6811b2d5459583e11ae9005e00b805a804f456441540178002) (ReplayFast.packedGroup 6 0x14e42be928081830e1c147406180c216fc57f865d166e3acc00a85ff0f3618fc5b780c10d2653ac3b140c1922e3abc00c40618092190403084d90e1e341c132938101820f7226cca9f0f8a1c7a030c0490c823b1c2d38bfb14a21a3c34983db07ba1364030816718613b1e38c805b036a0c4476a8cd903f23b1c0e38a6b94d60be463c83ef1cd53b5662082b103c64b640a54ec7929e3af607092949d770a9c7fa4eb38b7e4d02757c05b15fe2ca40084eab8aba056c4e8419b83360b3262bd1d10d5602c24bfc97f138924a63e29210816302c449442b1a3e60ac21fac3f524520912158cc57246615c41584a2782960c424f8c9f1144e097c5094ea389ea4a02192cad3064a0a2419d4231a6a208c26a2c75d0ed23c2a37dc2b90df509166a28244985f4fb47194b0198d630bc13a8a44828305f42a08140849f093c5804e8b8a82050a0ffc7c503fd0b2e16584871e5d359e0488028996f2fe41a38b0e98af47cc91983f51e6e091259ac38304ab2cc412a83108517315c1454b23832206aa58bcab3135a2aa418c8aca864b058419282de85170fd4122816705163512272c4f109ca2692198c2d105a60cc46b3816c92ff2cd458b801f1645247e29e941885430a844bf891e8dbf02a436f45db93be176a652c79b196d30163cc8ca48bb70f4c2ed47639ca6136234dc7630d363012741d41d2321396e6bd8780866305b41988dd29caf35e416f4885899a221223ac73908e9300e7e28c1d067e300a412c8251559394e3cf87a50f4e1dca728c87b0b11393e2a282b9057a3b8a725d12d178d122681484892099392600d931e9c6f17ec01a91549c6b004c76a4027a192009a0ccc6db033138c629c84fc95772aec17a8a5e9c4f00044274e2582f225a270ec001290d0f4600083d09be7387434046d98db237ca175ca4705d62b5a70fce1f132d1836197860c9c3f4dac4ee4e1da26a5022580d2bb160226e270dc15d0279386639d83709bf31ad435e858890571f246fc482198fe0b9240bc82b0b12205c41044b783d6162217bc599212a063a172c2e505ed013602684b68bab17545d14e15a36a49c48e24e1383260dea708c7bf0ef61562306c60d0e8d170e91985c29c031dd42ac4da78312369a32fc7ab283a197a6fed41d0b11170e15a83d7281e170c16e424d8cba09326f9c6db07b90936057824c9bcb01a416c4de3a41e04e22f5c5a30bd5296e304860d227d18d60bb863485ef0bdc52d4ddd8e161bfc6be91531bb925164a28e8a9ba717dc14a4dd18526458c55f4dcd93be111a6e4c2a71fcd32d675c82a71fe53236248849519192a363a28a8c8c9f193c84c4c398b0632d2585c539086923ce80182a71dbd1c2638483dc855b2c2c1f682ac904b0fc476f47939dda0a9c80646fb854e3fa22e9c7930ba6209447986fa98170b44192816c93ab30e44ea4a73970e0d5c56f45338a6610ba384d1a510f504de3b4875d036104ce09b813302d9047608e870894a315c48f749ff88561134605489191221274528426993fe09a252ec7c50f7e1b0a403c7c5100d296e52d82e314b90f0653983c114ed29ce27284f114e52d2674d82a71fc10bde17b8b489b87169c5f3875d0c8504be117812f046534d669a8fb088df3d9c62183f1139d0336628869501a2033423782909b73380473082bf1efd0bc615c82f09b6b274c19180d6951b448c1ba42f1854e3d82172c2f705e20b945464db18c8208bc119836926a1368e159829d1cbd36767bb84951ee1366673082a71ebd182e303860a9b0f1b8c5d7428b85160b7a664c1f9199135fe8049409246135de53583ef05f134d615f8e6696a30af473b47c7829a37223b7c2670edd0be669a8e7284270be410982f305f62d42097c1e306e9006609787c700323e523e3c3ed07e23ef2108c2111cc504be0978fb88463112422391a702ba059c11843078f8e1b741834d7594920a526b5c2bf1f8135a6306860901e5357e52487f49a7f0bc417b8a5e9a6b0afc7eb41b1871206c2640d08d024e38c201bc03719012a9e2bd8573154d345620b8fc699f707d47c24ce59f22127c7c04cd98a7212f2664cdcd13a532ee2d483b292f7012c4bd8102996b15d43214cb3a20242dc1f290d0992b277c2264c8b9b16092a640c0311b592fa63db8be898f7108c2ac4c7580d2285a584c5d316111b8e23f86e298df0ae41538fea988739cc1538f6891e323c4897933e860f0c1c8e448a584ce22922f0c7c30bc102066b4808097e718f479a4be98602389a35dc0150d752cb60b98b2c85931cd41644ad9869a2b62377c1ed0ddd1a5e34f8696977f1ed46bb4bb1a61e368a516c0011459082e000820a8d9b00043664bab80023aaa5aac00122c1079e00a81e687eb00546bf4279800209e20dcc1b907e90c9e34e8326969b1154903446d8002357a07dc0fb08d917160c885c491f713c447d4b2d8a9a32d2164c79f059111163d28444963b00048bb4a558f723362106c47f14a9078610681e08eff087c3bf42678002099a107c001041e3e22588ce651f3e087c6f24b0d80da088c9ab8029051b04741464afb892a120c81549cf9cca0a9c7b1425784ae273a553c5831f2d2a8629a837494d73e8415f8e64939f273c5a6441388264c2a4e7c9cf04ba2d12136c26d1db501f603e818705ad298e1178a4903ed2946243849b2169)) (q (ReplayFast.packedGroup 6 0x97e12f853119093ac611293b286731eec716862d06713a9e7b88c791cc116d68168c791d2d01062da80409d43168c7a14e919bea1d6273bcfa118f239da381c79b0e0536fe29692ec8de3149c2348dbf0aba1e7c3784e818f560b4c9044e558bce2ad2729c02f031d39461338dca9c8f11fc63c488995b6007c4d8429f859a0a7c444426f800209ba4dbc9dd13b2279c4db89969837306c5f18c19142a034c52f426f84de2b3a6a1c7bf0a7e18f472d4b7d81a62df25bfcb970ba22e6226cc4d91d411dc63b887651a8521467a985bf8f1a4ee2246c5bf10a10f361e6848c80eb0b4403a4ad984f6040403ac07502d9183627a8138868b2b641a28b7e822b49bc30687aa808308dc020811495f738ac804877c84b72bec12d484d8b3221345f24ac7958e3bf259fc725167e1b1a70cc87b07b9373e2cc8dce9a370f8468d45958bf61652709cf8709163e023b1c7631cc9166e2cd918c8ecf1d9c3d54e1195ea40ba707c77d1c321e126e4c7110be10cb62b88f5480eb01d41968ab71ba5367e4b284dc81a31a5406845958b2a367a688cdc91d412b1656283d6967b3f7468845d5967a455c2ea4de387d63fba5bfcb7f068e2b6a6eac061045d370e3cf87971b85373e6e78ef70b2a3be26e7c5930b1e163477d489f9492227c531485d8ba22172292c1290a4936de37d8e8105463a9a05ac1530169135696084d49b57000486f41f383e633a26d4ce110e32384a346c2670d1a19aa6c8c19f1651363e67e89e69a8718b43b94d0f84ce19ac1c587aa99fb0004a1e8ba285e30bc473140c181824042679c0011e2d331e5f38e508edf24fc3b7889084b3000456a8259159d0f7e1ef8682991725dc750405f8dca017a35fc5a70d7d2d768278b5d1eed32069f68a4e97f7121c8154b5d9c0a3a5c8248b5d20cd2e6e31d8060972b17140d94b8f9cd60ae47c24b8387d63e0a146c021051a07da5a5c63b05f12c460008b10801306fc0044a198f7e286259bc01519150476012811c953b2cdc5c1469b8c021a6a0ccc7c50331094e02582528c13182454e45658b461592586c1891619173600a85cc95d71a5474847678f321d9a401c17110052abe3b68aae85db147417644a78316129a539c4571b5113a62748aea84db0d446e741ef83de09b2102cf45040a383a49ecb8f1c8e2e9210acb9b15be2e545c382150a3a24f210ac21514e52c0e65293e2868b0d6456c834516052cde1a6834506b62ff259ac00115aa09845724b17966e3202502c267169619aa4bfc267048e19aa068c293052203448e34945928a25fc5024aef8f7e14ac6794a9d848643224f8c19f056925fe10d82031ba925166db8e5504123a9a244c48920ad0af615e82b3055e3ac215ec94505720af474f49658f32394a343d1d105f64a522fbc5f7051d16be4e280db135915be2238cfd089114be6f1913c879b127459a42f9830a01842d482df0f8a156427d83b285bf108c030428b84ea2bba0c2c3150c5e01842118427083200542d481f9039e0c44034828b0a5e08940c28367281a0b7c89e83cd007629ac02a829500921a1c64f8d6b153a0be41f48de71e623e8c6a18fa6830b14bc112828b00c216a431783110c82108c20c81f906ea07540c243ad9ad639aa0c2c317002a01a401d80550766525402482890b120eb42d7856f193e06142ffc2f907d20afc7d841859f7a3f047d98f331f6e164c0c2452f8516018417081d50846109c77f8641083216a401d805507662604024852e851701842d4862f002a0c4403481cf0c82108c21384190c260b842ff833d044a25fc1b3940d05be44f414543cd8bd215f40be896502790a2e01d8055051626045ad933301624a548e88c5713ea1ebc1e68b4101de0f2c59989f092ff0c442d4837503aa0054034803b00aa52541458049051200446d545ff8c82018421184270832184c1708eff0076075402a822b130201246878e4f188e17fc3558b1701b625fa2ffd09b07d2421a297c55712fe33ec5fd83ad0bfe114c2974a21945e11445104c7d945611445214bfb9f821d447dd4b5d8b3a42025a0c4e90da203bc9e68464966f04ac6634195832a2d045ae448d966a12348744b35a1d6121c8774a97a206123487b47419f1a0fcc7c243c783423642192c559078e156a030d40700c2016a0b0c74118fa41da030c0610c822cdc18591c10d85018659b85a7039e01843208015064a4514370871506222cc49e88069292a509c2d3831116622cd43618069292a05840ad8d8e864b005459b85a7039e018432086e10e2a0c4459893d1166a2fec528806902c21a441928337152d343e15081e3049d30c66878310966f018431982bf12712b0620e8578952f0a843154a6b80263c924ded09f272a3c42192c225064a0dd231fc6df0899136615f907c80c313640308a9700921904a13863f0e2a3cea3b1c48b1cd918fe03084d90b7e4d0c759805b039e06d40fc84f91d5e18fa26cc06100b6136438a830909f2012402a8013268215f41498c3c89b30184024864109b229448f286c28d1f1b4c07694708bff26f44dc8993130a270a26cc04900c20154009805b036a07e426c84cd0bfe18fe49f8a6a8bff018402480550026136426884d30bfe13d402d8e87070a1f341829011187917fe02d81cf05622ca411281e3288246842be8ac089b313f49cc934127c2) (ReplayFast.packedGroup 6 0x57c2b045d58b5612c42fe42798b7606de2d1936882931ddc6b941478b4e05249f180f31ae5015e2ea900700ae11fc98b8ff9092a051c80788af07c23ff202bcf6d04f23c047448001036e015c63c8ff880af0f1474490071ffa0f847fc805703aa0acc7f244378b320004772846c84f318e480a8e891eda071413c8ff9000231c41f28ffd0b8e2064435862684f310dc80b82791eda401c05985e0886f18e480a84371ffa0fa480344378c8a401c3298fff1d123db431c9015038a00048ae88d3086e2362329c2791eda401c059841b1bf519163228ff884f3016c31c9015200e09e41f48ffc84f3073c31c90151eda194c80b8669008e3a240e285930002171c1ee914b269208d413c8839102652f221bc86f103648cc9de8437000d194e7448f6d0c7240540e285930c8a3fe421390071bf610648408ffe8c8b18e480a83ef200d18e60e9805a8c4f390c24a814707ca403c9a18ffc8bab175480a45e1884e37ea2ead00707d20fbc7fe83c51ff115a65f2877f102615a49b245d38bf617e47ab450da27a09ea108c21105722d42240c5a30e2212bc2328480828b1eac66b928d0289140e03188cb24f2499a26cce4b05ea0bcc54444c7957627dc50344c59d1a122c74a44658ed61d7c8a98dfc88bb1edc37a43f985721362198cd9f09f900be01793391ca50cbe48386090f550bf638a8ce685d7334c93c932c8553040c2ab801e854b3e249348f8c853f12542418eb683fb1ef42d1875d0c4e19dc0fe8dfc823f458c3a2811e84df09d422b867484b313ec2bc425184ce4c34335424d83a62ca20c6c191165103c613a885d19e9007e52389b104a225b40c68ad5014205d412880f1049a007c57080ef09ce2ccc3fb87fd11421fb405e88890e32468c56e84af27c22b7c27e8ae31e921c54388845d20ba0fa42624251831a2b5400f8ae101de191456d89b105e6094412c8b330fee1fec450885b08ca51f469783c915ba1ecc226899515d1096600f88c084a30bcc0c68ad5003e2b844d887891a5e216c3fd81cb81de139c59940f1831a2b540788adb04ba26c2078c18d01e205fc3e691a122fe0c2c57386eb049a1f341c2801f0c8a0c140e586c30ec21d9a126d467031a2b5400f8ae101de139c4d881750142072c57384fb0ba6093405e87eb0ff621e44518b3305c21c9497d85cb0d960fe426383bb2521093656a8b3504ba09644e38ada839726c40c68ad5049a09740e5424d803e2b844c281cba3822b6a0cdc0a10c920984539418d831a2b6c179801f15c2139c0cd89b1031a2b6c077864516661fdc3fd88a110b633d45728c411c12469c573883715b9066e4d8818d15b605dc00f8ae101de2b3c13782fd09ce2ccc3fb87fd0ff622843f6885b1ab60e6456e87892162469a0c6c9b110762b940558ae7003e2b8462a8acf11c6034c56b40ab82fe026e970805a803f26c40558ae501362b9c27c86db0f8a191422b8e2f0e32156446f815d02be2b6c28c845b0f5609d400f872b0a1a2b74571844b07f6140c45688b10fda2184431863515aa0b8417589f100b5007e0c6801f07924fd417540ab81362b9c4a5864509f21b6c3e28e2f0ab2237c0af91fd0f5602ac34d86808157178433d871f09524e0a04dc64509e2026c3298005049a1f244d881cb15b609bc12e8ad5033602ac057829f15ae1b9c12892c1033e1eac8e582b1065e294c516429f86021edc4d8817509e203b4369829f246e0a94a38419b936219146ac824b15ae06440cd424d81360aa40bf87cd049a45fa154cae515b609d44d8424d95ca26c415480d3060a2b5a04dc09b06622ba41268adf09ea174e644882b15c90cc66ae87bf0c8a28f2126c1cb15b61edc0bb83010732216c47784f10c8a1aa44bc89670b962d1c57241cb8ca61c6204dc09b136219d456d817f0baa0e144d8879109e2034c324864715ae2b5456e88e3015e2b3c18185d303222b64126409b936205d433a8adb01362b5c06982cd15ca1ff441d87ed23622b5204dc67515b61f340bf86450712072c0c882b504f649bc198809b14e61756572865325fd072e33a8adb0dd62adc0508ad51076238c5728acf0baa18e4181882703952ade33a8adb02ea29cc05e8ae50fd220ec4188c848ceb05d427887b7060242fc80f465389ea519a322c2670cea2b9c70b864515ca194432989b115ba2b54523817522e21fac3f487fb1146221c166883717de2b5c57083c9258213d478f4645948e26c470b82670cea2b9c322863911ca1fbc0ba8a7322e2028455b46758cea385e4448add0ca235765728c8988ae26c2444c453136119d6523867509f22b8407784df04ce26c40ba888915ba00760519171003a1fa2444c9b10cea222438e85cb19122b9432e8ad5218a0ea456d46759112172c5238c8915ca26c40ba86750cba2b54862871915b519d64d88ae504ce191456e8d5d22e22b6c3f793db11ca19d429f87b115d122266448ae50f361e9470b865515ba3b544444e17948e385c27d8f1e9c2f385c32c8add19122b943cd87a511131c9c1708ec70a724f6c4444e179c2e3b5627d8ec79e3e291a70bca470f361e944a5871f029a3c7a644c2670c8a194432989b115ba2b540518a4702ea45c43f48887191210fc57083c909f2385c4e84c8592022b5255bcad50cba2b72410c28f0522008455b465f8c16197a298c8210425))) (q (q (ReplayFast.packedGroup 6 0x4d440b28d2918ee04442908ca10b3e420469541658466190439e413b8e9e08ac045c07b061d012e025800502220e1c1c58ce919aa4d44678808b24a24c940f88d0118e617d42cb8221070e0e142908c99005e21341ab834a811f2e6c119408b81162e6c0e8830e811707e404586f1061d022e1c5838726a233c4088830f193206e42cf802e8097022c0ec800503560e1c0af816507160e1418781f300f604ec115801f0de208dc1318b6316ca0d046988d33009619aa045c61303b20014088815f02ca08b418786cd00f604ec00f86f103560e1c1c58385046e27245b28b6310520d04408846d194100163a2874702d2057c1c583850e9e1dcc013863b11fe0184320800501164cd40478983038d023e1878111077a361439284cb0166023a045c38b070a02c41c4808b11fe0c3c03d800102220e1c3ce815f09260b1409288830b3e31e4357802f083a35c2002c7730e9e18ec320937d000204441c4838b070a23fc0458061058a31e423f8ea10e2200123b9c74f061e01ec1c3838b045e4d44187807b085d1d9e8ad8caa8e9f0e2c1c2866b0f521e742a482628e8f1d1c9be8d05057e32623a3cce3054e3262162c1ab19360b1464e4745997a1d146d2937d054e344a3a2c2bf19791cf61c3815f02ca0e1409d82a08e4b0afc670471f899a4dc238dc3eb1f5d112636f8448893b1c541a940e5a86e039224bd097220e1d3c882437786ee125c24e848721f51c260888005892a0012378c12719d11afe5688b09160d080e1018944864f3dbc1598e6282d70c24193871a80e305ac038469d8f9244d2169c7a505a51a06184805a8cfb13d43784255a7a2095233cc16313fd19de2d18ddc8c632c349e446298b462baa306c97b13a518162a48c1e809b16ec02646038b46369a09bc5a7026d08f629f823c8b1713ec64945538b864b022a4c68302061a0228ace350a910e96306917a82df05bc0b88173133d0ce631e8f0b283a0ce210dc227158504d658b8135003d009e30282250f16009a104cf23074908168d184ad0e31080e1018c8b07de0822101c20512ee080c10d83ef1bb1081657883ef040908266de8e5904122bc2242ccc9085d0f7e91981d687a715f42b88cc487833a4c63c902881531964225815d088e0f4c1ea85bb0b8e1e1c2be8001015212141ef866b25c2075c18283c100aa29ac01d829329922e044a683ef19690f7e32c84470b760f4c1ea87c907bd10a609f8429222106162a3813e8153016c32c84470b7648b432c844b0152111c1e983d50f0e14542c5855302ba15f42bd85710c0613040c281c70d8a0ecc6c341858afa15c40c28a250d8106162bd8603098206145d7942714c5180ea138055190e00ec030458b8cb2111c2e385bb09ad154e0ae8e2e8a2b1964225815d088e0f4c1ea873d0f0e14542a984fb1d0d154e1e4868713ea474436884df252a13f4406897d114226bc0584515a5c226fc27e91a12346154c1b085270e1112164528b3a86ef125c54b42a989f2274214cc6830ca2372a135c1430551040e02584290205029e2458cf6811f0afc6c0404b8206005c21185e7083a18ec047800f280e074c71882b504d60e14088873d0096472ca438d1b1a3d023e0478103083a19dc33c80150532112c39e816302ce029c36f42998c6e18ec08180170846137c2f385dd0a72492414c826b8cee023c33c9249020618ec1bb919904d50dde937915313a90a661c2838b07120e1c088830f00960ddc00f829907c21214a208cee890b33cc6d580b313d227642c589dc8533049c69541f3800207ca10ac1631c35040e2f385dd0b4219dc33c80170c2600542af9253234605640af829909fa18c435f867d0c7614543018e150b121dcc8fe872b090a1064210810311222e1c5388b990602085228ad2530cf2157c0ad815d02be179c00b829909fa18ec2ee8677089614549d3808f07b647aa28ac6770cf2157c0ae844b002a16840ac85dd0a2a056c0af85e7002e0a6427e86310c5216843008ad30e8e47ac5b58b428cfb19e42af815f0532179c2ee91a324a618ec33b8679002a005c27e86310b4219f41bb46298c521dca14cc6790abe057c2f38677002a1a743cf871f0e4a28d400a86790abe057c34e879f0e3e005c8d185a10cee18a4047806924de258414c47258ca6286238fd1a324a618ec9e2469d8cf2157c0af91a324a617742d08677002a2f9c3e587ab0b12368438f86790abe057c33b91530d3a275238fc63b06ed0f760a1801e80a3169c02885c707ba13441ed934b030e1c345f385890d221a5493a865d17b50b5e3d09123281103f607e82d68e2f025c150470596260a2c4dc46f58f321e7c3d28144880700042018def043e3f4234dcb2309ad19eea13804709ad194e2d381fd1a8917362d08f190b9a17a2322c7a90f361e9433b8b2a8c4f126c24a8fc6853f0a7c5904535812e14d2197c2b3053d01c6038832e8bc331048d345cd8e2e1c1459542d38f320b4c0604335a44e0cd20e8c07b04650326a2086e0802f016c0ea863b002e016c2f381b50bc219e433b92bd0e321584214815b03a21074047882b0846454c8f58e5516ba387406441d18cf215840ad92bd00b617742f086770b420054314841d102e013200bc05b0bc219e433b801503a2023c314926f29d6005a0e8c67700b6177433c81d10b4253ac2e645e18cf2) (ReplayFast.packedGroup 6 0xcbc7e9404f809e0f62031c05b00c6026c078c1b9038d018e541806301e20bcc5e040f180c6026c69f8b4481373d44078406380c62f040bf809b01e1018e4f98a8302ea03c41c687270722216c42f87fb0fde21540e58bcf09f2018c8b88bcb01e213e44a0898b27c22bcc46f8bd717a2116c21e406393e6115c2298bcb1316018a139c06104650736548854881e32f544f980f117962a0c0ba81cd17a61ed4139826f168a1d3c5e041cd97aa2a0c27889f301e22f2c0518453069a0dac18787eb0ff6208c47782cd175a4b1c5a285d70606073415f86f886d70d34541800123422d9c1b580db15e50d365ea89f301e22f2c2298a83178206e433a40f197aa1d1c078416f809218fa078c0f117a619440b7909d17820d345b3840f1c822f5a207c767178105be0788bd3002a103c5e0816f2345103e20782e101e22f4c328838d0d96018e0318bd68d972f544f981791c66217c2a58af30d9627cc000807f016a2a0a3b3c35724922bca031cbc117a627cc92493e103722bcc5e888b50a3a01fc03146cb9c822d9a207c0f117a60ea45e086510f92103c365872786a20d3c5eb854b15e5103e328840e8d9727cc0bc8bd505ea38cc42b884b10b623bc5f589690df21b2c3c686d1175a433419a8bcf22962f5c39d873904fa152c37a8bb881e303c45e0872717aa1d3e1d489f3060a2eb40698a8281e327cc22b8bd505ea03c23a5c3fb241d1d1e2788a828e8b0bcc1718a8e8e7b0d3c1a6801e8e4f14845a24725a78e3162384c0150ca517fe191868a8adb1ae498d40f581ea14fc3df931d0ab10b1e13382490cd506c60d880c08347068c16343c79b8204a477a43c38ada075a046c08d1929096669c816b857e0a9c02b40f582d60ecc3928259078603d41e287bf0c82005466e8637242a0f1c68785c9993e17fc6b543c7802a33740b587a11af617240d3805a81eb1efc29f855f02ba156420c816b01ea1c221e1c0150e4a0f0c29f91db0f7e1df439d816b1c064f5c39b805b034e0f1ca03853f27ae1efc0b580151c06476c02d81a7078a17221e3cc7505b200841e342598a7e0962392c53f0e4a09640b583b28e4b05ac1d9921506220f0c0b5853f00aa016c1e28043008e075c384cdf51c721162383c1ad14411bd6892831d021a2c9235fc6bf120d05ae31e853f0f7e16ac3be878502d632fc218863d0a7e1efc2d5877d0f0a05ac65f92150e76152c1b88e2b1b624ea41e291a682d7485431e853f0b561e143df877d0e76152c1b885a527ae15d42b8822f0836157c0ae844b288229ac14a8e3c800b00140b54339800a0ce2378c0050de9173600285cc8ca7001432946bf800a1d2a0a2c005028911960028464828f00140a34481800a12020fec00503f9197e002865e8d3700143b8468b800a3a02341c0051c3101d600280748cef00146054115800a04522fbc0050bed196e002876e8c970014663460b800a3a0a302c0051109180e00286768bb3001450645cf800a374a2e2c0050c0516d60028a5a826700140994197800a065a2abc0051b8514de0028d688a1300143054507800a196a265c005155d130e00289f881e70014079404f800a013a249c00510f511a60028dc4880b001466b43dd800a48221e9c00517cd0f1e00293ee877b00148a9438b800a50721c4c00523250e1e002890e870b0014383434b800a35f21a0c005227d0cd600287aa82db00140b6423b847611a45424333800a00548b7890f1bf10c4e258924e861f05d405e42c7a39e2cda162c00517e5098e1b3925884af0c04719425384b616d2115c7270bca3cfa0f2c19f253a079450b41f382fa14f48ec927d1ace050a0e8c3c7176106fe25892bc837b035c2ab83dc830f169c0c38695070616243ae87690b89044615081110ddd02fe05f86be837700142d0870b0dfe177c5f38b15032d0026414881d001103d612c84f5253e0132031d25f10b2236c42f885510ae1ecc0b9837d0a9a491c3978507087a0c4c899802d075e018c8ad868b018e06f4469886f112a101423180a3165a130c07a88c30a12192c4b741b984ae173c67940b58ffe1fbc05a8b32835b114c22b8c348357147439790a310b105be32887c9226a2d3c2a4911f0c0a10744978dcc82cb29742af415f800a01840a3413b85f651da088c1e30666058c19a40a783420912045c5990b263f52025c3af00c61f4a017c16f058e3202002c02f000a1e740af934c805f00141d9857300764ed498d838507161d1c01787a3070e1ea43ce87a70cd645140fb822f045a109404b9000805f00bc3d4879d0d0500be98b8005800a06ac02580050b9600bc0458253193204440d581bb035a31e423f82bf014e1c2468283d3268500be045813b000a0e2c1c3816526a206ac0df80010b6604442c88389070a00bc33483110dd6176446888cd103623542368766805f05940d58191070e1ea40178b9b14a500be002838b070e05949a881ab037e00040888591191e33046b7802f01c631e20b4cb9b045d059608881690a6e325c0b288cf0fca2a8c6564165835604ec00281bf0b6604442c887a30f3a0e243d3838502ca0c420b4c13b07120e1418881ab000a16cc088846d10261f5409d81bf0b221e8c3ce87a7070a059637585d90cc23754687404b8b96012a09dc0050b961a6a025c19109ad0016002804b0e9e04ec045838b070e)) (q (ReplayFast.packedGroup 6 0x26a40908a3684d70dec135420f8d9e00420edc10300b5060631384911f31040e2f3816f0bce040c0c085dd03b61f9c1078ab50d3a1f242b0815b2882136a107c1811055076e0ed818102063f2c2f185dd0bce19840da8e6f0066083c6f68e3b0efe17e47da83331f9a0bdc68a43338cc2040c0c08fcb036a179c2ee85e303b6083c7378ded002a1dfc2fa85890d2a3d9a107ce6f0bfa109475287e706660afc7e693d11ecd076e0c081031f963e6473781db041e38ea0edc59f030219840da94bd18f2205423f894f11aa4e1c0ed420f8302040c0fc806b041d0cc61ba8a4906f50b5602e93d08597126c63c428d912a3242145cee52979073673e87e12679060614685e3020645140ea81d3007220b414581f90bce06d41d487c90d3a07346fa8a9503010a36081828b045e040c34e8e908517040c3f381d303aa179c14582b527fe13f4a13941516150a2e0ea828b00b20af2145c06b067a075426f85e70206172c0b7828d059622fc14589b6859701ac8a281030fce074c4e982cb0f9201c2165c9d30d0a46ec6fa8484851b040c37681d51eea179c45f948685170a2c1468e2508a61a745c2428d88a61a745c9428b88a61a745b94219876239b414e8d891cbd060673082bf1d4e3dfc02c8d9c82df2a4408ec7c90a91016602c828b228a28a202cc05b020601641198039045a177410c84a5095e507c98e80150b463a94215860f0aca2ca43288631051a05ba02cc05b043200540c0811d0f7a1ad402c411d8b461c4410c805b0516451408e8039095e501c360858523462a5208ec1810516088c8a2803903f2016c08185dd036a086425284af08fe501c98e87110b463a9c54880971c8223a408e429196b6509a08ed3d11d4a005408e80290d822cc41ba8a8d009219e48dc411d823a0dd2145c05b043212bc98e81030869060602d810304324c74585806b8072451403588bd030108663888219065a15fa10cc1db0432040c34e94570fce177400a87110b4611a41c3869302ca056c19842198a7e076e2f386c283831c442c381db13d612020c5c06d184d03e61458218819b01d4066405d8eee03d402e87790869017607a854b00ba0da471a93a70ef2062c208842a80bb03d42a58695052a38d41b6822303f20084009877900ba0a4489e876d0ec2062c2158df3080203e4110868b05aa1b9412383b912860b2c2f581c104263a9a1dcc1d70b461f4207cc54b0d2a0a5471a822306da1de4215805d0042062c148840101f2006c3d28607281211044ef86591bf247cc2d183b9002216c2200c76d0ec248c46cb8d7e87cb00546c143bf802a362a1dcc315065a4a9a1c8c5ab0bf907f63ae876903fa182a1c0c1d7008e2e521b5cf6b054e39d2001c00307010d360019312865f000c462431380061f7a0abc00302ad0c0e00187da85d7000c404429f80061e5214cc003121508ee00188c684431db43b0833483030e24a134127884e133c31d87c31bd6099c14c402b8b460ef42c44025894a1c7a001c221053e08ec1b580030302351c6a78715094a133427e4003800635240128049195e49040e7802b199a049c44e846c853f34841598cae8477009401c9265000608ec68e82b3195108ee001822107e2501c6b042219a8200942128d550aa2109c20d82211aa635449d69131083d06066a4800380060a7c6a083e31a8d000e14f836b1a82000c2d183e51aad000e0c0887310fe0dac0018d4f094a0a7c6a08025002a0f946ab8711266e194c3a48d53081e10041c88d5483030a7c6a0836b03020f9411d429f800608861b585ab004a17f42558d4e800708846a38025000600f4189836a8007000c6a0422189064b7c44c887f112e21c400180250aa2088421384251aa6355420d93ad1aa108860c08ccb07d618e46a6400387c6122c0018865112a4b7a001c54d0a9e0884230845f0006159c1df4221912e21c40c083e504420f9444b887103020dac11dcccd283e355a110cccf0c723652093c48b25bd033e2d387690c5a124c2c440318cfa1e6411d40259906121c018854d053e354c0128d5509360cbc47c4025890e00946ab80cf07e2351a067c29f004a355c0678d4906d613cc6a784a9090e1a4c1dd84cd26be10ba067c3e5090d00961b584f31a9e12a46418487053e354c2cb86930062168c01284951a8e1c4499b87490ebe1dac3bc838b002a34942c4812704420bac2818cdb0c1e3542012c36b0b4613cc6a784a91906121c14f8d530b2e1a4c2a8854d06063544285935f004a033c239840d13be25942c484810b76136a14fc36b09e6353c34984871906153c1dc8d57053e12a420e93611aa21bac38887131126351c6908881092a0d3214fcc83090e15346aa849b02520a7c29143b989e6353c2438c830a9a16442eb8d55093604a41dc942c8baf121c1b585a70eea12a499b83f107ca351c6a4870d009213343eb868289e7320c243848b25be22643ec887f116e21a48db8d530a9a224c6a8841d25d23552243cc8306d6350498d836b0a9a11fc25984ab1aaa4c046a7423b8f2e08ea21ec55727c61014658441f890e4b7a08dc52d023605f409e440f8a9a126c01a859715010e4620f8d50853f22e4434829e86d7352c15f8cae830315442a78180869b041c45584f2865f21a445c92e88607224c43e942c853f345c65741b99166148a04dc25b053e) (q (ReplayFast.packedGroup 6 0x350a020c001008116ce2b885da8b3f3a6c15f906e80af015c14e82588b2f3d7424d8c4c876f0ef41db459188ae0062036c06d124d163e1b9854b06e1161e17982f51599161624a80828aff0ae4811457b9412388a2b9c17902ea2a922b4cd750b06298a2b3c2351639153627c87c08a8b13e497b44f385fe008c20b448b93d229e45d28b7d174d113e0008d8e84a3094402d444b881a113a03bc6df005201dc22544498bbe180a207cd072651065e019802d1b650636380870d032d01de03b816c82df1b7450b413b808a1c8a011c44900b6000424584f300460ea41708305027605bc5bd89e701da4a0c67e87f7108222840c68b9f09ea4fe20c6c6d528fa4b9c0c68b928277008c1d4805b060a0b843e684f3091600043d786ab027605d4274868f16ee13d45ba413b8002276441e80db081e276a011c44909e60004245854502de04ec2a684f5004600040708b86827715143d780010892213c245813b0da223d468587ff03962772011c02301c22dfa2a6cb9d1712174401144f38002007c48f84f3000250648784545889205bc4a944f3800213cc2a090f089e714f400f448b8892000426f89e309e205bca42895288931f1490884478002007e06d801e82df05bc02d438780020e1c4ec4417800251ec53a43d194a211b21c3cb7104ea2de217fc00112790816355896683070434961412d9de64d12026c9eb23e101162238183009a16ac98e803b002a44a402282051a0e186c12a404d825a111c17082ff1bea01340c1803b002a468433f8ac71c9e247c1c3805b075e14e40e78559228a0f1401783250f321bf4224929517d227d21c3c2ff1bea105c096c44705c20bfc6fa804d03064edca0a83c5008615148d084f5095a1e1425184df221a19fc67d83af07a208cc04b807b083600bc17b84f3070e1124617885f100a04b42298ab0825b20bc5f4814f165e04b462f444998422a9469e8c0e888f0bfc222cdf507870f0c02d44178e823e2217fc2ff026b00ec20d813485ff00540c182ff007613ec0a6841700b6013453583c50c7e469c00881bd846606f2218c5990ad10bfe00a803b029a105c53583c50c7e1e6c2ac404d809a07d620c814c826b260402a404d809a18ec32085a9030600ec6fa8d07238250540228047002a135c12a82f8809b108c21385a90306013417f8df5086204d48e084f501ea4e649d99415008e25fc0fa443185fe37d42118427168e099c57f81f502690bfe026931d084616a417f865116050bfe20c83c5088d013600a818308620bfc20c85a90076016c6fa804d090606ec22242ff8862108c2d481832382186c2ad93b3078a057416382fe886320ac0c14135828604d2108c0010421060e01d93172636122c1e28a6b00aa011c0c193b5158e19fc67d80010862106c0a1823328d2007a218c0010f0a29ac00a84490862153404b896a8a9b2e944f28ba301f634345cb4183a76a005420b8425158e19fc22480d7046627945d180fb172e42448499089211e3c34353818289174c6c2458681007644ac2ba8a6b05262752245d31b0579016602c8dc888db168c2424329926a0acc14e8e7a8503445c327401986520a047e0931b00310ca673582811f8200642d58b8f054e3d9402e8d0727a1006600c845e84a7074c1294019a80e0062140c2bf1cd500661408018836f1c440db80f506510a0622f852108da122c1d687151f2a39ac5c782a71eca1a5402e91af166231e40fc86ed29520a02245c46d1f2a117c23f849f1f821c5427e845f280e11b47ca848b1f6e13342d8446d9cd64c746b5445f9b763dd221bc5a10909101e0418c110cae0fcc81843558a7a20ca0a6c9812829020e041814d2059094e0ed84068107413c0418656829b413c041906307d20f1481e4083a09e0054129902d262e016c6fa803b036a040c7bb8e970002053420c841b082e4194702808320c1053602680a9090619540a688a884a73ddc21b9065002e0d54783805b036a3a5c2368811103a117c2a6843720ca413c02d81b51d2e00041dd801507c240f42dd8b6f229a1a4c129445f9e0e08d4594939528ae40f221bc729086e3ca40e9845f080d10de827866d07761ca47838e972016203c21b85bb28ae3d048248485088217148a6404d809a120a095cf6f02563de22b2d035057e3a322a8ce1115ea2fea2a7c5bd090915361d4866a8a9325249f4827512d5149e27c89408063149c01845238af615cc242425d84ba3f0a28bc38b0909143e3db87b318d5142e27d92fa8a07087c73444f38a2225cc28744db875a021433482bf21e9133e33b85ce8957006c8e644a98a2e41c2248c7bf1c01121e5d98ea6890b17bc08185e888d3005401d8a6b08d108c68d3823081f753a42298b90809b111c225804d01f61b7a241c5a5141e486c2f444819566304c6258985187d11ce4158f5a88d3169402d8df502061b7c22c40e58fca1fcc09480e488c300e4119445f8f92005c8a7441f814202f48fa9272839b00b409481cc836f06dc081857e84430884528440f8d92007a16fc2df2345100631d840085ff3e345c18f88834b0bfc532830116a503f60d280fc803b03bc0ba801c8803040c33f43b9889602b4705401d88a600721d8c479056a458a1d7cd07188d060e2fc83af0b1e16cc0c186af22a10e1e8d184530667304c515827518910bde4e08a431436) (ReplayFast.packedGroup 6 0x5f41b992b51e32244c2618098809f03240f6810100b60c24030801505f2065c0a4820306760dcc1bd817d0a8246a495a806b009d080e0f680c9002a018402d830905f20524266819702021b9c0d185c51872073c535914505223c4c59482951592381c10190f0868b1bbc54e817d08524ad219dc1010dce152c31e862d0eca173c1b885890cba0a2434b86a085f316842e685bf13d61efc29f808c832f15f40d38196819307b408086e700b60c240d18061258245042df80c927c204e478940c993163c6406441ed80b60c240d1806109fa36a40d1805b06122ad427e8061280e262c0c990f103da30ca0f8c37b023305f408c41a39a0e01840d18f19086e30e466c84f503e24f841eb814883e314e453585d68347485417c81a3098603d40f89129228a4eec70383231652289c9cc8c6683e3068c3b2921505f21efc00a831119ba18f42a5837101ea130c90e81590dd20a243258126834714ec23f921505f2152c5778a19180a329439a80f50c7a171419d87350e76180402d81b5034609cc0f8433b81ea14ec2a58e350bad07c633581f11cc63e043068c78857701243414273868a1cec37742178e6e1cd437b8216827b13e42bc402b80561c2c23641198a8e04f408c93ce84b327ac2df8dcc849f4d040a441bb802e375c3228601070a148a0c0c62703023e6a088c001127d019608181bb009a1c2c37f83d3002a1bdc348871104b2168c0328eb1094e0ea44a0856106ea056419d4065820606ec026870b0dfe0f4c00a86f70d26177c38882591a46129c4a08c7b11be040c1948111049e4d0403241bb82061c2432080150375096608187130e1217a20b1c1c3098d01ce117897e809f10b4039815d02c6110c02784cd0a2507de15a81f705ba13f40ad84f683ef1b7427e41498292057e02d81cf04e5049e0af91a703d6194402d8347024e073c2d88deb1c4e19ca093c15f234e07ac3288deb024e135a0afc5b102be016c15d811c81f303e4382415f84b2057c0f5c3470cd616c20afc15f03d6375413941eba28a09640af86e103ee07ac13981270e2a01845318e3c84e70e8433941f7a28a09640af8aa703ed096602d863304b2073c159867284b3016c37085b103ae0004093871504b2099c0d085e684b345140af8259154e0d1c0f1806104e614cc550425988020e1c33982590ce6016c1a385b1253a38721c3c347225225fc2d8425980b60b8494e84010b620b841a386e109be000412c83871c3e09d4301864722d606645c4440180b60d1c0af86e10b623754339929d080224a427d854888030d1c54a43a1856618ca1a3c34712da19ca1a3c05b0616049a15dc40104cd0686a74801e82bf19ec894814982be16c2093c1490b6102660939145007202640d085b104ce016c63089310cd506860939145007202642d8814904ce29ac0358b5f074219aa093c5b1024e052433d415f8dc218cc26b82bf02921c5449c40f981f229020a4c2bb0292469c0af826700c2182c0af8267225205245358039048a088c15d80610f421e6c92d815f04ce05248948a6b007209140f1822323421c5c315415fa28a29ac0a491a7002a016c89481a1048e00e43ac81492252092c0ae805b05760004030834702be176c2d98938868f00042a5897d21e10aee67c814980b6004408e86e100b618cc1a3814914d6005400882e109be113c8e8929506220aec49c860f016232e48d587af25a610d44fa80390da213a45a0863f1a160f2c0ba8a128c1f1b8402d80110c660d1c22791d1057624e4535860f25e21fd2307c54b005e0c4494a91d1002a44a41708c3104f61ad425786bd13ea1efc69e84e9011a1edc3da8c0e857729ac31986a30d5a1aac15d81c7016218ac1b48c3d05a644f428384ba889f1f348d086e100b600441828a6b018230f468491a2868f0524535805b0022000412c866b089e0d1c18285d100d60e7421a80c11a124fc20a4ca6b00b60044030866b068e0c141ce8149018230f2305c7591ba9181e2c1828903ed145e3b085168a031c542bc41b9818e140473e81b88c07000413a8b848bf719a400082588bf33bec2fd9415218e43d41f79109280e17e22fdc5f90092438ca03910907d243d22fcc2b320e117be2cc895a8957005472d43d987ae0f642be84aa8b7f16ec21b45b98b7210da09bcd91152903ee2d381370c85007e53a801f14ea03ec5ce825912522e8c4c2923f171503ee53a801f01f61f34a31919681f7007c07d84478a7a13d4a0c40fb9716007c2a58ba5172e0d4400f854b174a1ecc0bb8259072e216c42c88ef11b603ec22385bf17461f146df8ba10d5e1d5a2dfc3011ea613bc2df444781f6007c2a58ba50f6609640bb839710b2236c42d88ef09be13e45d1830110a103ee00f854b174a096428d8ba127c2149c5d189e501f619d212cca75088e29d42a580231749015e12c82b700ad17ae4218062801317ec5aa800911a50cbe477832e8bd31c4c0264127824e19fa2f3ce4f000a18722f1c3f10105068601481a11761133e26782928bbb485470745db85fe0c1424545b38d56008c53b4581899601321a3d1a10cd5060e1a38182803b139c00e40a7801e029a0cbc5810b6500d601a81968a1f1ee4287435582fa0d520dbc4b1036d095e0bb8256806313d401845d79d4612f2232c5a308c914c617085308b9f18f434d45c5802a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c34a82c503ee0a4a0fec62d024e0522010c0210a29049e00a875d0ed201941c58b1503f903263ae8015002e1da402783392636052200bc127257a005c06484230291049e31d80c903b603ac09340c980b6040c064804f07bd0326064805a83eb29ac23e41bf809e07d42224165809e015c0df827706521ddc211827912c61b0c34891a302ca24a40ac809884f3013c13b832900ae12c40df877708463aa438c855b283215e40ac8375237246ba0dfc04f037e005c026805684e709dc19441bf809e015c13b832904e612cc02782770652015c0df827284ef0abc15c82a31cf109ce027805714b21ddc3f186c284d70a4c6e88e4884c716742f7424d854e3fea0f4c89f045e07a49bd40eba63a03aa115c8251db5080e4a88a7e835f0b943d281af0b8214c20fdcab5010507362d2854e8397163477041b98c0e12dc14a400980b606e40fd800903830934a2b41b983f6002400c81b905c2070402d81030aee3ca415a8498838325b40dcc009280e40a2004c1b9245a07ec0dc80190012072c41f804f20520ac411281c08397072c00481cd009e07ec158805b039e2ca43ac41cd837200240fd90a7039638841588c4100b606d411a8019205227c475a8277071e41d411290a90c9a10c20e5cd6303f50026004907505723ad2004ceb5039a06e4004842f045e4d4452482a71fe100260e690a900b6072c0e781b904463d3c853801900123c3a0fdc05b039607540a441ed809e0ea20e0c2af20e906e60e081b92152073602781ca8383016c0e9805b038207540e5ceb5056640a20e0c05b037242a40ddc04f03ad06e63098019214e19fc2fd41b78ab2156c3cc8622835b48643ab41a7809e135a0d1c04d0e2a03d427c84d702bf4a6c0af40539e12014a0cbcd191d3903ae0d382bf032e068c0d385a92756013c07582b320bd03ae211804f01d60acc83640eb8b520ecc23f804f01d600041598f7e834f065c2d493ab076611fc0d18423084e069c77a8ee9078e06e20d3c423009e069c15b8e98834f16a41d9847f2756013c09482b703723a520d1c427009e068c6d782b71b81068e213804f057e0acc70641978832013c1e28197029a37d20cbc197057e0acc82541979da23b0c1f48ed283130b5494393d082c3058452782e31495058617982e715f901669e88b3100b1053e2ac855b0f3244ea0a3c5df0dfe1c2c046804d031216d4115411d9b2e0d2a08cc6c105421a4419b411188ba235c636408d8e26148c04680150b4612142db8a5108ca0cb488d804f009a1efc9ed92770aba0c440ad92ef01ea12d2046c7130b021c4c2d18103062a0e7428b83d080b3379454a404d80b201940818015038206dc21a842b00de1c44291804d082a04442658d26809b0164081801503821c444f582790b4602343df804c82231c4402c81030099042e4a1801881d7031c0e640c3954e08ba025c96b157248fc60c8a2f0a96316c3d9817900960d4496482f310b6217c42b87fb0fde212c0e58863189e018c2938c5917ea21dc33a831b105e2fc46158613029e052c13e826325e63002025c0c3145e24a40758947009503ae2a58c5b145e06b49f08c530e5e030c60c8ab912523164180819309fa2fd4908879b00b605f40bc80af234e11c465392b502da300408583431c6620bc42b80ed10962fc418f81d923ad030e0558c59145e1bac06180b30095030e90a8c5918b61ebc5178ab902ea1c948d1923f213a14a459382ed18a5012e62c8ab901863064180804a818748fc08c404b945e05e462c8c6d10be215442d87fb131e2ae40888c5317ea0b3433a8985166602d45f88453189e030c01680e7029e03ac03d86e7023a03d462d814700961cb20a3c0f518b61cbc282845b078a4c6208ec11d05ba18e44c6411d809e10d42a0896a8233036c5934111957228bc62c93e1035a19d2074cedf057e43ca064c103169d013e0279249009e18ec02786370192016c0278103169e394408e40c9809e016c0818427023a33e41338423234607ec13540999d5224aa030c4cd07b1013e027805b0b4e0264030864105be108c24e85790ab615649e8831102b61e647894099813203d43169215009e016c2d380150922487438a815b01920bf427e8965139903262ab805b00ca005435a80cf024d02660a3804f809e16a41d9804f01ea108c8d18b4b084e046402780f50846468c5a5837b009e03d421191a316961bbc022404f80c2013c90a80990e3217340d1805b061613f43e69211068e43c426681108133068c02d804f01d20c14185923f12d6252450080d314ad013e0d1809900c2016c0ea804f002a0c445358e2d08ce032432d89e1028735dc1d640c98f7e11d42ec84771a1e4f846e5409980c23c640278311013206ec4a08467122e0dec37780c907ae0582064cac107710266027831100c23c6427c85cd2682049a027c1a300c2016c309830903da0404064804f032e069c78c85cd068a080c2a0814328820262101c94921e200044b593e919ca0c64555826f186d069e0cb804f0192137c0f6810100b60c240d1806105c2184c3df854b0c7a14fc2558aef0f0225240d392ef0e7609cc1d28a0512d64fa44488cc306321c1c42e8c36832f013c0f686e700b60c2403080150986065c3df87650b9e343c6e5419780b60c24030804f03da04041b9837b02fa150495a821506f6) (ReplayFast.packedGroup 6 0x3462e584da816b0d5c0d540af809e35d2016c02d01c902b60ba80b481331a3402d4059845e06240f4405380c62fbc604405182b21442013c0ab170d00560f68521002a02640fc802700fa013c02885a7009a0d4c361847f09ea0f040af805880a3014400a80270042005c0298019026e1a1a029c015004e005c027905700a6315c00c40538132009c010807d009e02bc32e8b2925321e1c8d382490bc2106466f822509ea1224601901c80a3148400a8027004201f402780511652469c94d84f504261b0c5ab905680a3005c013810a802b014c013802100fa005c027804d024e005432e81ed021602b40288cbb029102b603e804d0375026603e801700a6169c0c68d7280a703ec013c04f0752014c03e8027009a06fc0a484fb09f209949a04053804e01f452886c309ea0352013c02100fa005c013892902fa02642d085cd08b20964029822906ce02b420e8cd1022d026600b8099037e013c183859e8133511422b813080a7005c2d0845904b21084888402780fa009c27d8053002e25aa013c1bf004201f400b804f01320344496944512d611fc27a80d50ae203ac2f885bf08b209640da91a7136a05740b38421004e077424340eb837e052494d81a681ab06fc21b824e81a3026400b8b1301b62a9204cc457013226e406d899e8133115c03e84df0c2600bc2d7831b1386036c4d5402181d6005c01091c1247e0262010c0d5002e03ac0688c47004206fc03e84df009e0464098811f0d5631f208fd03507c20fbc822945720dd046600b861308ae114c2b98c490636303a06ac0d1004206fc03e804f009a0e0c52886c303da13d406a83d70ce50346075801700fa13ec494809981321c1a067c0cf1486114c62440cf88ae11445154099841a014e22b8948804348740ae8021009e0824320801700ae0af408c82c71b7100863df804f037e01f42d387770eea1d742af815b0c8209cc34a80cf0c5a0b14010809914460bf402980d082331dec19180f5043503ee0278412804304e4316854b0ed2046400b85570b4e03ec0d8811f004104e600b85570b4e01f49f18405070503ae03e80c301d6016c02783df0291046603e8695095e4e0a06ac04f152a170c0a484370b7216f416c409981920c6203ec07d01aa013c02b407d83da124400b81390b4e1b044f586910d8601f406a804f0a72064c2ad8a9502b2026408c901d037e0ab209cc0170272019448d847304c904e60278959024f1f141de8d07270101f606a804f0b4e049c317807d02b638bc3618539036d049e2d38017009e155c6b993e30682201a06ac0d514d60a4c34c857d18a2013c97d843709ae03545358293009e1a6462892fb22c6013c1d48a950106005c023941504b612e46dc804b05c609d460d40d5809e049c40380d50f7e33ac3168329029e056c0c382dc81ab013c09388070706035429c81bf0979035638c804f024e201c09c814f0e32013c093880702c6154c06a87c122824aac144847a82c7013c23c837703f5053e38c804f024e201c2ac8539027314a42118139038645040fd4127809e16840a786dd0f8a4bec1e98695024e37fa0a7c437009e16f400b85f10b7e13540328719029e14e421183b1156a058c04141fb898e07ea18cc0170b4e10f2183c3ef0ac90bbe73f82f305dd0ba636d831885cf199c00c42d589e2020a121c04f025d06262fb824307b9030e02d81d305aa023459e85a301860624183816f94d63142061c1db05aa00640468b3d00b601940e9869502de1bfc193870b018618a43a18d0e82df023459e86950b4601349e8861b264d030e0e98257064e29ac8a280c3052600e40b742d5a80e104a12bc05b1bea1694a039317078a505423480430bbe095c36b86b30a15095e1738315089504264d68109238228cc91f80dd138904264d68a4514160b5450f833d04ae216c3fd80ed02ee13c408442d585d2291214cc6d325ba199414c408b811652f214cc8490531005600a82d4837300540dc4059802a016208ec0150239096600a8258805700540154217802a085a1c3c015076d03ee00a80fa870b00542244077802a01da0d8c0150361033e00a80ce83e700540f94371802a1bc20a2c01502890d2e00a873e868b005472b433b802a18fa19cc0150dbd095600a825483ff00540ff4337802a37e2194c01519b9045e00a811680d300540344327802a1bda18fc01508210c6600a86fc862b00544ef42fd802a364a17cc0151af50bb600a8d788053005401442e7802a1622172d26304590b8e51884f113450b7e4d480dd1381065e27582b3032d04a6094857a85ab195432c87c684a715dc94d81d684a3012426f801528ae16ec16a85a308da468436c870b023a094c349858913be16d428483d30c2208b43a18a9d04a1094e04685770b46094c15a85bb08da2afc628827285ab501c15e42518b76515c024808d0b4611b412986d904a21a5413942518e16468459485a3011a00542c485b507a608b4128832685633f547eb874d1f9d0a8e3a28a5f05ce2f8a150cd0908690a3673983f31cdd0a0673983ef1cc9059615082a305020594119828c85473ab402782b320410a8601c804524ca0522146cac7003d04a60948cb284f306a49b8855084ef0fec20f41fd851a234a0fbc5ab05a9076e0ed81648397164c0e54165802e19fa064c04f0eea03240fe93b502ca)) (q (ReplayFast.packedGroup 6 0x287c0a082991826000c5f6819f010e25041358a3901e63092043c54b05b2025c08d82990a960b6450f818718261154323814102560dfc4c38989155200040928c290226021c0778c2509ea038460e4087814605d45e6830305d60ffc3f4888f087e0f3c05b80d90083037c04340038a96287c0c3829918261154051864705b20504095837f012e2aa40ba8195036a03b4189811b18521ccc0898bcd02ae000c1fe83ff10a6223c21f804104fe0c82189ca1f01460b6404b8313023630a2189caa901da0b640a0812b06fe150450f817502fa044c0ab8313108e228c96e826b25f2324c2938c1d09be328c61242998a960b640a0812b06fe15045548187016206546c88b2924224f845f68191283224a43d68c2909be09ac39982990c490c562ea814c83b711049d094048343076c0d0430783b6315a0eec1db03b90bfe0ed93328097076c02541eb83b607aa039c1db00e50bf60ed85fa803f076c00f42f783b6105a171c1db0ae50b7e0ed848a85b3076c17f42c983b6143a163c1db12d50b160ed897e856f076c24142b183b60cca156c1db075d0a5e0ed82f681f3076c07c419583b60652144c1db093109e60ed845884ef076c4f5409983b60262138c1db091902c60ed80b084d7076c580425b83b6132a006c1db001909660ed87d084a3076c43a422983b60ed2112c1db0cd5086e0ed8270842f076c4fa421383b64a52106c1db14dd08260ed8c4683f7076c4d441ed83b62f120e3c1db150d07160ed8c0e8387076c55841b783b62f620d8c1db187506ae0ed8bdc8353076c52141a783b62eea0d1c1db15ed06360ed8b1e8313076c565418783b630b20c1c1db18d106060ed8c6482e7076c5fb417183b6301a0b1c1db17bd054e0ed8c6a829b109420d80190786013c04583c5029a058c0a983e90561058e07a80cf83b6033a0b0c2bf021d057e333808a82a73ec43a68faa8287050c0a7d4071b71043e0a98fd7029e043c7d041539b7207540ed8db9299a36e4005814f1f9a3e840a983e31f61054e0ed85f10bda1a04135414f84ae00647eb83e9078a34d209cc3f3003104ae0ed8bfd142209d460340bf83b63dec09580be826f076ca22412983b603e407181c6824f076c2a440078b3219b430980010856049c12b90e722b6234c46c886f1036063c0038439078a4362093c3c507d2049c15f90dc824f0f1498e83f307d2434208ecedd04ae3bc41f483c51d9104660ed84f28117016c0458fcb02323f5408e83c50e35047602d808b1f9604647ea83f11f3d04660ea8f7d056639d2045c08b04ae0462045c05b036a39d408e886d1036022c15f82b906d6049c7ec411d9faa006408e83c507d23eba093cf8f0d2a07e4535806b1b6a0a5208ccf9f1cea046402682bf1fb104767cf91431fb2013408ccfd5021f0fbc00c410d85660adc77d410384d20a9c65a8de31fe902f62c28064805716ec291802a813f027c05e40f38a1a4502075c7530ea217e2012c3bb0b0a06a42a8849b004a202a032c0e5002f005c00481db01d63a347b883a900b6074c781856500ca01348198083032619b44078f3d12d6013403281d30a72051c58583250982088c1288fac81d700247b8800100b6074c08183a903422ca4335401781ca3dc48188e8d038a005c02d81d700020a5c0a4840719be094c25f94bd102a235440888952056031c81986691d1a00045aa862125ae15ac3a486eb08c611fc3618954802f005c81880090cde016c0eb8149080e4a6c66f84d109ea0a440258a9305be15042a840e584ae0f0a03bc33b009201da05dc309132102862e887b509e2028447388f7124102863f88801061e054c599407d8f222982029c053004e013c696405380b6009c3dd821721ad009e0d1853f0d621adc3dd807d00a61e943d08315077e0f94013895901ca197c21540278a7e014c35886b707ca0efc0138ced0ada3af40c040538d6e1ae41d981db0a961ae40508053004e14fc0798a6b0592165c03e856312d619a40c040a18d720e1402d40538cf61adc35c83b30d6e1ac435c8b3f0dba219c8de853f004e152c0298a6b04f24dc464693db02520582029c7bb0926510454f80ea804f046401384051315009e35c80ab0d621adc3dd8315077e0f94031804b038e009c28c8127142a302452f80a108aa02ec3f4888700a60f2400e8c1509f23aaa05dc0ab061e2852013c11d004e1ae405586b10d6e0efc1f281c70096018c18a8127142a30240b880a108aa04dc05d88030fd20434087888717f2305c5a6852b0e9504de35c86b10d6e0f9402580ab024e285418a8c0908aa04740b883bf038e018c010807b0a7e03d413b8432824f1ae42a58949023a009c35c86b10d6e0f9402580ab077e071c18a812701b62aaa093d20d02e64baa08ec0270d7202ac35886b707ca012c18a854b13762c3c6b28b18804f1ae4055854b004e2c3c08e92f10e79009e35c80ab0a960d3c1ac8cb725e2009a08fc0f50865046608c884b10ae1cec35c80ab0a96076c01793e9009604743dc8549072d046639c873b0ec21cac35c80ab0a964fa408e811f02321bd414e81db024e15243408f6e824f2804547411f9532036c582411d867e0d3c582411983064b14592410b867e0d3c1798a4c81f701f43c940eb8d6e0472072c25706c9035600b84c2814f184c6e7401b8036029a008c01100b5) (ReplayFast.packedGroup 6 0x1de2d0827880db002ca4340618016007a01ec66f02bd00de2d380210cba051200ec149009a07ba004c0c31dbe007400480011db60fac1e28ec4803b0eec06180119ac60522003c14926861334030857d26be02a2000c0070032001c290841b084a109c0008257002212c425180e90396034400e93e508360afc44d8ed11db207f46b6401da1ca3b8c14590f4802300f48958257000e109c2d58011010a0afc59c4011800e106c212804b079a14bc30e40078016106c21291a3000e004411287870341004612b8314800f175412b814d012e004421291a301ea106c2fe807b0ae204d412b8037084a109c00e83e92882095c0a68037084a109c022852101d6001c86d4011884a468c07a8257006e106c21384b109f613d418a807b00da15bc3c380a9002233fa036c2ad003a19bc14b8453038606c40e28121031900de20d8425007a01b411180970baa00dc2d280f52346103c1ba82b7041207341fa80cf0d56077408740378baa053403680970446002c20d8425084e03d48d18521006e01dc053800700f61d342e9861f11a62364414886f103652f476b895f1cba08d499f851d01f101ee0678787016101de21380771dee0fa41e28ecc80ef17542138075857e17e2003c41b084a001c08e4037806e24da036c0750baa01b203ac00b0836272c0d084fb056d01b6005801f084e053449b800b003e109c01bc2bf0109007624b81650ea21d4c884400b803a00540368075006e1b3400581f9123e062a036c03700ea01b4366800b000207e4026807b031619ec0c2817d019a0bc203ac06d00160e44000808b00ee1864025806d006e01fc535807502aa2c6a03fc0370d9a002c0fc818a80f70d6c03bc00b006e1b340fc8003031501d601b80010116384c10e876280db084401bc00b03f201aa005c01d0146002c0628037001600046dc400b80fe000404581f9003a035c4e9800b0c1205740b386bf00da024403b82ab016e0202036c5ff0f9a4e8a005c00100f601b403a800a80db028403b80a30002022c0628b0b003a01b4025861918ba0c041d48c1c814301ec0408077014101ee051801d0196031401bd43b003a028c36180d700fe000403b8b11006e022c4e981f9095e129420188f9056621946d68e6d10de225414e80c726b602449c6807a819701fc0008077011601d404880b7854e0134140801880eb274c06b801d03f236d49d18379104205ec03a40ad84ae0532051c9d300fe028c38a80ad07461c348cd8027009a07e402d84d706f20c8c1958c45080a09041c040ad8146009c03f804d0e2a07e406b89d3018a20d49d18405015a075c8a288c8815b14c412081ae81470074055808101ae000404581f906f6000c3a685410805024600080908143127c588407f803a005406b80770002022c00e8b1113a638ec05080c5014636b4083821900fe26b430c81fa8147028415980c4814301dc5888e3b280e0fc46f840919cbe087c6ef40778002022c12b83c51be2006403b821f184501ee00085031bd101de1f48de680db2af430c804a80bf1efc2ee401d8002007407a8142803b000402f801d0a9607e40368e611cc6013c105818b121901b6000805f003a152c0fc82b91ede013c366818b01ad017e000854b03f201743bb836b00be087c10382a71e56062c6ef405f8002007402e8d99011a1ddc2a581f900be01dc03d806d09620a3469b407b83f2152c02f8e35274e0c7c02e8001003a36640468c4300ee11fc4e78e4310ca225472f87791ce239a40658e6d094a000423740778a96000402e801d1b320234621877700ee0daa02fc05d000200746cc808d18861ddc1b5854b00be01de17382c680bf1ddc3b0876d0ef2009c35e86b5023e274c0fc8cc9236a471402f8542803b0a7415782b31cc6017472f40038a96000c494801d148a16440a9401d812224a491f80030a9601dc0c38a1f0336034c22b8bc917da028417081a513e23644240801d184901de03d80a30a9624a41648003012205dc180839910b623bc0be80ad09e2261452a85412422064c4b38a3b141629ac3cd86a309ea040403b8a330076280a056c07b04de024203dc0a30a9624a41648003012205dc180839910ae212c42d87fb10be05f40d484f1130a0b340568b33030205cc2a093e100f6039c3738e8b1e0a060c19e817100b61a2478940a38a9624a416480910006033c05186750351028e067817706020e64278885c8123000c2a581890b2226b2001c54b0002000c1d48b5900b60c2c18282de8007152c16c81950162000c05b80df02ee028c97c84f504d60c04007833d06ce38cc095885b10ae228c4258091012e4be4135853d0162065416c817d02360d5408b81d1003619740ec82b1244a20dc63140918006152c06f817701464be4135830105b20654058800f067a38cc42b884b06ce04ac00a8091045e046c0ec9225030609d451f400f8a7a05f493e91fb03a2003c0f940df831209d44d640d9809a1c7402b40a38a96028c00140b78006152c16c80b701b20d9c0958941067a161c135831105920424041827505c606240b98395020a09fc71440d98162065416c817d014614f48ba81f324fa1e6c00781d0816f152c058819505b2067c2a080868147028c13a89ad01c228ca051c18901c2012a043d2ed0f36091c125813f04460852001c54b0162065416c81871552))) (q (q (ReplayFast.packedGroup 6 0x1de03b801302c501de03b81a3038e01fc97c81ab2592216c477878f088e06da031c0e100c501fe03180e1038d01de06d81c680cf174435582f500cd018603e80610026016c54580ab15120ea4182883d14f5018603080ab00262f844fe816300b60ea418280d31769018603e8077015606ac03f806080ef02ac03b800b16da2d6457c80e32382018a03bc07d00ee186403f808193ae016c0698a9b16c101fe03f805a80ef016c03e807700ff2d641d48305107a287203bc07f00c6521403f80630f6213d4005807716d2174417d8ee680ff01f41a487310016275c27786a90f621d5448288e1120623bc2e884570de501f60408aed00fe2d6403e407f80fe2ef40d38a7d13da09bc5db408181b629f203fc7c500fe4844576407f9a0e29f406e806280fb002c5b1407b8016299a03bc9d702ea299a034c069068901c6131818e80df27f41a889ee802b004c00a406780fa0442002c2250115000e0098067000a000c8d1837506f60c8c04a910f06220a1c12281dd015a050a001c00500ce025c04991a30016007c001817d067a004c887831127460dcc1628677050e043c19c86ab1726279c6b28b8c800b15e434080ab061a1c74000800509f23acc0a440678a02468c033806d8622004c361808d009e00e4215806f00e201b425a4071811a004c3618a5109ea093a036c287005201240a44067802612742bc81f680bf0eec1348c51054e2e041f18ffa80a72574536405194d600c43fa819680630434254402f802629e4007826105ee016c8d08c6114ce238c1b18a770e4229a2007c00f13261fe468381fb0062267c3dc800f132600bc4d389ab026224ec05a80508063003c8e08948805f01b401781fb27c211444d0402f802626b402d802f02fe02ac3e689ab074e45fc1b08305133a20f44cd402f801e264c00989ad06ba07ec01889990c9213fc48c891d133e00bc109925f1212097c42f88570c2e18544468831109614a49f089a1014a08e493983fb00ce483c3ee899d050a4bd2018c03100a3004c4d6403183f64f844d0864700a61ec4007899300a226ac2e88031134a1394368805f133a495c69d899e80bf1b441bf8731053e08ec44588a70d4900c6007899300621fe2028d3e10a521f1402d805109f2157407f815b02ba079c8b382a880a302ac4cf87c503f64f844d086470a52014c11a81f9001e264c4d28c41079601c402f85cb0176266c028885f05de538a028c0f70daa0f2c453888d245e132421d84df08b60fec028855c80bf07ec9f089a10c8e014c3d8805f0ce101c60fd864709fe003c4c988e511ba2234425843b07f623c490792551339017e9f089a1079614a4007899300be147c3a689a30b1605640ae917d0d76079c2f290e080bf4f844d083cb0a5243642f2805f1346162c0ac815d22fa079a02fc3cb09c2434402686af21b9014e0fd845124262682007d23f002626b40fd899f06a2003c02989a325f226ac09886ab273a216c477896709be064a029c00f002626b44cf835100f601c402986af00be269c28d839305c204c42a682ee801f004c4d6899f06a20bdc109821b00ee269c00789a300e2014c28d86af133a1d5c47e884b258a44944cd827d17fe052a007c013135a14f497c89ab001e45d43cb846b133a20f44cd819f010d003e00989ad25f226ac35581fb0f62003c27a8367134a26745df86d111d623b446d803680ef01dc17b405f8a5a004c4d680530a8a017a03dc013135a1cc4038899c80bf26ac038899d0e62017c03bc0970235017e4cf81fb132e0bdc30c826c80a701c44ce873100be267c1be81fb0f62269449489ab0d521b4403b89a727c226840988647065e014a03bc51b035a2442038c14100db002c4cb405f86a2267a029c6d109c64ee201bc731069a198c3aa4021804201c4162402184960892009c7bf01ea14fc4c58021006e13d400980890efa1cd40fa84ba8027262c01b84f501ea14fc0108435085601bc009921d02b21efc25287610942014c2498ac5081a0cda029c0f5131601340a4403781ea14fc010842b002648740ae815913161efc01b813d1b8e014c02687610292133426884a103b60cd2029c435085601bc8ed93d71c562bec2268605052100de07a853f0042262c3df8053006e1df423a889080a703d429f8021086a004c02982230a9648740ae898b242a00dc9eb824901e2018c6dc808b009607e43a482e100b606d473b894927d20afc2f985951cc9014e29f80211316152c02f8037804e13f2010c54b0042190403d4021802619044c580f50f7e13ec27a80d502921d9415d4013a43a05744c580f500a6004c27a80370042190403b802100b617840dd929b03d500de009921d02ba14fc07a87bf085610d469387830e061e140379009089a1cdc19b83d5284d004e2a58013047a01ea009c053243a05644c5853f01ea1efc946832d00fe004c39d927725e2471c01b93c880271efc07a853f00a60cb403f898b0a96485409393e912920b1c90e815b00da18f42158d270f0649ec037900901024cc43fa80131c6a021416e8191012217ac0f2805a81231ee40178649120220c442b839902160972042d4a31b220b92040c27329463c4c995406d80a60cb402681270d8a0dc417c86950f06013c3208037044e0b6c9d381b300da06ec05f407f886a10b401080c908820e1a03dc00b21e1) (ReplayFast.packedGroup 6 0x3a03ac0031ce501ce0018e8480e3000c747406f80063a6a036c0031d9501ae0018e6480d3000c775406780063a4a031c0031cdd01860018eb880bf000c74e405d80063932022c0031cc101060018e44807f000c72e403780063a7a01ac0031ccd00ce0f1800e805b067c007401180063b02003c0130b560eac2478254800b013415e40038006001c0028273011a31bc0088037008a4c749fe83f31b6d00460018007000a09cc0468c6f07de1bea003c003000e0ae40224007800a001c016808d002100b600182b300160ae4037804d02764072003c015000a000c1198007005a00cc00991a1023100ce046800305720a92016c0150466016c38a8a6b00ce31440de8305001b004c08c4007800608cc159800b0afe0ae47b7806f05fa01340b2400580060ae402283f9057a0afca03816507de424a001c005000e000c006931d04ae00b45c088f307ce0f14126402d8b2614840028003263a001c0068033005a106c0df825700160a9ca5e803f102a0bf433488d50446456c6c68f3880670a9c01980050006001c00680351d7e4c740df82570016148401f8599297a20643f280411bee3c7447980b31229010640a88d50b3200140018007001a00d401d8ebf0b5606fc17e866925ae2d5403c805b0dd617d40e78069062214841c68567190d00fe07d901307e6401201ad31d005b095c7b38139188500360fb868102dd000e0b58007000a00342128002801b00140068161000e00860df8a6b282a010c01a85750d3e10241d9400d800a06fc003800114d65054021800d006a15d41d9802d004100d626782931aea0e6c04c402d800a06fc12b826300161484a5e88191176204440e82bf282a00048948013007e0f1402d847f094612b401a90e11c7e3c9c8839395033a14940168235058607a40114035800a06fc12b826300161484a5e881511aa204440e82bf228a29ac01d82fd1bb629242b4828f046a08046c8830527ee0dd416b8f1a804b1a04676828f064601ca010c005037e01d2006c005078a095c2e4400781ca00160069407000a001ca138049068d001e006800519da001c00a801316161b0a00dd145002a0db45288b31190e2ca4a208346800b00340038005004201ac00d802480430034a038021002200960069129000a0c4413d8015280e001c290800b004a0a8401a8e47002a248c21a4035820632d462082fe804b002ca038521139e11bc11f8c78804300348949407000e00145358715003600e404b8223048a0774237401ba80e00544ab87150016148401a818f08de009c34086eb225229ac00d8c7908fe099401092d71702017c276804907b62ca41094021892a03ea00dc7cf25ae3aea006c007000a016c00a8197001a006c13382fd00c618e402e86ff0e160d04013802123360d2c1bc401b87520014006800700b6002c012867b284e088c026801b01fa0a240374025800a003400a8197000e29ac005822f008201740318669026e019401285e280bb096c1e8404180b6002c013805d008201342f281470d8e01bc349809b0545010629086eb001600540cb8599006a063c020800c80bb1bac0058015032e16642908035031e003463f81d300834b5c031400d85663662003c00500ae501c61e400594d6016c003805d18a2001418283090d86003429c806c801b017400a8d5f03e10016535800718a201748a2805b000a00e433d82ed07a218e42f2800c800b29ac0038c51103e1fd418b805d002a00d46af83a900b64a741bd8225000a04941598f2d03c23782003ca6b00b6001c030804100d6509c04b8223003607740a14061873a0c14060828f06c2099c0a140418a4200540039407001600d40388811103a018453582d322524514188804105a20c8c6c482950b1e15f43038b29046a510426e80770dc612e455a8c79137901de00a84fd002612ec29e812e80c3005400394070b5a44a4535805b0d020c2c4928293051e160c1918041284e0e240ff8555000501060398142800f0acc00a859b0a42016c0058db900ca00cc15f94bd05962064836886b00de31e4030804112aa074c003402580ca14848d6802518f101be2908065017a31e2033c0132355018629082b300c2391c032406385662d22030c057056600c41d8806512aa23e2020c52108fe31e41598064806f0ae4688400f801e0184422807b001e018442280ab0016007c0408b6c801f003c01b8062801f003c53f4037801e29fc01b8bc700820b8403382e1001e27bc0ba81ed00262f243d885d109e2034c22b8ee717522f0c96083c907ee0812033c00f13de05d40f6801317921ec427a8bc30ba23b9a020c00f006e2f1c4f78a7f02ea07b40098bc90f62010427a8bc30ba213647734041801e00dc5e38a7f09b20b5201bc00f25f2080a007c07f00ee1ee41c6800f008209d45d5910b00260c1c058806f2592215c42c88db00ce03e40a0807d0e6200dc8e187550f2219b447d404180fe003c03b8067008226cc1378af88083004c007807f00ee002c042808716da25c44ba8be10282115c020807c810f0214007826f00ed0216009807f001e0bcc03b863510b623bc4fe89fb09e20812033c0db001f01fc03b838d001e084c5448013151605e422b80668083049403b827502f2002c39883431a06217c42b87ef10960c3c05c809f02a2027418e8283008101fe4948d070bd5)) (q (ReplayFast.packedGroup 5 0x1413b8a6b0529000e02b801514d635d2000c01b000e000400183c500fa01ec1f3806c800f006c012800f000a005411981cf263a1c64003400f803600940078021003600941e28e3d282a010c1e28a6b002a08bc8a2803b039e08cc0028a49002e02bc6c482d3014208c42ba8b5b00ee0b040098e3105ae0cc200dc025002a003c00281490092073ca1380551d5e08cc117842f086a006c61e8529059d009633d83c3002a075c0078005041e08bc1198149004a10bc21a82530b8e48cc6cd840b235a134c26880570266141c0918331022a0e7c0b64021802a08cc1e280211265006e0e7801504660014535801b1abe0c4413d8c0d04424d02012c0a7011a01a41f78060801f003c03a80a9263a04e40314017802a0162007c143078a0212002c00500b50026026814e800b00140ea800f002e00141858309009e29ac8a2803b078a50541748043004a493c045800900fe0204273807c804b24cc8b1828f052629242ba842526d9003e00b86e1002e0014185804f039e29ac8a28049153e00a4a13846102d200943878537004e00b40438535001d00b60448335012a10ba012c04f053600940a14017802e0004002871d06120c2c995804f14d645141e2822f005a00cc1478e3c805b0004027871d014238f200bc00506120c2c995871d039e052453581430e3a013c0249427187a00940474005805a012c12b8017000a020c1f68066800b00b4025800501b2013401b8257002e17942ef81b514d645140e980412286219440e804701464e540384047808200540228047046e0264111805c809700b400a805f008a135c03783c30cd20194339929b099a0d7c04f804a805b3d440288015045a00b412b8005046629ac0ef809080a30144016807305de08a422b80c280e7005412b80790136088c3ac4051805a014404e82ef0b2208a2028c6390bca177c5359145008f005412c8c7f00720294117402d805a005433d8232805b005426b8a6b0cf608bc023802d006608a4147805100e6368a023c0150cf608bc26b8047228a0f0c04487c503321a0c0a4406580de020c1f88064811b0fb404640738cd20a74039405984660e741cd83610eb60162054c0a90031002603a806307d600d2001c00300110076001801c816308d4094400f8486003a056c235060d02a60018280814f000c11540a5846a06e2051c1c1001d028611a8568813f000c262409d846a0a2204dcd91001d026611a81e8812b08d41384093848a003a048c00303dd02360018aac81171aec0074089846a0722043cb29001d02160018c9e810308d410b407f846a084a03ec0031d9d01ee001942280f34a7400740778496) (q (ReplayFast.packedGroup 3 0x1600187190006470400a80130016004465c8005021d00561d48002802302ac001400d80160032001c00300b5000600090f0801f0004017400d8002007a004c0010045001e00082de800b000409640038002003400181d50002000c027800b003e01d401e80188007011400280090016000c12b806300d60f8c01a857703a60ad2002c001002a002c00f8075007a117a001c00106de014a000c05b000a000412b8003041a00ac00e4003800207541d4800104ae104c0028251057a09dc00182230072004404b8db9002a00c4336800706d2003a008ca6b0125003e00281f9015a02c4008803f08fe38da003c00100ae) (ReplayFast.packedGroup 1 0xb6003400a800300160c1400380050012003c8e08000800f00440058013000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31087 : (runProg 6 (evenMask 217) (s31087,get4 s31087 0) p31087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h36 h68 h72 h76 h82 h88 h90 h100 h102 h104 h112
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31087 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R Z7613 u104 104),(R u1 Z4 1)⟩,⟨Z1080,(R Z4830 u72 72),Z1080,Z1080⟩,⟨(R Z1892 u38 38),Z5690,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6973,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3666,Z7700,(R Z269 u38 38)⟩,⟨(R u26 Z1238 26),(R Z4958 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2139,Z6071,Z2139,Z2139⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7220 u82 82) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z557 79),Z3875,Z7843,(R u79 Z557 79)⟩,⟨Z1413,Z5124,Z1413,Z1413⟩,⟨Z2300,(R Z6394 u88 88),Z2300,Z2300⟩,⟨Z3100,Z7331,Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4544,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5360,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6650 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3226,(R Z7512 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,Z7640,(R u65 Z28 65)⟩,⟨Z1096,(R Z4876 u72 72),Z1096,Z1096⟩,⟨(R u102 Z1960 102),Z5740,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2777 u38 38),(R Z6994 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3716,Z7738,(R u15 Z308 15)⟩,⟨(R u26 Z1293 26),(R Z5006 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2163,(R Z6190 u82 82),Z2163,Z2163⟩,⟨Z2961,(R Z7238 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z660 79),(R Z3986 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1473,Z5170,Z1473,Z1473⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6467 u104 104),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3119,(R Z7381 u104 104),Z3119,Z3119⟩⟩,⟨⟨Z949,(R (R Z4743 u72 72) u76 76),Z949,Z949⟩,⟨(R Z1653 u88 88),Z5409,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2568 113),Z6699,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R Z7530 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7657,(R u1 Z104 1)⟩,⟨Z1168,(R Z4901 u72 72),Z1168,Z1168⟩,⟨Z2015,Z5829,Z2015,Z2015⟩,⟨(R u102 Z2799 102),Z7036,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z406,Z3765,Z7765,Z406⟩,⟨(R u26 Z1310 26),(R Z5044 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2191,(R Z6226 u82 82),Z2191,Z2191⟩,⟨(R Z3013 u90 90),(R Z7256 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z721,(R Z4078 u76 76),Z721,Z721⟩,⟨Z1503,Z5210,Z1503,Z1503⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6543 u104 104),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3164 127),Z7429,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z979,(R Z4765 u72 72),Z979,Z979⟩,⟨(R u102 Z1755 102),Z5457,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2633 113),(R Z6916 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3294 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3619,Z7678,(R u1 Z200 1)⟩,⟨Z1192,(R Z4934 u76 76),Z1192,Z1192⟩,⟨Z2105,Z5855,Z2105,Z2105⟩,⟨Z2859,(R (R Z7203 u82 82) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),Z3829,Z7795,(R u26 (R u10 Z475 10) 26)⟩,⟨Z1394,Z5082,Z1394,Z1394⟩,⟨(R u36 Z2244 36),Z6346,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3057 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4301,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1528,Z5314,Z1528,Z1528⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6591,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3210,(R Z7490 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z1048,(R Z4792 u72 72),Z1048,Z1048⟩,⟨(R u36 Z1819 36),Z5508,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2684,(R Z6947 u88 88),Z2684,Z2684⟩,⟨Z3372,Z7575,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7622,(R u1 Z8 1)⟩,⟨Z1084,(R Z4836 u72 72),Z1084,Z1084⟩,⟨Z1897,Z5725,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6979,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3683,(R Z7705 u104 104),(R Z273 u38 38)⟩,⟨Z1274,(R Z4964 u76 76),Z1274,Z1274⟩,⟨Z2144,Z6083,Z2144,Z2144⟩,⟨(R u49 Z2917 49),(R Z7226 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z590 u4 4),Z3879,Z7852,(R Z590 u4 4)⟩,⟨Z1429,Z5136,Z1429,Z1429⟩,⟨Z2321,Z6402,Z2321,Z2321⟩,⟨Z3107,Z7339,Z3107,Z3107⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4551,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5367,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6659,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3233 63),(R Z7517 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R Z7645 u104 104),(R u65 Z34 65)⟩,⟨Z1122,(R Z4881 u72 72),Z1122,Z1122⟩,⟨(R u102 Z1970 102),Z5746,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2782 102),(R Z7002 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3724,(R Z7752 u104 104),(R u79 Z341 79)⟩,⟨(R u26 Z1297 26),(R Z5011 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2168,(R Z6199 u82 82),Z2168,Z2168⟩,⟨Z2977,(R Z7243 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u10 Z689 10),(R Z3998 u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1481,Z5176,Z1481,Z1481⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6502,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3123,Z7397,Z3123,Z3123⟩⟩,⟨⟨Z960,(R (R Z4748 u72 72) u76 76),Z960,Z960⟩,⟨(R Z1657 u88 88),Z5432,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),Z6711,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),(R Z7534 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3579,Z7662,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1179 u88 88),(R Z4906 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5836,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z2815 63),(R Z7185 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3774,(R Z7777 u104 104),(R u1 Z423 1)⟩,⟨Z1363,(R Z5054 u76 76),Z1363,Z1363⟩,⟨Z2214,Z6242,Z2214,Z2214⟩,⟨(R Z3017 u90 90),(R Z7261 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4112 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1507 26),Z5236,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2393,Z6555,Z2393,Z2393⟩,⟨Z3177,(R Z7437 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z988,(R Z4769 u72 72),Z988,Z988⟩,⟨Z1765,Z5463,Z1765,Z1765⟩,⟨Z2645,Z6930,Z2645,Z2645⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7558 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3637,Z7682,(R u65 Z221 65)⟩,⟨Z1196,(R Z4939 u76 76),Z1196,Z1196⟩,⟨Z2110,Z5867,Z2110,Z2110⟩,⟨Z2872,(R (R Z7207 u82 82) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z513 15),Z3854,(R Z7819 u104 104),(R u15 Z513 15)⟩,⟨(R u26 Z1398 26),Z5087,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2252,(R Z6358 u88 88),Z2252,Z2252⟩,⟨Z3068,(R Z7282 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1535,Z5321,Z1535,Z1535⟩,⟨(R u49 Z2514 49),Z6610,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R Z7498 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z1057,(R Z4798 u72 72),Z1057,Z1057⟩,⟨(R u36 Z1824 36),Z5605,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2694 u100 100),(R Z6951 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3392,(R Z7581 u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7627,(R u65 Z20 65)⟩,⟨Z1088,(R Z4848 u72 72),Z1088,Z1088⟩,⟨(R u102 Z1905 102),Z5730,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,Z6983,Z2750,Z2750⟩⟩,⟨⟨Z290,Z3690,(R Z7716 u104 104),Z290⟩,⟨(R Z1283 u90 90),(R Z4986 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u10 Z2149 10),Z6098,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨(R u113 Z2943 113),(R Z7230 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3883,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5142,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2343 u111 111),Z6434,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3111,Z7357,Z3111,Z3111⟩⟩,⟨⟨Z917,Z4725,Z917,Z917⟩,⟨Z1627,Z5394,Z1627,Z1627⟩,⟨(R u49 Z2544 49),Z6674,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3241 63),(R Z7521 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z7649,(R u1 Z42 1)⟩,⟨(R Z1126 u88 88),(R Z4887 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5817,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2790,(R Z7018 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z349 u72 72),Z3741,Z7756,(R Z349 u72 72)⟩,⟨(R u26 Z1301 26),(R Z5033 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2176,(R Z6210 u82 82),Z2176,Z2176⟩,⟨Z2992,(R Z7247 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z706,(R Z4038 u72 72),Z706,Z706⟩,⟨Z1492,Z5185,Z1492,Z1492⟩,⟨Z2380,Z6522,Z2380,Z2380⟩,⟨(R u63 Z3128 63),(R Z7402 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z967,(R Z4752 u72 72),Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5440,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6906 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),(R Z7538 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R Z7669 u104 104),(R u65 Z130 65)⟩,⟨Z1184,(R Z4914 u76 76),Z1184,Z1184⟩,⟨(R u36 Z2036 36),Z5841,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2840 127),(R Z7192 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3800,Z7787,(R u65 Z449 65)⟩,⟨Z1370,Z5061,Z1370,Z1370⟩,⟨Z2223,Z6289,Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R (R Z7265 u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4130,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1513 26),Z5266,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6563,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,Z7451,Z3196,Z3196⟩⟩,⟨⟨Z1005,(R Z4781 u72 72),Z1005,Z1005⟩,⟨Z1791,Z5489,Z1791,Z1791⟩,⟨(R u36 Z2664 36),Z6936,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3318,(R Z7562 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3644,Z7687,(R u65 Z232 65)⟩,⟨Z1200,(R Z4945 u76 76),Z1200,Z1200⟩,⟨Z2121,Z6043,Z2121,Z2121⟩,⟨Z2880,(R (R Z7211 u82 82) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z524 15),Z3861,(R Z7830 u104 104),(R u15 Z524 15)⟩,⟨(R u26 Z1405 26),Z5094,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u36 Z2262 36),(R Z6370 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3087,(R Z7287 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z760 15),Z4361,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1547 u90 90),Z5341,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2525 113),Z6626,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3218,(R Z7502 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z1071,(R Z4805 u72 72),Z1071,Z1071⟩,⟨(R u36 Z1832 36),Z5635,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2698 u100 100),(R Z6956 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3399,(R Z7590 u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7633,(R u65 Z24 65)⟩,⟨Z1092,(R Z4854 u72 72),Z1092,Z1092⟩,⟨(R u102 Z1956 102),Z5735,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2768,Z6989,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u72 72),Z3701,Z7730,(R Z294 u72 72)⟩,⟨(R u26 Z1289 26),(R Z4995 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2153,(R (R Z6178 u82 82) u88 88),Z2153,Z2153⟩,⟨(R u113 Z2953 113),(R Z7234 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z3973 u72 72) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,Z5165,Z1452,Z1452⟩,⟨Z2348,Z6454,Z2348,Z2348⟩,⟨Z3115,(R Z7363 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z939,(R (R Z4736 u72 72) u76 76),Z939,Z939⟩,⟨Z1631,Z5401,Z1631,Z1631⟩,⟨(R u49 Z2548 49),Z6686,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3249 127),(R Z7526 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,(R Z7653 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1153,(R Z4892 u72 72),Z1153,Z1153⟩,⟨Z1978,Z5823,Z1978,Z1978⟩,⟨Z2794,Z7028,Z2794,Z2794⟩⟩,⟨⟨(R Z376 u4 4),Z3746,Z7760,(R Z376 u4 4)⟩,⟨(R u26 (R u10 Z1305 10) 26),(R Z5039 u76 76),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨(R Z2186 u74 74),(R Z6218 u82 82),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3003,(R Z7252 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z717,(R Z4058 u76 76),Z717,Z717⟩,⟨Z1497,Z5197,Z1497,Z1497⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6535,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R u127 Z3153 127),Z7415,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z972,(R Z4757 u72 72),Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5447,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6912 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3273 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3615,Z7673,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1188,(R Z4921 u76 76),Z1188,Z1188⟩,⟨(R (R Z2054 u38 38) u48 48),Z5850,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u127 Z2849 127),(R Z7199 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u26 (R u10 Z462 10) 26),Z3817,Z7791,(R u26 (R u10 Z462 10) 26)⟩,⟨Z1389,Z5076,Z1389,Z1389⟩,⟨(R Z2238 u111 111),Z6310,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3049 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4254,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1517 26),Z5297,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6575 u104 104),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3201,(R Z7471 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z1023,(R Z4786 u72 72),Z1023,Z1023⟩,⟨(R Z1813 u100 100),Z5496,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z6943,Z2669,Z2669⟩,⟨Z3324,(R Z7566 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3654,Z7694,(R u65 Z239 65)⟩,⟨Z1205,(R Z4951 u76 76),Z1205,Z1205⟩,⟨Z2133,Z6059,Z2133,Z2133⟩,⟨Z2896,(R Z7215 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z550 79),Z3866,Z7835,(R u79 Z550 79)⟩,⟨(R u26 Z1409 26),Z5100,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2274 112),(R Z6382 u88 88),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3095,(R Z7291 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z766 15),Z4426,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1551 u90 90),Z5349,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6635 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3222,(R Z7508 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z1076,(R Z4810 u72 72),Z1076,Z1076⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5656,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u49 Z2706 49),Z6969,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3433,Z7596,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R Z7615 u104 104),(R u1 Z5 1)⟩,⟨Z1081,(R Z4831 u72 72),Z1081,Z1081⟩,⟨(R Z1893 u38 38),Z5692,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6975 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3668,Z7702,(R Z270 u38 38)⟩,⟨(R u26 Z1241 26),(R Z4959 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u10 Z2140 10),(R Z6075 u104 104),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7222 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u76 76),Z3876,Z7845,(R Z562 u76 76)⟩,⟨Z1414,Z5127,Z1414,Z1414⟩,⟨Z2316,(R Z6395 u88 88),Z2316,Z2316⟩,⟨Z3101,Z7333,Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4546,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5362,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6651 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3227,(R Z7513 u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,Z7641,(R u65 Z30 65)⟩,⟨Z1110,(R Z4877 u72 72),Z1110,Z1110⟩,⟨(R u102 Z1967 102),Z5741,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2778 u38 38),Z6996,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3719,Z7740,(R u15 Z309 15)⟩,⟨(R u26 (R u10 Z1294 10) 26),(R Z5007 u76 76),(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨Z2164,(R Z6194 u82 82),Z2164,Z2164⟩,⟨Z2965,(R Z7239 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z669,(R Z3988 u72 72),Z669,Z669⟩,⟨Z1478,Z5171,Z1478,Z1478⟩,⟨(R (R Z2370 u38 38) u48 48),Z6490,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3120,(R Z7382 u104 104),Z3120,Z3120⟩⟩,⟨⟨Z950,(R (R Z4744 u72 72) u76 76),Z950,Z950⟩,⟨(R Z1654 u88 88),Z5415,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2569 113),Z6703,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3256 127),(R Z7531 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3574,Z7658,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1171,(R Z4902 u72 72),Z1171,Z1171⟩,⟨Z2016,Z5830,Z2016,Z2016⟩,⟨Z2801,(R (R Z7174 u82 82) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3769,Z7766,(R u10 (R u1 Z408 1) 10)⟩,⟨Z1341,(R Z5045 u76 76),Z1341,Z1341⟩,⟨Z2205,(R Z6227 u82 82),Z2205,Z2205⟩,⟨(R Z3014 u90 90),(R Z7257 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4080 u76 76),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1504,Z5211,Z1504,Z1504⟩,⟨(R u112 Z2390 112),Z6546,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3165 127),Z7431,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z981,(R Z4766 u72 72),Z981,Z981⟩,⟨(R u102 Z1756 102),Z5458,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2634 113),Z6921,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),(R Z7553 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3620,Z7679,(R u1 Z201 1)⟩,⟨Z1193,(R Z4935 u76 76),Z1193,Z1193⟩,⟨Z2107,Z5856,Z2107,Z2107⟩,⟨Z2863,(R (R Z7204 u82 82) u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),Z3830,Z7796,(R u26 (R u10 Z478 10) 26)⟩,⟨(R u26 Z1395 26),Z5083,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2245,(R Z6350 u88 88),Z2245,Z2245⟩,⟨(R u127 Z3061 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4302,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1529,Z5315,Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6599,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3211,(R Z7491 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1051,(R Z4793 u72 72),Z1051,Z1051⟩,⟨(R u36 Z1820 36),Z5601,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2686,(R Z6948 u88 88),Z2686,Z2686⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7624,(R u1 Z12 1)⟩,⟨Z1085,(R Z4837 u72 72),Z1085,Z1085⟩,⟨(R u102 Z1899 102),Z5726,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z6980,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z281,Z3684,(R Z7713 u104 104),Z281⟩,⟨Z1277,(R Z4965 u76 76),Z1277,Z1277⟩,⟨(R u10 Z2145 10),Z6087,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u49 Z2920 49),(R Z7227 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1438,Z5137,Z1438,Z1438⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨Z3108,Z7340,Z3108,Z3108⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4626,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5370,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6663,Z2541,Z2541⟩,⟨(R u63 Z3235 63),(R Z7518 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7646,Z35⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4882 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5750,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2783,Z7004,Z2783,Z2783⟩⟩,⟨⟨(R u79 Z343 79),Z3729,(R Z7753 u104 104),(R u79 Z343 79)⟩,⟨(R u26 (R u10 Z1298 10) 26),(R Z5029 u76 76),(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨Z2170,(R Z6202 u82 82),Z2170,Z2170⟩,⟨(R u26 Z2978 26),(R Z7244 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4006 u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1482,Z5177,Z1482,Z1482⟩,⟨(R u112 Z2377 112),(R Z6506 u104 104),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3124,(R Z7398 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z964,(R (R Z4749 u72 72) u76 76),Z964,Z964⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5435,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6902 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7535 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7666,(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R Z4908 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5837,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z2826 63),(R (R Z7188 u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3794,(R Z7779 u104 104),(R u1 Z426 1)⟩,⟨Z1364,(R Z5055 u76 76),Z1364,Z1364⟩,⟨Z2215,Z6255,Z2215,Z2215⟩,⟨Z3018,(R Z7262 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z728 15),Z4126,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,Z5260,Z1510,Z1510⟩,⟨(R u102 Z2394 102),Z6558,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3182,Z7441,Z3182,Z3182⟩⟩,⟨⟨(R Z995 u4 4),(R Z4773 u72 72),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u36 Z1770 36),Z5481,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2647,(R Z6932 u88 88),Z2647,Z2647⟩,⟨(R u127 Z3299 127),(R Z7559 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3639,Z7683,(R u65 Z225 65)⟩,⟨Z1197,(R Z4940 u76 76),Z1197,Z1197⟩,⟨Z2112,Z5872,Z2112,Z2112⟩,⟨Z2874,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u15 Z517 15),Z3858,(R Z7822 u104 104),(R u15 Z517 15)⟩,⟨Z1400,Z5089,Z1400,Z1400⟩,⟨(R u36 Z2256 36),(R Z6362 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3071,(R Z7284 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z754 79),Z4326,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1540,Z5324,Z1540,Z1540⟩,⟨(R u49 Z2518 49),Z6611,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R Z7499 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z1058,(R Z4800 u72 72),Z1058,Z1058⟩,⟨(R u36 Z1826 36),Z5606,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2695,(R (R Z6952 u88 88) u104 104),Z2695,Z2695⟩,⟨Z3394,Z7585,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7630,(R u65 Z21 65)⟩,⟨Z1089,(R Z4851 u72 72),Z1089,Z1089⟩,⟨(R u102 Z1906 102),Z5731,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,Z6984,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z291 102),Z3692,(R Z7717 u104 104),(R u102 Z291 102)⟩,⟨(R Z1285 u90 90),(R Z4988 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2150,Z6099,Z2150,Z2150⟩,⟨(R u113 Z2946 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3884,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5145,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2344 u111 111),Z6438,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3112,Z7359,Z3112,Z3112⟩⟩,⟨⟨Z922,(R (R Z4733 u72 72) u76 76),Z922,Z922⟩,⟨Z1628,Z5395,Z1628,Z1628⟩,⟨(R u49 Z2545 49),Z6675,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3242 63),(R Z7522 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3538,Z7650,(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4888 u72 72),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u102 Z1975 102),Z5818,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2791 102),(R Z7019 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z369,Z3742,Z7757,Z369⟩,⟨(R u26 (R u10 Z1302 10) 26),(R Z5035 u76 76),(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨Z2179,(R Z6211 u82 82),Z2179,Z2179⟩,⟨Z2994,(R Z7248 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z707,(R Z4040 u72 72),Z707,Z707⟩,⟨Z1494,Z5190,Z1494,Z1494⟩,⟨(R u102 Z2382 102),Z6526,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3140 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z969,(R Z4753 u72 72),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6907 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3268 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z3595,(R Z7670 u104 104),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨Z1185,(R Z4916 u76 76),Z1185,Z1185⟩,⟨(R u36 Z2037 36),Z5844,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2841 127),(R Z7193 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3810,Z7788,(R u65 Z450 65)⟩,⟨Z1371,Z5070,Z1371,Z1371⟩,⟨Z2224,Z6290,Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R Z7269 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4131,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1514,Z5267,Z1514,Z1514⟩,⟨(R u112 Z2492 112),Z6566,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3197,(R Z7454 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4782 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,Z5491,Z1808,Z1808⟩,⟨Z2665,Z6937,Z2665,Z2665⟩,⟨Z3319,(R Z7563 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3645,Z7688,(R u65 Z233 65)⟩,⟨Z1201,(R Z4946 u76 76),Z1201,Z1201⟩,⟨Z2122,(R Z6046 u88 88),Z2122,Z2122⟩,⟨Z2883,(R (R Z7212 u82 82) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z529 15),Z3862,(R Z7831 u104 104),(R u15 Z529 15)⟩,⟨(R u26 Z1406 26),Z5095,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2265 u48 48),(R Z6371 u88 88),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3092,(R Z7288 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z761 15),Z4362,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1548 u90 90),Z5344,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2526 113),Z6627,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3219,(R Z7503 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z1072,(R Z4806 u72 72),Z1072,Z1072⟩,⟨(R u36 Z1835 36),Z5640,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2699 u100 100),(R Z6957 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3418,Z7592,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z7634,(R u65 Z25 65)⟩,⟨Z1093,(R Z4856 u72 72),Z1093,Z1093⟩,⟨(R u102 Z1957 102),Z5736,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),Z6990,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3703,Z7731,Z300⟩,⟨(R u26 Z1290 26),(R Z4999 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u10 Z2154 10),(R Z6182 u82 82),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u113 Z2955 113),(R Z7235 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z3974 u72 72) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1469,Z5166,Z1469,Z1469⟩,⟨Z2354,Z6458,Z2354,Z2354⟩,⟨Z3116,Z7376,Z3116,Z3116⟩⟩,⟨⟨Z940,(R (R Z4738 u72 72) u76 76),Z940,Z940⟩,⟨Z1644,Z5402,Z1644,Z1644⟩,⟨(R u49 Z2549 49),Z6687,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3250 127),(R Z7527 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3547,Z7654,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1154,(R Z4893 u72 72),Z1154,Z1154⟩,⟨Z1998,Z5825,Z1998,Z1998⟩,⟨(R u102 Z2795 102),Z7029,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z377,Z3747,Z7761,Z377⟩,⟨(R u26 Z1306 26),(R Z5040 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2187 u74 74),(R Z6219 u82 82),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3005,(R Z7253 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R Z718 u74 74),(R Z4060 u76 76),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1499,Z5205,Z1499,Z1499⟩,⟨(R u112 Z2386 112),Z6538,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3154 127),Z7423,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z974,(R Z4761 u72 72),Z974,Z974⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6913 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),Z3616,Z7674,(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100)⟩,⟨Z1189,(R Z4924 u76 76),Z1189,Z1189⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R Z7200 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),Z3823,Z7792,(R u26 (R u10 Z471 10) 26)⟩,⟨Z1390,Z5077,Z1390,Z1390⟩,⟨(R Z2240 u111 111),(R Z6323 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3050 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4256,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1518 26),Z5310,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6579,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3203,(R Z7472 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z1025,(R Z4787 u72 72),Z1025,Z1025⟩,⟨(R Z1814 u100 100),Z5497,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6944,Z2678,Z2678⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z247,Z3656,Z7695,Z247⟩,⟨Z1207,(R Z4953 u76 76),Z1207,Z1207⟩,⟨Z2134,Z6062,Z2134,Z2134⟩,⟨(R Z2906 u104 104),(R Z7216 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3868,Z7836,(R u79 Z551 79)⟩,⟨(R u26 Z1410 26),Z5101,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 Z2280 112),(R Z6383 u88 88),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3096,(R Z7292 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z787 79),Z4541,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1552 u90 90),Z5350,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2530 113),(R Z6639 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3223,(R Z7509 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z1077,(R Z4811 u72 72),Z1077,Z1077⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6970,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3434,Z7602,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R Z7616 u104 104),(R u1 Z6 1)⟩,⟨Z1082,(R Z4832 u72 72),Z1082,Z1082⟩,⟨(R Z1894 u38 38),Z5693,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z6977,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3670,Z7703,(R Z271 u38 38)⟩,⟨(R u26 Z1242 26),(R Z4960 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2142,Z6079,Z2142,Z2142⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7224 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u10 Z569 10),Z3877,Z7849,(R u10 Z569 10)⟩,⟨Z1425,Z5131,Z1425,Z1425⟩,⟨Z2318,(R Z6398 u88 88),Z2318,Z2318⟩,⟨Z3105,(R Z7336 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4548,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5365,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6654,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3228,(R (R Z7515 u88 88) u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,Z7642,(R u65 Z31 65)⟩,⟨Z1111,(R Z4878 u72 72),Z1111,Z1111⟩,⟨(R u102 Z1968 102),Z5742,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2779 u38 38),Z6998,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3721,(R Z7749 u104 104),(R u15 Z320 15)⟩,⟨(R u26 Z1295 26),(R Z5009 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2165,(R Z6195 u82 82),Z2165,Z2165⟩,⟨Z2966,(R Z7240 u82 82),Z2966,Z2966⟩⟩,⟨⟨Z671,(R Z3990 u72 72),Z671,Z671⟩,⟨Z1479,Z5173,Z1479,Z1479⟩,⟨(R (R Z2374 u38 38) u48 48),Z6491,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3121,Z7395,Z3121,Z3121⟩⟩,⟨⟨Z951,(R (R Z4745 u72 72) u76 76),Z951,Z951⟩,⟨Z1655,Z5416,Z1655,Z1655⟩,⟨(R u113 Z2570 113),Z6706,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3257 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3575,Z7659,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1176 u88 88),(R Z4903 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2019,Z5831,Z2019,Z2019⟩,⟨Z2806,(R Z7176 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3771,Z7767,(R u10 (R u1 Z414 1) 10)⟩,⟨Z1343,(R Z5048 u76 76),Z1343,Z1343⟩,⟨Z2211,(R Z6230 u82 82),Z2211,Z2211⟩,⟨(R Z3015 u90 90),(R (R Z7258 u82 82) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4090 u76 76),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u26 Z1505 26),Z5215,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u102 Z2391 102),Z6547,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3166 127),Z7434,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z983,(R Z4767 u72 72),Z983,Z983⟩,⟨(R u102 Z1757 102),Z5461,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2635 113),(R Z6925 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7556 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3632,Z7680,(R u1 Z212 1)⟩,⟨Z1194,(R Z4936 u76 76),Z1194,Z1194⟩,⟨Z2108,Z5861,Z2108,Z2108⟩,⟨Z2866,(R (R Z7205 u82 82) u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u10 Z481 10),Z3831,(R Z7802 u104 104),(R u10 Z481 10)⟩,⟨(R u26 Z1396 26),Z5085,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u36 Z2250 36),(R Z6354 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3062 127),(R Z7278 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4303,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1530,Z5316,Z1530,Z1530⟩,⟨(R u49 Z2510 49),(R Z6603 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3212,(R (R Z7494 u88 88) u104 104),Z3212,Z3212⟩⟩,⟨⟨Z1052,(R Z4796 u72 72),Z1052,Z1052⟩,⟨(R u36 Z1821 36),Z5602,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2688,(R Z6949 u88 88),Z2688,Z2688⟩,⟨Z3378,Z7577,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7625,(R u1 Z18 1)⟩,⟨Z1086,(R Z4846 u72 72),Z1086,Z1086⟩,⟨(R u102 Z1900 102),Z5727,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z6981,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3686,(R Z7714 u104 104),(R u102 Z282 102)⟩,⟨Z1280,(R Z4980 u76 76),Z1280,Z1280⟩,⟨(R u10 Z2146 10),Z6091,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u49 Z2932 49),(R Z7228 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3881,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5140,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2327,Z6410,Z2327,Z2327⟩,⟨Z3109,(R Z7346 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u26 Z875 26),Z4654,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1606,Z5371,Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6670,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),(R Z7519 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3524,Z7647,(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4884 u72 72),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5751,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2787 102),Z7006,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3738,Z7754,(R u79 Z344 79)⟩,⟨(R u26 Z1299 26),(R Z5030 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2173,(R (R Z6206 u82 82) u104 104),Z2173,Z2173⟩,⟨(R u26 Z2981 26),(R Z7245 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z695,(R Z4008 u72 72),Z695,Z695⟩,⟨Z1490,Z5178,Z1490,Z1490⟩,⟨(R u112 Z2378 112),(R Z6507 u104 104),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3125 63),(R Z7399 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z965,(R (R Z4750 u72 72) u76 76),Z965,Z965⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2593 u82 82),(R (R Z6903 u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3264,(R Z7536 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7667 u104 104),(R u65 Z127 65)⟩,⟨Z1181,(R Z4909 u76 76),Z1181,Z1181⟩,⟨(R (R Z2028 u104 104) u111 111),Z5838,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z2834 127),(R Z7190 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R Z7780 u104 104),(R u65 Z446 65)⟩,⟨Z1366,(R Z5056 u76 76),Z1366,Z1366⟩,⟨Z2217,(R Z6267 u104 104),Z2217,Z2217⟩,⟨(R u63 Z3019 63),(R Z7263 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4128,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u26 Z1511 26),Z5261,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6559,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,Z7442,Z3194,Z3194⟩⟩,⟨⟨(R Z996 u4 4),(R Z4776 u72 72),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨(R u36 Z1771 36),Z5486,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2655 36),Z6934,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7560 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3641,Z7684,(R u65 Z226 65)⟩,⟨Z1198,(R Z4941 u76 76),Z1198,Z1198⟩,⟨Z2113,(R Z6034 u82 82),Z2113,Z2113⟩,⟨Z2875,(R (R Z7209 u82 82) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z518 15),Z3859,(R Z7824 u104 104),(R u15 Z518 15)⟩,⟨Z1401,Z5090,Z1401,Z1401⟩,⟨(R u36 Z2257 36),(R Z6363 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3073,(R Z7285 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4328,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1541,Z5325,Z1541,Z1541⟩,⟨(R u49 Z2519 49),Z6615,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3216,(R Z7500 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z1063,(R Z4801 u72 72),Z1063,Z1063⟩,⟨(R u36 Z1829 36),Z5607,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2696 u100 100),(R Z6954 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3395,Z7587,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7631,(R u65 Z22 65)⟩,⟨Z1090,(R Z4852 u72 72),Z1090,Z1090⟩,⟨Z1923,Z5732,Z1923,Z1923⟩,⟨Z2755,(R Z6985 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z292 102),Z3697,Z7724,(R u102 Z292 102)⟩,⟨(R Z1286 u90 90),(R Z4989 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u10 Z2151 10),(R Z6170 u82 82),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u113 Z2947 113),(R Z7232 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3885,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5146,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2345 u111 111),Z6442,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3113,Z7360,Z3113,Z3113⟩⟩,⟨⟨Z936,(R (R Z4734 u72 72) u76 76),Z936,Z936⟩,⟨Z1629,Z5398,Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6679,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3540,Z7651,(R u10 (R u1 Z44 1) 10)⟩,⟨Z1129,(R Z4889 u72 72),Z1129,Z1129⟩,⟨(R (R u102 Z1976 102) u104 104),Z5820,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2792,(R Z7020 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z374 u4 4),Z3743,Z7758,(R Z374 u4 4)⟩,⟨(R u26 Z1303 26),(R Z5036 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2184 u74 74),(R Z6214 u82 82),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2997,(R (R Z7250 u82 82) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z711,(R Z4042 u72 72),Z711,Z711⟩,⟨Z1495,Z5191,Z1495,Z1495⟩,⟨(R u102 Z2383 102),Z6530,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3151 127),(R Z7406 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z970,(R Z4755 u72 72),Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5442,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6908 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3269 63),(R Z7541 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),Z3613,(R Z7671 u104 104),(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100)⟩,⟨Z1186,(R Z4918 u76 76),Z1186,Z1186⟩,⟨Z2040,Z5845,Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R (R Z7195 u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3813,Z7789,(R u65 Z452 65)⟩,⟨Z1382,Z5073,Z1382,Z1382⟩,⟨(R Z2236 u111 111),(R Z6294 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3037 63),(R Z7270 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4132,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1515,Z5289,Z1515,Z1515⟩,⟨(R u112 Z2493 112),Z6567,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3199,Z7459,Z3199,Z3199⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4783 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1810,Z5492,Z1810,Z1810⟩,⟨(R u36 Z2666 36),(R Z6939 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3320,(R Z7564 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3651,(R Z7690 u104 104),(R u65 Z237 65)⟩,⟨Z1202,(R Z4949 u76 76),Z1202,Z1202⟩,⟨Z2130,Z6050,Z2130,Z2130⟩,⟨Z2884,(R (R Z7213 u82 82) u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z530 15),Z3863,(R Z7832 u104 104),(R u15 Z530 15)⟩,⟨(R u26 Z1407 26),Z5096,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u112 Z2269 112),(R (R Z6375 u88 88) u104 104),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3093,(R Z7289 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z763 15),Z4363,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1549 u90 90),Z5345,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6631 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R (R Z7505 u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z1074,(R Z4807 u72 72),Z1074,Z1074⟩,⟨(R u36 (R Z1842 u4 4) 36),Z5650,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨Z2700,(R Z6958 u88 88),Z2700,Z2700⟩,⟨Z3420,Z7594,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7636 u104 104),(R u65 Z26 65)⟩,⟨Z1094,(R Z4857 u72 72),Z1094,Z1094⟩,⟨(R u102 Z1958 102),Z5737,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2775,Z6991,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z302 15),Z3704,(R Z7734 u104 104),(R u15 Z302 15)⟩,⟨(R u26 (R u10 Z1291 10) 26),(R Z5004 u76 76),(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨(R u10 Z2155 10),(R Z6186 u82 82),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R u113 Z2956 113),(R Z7236 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z3975 u72 72) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,Z5167,Z1470,Z1470⟩,⟨Z2358,Z6459,Z2358,Z2358⟩,⟨Z3117,(R Z7378 u104 104),Z3117,Z3117⟩⟩,⟨⟨Z941,(R (R Z4739 u72 72) u76 76),Z941,Z941⟩,⟨Z1645,Z5405,Z1645,Z1645⟩,⟨(R u49 Z2550 49),Z6691,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),(R Z7528 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,Z7655,(R u65 Z68 65)⟩,⟨Z1155,(R Z4896 u72 72),Z1155,Z1155⟩,⟨Z2001,Z5826,Z2001,Z2001⟩,⟨(R u102 Z2796 102),Z7034,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z378 u4 4),Z3756,Z7762,(R Z378 u4 4)⟩,⟨(R u26 (R u10 Z1307 10) 26),(R Z5041 u76 76),(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨(R Z2188 u74 74),(R Z6222 u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3008,(R Z7254 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R Z719 u74 74),(R Z4062 u76 76),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1500,Z5206,Z1500,Z1500⟩,⟨(R u112 Z2387 112),Z6539,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3162 127),Z7424,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z975,(R Z4762 u72 72),Z975,Z975⟩,⟨(R u36 Z1726 36),Z5452,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2624 113),(R Z6914 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),Z3617,Z7675,(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100)⟩,⟨Z1190,(R Z4926 u76 76),Z1190,Z1190⟩,⟨Z2084,Z5852,Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R Z7201 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u10 Z472 10),Z3826,Z7793,(R u10 Z472 10)⟩,⟨Z1392,Z5080,Z1392,Z1392⟩,⟨(R Z2241 u111 111),Z6330,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3051 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4270,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),Z5311,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6583,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3208,Z7486,Z3208,Z3208⟩⟩,⟨⟨Z1044,(R Z4788 u72 72),Z1044,Z1044⟩,⟨(R Z1815 u100 100),Z5506,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6945,Z2680,Z2680⟩,⟨Z3326,(R Z7571 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z259,Z3661,Z7696,Z259⟩,⟨Z1235,(R Z4954 u76 76),Z1235,Z1235⟩,⟨Z2135,Z6063,Z2135,Z2135⟩,⟨(R Z2907 u88 88),(R Z7217 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3873,Z7837,(R u79 Z555 79)⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6387 u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3097,(R Z7308 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4542,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5351,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6643 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,(R Z7510 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z1078,(R Z4812 u72 72),Z1078,Z1078⟩,⟨Z1885,Z5662,Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6971,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3436,Z7604,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,(R Z7617 u104 104),(R u1 Z7 1)⟩,⟨Z1083,(R Z4835 u72 72),Z1083,Z1083⟩,⟨(R Z1896 u38 38),Z5706,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6978,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3680,Z7704,(R Z272 u38 38)⟩,⟨Z1273,(R Z4963 u76 76),Z1273,Z1273⟩,⟨(R u10 Z2143 10),Z6082,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z2912,(R Z7225 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u10 Z581 10),Z3878,Z7850,(R u10 Z581 10)⟩,⟨Z1427,Z5135,Z1427,Z1427⟩,⟨Z2319,(R Z6399 u88 88),Z2319,Z2319⟩,⟨Z3106,Z7338,Z3106,Z3106⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4549,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5366,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6655,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3229,(R Z7516 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,Z7643,(R u65 Z32 65)⟩,⟨Z1112,(R Z4880 u72 72),Z1112,Z1112⟩,⟨(R u102 Z1969 102),Z5745,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2781,Z6999,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3722,(R Z7751 u104 104),(R u79 Z340 79)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R Z5010 u76 76),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨Z2167,(R Z6198 u82 82),Z2167,Z2167⟩,⟨Z2968,(R (R Z7241 u82 82) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u10 Z688 10),(R Z3992 u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1480,Z5175,Z1480,Z1480⟩,⟨(R u112 Z2375 112),Z6494,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3122,Z7396,Z3122,Z3122⟩⟩,⟨⟨Z952,(R (R Z4746 u72 72) u76 76),Z952,Z952⟩,⟨(R Z1656 u88 88),Z5417,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),Z6707,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R Z7533 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3578,(R Z7660 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1177 u88 88),(R Z4905 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5835,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z2814 63),(R Z7177 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3773,Z7768,(R u10 (R u1 Z415 1) 10)⟩,⟨Z1362,(R Z5049 u76 76),Z1362,Z1362⟩,⟨Z2212,(R Z6231 u82 82),Z2212,Z2212⟩,⟨(R Z3016 u90 90),(R Z7260 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4110 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1506 26),Z5219,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2392 102),Z6551,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3175,Z7435,Z3175,Z3175⟩⟩,⟨⟨Z985,(R Z4768 u72 72),Z985,Z985⟩,⟨(R Z1762 u100 100),Z5462,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),Z6929,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),(R Z7557 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3635,Z7681,(R u1 Z213 1)⟩,⟨Z1195,(R Z4937 u76 76),Z1195,Z1195⟩,⟨Z2109,Z5866,Z2109,Z2109⟩,⟨Z2871,(R (R Z7206 u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z512,Z3832,Z7812,Z512⟩,⟨(R u26 Z1397 26),Z5086,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u36 Z2251 36),(R Z6355 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3063 127),(R Z7279 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4304,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1534,Z5320,Z1534,Z1534⟩,⟨(R u49 Z2511 49),Z6607,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3213,(R Z7496 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z1053,(R Z4797 u72 72),Z1053,Z1053⟩,⟨(R u36 Z1823 36),Z5603,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2691,(R Z6950 u88 88),Z2691,Z2691⟩,⟨Z3380,Z7578,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7626,(R u65 Z19 65)⟩,⟨Z1087,(R Z4847 u72 72),Z1087,Z1087⟩,⟨(R u102 Z1901 102),Z5729,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),Z6982,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3688,(R Z7715 u104 104),(R u102 Z283 102)⟩,⟨(R Z1282 u90 90),(R Z4984 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2148,Z6094,Z2148,Z2148⟩,⟨(R u113 Z2940 113),(R Z7229 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3882,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u90 90),Z5141,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2342 u111 111),Z6430,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3110,(R Z7355 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z887,Z4661,Z887,Z887⟩,⟨Z1617,Z5372,Z1617,Z1617⟩,⟨(R u49 Z2543 49),Z6671,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3239 63),(R Z7520 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,Z7648,(R u1 Z41 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4886 u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5752,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2789 102),Z7007,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7755,(R u79 Z346 79)⟩,⟨(R u26 (R u10 Z1300 10) 26),(R Z5031 u76 76),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨Z2174,(R (R Z6207 u82 82) u104 104),Z2174,Z2174⟩,⟨(R u26 Z2984 26),(R Z7246 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z705,(R Z4030 u72 72),Z705,Z705⟩,⟨Z1491,Z5180,Z1491,Z1491⟩,⟨(R u102 Z2379 102),Z6514,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3127 63),(R Z7400 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z966,(R Z4751 u72 72),Z966,Z966⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6905 u82 82),Z2594,Z2594⟩,⟨(R u63 Z3265 63),(R Z7537 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,(R Z7668 u104 104),(R u65 Z129 65)⟩,⟨Z1183,(R Z4910 u76 76),Z1183,Z1183⟩,⟨(R Z2029 u111 111),Z5840,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2837 127),(R Z7191 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R Z7781 u104 104),(R u65 Z447 65)⟩,⟨Z1369,Z5057,Z1369,Z1369⟩,⟨Z2219,Z6275,Z2219,Z2219⟩,⟨(R u63 Z3023 63),(R Z7264 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4129,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1512 26),Z5265,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6562,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R Z7446 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4777 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u36 Z1772 36),Z5488,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2661 36),Z6935,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3317,(R Z7561 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3642,Z7686,(R u65 Z227 65)⟩,⟨Z1199,(R Z4944 u76 76),Z1199,Z1199⟩,⟨Z2115,Z6042,Z2115,Z2115⟩,⟨Z2878,(R (R Z7210 u82 82) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z519 15),Z3860,(R Z7829 u104 104),(R u15 Z519 15)⟩,⟨Z1404,Z5091,Z1404,Z1404⟩,⟨Z2258,(R Z6366 u88 88),Z2258,Z2258⟩,⟨Z3086,(R Z7286 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z759 15),Z4341,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1542,Z5326,Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z6622,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3217,(R Z7501 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z1070,(R Z4802 u72 72),Z1070,Z1070⟩,⟨(R u36 Z1830 36),Z5629,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2697 u100 100),(R Z6955 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3397,Z7588,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z7632,(R u65 Z23 65)⟩,⟨Z1091,(R Z4853 u72 72),Z1091,Z1091⟩,⟨(R u102 Z1955 102),Z5733,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2764,Z6987,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z293 102),Z3699,Z7727,(R u102 Z293 102)⟩,⟨Z1287,(R Z4991 u76 76),Z1287,Z1287⟩,⟨(R u10 Z2152 10),(R Z6174 u82 82),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R u113 Z2952 113),(R Z7233 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3886,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨(R Z2347 u111 111),Z6446,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3114,Z7361,Z3114,Z3114⟩⟩,⟨⟨Z938,(R (R Z4735 u72 72) u76 76),Z938,Z938⟩,⟨Z1630,Z5400,Z1630,Z1630⟩,⟨(R u49 Z2547 49),Z6682,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),(R Z7525 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,Z7652,(R u1 Z45 1)⟩,⟨Z1130,(R Z4891 u72 72),Z1130,Z1130⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u102 Z2793 102),(R Z7021 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z375 u4 4),Z3745,Z7759,(R Z375 u4 4)⟩,⟨(R u26 (R u10 Z1304 10) 26),(R Z5037 u76 76),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R Z2185 u74 74),(R Z6215 u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3002,(R Z7251 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z713,(R Z4044 u72 72),Z713,Z713⟩,⟨Z1496,Z5193,Z1496,Z1496⟩,⟨Z2384,Z6534,Z2384,Z2384⟩,⟨(R u127 Z3152 127),(R Z7409 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z971,(R Z4756 u72 72),Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3614,(R Z7672 u104 104),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1187,(R Z4919 u76 76),Z1187,Z1187⟩,⟨(R u36 Z2049 36),Z5846,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2847 127),(R Z7197 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z455 u74 74),Z3816,Z7790,(R Z455 u74 74)⟩,⟨Z1388,Z5075,Z1388,Z1388⟩,⟨(R Z2237 u111 111),Z6298,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3045 127),(R Z7271 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4148,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1516,Z5296,Z1516,Z1516⟩,⟨(R u112 Z2496 112),Z6571,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3200,Z7467,Z3200,Z3200⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z4784 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1812 u100 100),Z5493,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2667 36),Z6941,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3321,(R Z7565 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3652,Z7692,(R u65 Z238 65)⟩,⟨Z1204,(R Z4950 u76 76),Z1204,Z1204⟩,⟨Z2131,Z6058,Z2131,Z2131⟩,⟨Z2886,(R (R Z7214 u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z531 15),Z3864,Z7833,(R u15 Z531 15)⟩,⟨(R u26 Z1408 26),Z5099,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2271,(R Z6378 u88 88),Z2271,Z2271⟩,⟨Z3094,(R Z7290 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z764 15),Z4364,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1550,Z5346,Z1550,Z1550⟩,⟨(R u113 Z2528 113),(R Z6634 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,(R Z7507 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z1075,(R Z4808 u72 72),Z1075,Z1075⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5651,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u49 Z2705 49),Z6968,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3432,Z7595,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,Z7639,(R u65 Z27 65)⟩,⟨Z1095,(R Z4858 u72 72),Z1095,Z1095⟩,⟨(R u102 Z1959 102),Z5738,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2776 u38 38),Z6992,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3706,Z7736,(R u15 Z305 15)⟩,⟨(R u26 Z1292 26),(R Z5005 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u10 Z2156 10),(R Z6187 u82 82),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u113 Z2958 113),(R Z7237 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z3976 u72 72) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,Z5169,Z1471,Z1471⟩,⟨Z2367,(R Z6466 u104 104),Z2367,Z2367⟩,⟨Z3118,(R Z7380 u104 104),Z3118,Z3118⟩⟩,⟨⟨Z948,(R (R Z4740 u72 72) u76 76),Z948,Z948⟩,⟨Z1648,Z5406,Z1648,Z1648⟩,⟨(R u49 Z2551 49),Z6698,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),(R Z7529 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7656,Z88⟩,⟨Z1167,(R Z4897 u72 72),Z1167,Z1167⟩,⟨Z2002,Z5827,Z2002,Z2002⟩,⟨(R u102 Z2798 102),Z7035,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z379 u4 4),Z3763,Z7763,(R Z379 u4 4)⟩,⟨(R u26 (R u10 Z1308 10) 26),(R Z5042 u76 76),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨Z2189,(R Z6223 u82 82),Z2189,Z2189⟩,⟨Z3012,(R Z7255 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R Z720 u74 74),(R Z4064 u76 76),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u26 Z1501 26),Z5209,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6542 u104 104),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3163 127),(R Z7427 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z977,(R Z4763 u72 72),Z977,Z977⟩,⟨(R Z1737 u38 38),Z5456,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6915 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7550 u88 88) u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3618,Z7677,Z194⟩,⟨Z1191,(R Z4930 u76 76),Z1191,Z1191⟩,⟨Z2104,Z5854,Z2104,Z2104⟩,⟨Z2855,(R (R Z7202 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u26 (R u10 Z473 10) 26),Z3828,Z7794,(R u26 (R u10 Z473 10) 26)⟩,⟨Z1393,Z5081,Z1393,Z1393⟩,⟨Z2242,Z6335,Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4272,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,Z5312,Z1520,Z1520⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6587,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3209,(R Z7489 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1046,(R Z4791 u72 72),Z1046,Z1046⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨Z2682,(R Z6946 u88 88),Z2682,Z2682⟩,⟨Z3327,Z7573,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z261,Z3665,(R Z7698 u104 104),Z261⟩,⟨(R u26 Z1236 26),(R Z4955 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2136,Z6067,Z2136,Z2136⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7218 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z556 79),Z3874,Z7839,(R u79 Z556 79)⟩,⟨Z1412,Z5120,Z1412,Z1412⟩,⟨Z2295,(R Z6390 u88 88),Z2295,Z2295⟩,⟨Z3099,(R Z7317 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4543,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5352,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6647 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3225,(R Z7511 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z1079,(R Z4827 u72 72),Z1079,Z1079⟩,⟨Z1886,Z5688,Z1886,Z1886⟩,⟨(R u113 Z2727 113),Z6972,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3437,Z7611,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31087 ok31087)
