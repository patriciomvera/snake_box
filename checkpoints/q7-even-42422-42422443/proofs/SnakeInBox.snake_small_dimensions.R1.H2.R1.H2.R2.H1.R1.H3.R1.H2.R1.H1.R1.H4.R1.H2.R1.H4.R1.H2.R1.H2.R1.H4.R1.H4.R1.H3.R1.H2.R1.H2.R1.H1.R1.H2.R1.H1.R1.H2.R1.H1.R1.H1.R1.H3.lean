import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36478 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7231970434992514236436) (lf 90117)) (node (lf 1319063) (lf 138546787385368) (lf 9002857882564526833714) (lf 1319063)) (node (lf 1477237857751433224) (lf 1099000914557960212) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16846266603) (lf 122610311299164) (lf 16846266603) (lf 16846266603))) (node (node (lf 756683911430455428) (lf 3440993) (lf 115454224236580) (lf 756683911430455428)) (node (lf 57728185999397) (lf 116559910174766) (lf 9003074058645175894072) (lf 57728185999397)) (node (lf 120410953392339) (lf 882810541734133802) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 74773770403848) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175837705) (lf 11274616867) (lf 1098999263142838308) (lf 26939175837705)) (node (lf 1089973376620322978) (lf 1117012562409160794) (lf 118760812445770) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 1099000916571226162) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 7453151215494289850380) (lf 2056315) (lf 2056315))) (node (node (lf 10330320810210796666888) (lf 119856431841296) (lf 846777889042399280) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 846753702135431180) (lf 102816351084699) (lf 102816351084699)) (node (lf 70925010313297) (lf 108858631249990) (lf 70925010313297) (lf 70925010313297)) (node (lf 2056439) (lf 9003001976861882023948) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 3522871) (lf 891794095449096212) (lf 1335431)) (node (lf 2214830097) (lf 119857237147676) (lf 97863514849330) (lf 2214830097)) (node (lf 13624713357) (lf 108864469516324) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091627) (lf 7231754255613330292744) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3244397) (lf 846777889042399268) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 116560715481146) (lf 103361072988220) (lf 10994736874783047434250)) (node (lf 51132995625029) (lf 105015708942384) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 7305739390291907379208) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170764) (lf 14631329882) (lf 828753597881057318) (lf 87970662170764)) (node (lf 7852236857) (lf 860280996443275272) (lf 1098999263142838352) (lf 7852236857)) (node (lf 51133398278171) (lf 882810542942093372) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889492573) (lf 765688905688498188) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 981863890047156240) (lf 891820483057057840) (lf 12550627475)) (node (lf 139100906021021) (lf 122610043158540) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 122609103339594) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 1098959680723779604) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 8117513229723985657876) (lf 2483200005)) (node (lf 30239724216359) (lf 1080949679992864796) (lf 846777891995222072) (lf 30239724216359)) (node (lf 43435743043599) (lf 120952655151140) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 666607518621007880) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155211) (lf 3187075) (lf 891820483057057828) (lf 1155211)) (node (lf 129754989936780) (lf 136353804124246) (lf 118760409792580) (lf 129754989936780)) (node (lf 121510330785989) (lf 14496292912) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 7748515291257270468616) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 119859854442586) (lf 990885382684278826) (lf 1220629)) (node (lf 101717107859607) (lf 909801897895477256) (lf 1098999263142936668) (lf 101717107859607)) (node (lf 68725987057755) (lf 1004413780731969604) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 6789203536828359393292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 11274616856) (lf 111056043720752) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1004400583371014164) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 14966128720) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 828743699055116308) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 91264834125860) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 8043735271623384268840) (lf 9002920936257845018680) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 1004403883113906214) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 747672308155727880) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301723147) (lf 1080953530431176720) (lf 115454224498724) (lf 5301723147)) (node (lf 26941189333009) (lf 9150566958536455831630) (lf 1062957271447568452) (lf 26941189333009)) (node (lf 9003002018649834406084) (lf 882803389875388466) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164280) (lf 1098953083654373384) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910035) (lf 9297861653864642740240) (lf 909820590197129258) (lf 1677910035)) (node (lf 8120639529) (lf 1062972116733624328) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 1098986074036666436) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056891) (lf 882782498147827724) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939732) (lf 16643981336) (lf 1062970465587003440) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 945837291984273428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 1062964968028889170) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 7748434233061047418900) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 846758100785922068) (lf 90119)) (node (lf 1269911) (lf 756690505747988508) (lf 8117450195821876772914) (lf 1269911)) (node (lf 12175328513094792527882) (lf 122606955348004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 1098999263142862940) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368641532038) (lf 3539297) (lf 129749620228132) (lf 92368641532038)) (node (lf 57727649128457) (lf 131953073193006) (lf 882808888037507132) (lf 57727649128457)) (node (lf 120410819158163) (lf 909832139498405930) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 6936777487219280986120) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 11678277678) (lf 7231889380094826070054) (lf 44533509398541)) (node (lf 4094107699) (lf 107764958093380) (lf 990902975675990090) (lf 4094107699)) (node (lf 9076798002144061571222) (lf 891817741928415288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345582600) (lf 138548129792016) (lf 101160438923312) (lf 10330428900450345582600)) (node (lf 7010609527555859234970) (lf 1004410478438940684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 1098987168514957382) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 801722100888141844) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3547567) (lf 9002902902068126203924) (lf 1597579)) (node (lf 6509830161) (lf 138548935098396) (lf 990910677223440434) (lf 6509830161)) (node (lf 15906611397) (lf 111057050353700) (lf 15906611397) (lf 15906611397)) (node (lf 1941739) (lf 666607514057605128) (lf 1941739) (lf 1941739))) (node (node (lf 13624500363) (lf 3285391) (lf 945857082320945188) (lf 13624500363)) (node (lf 15772016811) (lf 954865382027067450) (lf 118759873118268) (lf 15772016811)) (node (lf 46734814781461) (lf 107764957872176) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 828737105206640648) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 16107724912) (lf 972885282792177702) (lf 3422724115)) (node (lf 4093943829) (lf 801715506838388744) (lf 990910679370924114) (lf 4093943829)) (node (lf 121510733439179) (lf 103360469008444) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 828739301008605196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 1134986279256850448) (lf 990899676335603760) (lf 14698373275)) (node (lf 516151) (lf 122604942589964) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1099000918181838922) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 7231871355800711905300) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 118757188763668) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 100066832859176) (lf 7748515317645549535288) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 14966128676) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 74770012209160) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3416479) (lf 990899676335603748) (lf 10537279629)) (node (lf 26941189316623) (lf 136354072559706) (lf 1098986069003206724) (lf 26941189316623)) (node (lf 117112149942421) (lf 14966128688) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 9002893888271801679880) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704458261) (lf 702640708586242064) (lf 9002812842170206535722) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 122604673957896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 945863680263340100) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 801717706465624076) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572230805) (lf 11677319192) (lf 14496170032) (lf 121506572230805)) (node (lf 14295801989) (lf 1004406080929234964) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 134148203872319) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 81369229557780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 801734195516096548) (lf 13355901063)) (node (lf 22542605918217) (lf 981877084186689576) (lf 1062950674377605176) (lf 22542605918217)) (node (lf 62128917192721) (lf 1004411579695415334) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991998988336) (lf 747672311913824264) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745239183) (lf 548888) (lf 129749620490276) (lf 11745239183)) (node (lf 1369155862660497448) (lf 9298239990318203011150) (lf 118760544010310) (lf 1369155862660497448)) (node (lf 9003002017000365523092) (lf 105015306485810) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 990910674404868104) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691175955) (lf 7822176171160722800656) (lf 990885382684540970) (lf 3691175955)) (node (lf 12416630952) (lf 860268902083624972) (lf 12416630952) (lf 12416630952)) (node (lf 14832803997) (lf 909835982755938374) (lf 14832803997) (lf 14832803997)) (node (lf 1007735) (lf 891789697402585100) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 113256140750872) (lf 1099008059235991600) (lf 270359)) (node (lf 7047012421) (lf 122610043224084) (lf 7047012421) (lf 7047012421)) (node (lf 7584161893) (lf 120960775348316) (lf 7584161893) (lf 7584161893)) (node (lf 3408159) (lf 8707664924895688933396) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 882786896194338836) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 95667980976156) (lf 972886383109128242) (lf 1237135)) (node (lf 15772278987) (lf 122607492284452) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 134153237332072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3309923) (lf 882803388063301668) (lf 2885787659)) (node (lf 101166412513416) (lf 116560447045686) (lf 8117459208518689669180) (lf 101166412513416)) (node (lf 133605092909203) (lf 118758665084970) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 801715505831755784) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 13087719478) (lf 118758396264486) (lf 82209907429036952849072140)) (node (lf 4094058533) (lf 1004379691844468744) (lf 115455700910160) (lf 4094058533)) (node (lf 136354006221012) (lf 1004418177973239864) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846315739) (lf 909804095509135372) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 9150512881256066826256) (lf 1062950674377408560) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 909804096918732812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 945866978798223434) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 891794094777729044) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3293509) (lf 9002920916466635718676) (lf 1089541)) (node (lf 319523) (lf 8855364982673246896156) (lf 990889781536456754) (lf 319523)) (node (lf 129757137682628) (lf 14965932068) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980517101) (lf 6789068426640514777096) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206973497100812292) (lf 3506545) (lf 1062950674377408548) (lf 1206973497100812292)) (node (lf 8633913991695749628042) (lf 117661971955796) (lf 1062952873401057340) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 122608834625584) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 7305757404690416893960) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 16913031292) (lf 118758396526630) (lf 10134659219)) (node (lf 11363716799950966112276) (lf 1004406080123928584) (lf 9003002015344788996178) (lf 11363716799950966112276)) (node (lf 138003407855819) (lf 122608163815484) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 909804095509233676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129505521685) (lf 783712100156669976) (lf 909835981346619440) (lf 51129505521685)) (node (lf 1564847) (lf 1099000914021089292) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 14497079376) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 6567806583544469602324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 8707854076080038838292) (lf 13221666949)) (node (lf 100616656707719) (lf 117659019165736) (lf 8707746009480191049784) (lf 100616656707719)) (node (lf 1071978770998050958) (lf 134153237332004) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 882780298319003656) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 3383707) (lf 909835981346619428) (lf 10537246853)) (node (lf 96218744414351) (lf 16912449632) (lf 9002956971651933814852) (lf 96218744414351)) (node (lf 121510599237781) (lf 134153237332016) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 891787499989942280) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 1080943082922508304) (lf 9002857878166480322602) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 118756383383560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 990899676335603775) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 828739304229896204) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506840682645) (lf 12214255640) (lf 990907372917112880) (lf 121506840682645)) (node (lf 5839118407) (lf 891794096455729172) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 118761350226002) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 81370840170516) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3195229) (lf 1098971775351734308) (lf 13745036271621)) (node (lf 57727649128487) (lf 1116985074618466344) (lf 990910677626093624) (lf 57727649128487)) (node (lf 63228026200147) (lf 1004418176765280294) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541484) (lf 828737101985349640) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222791) (lf 138546787147800) (lf 1062964968028782628) (lf 11745222791)) (node (lf 3959873587) (lf 9298140914424935563348) (lf 1098987168514834502) (lf 3959873587)) (node (lf 47834326425623) (lf 118759201955890) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 9003001974662858768392) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159239) (lf 8855220860888101011472) (lf 846774590507466800) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 860278797688422412) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 122608834707526) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 118756651696140) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 1080980466318344216) (lf 828760194950823986) (lf 221199)) (node (lf 7047012361) (lf 105013293416468) (lf 7047012361) (lf 7047012361)) (node (lf 108807751488355205487820840) (lf 14967046248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 882786897804951572) (lf 1335429)) (node (lf 1826959) (lf 102265050841116) (lf 9002920932959310135346) (lf 1826959)) (node (lf 129207314800843) (lf 122608163455012) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 5460866824533992112136) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9597722763) (lf 3309929) (lf 990889780730806308) (lf 9597722763)) (node (lf 101166412513416) (lf 131953610063926) (lf 909830485801779260) (lf 101166412513416)) (node (lf 8929188018558074372242) (lf 122606955855914) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 8707664918298619166728) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 13826023502) (lf 6936777503711955402790) (lf 88520417976457)) (node (lf 7852154917) (lf 105012487553032) (lf 129756868477008) (lf 7852154917)) (node (lf 16644776150) (lf 122607895380024) (lf 16644776150) (lf 16644776150)) (node (lf 16846119099) (lf 76972793561100) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 8855391997673941401616) (lf 990895278289027120) (lf 10537361555)) (node (lf 68723570860061) (lf 945832893937762316) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 122610043666506) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 118757188206612) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 81370840432660) (lf 4630585349)) (node (lf 1400995) (lf 8043744272225569259548) (lf 9003074055346641010738) (lf 1400995)) (node (lf 1062970471896088716) (lf 14497079332) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484325) (lf 666607517010395144) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 3375481) (lf 118759872757796) (lf 86321394720907)) (node (lf 15906349197) (lf 136353669906516) (lf 891820485338775620) (lf 15906349197)) (node (lf 121510599237843) (lf 6375997488) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135041812513980628) (lf 8707709954294892953608) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 116561319559252) (lf 118758396723238) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 891817738707189768) (lf 1098999269853921372) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 891820484734795844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 990868890009862156) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 981870486713761816) (lf 990900775847247920) (lf 51131384569869)) (node (lf 680003) (lf 1004396185324437524) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 120952655151184) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 765693305882492948) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 9003074038853966594068) (lf 4765048839)) (node (lf 127005338427527) (lf 136350717116456) (lf 8117459206319666413624) (lf 127005338427527)) (node (lf 7583965263) (lf 122606686961702) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 118756382900232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 10939924496) (lf 1098987168514752548) (lf 1140973579)) (node (lf 1071961176664260774) (lf 8043735292514105196622) (lf 1098997069488488516) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 1004403883919212594) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 118756383260680) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 7600761199080276983824) (lf 972885283060613162) (lf 116558232961156)) (node (lf 8120639543) (lf 105012488110088) (lf 8120639543) (lf 8120639543)) (node (lf 12839492372788973043740) (lf 107759119622212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345000124) (lf 972880883000770572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730837) (lf 14362001432) (lf 14496366640) (lf 121508719730837)) (node (lf 118211393151111) (lf 105013293219860) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 990907373118521426) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 6936777493816350752788) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751668233) (lf 3342685) (lf 107756703318052) (lf 2751668233)) (node (lf 31339370061861) (lf 8855256906177794457646) (lf 990893080071340088) (lf 31339370061861)) (node (lf 102157552558725185994768402) (lf 122606687420454) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17181843692) (lf 74772159791112) (lf 17181843692) (lf 17181843692))) (node (node (lf 1187857) (lf 981874339434151964) (lf 129756868476964) (lf 1187857)) (node (lf 133603213631667) (lf 981902372954128470) (lf 8707854103567829532742) (lf 133603213631667)) (node (lf 119311441748167) (lf 105015306682418) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 666609713886167052) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31337759301653) (lf 8855274904083629555728) (lf 990889780730806320) (lf 31337759301653)) (node (lf 103916399648923) (lf 122604942131212) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 122610043633734) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 1098955282677628940) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 119853210615832) (lf 846774591849726002) (lf 778263)) (node (lf 7047094281) (lf 1062930883168428052) (lf 7047094281) (lf 7047094281)) (node (lf 7315742795) (lf 134154915668084) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 8117396136133673811988) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 7305757411287486660628) (lf 155653)) (node (lf 1319055) (lf 92369446043676) (lf 7305793456577180106802) (lf 1319055)) (node (lf 1663051) (lf 105014500835364) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1062970465587028060) (lf 15906726091) (lf 15906726091))) (node (node (lf 79174032212100) (lf 3473761) (lf 14495907876) (lf 79174032212100)) (node (lf 57727112224777) (lf 117659421818926) (lf 7305793462074738245692) (lf 57727112224777)) (node (lf 133605092925651) (lf 882798991828877354) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 1062924286098276360) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 11275624488) (lf 129749620686884) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 1135026961187078234) (lf 111057654382666) (lf 1089971177395601554)) (node (lf 118211661586583) (lf 1004406083345154104) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 666609716033650700) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345598996) (lf 9664462864) (lf 882806686598234160) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 1004406080392364044) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695248) (lf 122608834904134) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056431) (lf 1062926485121990668) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3359035) (lf 972886381095862292) (lf 1597575)) (node (lf 6509830173) (lf 10469769244) (lf 1062947375842721842) (lf 6509830173)) (node (lf 15906611403) (lf 108858027065380) (lf 15906611403) (lf 15906611403)) (node (lf 16175177963) (lf 630578719991365640) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3260781) (lf 882806686598234148) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 12483035194) (lf 1062952873400860732) (lf 10994736881380117200906)) (node (lf 64327672045651) (lf 122607894986800) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 828737103596027912) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170760) (lf 1335392) (lf 9002857875967457067046) (lf 87970662170760)) (node (lf 3825508373) (lf 1004396184519131144) (lf 129749620686928) (lf 3825508373)) (node (lf 67626072694859) (lf 882808887433527356) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 7453250294686092181516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 8855419019271705673744) (lf 107757508788272) (lf 14698111123)) (node (lf 16980091037) (lf 990868890211549196) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1062960575552520266) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 747678905225494548) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 945837292588253204) (lf 4630683653)) (node (lf 56628003266567) (lf 1134992876326617116) (lf 9002857885863061717048) (lf 56628003266567)) (node (lf 100949364644900102929465358) (lf 122610311200804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 8707529810309797806088) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3219847) (lf 107757508788260) (lf 86321394720901)) (node (lf 15839232140) (lf 138552827412566) (lf 990899676335702084) (lf 15839232140)) (node (lf 134705007206611) (lf 14967046192) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 972885280778911752) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677893651) (lf 131952334995552) (lf 6936777505910978658346) (lf 1677893651)) (node (lf 135802102669479) (lf 1004413776705437704) (lf 1099008059235991656) (lf 135802102669479)) (node (lf 53332555816989) (lf 107764957970500) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 7231925394598193938444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736230924) (lf 954855485616750616) (lf 118760812396592) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 860288693830090772) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 129755190755408) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 846758097833033748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 118758396182564) (lf 11208351879)) (node (lf 1384489) (lf 954855486422417448) (lf 118759604486200) (lf 1384489)) (node (lf 7584096337) (lf 860290894061338662) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 6789149491433807593480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 107212852920344) (lf 14496170020) (lf 5301985295)) (node (lf 62125695688745) (lf 1080977167783559246) (lf 1098986069003403332) (lf 62125695688745)) (node (lf 8117540287063797563540) (lf 1004410480989077554) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259417144) (lf 972892977360420872) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910023) (lf 6715371526736136437776) (lf 9002920928561263624234) (lf 1677910023)) (node (lf 8120639513) (lf 1098983321566609416) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 1098986069003329604) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 972885281047347212) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939724) (lf 16912449560) (lf 1098999263142838320) (lf 8117414157133615939724)) (node (lf 1035945575395639430) (lf 1004418175557320724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1098993770618060882) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 972875385979420692) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 9002857866071852417044) (lf 155655)) (node (lf 1269903) (lf 8855193845887406506012) (lf 882803390479368242) (lf 1269903)) (node (lf 12175328519691862294538) (lf 12818186276) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 1099000919389798492) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368641532036) (lf 3162467) (lf 134148203610148) (lf 92368641532036)) (node (lf 57728185999369) (lf 136351119769646) (lf 9002893916859104002108) (lf 57728185999369)) (node (lf 133604958691475) (lf 105014769614890) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 7231925392399170682888) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 11677491246) (lf 828753594659766310) (lf 44533509398537)) (node (lf 3825623077) (lf 14966128703) (lf 1062960569982451786) (lf 3825623077)) (node (lf 9076798002144061472918) (lf 1004411580903374904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 76969035464716) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 8043708236831480463376) (lf 118759604289584) (lf 1269787)) (node (lf 9224227824150620029098) (lf 891817738975625228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450596896) (lf 1099000917913403462) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023647) (lf 828743699055018004) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3178821) (lf 909808493958610964) (lf 1335443)) (node (lf 10805813393) (lf 7822347314543632957468) (lf 118759202029618) (lf 10805813393)) (node (lf 14832672909) (lf 122609103093796) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091621) (lf 6272559592575707807752) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 118759604289572) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 13825212494) (lf 1062968271932588092) (lf 12550758539)) (node (lf 64327135158293) (lf 107758515421232) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 8707691939896383438856) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570207763) (lf 16644333688) (lf 882796793409601574) (lf 5570207763)) (node (lf 7852236837) (lf 860288693024784392) (lf 1062968273408983122) (lf 7852236837)) (node (lf 138003542139091) (lf 118760075132988) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 846753699786522636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 9150666003643397701648) (lf 107759119401008) (lf 1286173)) (node (lf 516143) (lf 1062954524816015372) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 115461539381328) (lf 1990891) (lf 1990891)) (node (lf 141304157634800) (lf 7748380189865518874644) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 1062968269248233492) (lf 13221568645)) (node (lf 100617059377319) (lf 102265856147496) (lf 972885284000137272) (lf 100617059377319)) (node (lf 131405532684431) (lf 129755190755364) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 801715503818375176) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279629) (lf 3506557) (lf 107759119400996) (lf 10537279629)) (node (lf 91277957943850287122169870) (lf 138553095848026) (lf 972892981386952772) (lf 91277957943850287122169870)) (node (lf 134704470319253) (lf 129755190755376) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 891787498379329544) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704491029) (lf 9663873040) (lf 972878685990748202) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 945830694914506760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 1004418178778546244) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 9002812825677532119052) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730843) (lf 981880382318559256) (lf 120952453726256) (lf 121508719730843)) (node (lf 15369543813) (lf 882810540257738772) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 134153237332048) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 945837291111579668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 909820588183601188) (lf 13356032135)) (node (lf 57727112241189) (lf 8855419032465845207080) (lf 1098979471933440056) (lf 57727112241189)) (node (lf 12396716473473078771728) (lf 909832139229970470) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991730552880) (lf 6936741458422261956616) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892722831) (lf 1597464) (lf 134148203872292) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 963886874932985940) (lf 990900775847329862) (lf 11216124826914795094032)) (node (lf 9003002018649834291348) (lf 97862910869554) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775325369) (lf 118756383457288) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838921751) (lf 756683908678221840) (lf 93465468338218) (lf 5838921751)) (node (lf 16644513974) (lf 666609717040283660) (lf 16644513974) (lf 16644513974)) (node (lf 139103053717661) (lf 1004413780866187334) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007727) (lf 909804095912099852) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 1135020364117164056) (lf 6936804531906789441586) (lf 270351)) (node (lf 4765294601) (lf 990896931314827284) (lf 4765294601) (lf 4765294601)) (node (lf 8121098345) (lf 122610312216668) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 9002812830075578630164) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 7748515297854340235284) (lf 1106053)) (node (lf 1564823) (lf 8855220867485170778140) (lf 891810589734125618) (lf 1564823)) (node (lf 13893197963) (lf 105015708942372) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 134148204068959) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3342691) (lf 891810587452260388) (lf 5033271307)) (node (lf 12349415590) (lf 117659958689846) (lf 891816087292264508) (lf 12349415590)) (node (lf 133605361344659) (lf 122610043404330) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 972875385174114312) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 12483584058) (lf 990883183661023270) (lf 82209907429036952849072136)) (node (lf 4094058517) (lf 860268901815189512) (lf 1098993765584617552) (lf 4094058517)) (node (lf 14564376788) (lf 118760075100216) (lf 14564376788) (lf 14564376788)) (node (lf 16846315707) (lf 76971182948364) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 9298086833846011674640) (lf 1098979471933243440) (lf 3959644179)) (node (lf 1548349) (lf 105012756348940) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1004418179181199434) (lf 942183) (lf 942183)) (node (lf 1827007) (lf 909808493555646484) (lf 1827007) (lf 1827007)))) (node (node (node (lf 872488965) (lf 3342661) (lf 945837291111841812) (lf 872488965)) (node (lf 352291) (lf 954848889352650780) (lf 9003001997752602951730) (lf 352291)) (node (lf 120959836651660) (lf 115461539381284) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980517101) (lf 6936642379230459625480) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094371930122) (lf 3539313) (lf 1098979471933243428) (lf 1206980094371930122)) (node (lf 12684976269) (lf 119860995244116) (lf 891820483728162884) (lf 12684976269)) (node (lf 64327135043605) (lf 111063492804656) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 846751502105542664) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 113260637192270) (lf 91266445082662) (lf 10403094675)) (node (lf 1499191) (lf 882810539452432392) (lf 1098993765584797778) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1098983325056270396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 76971183046668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 10469212184) (lf 108857020432432) (lf 33537050976269)) (node (lf 565315) (lf 105013292859412) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 14496292944) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 6789167512429386874900) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3162451) (lf 9003001981259928535060) (lf 1105927)) (node (lf 127005875314855) (lf 119858042454056) (lf 9002893914660080746552) (lf 127005875314855)) (node (lf 1071978770998018190) (lf 134148203995172) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 891787497707962376) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155205) (lf 3506559) (lf 108857020432420) (lf 1155205)) (node (lf 131403384971431) (lf 136355548954736) (lf 990910678431400004) (lf 131403384971431)) (node (lf 134704738771141) (lf 134148203995184) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 8707754990291166740488) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 1134986279256260624) (lf 7305793452179133595690) (lf 85771907383428)) (node (lf 1515577) (lf 122610043125768) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 990899676537126980) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104127525053) (lf 9002839847275296391180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719763613) (lf 12482723864) (lf 115455700910128) (lf 121508719763613)) (node (lf 56630687948871) (lf 1004411578487455764) (lf 56630687948871) (lf 56630687948871)) (node (lf 134156258156740) (lf 118761349439570) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375385) (lf 1062930883168043028) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3244381) (lf 97859890708516) (lf 22541666230281)) (node (lf 31338833174537) (lf 1134999473396383784) (lf 118759604682808) (lf 31338833174537)) (node (lf 63228026216531) (lf 122610043371558) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175186156) (lf 846751500763267080) (lf 16175186156) (lf 16175186156))) (node (node (lf 13892706439) (lf 10940022812) (lf 1098993765584617508) (lf 13892706439)) (node (lf 3959840787) (lf 1080980466318442580) (lf 990910678565617734) (lf 3959840787)) (node (lf 12617996332616565440534) (lf 122610043469874) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956054201) (lf 1062924286098735112) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429642887) (lf 100065222246416) (lf 882803388063301680) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1004393985764278284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 945864779774967878) (lf 794719) (lf 794719)) (node (lf 909407) (lf 990868890010124300) (lf 909407) (lf 909407))) (node (node (lf 516123) (lf 1135023662652096536) (lf 8707691962986127622194) (lf 516123)) (node (lf 7047094341) (lf 81370840555540) (lf 7047094341) (lf 7047094341)) (node (lf 1925227) (lf 129756869156972) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 828743700665794580) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8707745989688981749780) (lf 1597573)) (node (lf 8191210140627507527822) (lf 113260167282716) (lf 945853783786258482) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 107764957872164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 630578717038575624) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10403029131) (lf 3342697) (lf 97863514603556) (lf 10403029131)) (node (lf 12349415560) (lf 136351656640566) (lf 945859281344397372) (lf 12349415560)) (node (lf 8929206032956583854226) (lf 1099000916034355242) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389599349) (lf 9002812823478508863496) (lf 8389599349) (lf 8389599349))) (node (node (lf 720655664502898824) (lf 14228676692) (lf 9002812839971183280166) (lf 720655664502898824)) (node (lf 7852154901) (lf 74773166325768) (lf 134154915053648) (lf 7852154901)) (node (lf 16644776148) (lf 1062972119954849848) (lf 16644776148) (lf 16644776148)) (node (lf 9298289549712696230074) (lf 1062926485121433612) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 9298113855443775946768) (lf 103361072824368) (lf 10537361547)) (node (lf 8389107741) (lf 1004418175020449804) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 990902975072010314) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 990873288056274964) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1062930883168305172) (lf 1409392645)) (node (lf 1466531) (lf 981870487116922908) (lf 7231970454783723536440) (lf 1466531)) (node (lf 129757137633420) (lf 14496292900) (lf 129757137633420) (lf 129757137633420)) (node (lf 1941733) (lf 7748299118475156291592) (lf 1941733) (lf 1941733))) (node (node (lf 9731940491) (lf 3424633) (lf 990895278289027108) (lf 9731940491)) (node (lf 12617859212) (lf 138552693194836) (lf 9002902928456405270596) (lf 12617859212)) (node (lf 119311307530437) (lf 14965932080) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748884) (lf 9002857859474782650376) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013756563) (lf 117658683703382) (lf 801734195516145706) (lf 12013756563)) (node (lf 101717107957927) (lf 891787499385962504) (lf 129756868477032) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1004411581708681284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 76972793659404) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 85768349646872) (lf 108858631045168) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 105013292957716) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 122610311200848) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 972870987932844052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 91262686642212) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 138549740404776) (lf 891813888269008952) (lf 6715398561535624495238)) (node (lf 5436465169) (lf 860285396503117862) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 990866690986508296) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 13087408144) (lf 111056043720740) (lf 1140973575)) (node (lf 1071961176664260750) (lf 954876377143345230) (lf 990899677141106756) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 860290894866645042) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 990866690986868744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954848892909928580) (lf 7822122127965194256400) (lf 891806190077001770) (lf 954848892909928580)) (node (lf 31339772715033) (lf 74773770788872) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492374438441811996) (lf 122608700686404) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513899808129212) (lf 846753702739410956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730829) (lf 14630469656) (lf 129756868476976) (lf 121508719730829)) (node (lf 127007486173319) (lf 81370236452884) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 1004423677276291154) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 7231925398996240449556) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 108856349163556) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 102266258800686) (lf 9003002001051137835064) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 1098983323579875366) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 945830694041813000) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 89620667432988) (lf 134154915053604) (lf 26939175854093)) (node (lf 133602945163411) (lf 1080981565830070358) (lf 1062958370959196230) (lf 133602945163411)) (node (lf 119311441748119) (lf 97863514972210) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521802424) (lf 6567707499954620760076) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31337759285257) (lf 113259361976336) (lf 97863514603568) (lf 31337759285257)) (node (lf 138001394393267) (lf 860285394758287372) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 990900776048754758) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 8117513225325939146764) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 1117012562409111576) (lf 972880885550907442) (lf 778255)) (node (lf 1477224662940811272) (lf 1062972117538930708) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7315742763) (lf 134154915053663) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 828743702276407316) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 846758099175309332) (lf 286725)) (node (lf 1564833) (lf 7822176177757792567324) (lf 882803388868755506) (lf 1564833)) (node (lf 12175328519692063694914) (lf 122606686879780) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726059) (lf 1062972122370768988) (lf 15906726059) (lf 15906726059))) (node (node (lf 756683911430455428) (lf 3490145) (lf 120952453464100) (lf 756683911430455428)) (node (lf 31339370061833) (lf 119858445107246) (lf 882808886426894396) (lf 31339370061833)) (node (lf 118211795902611) (lf 1004410480452206634) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 1098953083654111240) (lf 16846332147) (lf 16846332147))) (node (node (lf 26940249612301) (lf 11274838056) (lf 134148204068900) (lf 26940249612301)) (node (lf 1089973376418857106) (lf 9298239996915272777818) (lf 1062960569982255178) (lf 1089973376418857106)) (node (lf 9076798002144061571270) (lf 882810542673657912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 972858892767887372) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428896601853558792) (lf 131951059927056) (lf 891813885987192880) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 882810539720867852) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600452128) (lf 1062958376529264710) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056415) (lf 765693303332306964) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3506491) (lf 8117459186528457113620) (lf 1204363)) (node (lf 2214797329) (lf 131951865233436) (lf 1098976173398556722) (lf 2214797329)) (node (lf 14832722061) (lf 122608834625572) (lf 14832722061) (lf 14832722061)) (node (lf 16980484331) (lf 972854494452875272) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476885643) (lf 3309933) (lf 909828284765110308) (lf 11476885643)) (node (lf 12550791339) (lf 131953878499386) (lf 1098981670956695612) (lf 12550791339)) (node (lf 51132995624981) (lf 105015977410608) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 972878683709046792) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 87970662154376) (lf 1597536) (lf 882796791798988838) (lf 87970662154376)) (node (lf 7852204069) (lf 105012487651336) (lf 134148204068944) (lf 7852204069)) (node (lf 104576584825608357357961242) (lf 1004411581171810364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 765688907835981836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 9298140877041540218896) (lf 945863679390810160) (lf 12550627467)) (node (lf 138551150198940) (lf 1004423672578670604) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 1062960569982378058) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 6567788569145960087572) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 9002956945263654748180) (lf 4630814725)) (node (lf 56628540137479) (lf 9298239962830412316700) (lf 7305793459875714990136) (lf 56628540137479)) (node (lf 100949364644900102929432590) (lf 12818645028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 9002677715489687502856) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940485) (lf 3375485) (lf 945863679390810148) (lf 9731940485)) (node (lf 1433647) (lf 14630518874) (lf 107759119499332) (lf 1433647)) (node (lf 121510330785941) (lf 120959097602096) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 8117450172732132589576) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 138549404860512) (lf 7231925411090868355114) (lf 1946361877)) (node (lf 100617327796375) (lf 105012487913480) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 107758515519556) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719037) (lf 801717704855011340) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 981877083783626776) (lf 990902974870536240) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 1004403881905946644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 129749620613200) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 882786895388868628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 91266444738596) (lf 13355835527)) (node (lf 26940786663461) (lf 8855392010868080934952) (lf 990893079265935416) (lf 26940786663461)) (node (lf 6510223377) (lf 1004406082137194534) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 7231871349203642138632) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956875) (lf 286744) (lf 120952453726244) (lf 9731956875)) (node (lf 62125695688721) (lf 1117005965339394126) (lf 9003074065242245660740) (lf 62125695688721)) (node (lf 9003002018649834406036) (lf 891817741525762098) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710125199416) (lf 8117513223126915891208) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3691192343) (lf 6862945479326081286160) (lf 945849385739747370) (lf 3691192343)) (node (lf 66524279021593) (lf 1098953083654496264) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853149) (lf 1099000917779185732) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 8117450174931155845132) (lf 1056879) (lf 1056879))) (node (node (lf 8117414155484147122316) (lf 963883575726948376) (lf 129749620686896) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 118760074805268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1098993765584724050) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 8117369114535909539860) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 7305793440084505690132) (lf 155659)) (node (lf 1564827) (lf 9150341751067296202780) (lf 8707746006181656166450) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 14965669924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 129749620686943) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3228003) (lf 828760191729549348) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 138550143057966) (lf 891816085681651772) (lf 89464347826477860678582280)) (node (lf 133605361377491) (lf 93464864358442) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 7305712368694143107080) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 13087653934) (lf 882796790993518630) (lf 82209907356971112272592904)) (node (lf 3825623061) (lf 12818645087) (lf 118761349333072) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 1004413779926663224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 828739301008506892) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 927820694518611984) (lf 990893079265738800) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 1004411577950584844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 111063492853834) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 846758097832935444) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3227973) (lf 972888580119150612) (lf 1597587)) (node (lf 10805805200) (lf 8043708243428550230044) (lf 1062968271261499442) (lf 10805805200)) (node (lf 15906414733) (lf 12818448420) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 666607514862911496) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 3457393) (lf 990893079265738788) (lf 1155085)) (node (lf 15772115115) (lf 131955220676686) (lf 1098997068951617596) (lf 15772115115)) (node (lf 64327672045637) (lf 122608700391472) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 9002839845076273135624) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570256915) (lf 16644595832) (lf 9002893904764476096550) (lf 5570256915)) (node (lf 7852236821) (lf 1004403881100640264) (lf 1098997070428012626) (lf 7852236821)) (node (lf 121510733439131) (lf 122610043551804) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419772) (lf 882782497342357516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 9298239956233342550032) (lf 1062957271447273520) (lf 15944730714125)) (node (lf 1564859) (lf 1062926485121916940) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 115455096930384) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 972868788909555732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 1098997066267262996) (lf 10000375941)) (node (lf 96218610196615) (lf 113260972589096) (lf 8117450199120411656248) (lf 96218610196615)) (node (lf 1071978770998051014) (lf 129749620613156) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 828737101985251336) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187981) (lf 3539325) (lf 1062957271447273508) (lf 1187981)) (node (lf 91277957943850287122137102) (lf 16107044960) (lf 8117513256112264724548) (lf 91277957943850287122137102)) (node (lf 121510599237829) (lf 129749620613168) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130743) (lf 972886380290555912) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 954842291477086224) (lf 828755796904312874) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 1004418174752014344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 118760409915460) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 828739302619283468) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521223348365) (lf 95663954444312) (lf 6979977264) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 882786897200971796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 134148203995216) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 118757188304916) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3490139) (lf 93463857414180) (lf 1122313)) (node (lf 31339370061863) (lf 9150566937645734903848) (lf 8117513249515194957880) (lf 31339370061863)) (node (lf 1728595) (lf 1004413778718703654) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 7453250292487068925960) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11745222795) (lf 10939531288) (lf 990907372917112868) (lf 11745222795)) (node (lf 1369155862660448272) (lf 8855401042256591503444) (lf 108858631127110) (lf 1369155862660448272)) (node (lf 1761367) (lf 945860937054306354) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 1098997065461956616) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 1098971775352045610) (lf 12282159251)) (node (lf 16644513960) (lf 105012755988492) (lf 16644513960) (lf 16644513960)) (node (lf 16980353181) (lf 108864469598278) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 9002920912068589207564) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 981901273039798296) (lf 828760193340211250) (lf 778273)) (node (lf 7047094343) (lf 990873288258060308) (lf 7047094343) (lf 7047094343)) (node (lf 7584161833) (lf 14497079400) (lf 7584161833) (lf 7584161833)) (node (lf 3490079) (lf 6936804515414115024916) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 972885281584218132) (lf 1138821)) (node (lf 1826967) (lf 9150368772665060474908) (lf 9002902918560800620594) (lf 1826967)) (node (lf 15772377291) (lf 122607894986788) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 134155384815720) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885902347) (lf 3211625) (lf 97861903990820) (lf 2885902347)) (node (lf 11342758024) (lf 119858981978166) (lf 909830484191166524) (lf 11342758024)) (node (lf 8929206034056162730178) (lf 1004423674591936554) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 8117369107938839773192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849055752) (lf 13087752250) (lf 91266444820518) (lf 82209907429036952849055752)) (node (lf 7852236851) (lf 666607518017028104) (lf 120960775323728) (lf 7852236851)) (node (lf 136354006221012) (lf 122610043519032) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846250203) (lf 118756651335692) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644171) (lf 8043735258429244735504) (lf 882808885621522480) (lf 3959644171)) (node (lf 4094124061) (lf 76972189941772) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 118760813355082) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 81369229459476) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 118757188567060) (lf 1409359877)) (node (lf 417827) (lf 8855392004271011168284) (lf 1062947375842918450) (lf 417827)) (node (lf 129755929673868) (lf 115455096930340) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974509) (lf 7231790284410349322248) (lf 1974509) (lf 1974509))) (node (node (lf 1206980094170578948) (lf 3277173) (lf 882808885621522468) (lf 1206980094170578948)) (node (lf 15906349227) (lf 14227865684) (lf 972886384317087812) (lf 15906349227)) (node (lf 12544308438262509879316) (lf 122609103093808) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863572) (lf 972880882732335112) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 1080977171206242382) (lf 1098969576328790054) (lf 12013707411)) (node (lf 31339772796967) (lf 882780300131205128) (lf 120960775422044) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1099000917242314812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 945832893065068556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 927827290380009496) (lf 945864778902454320) (lf 51129237020685)) (node (lf 581699) (lf 122605478903828) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 14967046224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 7231889370199221420052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 1062930883168501780) (lf 2617319431)) (node (lf 100617059360903) (lf 11275075624) (lf 891813886658396216) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 134155384815652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 74772159692808) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286285) (lf 3539327) (lf 118760543928356) (lf 1286285)) (node (lf 131403384938639) (lf 138554572243056) (lf 118760409989188) (lf 131403384938639)) (node (lf 119311307415701) (lf 134155384815664) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 9002902895471056437256) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 6420169578360718196752) (lf 7453367404769078444074) (lf 954848892909928580)) (node (lf 3825655849) (lf 990866691188293640) (lf 3825655849) (lf 3825655849)) (node (lf 12839366271999406669852) (lf 1004423676336767044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 7231970430594467725324) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386137229) (lf 13825064984) (lf 1098993765584617520) (lf 103914386137229)) (node (lf 47834057990151) (lf 909808494965243924) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 122610043732050) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 1098959680723877908) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677860873) (lf 3277149) (lf 101158828245028) (lf 1677860873)) (node (lf 57728185999399) (lf 9298239969427482083368) (lf 1062968271664152632) (lf 57728185999399)) (node (lf 50033618214931) (lf 1004423674323501094) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 882780298319101960) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 13087506460) (lf 120960775323684) (lf 13892968591)) (node (lf 7718002739) (lf 1135023662652194900) (lf 118760544206918) (lf 7718002739)) (node (lf 12618104422856248672278) (lf 990896933328093234) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284696) (lf 1098953083654569992) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429905047) (lf 8855256889685120040976) (lf 97861903990832) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 765688908842614796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004418178912763974) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 76972793921548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 117654187327512) (lf 9002839868166017318962) (lf 778267)) (node (lf 5436383241) (lf 122605479460884) (lf 5436383241) (lf 5436383241)) (node (lf 7449976939) (lf 129756868477023) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 7748461254658811691028) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 9002893894868871446548) (lf 1138823)) (node (lf 1318945) (lf 116558702215196) (lf 118759201833010) (lf 1318945)) (node (lf 14832722117) (lf 107758515421220) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 630578717843881992) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11476770955) (lf 3178861) (lf 1062947375842476068) (lf 11476770955)) (node (lf 1400875) (lf 138550679928886) (lf 118759872921660) (lf 1400875)) (node (lf 8929206034056095482002) (lf 105015306240048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131093) (lf 6936804508817045258248) (lf 8121131093) (lf 8121131093))) (node (node (lf 720655664502898824) (lf 14362894422) (lf 6936804525309719674918) (lf 720655664502898824)) (node (lf 4094107685) (lf 122604673597448) (lf 120953259130960) (lf 4094107685)) (node (lf 1794139) (lf 1098983324787834936) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1098955282677268492) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 963849491537641488) (lf 1062952873400696880) (lf 12550643867)) (node (lf 12685107357) (lf 118760074739724) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1004423676739420234) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 81370840072212) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 1098959680724140052) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 8855419025868775440412) (lf 846777890384609336) (lf 10773348921001831055364)) (node (lf 1695823) (lf 14967046180) (lf 1695823) (lf 1695823)) (node (lf 2072813) (lf 972858892499451912) (lf 2072813) (lf 2072813))) (node (node (lf 9731940491) (lf 3449251) (lf 103361072824356) (lf 9731940491)) (node (lf 15839232170) (lf 14362083414) (lf 909834882237677636) (lf 15839232170)) (node (lf 134704738771155) (lf 122609640030256) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 117660831187030) (lf 891806189405732906) (lf 14161436819)) (node (lf 101717107957911) (lf 1004411577682149384) (lf 134154915053672) (lf 101717107957911)) (node (lf 1810525) (lf 909834889686761540) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 1062926485121531916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127537679366701088780) (lf 1080949679992307736) (lf 1062958370958917680) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 122605479002132) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 12818645072) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 9002776801278559600660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 828753594659684388) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 927833888658145320) (lf 972888582535069752) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 1004400584578973734) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 74773770305544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 111057654333476) (lf 3154255887)) (node (lf 1071961176664227982) (lf 963883576398102606) (lf 8707854102468317904964) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 1004406082942500914) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 74773770665992) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 116558702747780) (lf 8043483056850111528976) (lf 909820588586516522) (lf 116558702747780)) (node (lf 66524279136281) (lf 122604674154504) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853205) (lf 1062957277017636932) (lf 14832853205) (lf 14832853205)) (node (lf 9335178535360133824700) (lf 7305793435686459179020) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6936696433977169445004) (lf 786456) (lf 134154915053616) (lf 6936696433977169445004)) (node (lf 1035945575865442498) (lf 122605479264276) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 115455701016658) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 7305712375291212873748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 111055640854564) (lf 92918464454791)) (node (lf 57727649128485) (lf 8855274920576303972398) (lf 1062950674377801784) (lf 57727649128485)) (node (lf 102158438020455122562727954) (lf 1099000915765919782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 118756382998536) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361898509) (lf 107212853477404) (lf 120953259130916) (lf 44531361898509)) (node (lf 133603213598867) (lf 1135024762163822678) (lf 1098987168515031110) (lf 133603213598867)) (node (lf 135804250415303) (lf 122607492726834) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 6789068428839538032652) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31338296188937) (lf 116557896908816) (lf 1062947375842476080) (lf 31338296188937)) (node (lf 103916399583387) (lf 860288693293219852) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 1004423676470984774) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 990910674673303564) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 1135026961187029016) (lf 8117414167024857743410) (lf 86441664369572614215221262)) (node (lf 1477237857080344584) (lf 1098983322371915796) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 7181262891) (lf 134155385634932) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 8707691946493453205524) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 972880883537641492) (lf 548869)) (node (lf 1826977) (lf 8043537106642709839900) (lf 972885283597484082) (lf 1826977)) (node (lf 12175256455500754599946) (lf 105014769303588) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 1098999268176199772) (lf 16040943819) (lf 16040943819))) (node (node (lf 92368171745412) (lf 3514795) (lf 6979715108) (lf 92368171745412)) (node (lf 57728186064937) (lf 11677728814) (lf 972885284268572732) (lf 57728186064937)) (node (lf 133605361361107) (lf 891817740988891178) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 6789203534629336137736) (lf 16443662547) (lf 16443662547))) (node (node (lf 44532435656717) (lf 11677319203) (lf 1099008059235991588) (lf 44532435656717)) (node (lf 8929061901273685835922) (lf 1135039055815114848) (lf 1098989367538090058) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 1004410481391730744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 8117234002149041668108) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598984) (lf 136349106503696) (lf 909828284765110320) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 882782499154460684) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 1062958370959122502) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 81367081975828) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3350935) (lf 891794097059708948) (lf 1335435)) (node (lf 6509830169) (lf 136349911810076) (lf 9002956961756329164850) (lf 6509830169)) (node (lf 15906463885) (lf 111063492804644) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 8117197971152999383048) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3342701) (lf 101160438923300) (lf 13624369291)) (node (lf 11745452171) (lf 138550948364346) (lf 990910677894529084) (lf 11745452171)) (node (lf 64327135158341) (lf 122608163455024) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 8117396129536604045320) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 16107462768) (lf 7748515307749944885286) (lf 1204243)) (node (lf 7852204053) (lf 122604673695752) (lf 1099008059235991632) (lf 7852204053)) (node (lf 104576584825608357357895706) (lf 105015977574460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 801717702841729036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 1080943082923098128) (lf 118760409694256) (lf 14698111115)) (node (lf 516155) (lf 76972794044428) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 1098989367538212938) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 6936723450620822208532) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 990910675210174484) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 95668786282536) (lf 882806687403638840) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 6980100132) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 747672307484622856) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940485) (lf 3391869) (lf 118760409694244) (lf 9731940485)) (node (lf 26941189349415) (lf 131956025983066) (lf 1062957271447371844) (lf 26941189349415)) (node (lf 134704470319301) (lf 122610311200816) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 882780300735184904) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 138551552344160) (lf 7453286339975785627690) (lf 46731190542357)) (node (lf 135801968418983) (lf 74773166686216) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 122608700489796) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 972875385442549772) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186389) (lf 1080956277062172696) (lf 115454224498736) (lf 103914386186389)) (node (lf 15369674949) (lf 860290892853379092) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 129757338239056) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 891794094777827348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 93461709930532) (lf 11208417415)) (node (lf 31338833174565) (lf 9298113868637915480104) (lf 101162049732664) (lf 31338833174565)) (node (lf 7583965201) (lf 1004410480183771174) (lf 7583965201) (lf 7583965201)) (node (lf 111225344864161882050265136) (lf 747672310303211528) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731956871) (lf 1335320) (lf 6979977252) (lf 9731956871)) (node (lf 62125695639569) (lf 1135020364117311566) (lf 8117477228414757322822) (lf 62125695639569)) (node (lf 9002984002601856041108) (lf 1004411580500721714) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554777) (lf 9002956938666584981512) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838675991) (lf 92368640737296) (lf 118758664962090) (lf 5838675991)) (node (lf 136901614297257) (lf 1099000913752653832) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353237) (lf 909835989198389318) (lf 16980353237) (lf 16980353237)) (node (lf 1056863) (lf 882782499758440460) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615890572) (lf 981897974504865816) (lf 134148204068912) (lf 8117414157133615890572)) (node (lf 5436399685) (lf 118757188689940) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365720617126) (lf 120960776134748) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359007) (lf 801722104512135188) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548875) (lf 3326251) (lf 7453367392674450538516) (lf 548875)) (node (lf 1826971) (lf 9297915703657241051164) (lf 9002893911361545863218) (lf 1826971)) (node (lf 14698537163) (lf 105015306240036) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 129757338239080) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3260771) (lf 846774590507466788) (lf 1812045835)) (node (lf 101716168335497) (lf 9150666020136072118318) (lf 972886383780216892) (lf 101716168335497)) (node (lf 120410953375891) (lf 118760074985514) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 7453286321284087955464) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429028706310520840) (lf 12215148598) (lf 91264834207782) (lf 82209907429028706310520840)) (node (lf 7852204083) (lf 630578720997998600) (lf 990907372917112912) (lf 7852204083)) (node (lf 136903762043093) (lf 101161445752888) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980598971) (lf 882782497342259212) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 8855364976076177129488) (lf 101162049536048) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 909832137485139980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 111057050402890) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 882786895388770324) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 909808495569223700) (lf 7158066364012550996100)) (node (lf 303139) (lf 927827291588378652) (lf 1098997068280528946) (lf 303139)) (node (lf 15906611341) (lf 6375997476) (lf 15906611341) (lf 15906611341)) (node (lf 16175177957) (lf 6567707497755597504520) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 101162049536036) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 138552290541646) (lf 9003002003250161090620) (lf 129205167055019)) (node (lf 51132995510293) (lf 108864469516336) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 7231970428395444469768) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 16912769148) (lf 891803992664358950) (lf 5570453523)) (node (lf 7852040213) (lf 846751503112175624) (lf 990907373722501202) (lf 7852040213)) (node (lf 138003542139083) (lf 103361073111100) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 891789696731316236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 756690501989793816) (lf 1098986069003108400) (lf 51129237069845)) (node (lf 1564855) (lf 1098955282677751820) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 122609640030288) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 9002758786880050085908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3260753) (lf 990873288862040084) (lf 13221601413)) (node (lf 127005338443943) (lf 116559507521576) (lf 882806689014251576) (lf 127005338443943)) (node (lf 999912930287337614) (lf 129757338239012) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 846751500763168776) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246853) (lf 3359103) (lf 1098986069003108388) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 16643981408) (lf 945863680867319876) (lf 91277957943849737030778894)) (node (lf 134705007239381) (lf 129757338239024) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 8117459179931387346952) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 79171279847440) (lf 7453331375972059414570) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 118760074706952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 122610043617348) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 972878683977482252) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914654638229) (lf 1116988373152940056) (lf 134148203872304) (lf 103914654638229)) (node (lf 1630279) (lf 1004410478975811604) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 134155384815696) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 990873288056373268) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3178845) (lf 93465468026916) (lf 13745036271623)) (node (lf 26940786663433) (lf 1080956277062631464) (lf 9002956965054864048184) (lf 26940786663433)) (node (lf 50033618231379) (lf 91265841102886) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 801715503818473480) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706443) (lf 138546786885656) (lf 115455700910116) (lf 13892706443)) (node (lf 1466419) (lf 981901273442500692) (lf 1062958370958999622) (lf 1466419)) (node (lf 65426781003847) (lf 118760075051058) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 990866691792273416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 95667175669776) (lf 828760191729549360) (lf 14429642899)) (node (lf 1531963) (lf 122604942032908) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 108858027147334) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974959) (lf 945832893065330700) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 116554675683352) (lf 972878686527619122) (lf 221207)) (node (lf 5436399625) (lf 1004423673115541524) (lf 5436399625) (lf 5436399625)) (node (lf 8121032745) (lf 14496366687) (lf 8121032745) (lf 8121032745)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 8117450179329202356244) (lf 1204357)) (node (lf 1564815) (lf 100066027552796) (lf 909824988243640370) (lf 1564815)) (node (lf 14698504331) (lf 105015977410596) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 1099008059235991647) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 3228009) (lf 118759201587236) (lf 5033517067)) (node (lf 101166412513416) (lf 12214599734) (lf 8117477222917199183932) (lf 101166412513416)) (node (lf 8043744303020015894674) (lf 93465468461098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 801715507442368520) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 102265520914490) (lf 1098969576328527910) (lf 79724190736521)) (node (lf 3422855189) (lf 1004384089891045384) (lf 14496366672) (lf 3422855189)) (node (lf 136354006221012) (lf 105015709335608) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846250171) (lf 990868890009763852) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 954842292282884112) (lf 103359462211632) (lf 6107389979)) (node (lf 8389107771) (lf 122604942393356) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 118760812568650) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 945837291111481364) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 990873288056635412) (lf 2483101701)) (node (lf 1368227) (lf 9298113862040845713436) (lf 1098976173398753330) (lf 1368227)) (node (lf 129757137682572) (lf 122609640030244) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484325) (lf 7305577260705321746440) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094371930116) (lf 3252619) (lf 103359462211620) (lf 1206980094371930116)) (node (lf 15906201741) (lf 131955623329876) (lf 8117459212916736180292) (lf 15906201741)) (node (lf 12544308438262509764628) (lf 12818448432) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1117027414004498644) (lf 846751503716155400) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161191059) (lf 116559172075604) (lf 9002956955159259398182) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1004410478170505224) (lf 1062970472834891868) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 891820491177246788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 118756651433996) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 954848888546885656) (lf 118760543928368) (lf 51131384569877)) (node (lf 614467) (lf 860278798225293332) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 120959097602128) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 7453250299084138692628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 1098959680724336660) (lf 4764803079)) (node (lf 127005875364007) (lf 131952670539816) (lf 972886383511781432) (lf 127005875364007)) (node (lf 6510223439) (lf 860280998456541222) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 945830694041714696) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 878287698908119056) (lf 108858631045156) (lf 1171471)) (node (lf 855780147877691534) (lf 138555109113976) (lf 1062968272469459012) (lf 855780147877691534)) (node (lf 134704738771093) (lf 860288695843356722) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 945830694042075144) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 85771570872336) (lf 882798990822244394) (lf 116558702747794)) (node (lf 3825655833) (lf 1004423672310235144) (lf 3825655833) (lf 3825655833)) (node (lf 12839492374438441861148) (lf 107764958167108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131196) (lf 846753701128798220) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572181645) (lf 14227767320) (lf 120960775323696) (lf 121506572181645)) (node (lf 127008023109831) (lf 1004413777510744084) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 990907379560972370) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 6789203541226405904404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751602697) (lf 3293533) (lf 103358119936036) (lf 2751602697)) (node (lf 57727112241161) (lf 100067235512366) (lf 1098997068683182136) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 105014501376038) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17181843694) (lf 891787497708060680) (lf 17181843694) (lf 17181843694))) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 14496366628) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 9150666041026793046100) (lf 990900776652734534) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 1004423675128807474) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284664) (lf 666609713080860684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 102264245534736) (lf 118759201587248) (lf 963870385950048390)) (node (lf 103916399648939) (lf 105012756086796) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 118760544133190) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 1062926485121794060) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 1080981565829988376) (lf 7231970451485188653106) (lf 188431)) (node (lf 7046995977) (lf 1062954525352886292) (lf 7046995977) (lf 7046995977)) (node (lf 8255283307) (lf 129757339123820) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 972878684514353172) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 7453376399873705295892) (lf 1204359)) (node (lf 2214830105) (lf 117658213859356) (lf 990889780731052082) (lf 2214830105)) (node (lf 15906463941) (lf 122608700391460) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868452) (lf 6936606350433440595976) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624254603) (lf 3195245) (lf 1098976173398310948) (lf 13624254603)) (node (lf 10994520702000933650442) (lf 981884780768084022) (lf 990895278289190972) (lf 10994520702000933650442)) (node (lf 1744981) (lf 122607492284464) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 7231952413996934955016) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724123619464) (lf 14631067738) (lf 972878685722312742) (lf 79724123619464)) (node (lf 4094107669) (lf 1004393985495842824) (lf 1062970465587003472) (lf 4094107669)) (node (lf 51133398278219) (lf 1099000916973879352) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 747674507178983436) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698127515) (lf 8855401004873196158992) (lf 1098981670956531760) (lf 14698127515)) (node (lf 16980091067) (lf 118756651819020) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 111057654505546) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 1062930883167944724) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 972892978165727252) (lf 4630618117)) (node (lf 1368103) (lf 9298140883638609985564) (lf 972880885953560632) (lf 1368103)) (node (lf 44535523139655) (lf 120959097602084) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 8117233999950018412552) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3506553) (lf 1098981670956531748) (lf 10537246859)) (node (lf 15839084684) (lf 131955757547606) (lf 8117477227315245695044) (lf 15839084684)) (node (lf 119311307530389) (lf 14497079344) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 882780299124572168) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 119857706958938) (lf 118758664699946) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 909832137216704520) (lf 1062970465587101788) (lf 135802102669491)) (node (lf 53332555817045) (lf 909834883244310596) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 1098955282677366796) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 1134992876326060056) (lf 1098987168514752560) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 860285395295158292) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 6980100176) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 801722100888240148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 882796790993436708) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 8855364989270316662824) (lf 909828286778523704) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 860288695038050342) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 1098953083654012936) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301739535) (lf 89619862126608) (lf 1098989367538040868) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 981897974907617358) (lf 9003002007648207601732) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 882810542271004722) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515448) (lf 1062924286098538504) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 702640713149677584) (lf 972888581595545642) (lf 1237015)) (node (lf 3825541145) (lf 1062924286098661384) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 1062957271447494724) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872510601273245884) (lf 7453367388276404027404) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117288054694580748428) (lf 16107044888) (lf 120953259130928) (lf 8117288054694580748428)) (node (lf 963883583311200390) (lf 945860935041040404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 122609640210514) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 801722102901522452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 5369102372) (lf 92918464454789)) (node (lf 31338833158153) (lf 113261375242286) (lf 1098979471933636664) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 860288695306485802) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 990866690986606600) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 1135014318951071772) (lf 1062970465587003428) (lf 26939175854089)) (node (lf 837769598262853778) (lf 1080983764853325914) (lf 945866977925791818) (lf 837769598262853778)) (node (lf 119311441649815) (lf 1098983324385181746) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410180837560) (lf 7231790286609372577804) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84626873552489231146975240) (lf 117657408552976) (lf 1098976173398310960) (lf 84626873552489231146975240)) (node (lf 138001394393259) (lf 1004403881369075724) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 108864469794886) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 1098997065730392076) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 131948912312344) (lf 846774593460338738) (lf 1319067)) (node (lf 1477237857751449608) (lf 1098959680724262932) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040960235) (lf 120953259155548) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 9002839851673342902292) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p36478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f424c541d877e183c2da438d875a0e32407c827101d506e09b849aa82b5044a0a54198092055400f8080a82f15f428a541580be097aa09c57b0afa1252a08c5e30bbe1e52a07c2e5151550361e081370931502e387838ca81350247cb84a11f35502625784a921d9501e1e084988f7f21ec3df54058092021aa01c34f02e2021a166c0dd05990e3e1d6838ea80306740f153ff8f321a6c39753fd84564fee064812085bb0ec416e429f8466024414f53f985b24fde32a86510b694fd6119809105454fce9f992d507e24ad29f9c3f707d64bd29f8c7810eee1bf29f7c79b0e5d4fb61d686850d120e429bcc3b70bfa4de49f453eb807e4f929f4c233012e0a8a9f3c6b50d0e138a9f2c5c307894f8e2e185fb076608cc048803f05464eb41e2483190f620c23e7c87b0f9d492e2e6874f0d653bc63a88811899e1ad23e8c8270fa1202e7728ef1094e3b123e5c5a30b4a1c6a380c5e524951b0e0a581be82d311a411487a30ae6190c1d580dd06de21f444188d1115e1f9c40888cf0f9622b49f082cd0222044c334866b053a176402a8091006617ec2dc82a3101a202c43d88b70f76223440080110b2e09240b486c303fa1dd40c58701071d4f8632183ab05ca037416553df81d204829eec5730f4611a42c448598b8221629edd2770f4a1e529ecc3bd0afe15f41f24125812e0a8208fc1250406047a9ebc2e312dd4f56075811ca5cb4f542e485c525c94f5686685c1219d4f4e13d826f20bd443683c826922194f4609e849c866f0ea419b53cf8676492a9e5c02f26d60bec1a653c391a220429d5c205042e04720dec5730b1206f49d2c87f26d323243ef52778e161c242da5271a0fe443c1348e78a4bb181c32c425d846e0972925c23726d148fe32182e30cd511462bf80f508a1447e074811e910b221c44248a18e0e065c1b947b58af60eb438c879483cf1a4c09e830283cb07940ff81e68f5f165c88f861c8dff193433a4617a4e61ebc75290ab05064f2c925925d0b6e1bfc2e792750bf208f43fa87b5114248fc9d28616a47f1ebc75290ab05064f2c2db86ff0b9e49d411e87f50f6a1f0c925925d247e49dc39192712786024c9d580b0a78f01340ea81528dff1ebc9e38ea48df71bfc3bc86faa79700dc855524b8f5e3a9491f92770b6e4f2c92585cf215649d4141841d24e2498c391865d047a186c9e6d3b70fe94f2e3d783f71d494f2643188d10fa54f1e1fb924aa76b0a0c11e53a98e4618729d3c033020602c23d7c7af24ea173c9d7480784fa08f23d7d0ab0c264ed491f85d3100e1eba8f7c597223f2274460888a900f17e49d347af8c2648fc2e993b524ee497404f8f4f007a4ea440387af0fe2447c18c91eea7534ed492e80a9229617ec309923f0ba608bc04682a306de4ea29e2c65f0c314f0e2158f4ea78303e404153bf8cba4ef62fc8618a76b42ac91f9277276a01241978ff6a76b42ac9da923f24ee16842cf802f065e0c647fb813523dd4eee30e93b9905a4ede45b88a0a76b018492b83ed24c54ece0d58154a75b4eb4403523f8ba248fc92553afa75e492a91fc3f324c5447e93985b70b42167c2ce85991a263454197823d1fee098c141826b0656014409a8ea5223e0c14181923f00be0d1412e8379005e03b410d81cf02a54ec636b817506994ebe93183f324e520ee41d93ad918220aa9d5c10123154ea62ce8027004a174493b90ab06320c148f753a78b9e49d493985b70b3202341db92630cba4e9c30c880908114e9e014801d087a10fc1f09256a74b197c8c553a3803a005404153a1907623043f8539f8b8e010c25983c4a73b1a4438c8304a7371b5c0ba8508a733088c0fe85870fce234443e5397907623043e05395836a02da9c9c1670d7e4e460c386e3271f1f6c44388bea71b135c045461f8c9619d20aec20304020b743c4834e82af1c3429b408b82ba005c0ab40898116004c044461b8c3e163c30d4679a712054a339c6730ef619e29c5c5f90c394e2609981310435114632b8450a70f0ec416d475f8afe195c22a475d8eba1ddc3af536184764d829bec00700024df29c2c57f08a14e0e460883aa70310b4874537f9182201a44ac005000217ec15048598e4a18723dcc7b910b11ec63d88894a6fb17e4204537b907e22dc42b537988121ef440648438c3a202641d88c111390b5e1d882d68f7b1ef442147ff8ffe230c404537789aa4dd23fec8c10ff94dd61dd83cca6e704dc25f815aa6e3220c9b7c8af0f954db60b78173005d4dae0b8816d005d4da6035825ea6cf15ec2078450a6cb04d418146bb80fa01fc01746b58d76167435a4a9b95360d8c1ac89d095372a6c1ab89e0a6c7198c330927ca6c304d43448302a6bf080410481e2a6bb08dc01185a704c14d6e101820b03c54d6625684a124dd4d5e1f483f71d994d5619d836a847b08bc11e534b846e169417c8260a3eb47d49a59355217e0c2c90051f5a3ea0c84184831d213d4d369a68321063a422a9aac30f064a423a9a9c92911b60b944865351a0ee0c648b8534ba3ea4d2a9a7c135005e16c418251f5a3ea0c54195908ca3eb42cc18891f4a69b41d41959192a69742848f5831924854d269a486610cba466a9a4d19d0cc64ac29a3c06300ce086a9a2c04d02b538669a28e19006600dc77b4e19a68a38a401e8e18a68b00d401d80411c35) (ReplayFast.packedGroup 6 0x52fe3bc87810eb552f63e388a6a9771b3c3ca54b98c8a110aa5bc68d0f2952d63d887f2a967184c16154b1807e02d2160c0d5058152be0308082a95b153c3ce8588a95718d4161523f910622b49b7887d27860b9c06e8643247e0b3413b8112a9530a9415e416985ca05a2a53c5d126e9529641b8882a947219427b54a180ea044aa4fc19f28d1514ea298668a93b232ca4dc8850b0552661148075292f162ca1e8186a92b03440a881de8f931f5c3e454938ff620caa38c07528e20452062c07f018a047aa48d36b069d523e0718444a91b11a42c5548b8e3214eaa44c2b9023d521e362948582d613daa41c6350ce5515e3209456a9031c4c0d082fd072151fe07488cd854a4e1a3f4d3690fd11f963f288cca8fb065c3838374a8f7065c293547985620afaa3bc29d057d51d607493fca8e7017c12e5471a6de220c2c5546fa82a1622a2ad455030151b6309843aa8d706442a487030a4d51a62078538a8cf4f3430e5461819608aca305465882602aaa31c40f08a14fee07593fa8ecb06a438c85388cdb051c0df46678cda1d94333546181d60482a2fc0e9270d517631b86af0ea9516e9d281c0a8b318c430f545781be110aa2ad3690fa9514ea23858aa8a30f441ff544fa6f20212a26c1910e06512e2378524a8931624a23c8851161511632b93868f9b044c3e6866aa8871ee441754158e62500e454887ea7f34f749f2d37102254f5e13b9086a7a7032c0ef53cb90621fb23f7c80f0fdd4ea60b38182a733223c43e539589a2022a9bcc05b00ba086a459c1fd11211f363e688b2a69f192c229510d81be044a46ac64b0ced234e2538fc491a3193416c48cf827a1a4c1824169875a05a2464c3af2795231e2b9939885b708dc16d48c3875e500a460c3b127f122f611b9414837b088c0de48b7a7a644322c3c7a10b0d22d601d9394915f17049d4488784764d3a43dc09726f10b361d582cc90db0b9c9eb482987664f92092c5fd02490576102815c900f16fc40342cb87560b2a151c23305450a8611982a0881b0edc20645898ae6162219cc3a9067109261188248848f08c41234409876e1022167c3ab059d0f161d983c488f70ee423d4477877211da23fc3b908fd11e61dc84788a4f15d429344438af2110a3f5c8290fd5208641488208f9b20a43e641fd910e07f23f1c8870fc520e6443886c904f221c41c47db910e1f6a40bc827102d1fee41387fa8f8f209c3e3401190f6004243bc87b10ed214643d88508f8b21ec3e2485b90f6216a456c8af1159212e457884a906f22bc41b4805915e2012430c8bd10c1219645e8864906b22f441a48a99192231a435c8c910d5217e464885e9033232440c488f91a2223a3ddc8d10f7521a6468886890c72344431484791a2211a411c8d11045206e468881a912722a445a4875915221d2439c8b710e520fe45b883e902b22dc40a47c3916e1f0a426c8c31099204e46188129117230444547ad91821eb2429c8c110a51dd646a87749123234c3ba488f919e1dd22cbc88f0b2d223644685969117222c2cb47ef9126165a3f6c8910b2d07f63f681fc8fd71fbc0fe47e78fd607f23ddc7e703f900463dd80108f6f1edc00847b38f6600423d6c7ad00211f7e11185730b1221fc46487df031e06fc46387050e5e21f4468882306360dca1b8c3a706e10dce1d3837286eb0e9c1ba45258aea149227ac57709e913ce2bb84f289ef15dc27b44458af21112203c3b7080d102e1db840a880b0edc202447d877211f2a20c5730b0d160e2b985828b0b15cc2c243cd87760f320abc57b02ad507611c941ca8170eb4a05541b8782506a9e7c5e5279d4f7611493dca7d317f49f453d18d264f429cfc3b3273d4e7611d939c91430e9c45042d987620b6216fc3b105bd11562bf84548a6715ec299441b877e106a9b2c23b26c9113e2bf844e889b15fc22644538afe114a1a5c3af06950d3e1d7834e86a30ebc1a84495878212521c8c3ad07210e2e1d6838a87130eb41c4425f846e097a130c23704c10bfe11d82fe860708ec181449d8782127224bc3c1092d096e11b825a87c70ef41f1450d8afa1432285c57d0a1514262be850886930ebc1a4434d875e0d32183c23b060d0c0611d8300860b08ec18242b184720ac21f2c3bd07c90f861de83e087bb0ef41ee43df877a0f7a24dc3c1093514162be85048a0f15f4283453b8af614ea29bc57b0a6d14d62bd85348a7315ec29c5437877a50daa09c3c128254e6e2be939a83cf08ec0f353b1875e4ec2a1fc183287b22043ebc8bd0fad0b6e12d825f0bbe0b6aa1dc13702b5020616b80f101d202023f4c7e903f950e62d286b290cf221c433481d917a2072896c19d03b93eae7d5912c8c57178c37b46218c4218ac2da543780d617941f2543581e203b401751999f9e46640d98f38a24f449c25584a72029449e81f84b3259512661e084989f5750d47d584b3224d50d625584a71f5150ce25592cca86312cc25592cea85f039410d542d8f421534a11942b844622240df87e590521f92a04d409218a3e3c25290c88b1715cc2c543cd80960f32a14d2d5209212bc99a54278c92191c2da5425910222ee45e88baa84715cc111854d0b0d508655b8abf08de2b1a998d05325be12a499851378ef21e043aa44998d261262896cfaf226e12a4896541fa35e3f5425491d48933)) (q (ReplayFast.packedGroup 6 0xc2c18c8cd716262ccca6e8b6299af30845b8877f075e1e341d8805f2bc609846828cd71a3a16642d2959d09be1bf435b4dc387da370a6bfc4bd0df92d665b88b592bc6345c610830b2bf12d666bf8b589b7b300c11e4d7f96e257246bf83ef1b79581e654842d199530866228b712b9230841f68c2cac03017ca934b458f824e0c2044b3f842e1e442298b39164a2d1459f8663021210fc4c755d185ca272266bd5e12ba22f0c18b8cd6aba30c8cb004b138082574458954078d0e501ab02c4e526e9580e26f8158abfb0eb41d895fcac030c2caf08bbeabff02440498c812bae34f2afec2c3057657ee30282b08fdf17f43f793e8abf3578467c55f783b20552afac7b10be157ce0b395532be34e3c0c155ef85ca2a02af6c529092957ae26b86fcabd316ac35955e78d0e04dc2659406abcb004c00f8158abc70a3cac555e1875a0ebc1d895df86020bfc2d2801f04c135861d683af1ac2317c66f55dd813a0ac2aedc091016157662d18260abaf0eb41d895d58c1e02a415855d38bfa1022ae8c037006a2ecaae7c43f1b6e147c6d555cd9b6e06d45ec55cb8202040c65b485b90b61fe2ae4c3af0762571e2f2806b04c1566e049959aab8b197430c55c389f2570603083e2ab7f025c2fe840aab7b024c05a55bb89f2144aad9c8310789566e3fc87c50169563634386b098f70eb41d78c77827a1a4c1834c03ab2202c25b8cb711805318e2dc93c498bf1a241804c5b812202d262bc1d701152ede012815896e35634131959b18b60c5c1888319176e318c63d8c5f18ee16fc63581d516e200f411e8c572b231f0c3fa4c6b875a56440454c57875a0ec40d581d516e202d404680910126315c635860f0561317eacd8c5b061656cc62f55b980a25372adbc3af2b6b1bc41b555b3875e0daaad8c0492b4156be0eb9344ab5b1d3435a55ab8d0e1d3435c55a78fe61ec43fa93b70b7e197cad355a98db20daaad3c6190b2217c2ad2c4f92819568e26595a1826e0562acfc5d109a60f32acec04909ae529aa6ec5d129b9566e1d683af060254643448bb7065e31eaaccc71d03560e92acbc05126e956562e883ccab271a1ca0d558f875e0da2ac6cc032b1a316c1d7830b2b1d564635583a4ab1f0da462f558d875a0ebc18095190d122edc63d832f1805562e1d783b100be096aac4c3a70e0a223aa8fc2030416547aac2c5a507c25612ac3c239046e0b62ac2c4910a19560e3d48670a96f1a44a5b55819fe649ac19790a6907300bca1a8838aaff1a9c35793f6aafb4e1c16e82a9049e16d2a5cc0e3297120862a087030f3a088ca56839b1041549611480df2a4a162aabdc0cb0456078aabcc1a90e3214daa01c79d280555de113807508ca530aabac0e501ce00baab9c18f2ae31c141b9556f8daa0d42ab6c79d0a8216220d6c22110fa220c3dd936f035a0432a6ac22908be535219cc6c502d60ce2ab5c54f038155a60b386bf09e9559e8dd83eb235555962a78a66aac709fc8435561aac2558c857827b231d558e144828320e955867388ea904fa3932aafc881110622ec45686e30ede1992aaec5490a8e2bd2518c46308ae28c2aadc4631609516e11181910a86516ca20555982ea14324dfc541137d555e381946eaaab089c0c355538d7e1b7aaa8c5ed07fd553e0258086aa9b01240aa554b802a007404355498f42525e1139496aa8f0eb40ce821aaa8b067c20a8538aa871ddc33b54c780ea531aa62d34b298955062b49495033200baa9fc65701ea114aa9ec19b28cb03bca32550d82d65432a9dc1cf271154e6a8c91f4a8f71c1ca3d499188ca115c4c85537874618f406a82c28fcf1a2435b47e18322151c36147dd81e2095416e47c98442051403a87c9031105fe240850881ff063c1d3822101fe06ec07d81010fce1f5c0bf40ff8fc21f743eb87bb01fe05faa9ac5cd0d6554ce02a8248aa23195ca88553180ea061aa97c145043e06faa96c7db103d54ae18c8e84aa530c149ce86930a6d549e0248082aa4b110c425c84b1105548e06a839d280154862b480d5033306640a781deaa3f03540ee551d85e22282a8dc54b044e500aa8cc13505fd545e0ba850aa8075104410d4030e5d1dd64108774a8df1e74a375515a86a0b7220bc41709021e0429b551387820efc29a551181ea0b72a87c18703ee044aa86c6c5066d105e24085350a12105c9b654e582ca1194a72550b8092020ca84c01f02a5541e0788082aa0b103ca8055038d3e052c82954a3a9462122459c16b0d8a22caa80c7770ef653fe29c94fd84164e12a7dc7e5038153e63f18824a9ef1f5c3f354f584ba0d3aa79c7e50e5d1f7e2a787de90730a9c9c3452786ea20e429354f1874e208c3dd837302be0bbc1a6483990722092a77c20b0a7153b605682bea9d7179403583e2a9d30a94a22c0f52889539e3e38832901b0a8c02a8011101953961ab9498a9c701249bc802ea9c3500ca2054df8416048aa34c70d28d1530611181472982508aa6ec4df26e9536e09a8158a9b3166c2d586b6a99f0aaca6754d790ca2202733cedd1caa09ac733486b90d621faa6ac0df0221534e3d386330dfd5346431887d0b15533e17b802ea99b06640cd86baa99706640cd802ea993033416154c782ca061aa62c34506051f362f680770f991f263e4811283c306640a781e0a987162ca60d43d0311) (q (ReplayFast.packedGroup 6 0x1e143be95f90eb1582e00983deabf734c45fa8329189127b6afd8e152bc234624dcc9b913da27e42a789fc93db150c2a48a00936f27b44f78543136d582628c8df0abf73464afd8c49063a0c8c1858d3117ea33f43448135073a0c12afdcc491a320c8c5fa95f9a71a37c2af1c6f70a3157861928c48abaf15f42898df0a88f511c33547b38f861eca4fbc78f0efa19da4fac6350ce127963c7877d0cee15fc2be89e513ea27dc22e8dc0ab9f37c45a983f91b692c465888ba8ab9b017c04355cb86760da2ad5c57d0af656aaad9c687282556ae09b8496ab3b0f049e855498afa2e3636c851896e72e34a1b8b72aa6701841ef4b118afa15fc1f48b8d07ee0f7c0308b108e671e7439954b58e3206a41c74c8b8bf2170c64549bf846e0a4a2c3c5730a961a642c394250dbd26e64dc89bf13754d7626383cc9c970cec9a583029c4301641234dc3821202c26dbcdb706320c6c7144db79c5e0cbc72548778b2a11f22c0c12b036a147c62d847d10a61f022adc4ab0cfa04ac0da88af113a229445188530f9e21dc449847b029a059c2e084ab0cfa04ac0da8723115e05342ad86a10b020c9caa445818e4606d42e084ab0cfa04ac44e88a51146214c3e787c510ee224c23d814d116a156c3508327020e16049c94dab86ee0cec17f4d8d8bfa02442058845101e1f1c3fd82a101620b8411e4d858e1a14ca6b6c5a504bd359ea5a823c9ac30a248454d43812602c269bc6f30f29349e0cf853a9a3b146c36585129a0b0ddc1824409812617e42044cf58bf64fd2674c33b04bd33962ec953299b70cec1814cd78dae5562421c0930bf2210c2044bfd807a00dc7104beb875e098c1b44bcba8860f125e3c26504792efe1d681d919ad2dee02285cb07892da619a8b3916d2337c18b8bca96d32f1c19a8b39177e2dec18b8b6897871bc47784bbf99ca2f0c5df84af096633d466d8cfe9787339418b8bc317d60c6466d8bfc978712b45fe8be52b6e0c2c5e14ce58b96011467283c510661fec6744c17825e305a674c5cb008a2c4c11e826b17e1339618b85cb008a2c4c1e288330ff608f41358cf899b70eb40ed8cd78ea20e9260bc68108f92f1e19a8b39182e336c18b8bc698d71d34628c5cd0d7130fe04682b0982f0cd459c8c1698672ce4610c31119bd305e1888329177d303e2fd861c97671734ad54b6d8de21ad219acb39066a2db46098c0f182e0c5466b4b6d9672306c607833518262db461083ad18d62ecc61980d5074930ce0218b6d18a230fc4188c3298d70ae41d683af03aa0e946728c6b06d533963c3877f0eaa4e543bf83af0f1a1bd41b54c518636314261fc8a5075a0ae41598c4b180e170c2fd80d5074a1c7430e4c338e9e20a46254c2199ca30cc24f83ad184230fc0ed83a50ea231442598bb3026e4d12672c4a719af30e4adb8c50984312bc5d98c39009a07549b94b638a3e11f219acc0f16da2c4c19a83af07620c2460b82b3180e302c1638a7696732ce45b18b6d18360eb41d783b105fe54641808025176616ac34482b118a2301c66b8ce5074a076c15c8c21187e1c8c6254ce598a2306c5d9871d18430ae462585fb1842229430e4cd798a22ecc1968c16995f1ff41234bdf905e4e7a5b1cb3916c6171c60d4b6396720eb41d78c5f18a12ce61778b390b9617246b04b3996722e2c5b18bdf065e2e4c7084ca58bf61862645c3c518f74ee430c4bdf98f62f7c5c98bfd094e2eec0228b1304ca2d62643c4a707893086418939e96b32d6411e4b93875a0ebc62f4b8f804a0bfa5c5c3ad075e54625b1c3ad075e546459c8b6307e62f625b8c4a907892d8e59c804518f60eb41d7832f06021a246f184a916b2201c6684b59ab661fe259cc2ef075a0ebca8c8d61065e2f2a590c0930a3e102a589cb1316e2572459095e119c92cce9e6861896432d641f68b71162657846744b1398422d642df822f16262ccc590804f084210ac59c83b50bae2e2c11e87f10fea4edc5b183ed1b1a36dc2fc938b11161c8c3408dcb1b561744263937496c72d6459c8b33164210b46e14b3996662c84210842d162630845ac85bf16e257246c28d6d1ace19742fc8619114e1fec11e82630506562c59c4b21962630845ac85bf16e257245908b8b047a2d8c3fa8caf276e318c2fd85f9190e575c6b34b8b96b230845b8826304fa0a0c6824b6396b22c845898c210b7e08f43fa93b707da32dc63185fb0bf2322caeb8d8c967f02d42a4938a96432c845b895c91b0a370c5ac4b2196662d645b895c90f22085c3bf841f08a619dc5908b8b17262e3c5bb8663087e2ab2590c2171666107c2148b1318422d642df8b712b920ebc1d8935d046e0834590958b00be012c1318261047a168c3f887f927061f1459f80ab005e329404895db18b62d8c6b68d8d2b9a17f409b840b2b9e10225b1c09116e257240848caf16c632ca652cb5916e2572464383ed19152cfe599842916260eb41d882b50562023405880b519ae042466281b919492c863c8877f166619dc10b82050242107c5898c2116b216fc5b895c9075a0ec459f82832b9608f43fc87c52bb602c4590808d2bf5335e6db81b91a4d2c865ac8b712b92321c1f88b2096672d645b895c919ae2ccc69b4d05ab162c9266bcb5916e257241f983e91ad92d8e2fe843f08112cce1f68d429627308401b80450062) (ReplayFast.packedGroup 6 0x514a51cc0ad086525661fb8b42901f1744acb44f191de2fa21eac0d1093e0f545f78bd709e22fec40784c7179e16f401f83c510661fec5de88071769203e5f780ad040e083c0ef857b0afe2f8c28f8bb50b7e203c5e481b9145a28ec31a8a3d08ba2f72407c03d056a2ee46c68bbc8f6f147c60b44f18126127c06885b90bf21edc5f184c7179e00fc1e2882b106620b49c187c7276e13c420547b78bf203445909383113a17e42dc93c517790f5626b8deb01a2127c26f84cb09ae0f546498d990bfa1edc6a5851f16422114420880f0f72305c671872506de4fd23dbc5fd0b7a00fc1e2882b10664e0c3fd8b21186e201c65e47258d12156e09a830489e3024c59f43d58996137c24f80d107aa307c6218c37185616f401f83c50a3e024c415883310a61f1c60b8c110d1204d41828377183206e405a43d589ae137c24f80d10b7e00f46a783c510661fec11e827d198506c619d9360823b1a2468240e198b6539c41440d1823a356caeb80d101c215f46f884d717ea14643788d1902f62d741ea806103610f562be811d1ab615fc1ef81b19b060f9c6e0411dabae03442698df081a338543c787850efa15ec0688d5b023a37c42158e012bae12ec6ef8dc1084210b46d08e0f0eaa19bc28f87232ab62c0a08ec0d11ab6385408e8df113e6360c5d4857d040e083c2bd857f0a26133425d84d51c02377c5fa81df036a06c46d0851f145a0f4451c41b18afa144c26a8bf50976377c2668e0100da00ec4e6841f1932383c2fd855a823b03446ad8df111de2d740d88e0117520864103820f0afe13545fa81df036a370408e810312b2115c4af41fd8f721eda0d8c4cd1be1034670a80d1093e13c2068c0d1008a3122068ce15036203420d7d4250dc503460d78bf51c2a0f5433e80d10b8e0f14417889310661f1c3508b0b1c0207f470787251a6207645c641fd97ea38040fe81ab171b4e546f841fd885e108c5d48dc11b42024c0fe80ae961715ec2bf851f0a921c8c6d08e0f084e180c20d8ba9011a02d21eace150afa15ec1ea40d19c2a15f42bd80d107ab377c1e093d119fa37c41ea89ed897e56aa068ce150b8e0f1441788931056214c33e847708fa04ac5fa80d11c022e344f686a10db22c2a5c6c77d0f160d4c37b8b0b9be22b66268941693db38045fa8e1501c21df43c5857b0e3e2bbc268869b0dea2c0238fc167044e1e74096d43f2881034670a85c7078a20ac429867d08fa04ac5fa812d024e0034070847702ce20bc44988330f8e2c2c3be85710f1615ec2bf871f15de2b646f88227282e1b6437b86a106a6153c0c1808b02b21f4c0688cc88e3f038470a85c7078a20bc236867d1056214c23b847d025614f45fa812d024e00340b3887510661f1c1e18b0b0ae213844f6806d009257840a9818503561f4c2ac85550e3e1c9c11394971a621eec0ea8ba901fa02ba4f6cb5d0b8e0f1441588530cfa11f4095812701c211dc0b3882f10ea57845c6871f13d933263dd8ba901be02ba4f6cbf501c215f42bf8cc90aaa06ac1f589ed02a5332611381830fae22041fa858a971b224c2e3857d171a1a8263cc5f910ae1ee441f882f081600044144af180c24f62278c4b3094e13c45fa4497892e504c500c0170b3a4dd24fec6f1282d27ee2e884d32b2d27ce2be857f2a6527b6b058d8293d71324ad549e789760f324f2c57b146e2bc42a18af4939b15ec2bf89cb8152183c20d49538ea215ba478c689060907f60848cc881c303846f895d709a22fd426781fc91df15f428944f1ab56377a1eac31b17e90f4e44986a081c3081c107857b0afe380407089b907aa27ac50083d303be032c4a9845f1b810f4e1ea80e11c0228042bd89fd0a7e27ccb0683d288eb00fc5e543d59c0215ec4ee854113b50f4e70080e11c2a0f4c0fe8bf507aa1c8c7078c49063233f42bd89b913da0e7415a9519067632643c7821918f20b7c278854108ea2732278c57b139611d61638cc887ab07f45fa8e010af603844dc83d303aa2ea470a81ab13ca15fc4fe88ef11e227ac500853f13e6053c6248319007a33f4b0a8ddf08ea147c6d084f1060a16942d5841b011a007405493d91932360c62d83d50f6513c670080e10af626e41ce83d39c2a34c41958c4883fb38540d8c32f1891038662495f9074603820d7c57d0db25822070d60f17ea03841978e1481c3583c5fa8041045e57e44f683531c02279458585710af615fc34b874f1c1e0c5c2e28cfd2c2a377c1dc812b094a26dc35596191b0613c46f884d31ab60f1441588330fa205340d881af07a627e44f389fb07aa1e8437287ad117e03840fe43d3ac1e2fd418b8cfd2c2a377c70083d32c2526de2bd89b6ac3315fc2be86ab0a320f7c03095ceac2b15f42bd959c87a73804b0a960f17ea0c5c67e95f90e9e383c2e28041045e27b44f2857d0af60efc9e88ddf025611bc23983d31b06585e2be857b0afe0f741ef85a3003a106a1e9c3b90afa15ec2bf83d507a637c4378851509a6356c1e2882b11161eb42f9808d083558562bf89b50a8627a2b09c51f1b41583e4f695f92c1e312404587850efa584c31e8754ac27127c3a786ab09be383c1b68d5b0b8a098cb08c04516b1583e1d195f8abf7014426a8158abf31e143be8207041e34c43ac95fb2bf2078c0268c49062233f409a81592c1b135c6f855f9abf6)))) (q (q (ReplayFast.packedGroup 6 0x309418b8ae0991729bc22b8a5e95c331a45fd84968fdf17542ec85d70fde2c7c5788c6915c2125c6458c5d194e2fec6304c8b8baa17642eb87ef163e2bc45708497193e31846518c8b16ba32b626b8c4895c317642eb87ef163e17546348ae118e30c5c1918c5d18e23182653c30b15c1319e00f830298bb15f42bf8c5c8fdf175c2ec8c490fde0fdc63347ef8bae17642be87ef18c2328c5ae84d30a25322e2eb85d9000a125c5b98ae106160c746738c8b1a49328e1928ae08fdf1fbc2ea8c9b0bae17646518b5d09a61bc42e886b70d12339c18b8ae099470cbc57047ef8fde125a5dcc04b1771327e4f98c6918e30a3c02f8ce898cb3494a1b8c6498bb339ca1b8c5c967b15f42bf8c71286e35d258fc57d0afe2cf4a1b8b1e993715f42bf83dc98c315f42bf8d0b286e31825b9c57d0afe2dca570c57d0afe2b82645c135190f07549a24c598de2316263dcc7b06160c7466e4c7b9a060c4466c4c5989ae505a615c4cb2b552c465888b8897bb0cec1804b4d8af615fc04f841a96870fa46a74b2383b2022a403c5f91115002e4038a44800f2c1c22b8ae8800b00140058b23000d2c9e5ee8d469647107c0688bdd183d2bb626195b2933f1c8c35049998746022a4acc02502b5002e00289cd001653b2403cb050a862c1a005c0d117ba001420f8cad007a0344002857b0afe11c43fc87c5000e180c20f841b17ba02346e18d46800f00144e694ec800b03440058497000a16fc01e8007100e11c44ac899911de37da4ccc0d1045e16fc01e847112b226644cf49598ff220c459184db09ba13444ac48078016125c0028007007a03442df822f196a333c2fc8999100e329c0ec8c7b011526662fc80931646321c24f84db09ba326a403c03d0b7e08f4131828104d60c446518c592b96327a003c8070852034459189f71856001c6a5480781a213742688429007a16fc591895910661fec2388cc288e704d40a94471807a201a002c00b092e2d0c01f8c8b0009001e65680ad0432081c6a381210cc604244cc400581a21e3c3be8671197a00cc5918c4f000a2d344f98d7507da36ba002c0ad0432081c00284db02422c9c6da40058b7200fc0038001000a15f46a08cad18ce17e432f93c5113a4e0c445840b0cfa11cc2388d6509ba2bb2593c03307da19744cc8109164e27cc65849998afa15ec4cc4cbd89a223ba5a1c00b1686313c6158c8b8852307a615cbdd01a12d0e0058497191630ac3098b231685322e005849709a231ec2fc8d9898f7002c24b84db093e03442dc8b231916364c65a8d410772197c63d93ea9917002c24b84d109b6127c0688d4f1916197432f8cba99370edc3f887f910620f146a58d6518ce19f44454c93913a2d269c18408968703442dc878f0efa30c433793bf16922d0c44e9383081210fc4f98c24990f15ec3fc87f50f8a4edc05a861d03561c742b7499f91de36624ccc999134611bc4cf4b49812616e49df94bd274d2d0e2dc857d16862d345a480930bf219749df889d114a4e0c3e284090816350c22f8af308de2bea63ec5bf276931ae2df823c980b07642bd84dd12a52f761fb83e907e635c44f98b4896471314ad54ae18bb2175c51ccc05286e30924f5c68909ba31aa4accd4f1bfa321c6ea400b8016125e0688bdd07da2f4c4f983f9162d0f562be857b0976125a005c3d51472002c4ac8b230fde27ac3be878b0dea15ec2bf8dd50a3e2c0457084571b692c8e0058b2318e70344636d5cf16c327cc6bc8b3187da36d2591c6d909aa505a4accd990fdf1354477400b94720f540688c7313da1fbc1d985bd007e002c4ac8d931b52128433e83c510562c8c445822f18552c8e2be857f0bb2175c63694371ad5256606885bd16460fdc4ac4b23807e1284590883b0789256606889ed12b1002e51c83d518e61fbc06889ed00160fdc4accb4d13e60fa46ba400b94720f5463987ef01a2002c4ac83d5001628e463987ef01a227cc1f48d6a801728e41ea8c730fde00fc06885bd09420f1441588530ffa16542c880ad0efa15f4103820f0f1617f428f87b708fa002c0938b231936340462a83f716ce012428c86f717f6054c63e81e304d609241bb833305fd2c8e2ca83d5147231cc3f784a1007e03442de83c51056214c28f847d024e17f42fc882f112620cc3e38c932a921a8439383f716622c8c15a8b609927024c0248c9299331f4c43184f69927054c642c1ab01691fbe3f78d4098cf15f42bf85d90bae2cde63394371a751fbe6b289ed1a96128c33e80d10b76024c3be878b17ae1bdc6498d3b07e2175c59b8bfb18ce08c402c87ef19c632640fe47ef97f6319c1188049012602b4103820f026a054c0d581e30fde0bfc6428c99807a307a3f7c3b70fdd32161998367011203e460f80af04d61f043fe82488fdf0dbc1bb87ef1909324e4f68d4b012602b42be8207041e15fca1b83dd07be319c2d2801300a6007c0308231166e00cc0fe8ce3060a054c1ce81e283fb0edc3db812f03f931ce1ea8dfd2b9e012461e831919e6585409a84e102b131262be857f18e650dc6bc4bfb80922ee614795cc96bb15f42bf8c7d286e362a51ccb5d177228e25fac06128092f5e2be8518977b27cc6be4bb989aa37aa5d4c051171b173c9ba44f198ea50dc6be43d587aa13c44078a3896bb23bc6f54b3f894223bc6a74b0b8f46) (q (ReplayFast.packedGroup 6 0xc9c7ca565b86c62722934d36324d2197c933560f949a117452a436586ca277a93ed60f24f9596618d8f84acaf438c86a90f6a1b30f1c2e95093a1b23e4418d9092acab0174286565399861462b28c2272aad593e2b18754ac9b01ac12e564b9c8e09c472e5649955a115c56656479b6e397ab22c69d02924132b21ceed267a0fdc96c53579dd64d5c76156419daa3bd41f48ec8ac7f01a427f83e2ac7b0de4182563b94822bcca4c8b06ac6b089c36081650f4258d2b1cc55d09021382b1ac58b11021f5c40e88bb2c6958de992865f264d58d695c818306361b7ab18c65f258d58beb18962eac674c5c32f93189b0740646c19056ac63198c3309054ac5f40ec32f9038ac5b1e6434d86dea0c743dc1389062ac571bc42e9562980be01741a856279e26040472a5625844e162a3ffd0eb061e4252123c7ff048d588e24f808aab4f569c3309622ab4f569c88156238cbe439aa52d4a50b1557e63cf95f8806b00d472856218f4206bab0fc1452c3b50fc2c5561b8292060ab0cc18303de06eab09c2110235583e92883f71d5506be0d7858aac1b1f146a14801899e146a3e1c0b30f862002b05c49f016f1bc428d40b3816e0004059560987ea4a82afcc6c10cca1b8c455c8bb1155578607482d6abaf220c4568664ab8b2b4c1b189deab4f198c87455a585a619620fec09303f9564e0ff820b0235562e11581dcab0b01841f0557d8cae37da674c00d0169319e19d8c6719d155ce96483f71dc155ae1389060aad3052c0de41fd846a07f241cd5871071558e9fb957ca987089ca6155438f06550aa38c22528e123262d888c8a77f17149df499f8b82267a5b8c04316e1161e3cc8586aabb16e4ae2555b84fa569aaabc5412aad549622f9524a98b019ca62551b844655aaa81c79d2a35531e11294c6a9331544a814d2588ca52623efc3970fbd22f6ac588bc9a0b34946824c618a863182aacc03d04792d8e2528b62aa9300fc1e255458b864e2aa8bc5b9277d53762a1955ca92b15a4a4a545d8ace5172a26c54728992ece2618bb29bbf05c46ef4cc38dae330a63ec03718f9339613b8ce4a6bb17449ae4bfd808a2ff2a68c3992ae552d625f95a4a95b1594aa2549f844652b2a34c56328d1514e2b2949ea7d70ecc9f5412584660492a0bc4cb2b254d3e075934ea82707fc1058120a7eb244c497839911e54f661f683f3218143561f690d4a7a3558413c82871cb94f1604885fb05414ed69c4815aa74f01240ac534580925372976c6d72a2d3b2e2b08ecaa5731b0419b4fdd873a0a94a5a4ed18b12212c2224ecb89023af2763c42d023d3af60cf85369317262c232845b15bd262e4d084571315389602580829c2b0c8c1938e5e9c1f01a41ef49a7841208040ef498f803e05bcac2498d931e263422d846715c526364c7898d08b2269a700c6070835263e232846308ae263a6fbc5dd07c137c6032821a9bbf09441a74dc3850a0a2cab14da99b5237066e0810302163cda6e0ce25021239f26d4d1c91b433b640808f709b27364c7f183111f31364e1948313212d363611580e70435360e25684b3209d34666c18d8d1a4a0fc468c4d8d9b06341475f83ed1d8d360e6c68d251b0634626c6cd051d79360e69283f9256535d687383ef21ad346668c92c49a4b0fd46924d7187d20fcc8694d6b9ad60fa41f393249ad74bf41f992f09ab717641234d479a8e0c5c19792249a8f40f418c8fde9a7734ec18c8317205134ee7ee832f242934c66989237065e3f9a698c319062e415a692c3f707d64bb268cc3f907de4ae2682cd051dba0fa47654d0587e60f9c7684cfd962609a41328b2499cf52dc1824ce38afe03ac10d4cc9846e0ef42f29276998755640ba84bd0a1515662ac8cbd90e6215a65ac54d208d32c6658814b028a275a658c9b302922872198c2f1066132b681b90e5065e4c82653c64f0b69328e3c19384993f037c2308641088931c63bd87830ea931a63d286f498cb063c1ca87a10446150ca20888110fa21fc45d882326d21b94450831b037d31860c88c4898bb088c0df4c4984460702598c7a1044e5344ab44a39865e0c6c60841b194722cc40d84b6382562d8a615c68709392f5e02f808296e71a2466d4b4d8d121aca51cca391642351c1f681b0966f565c24b4b2189a623ba431d55310c622e258fc88b0be62d32570cae118220ca466e4ae1862e0c4c60c48778a3e21dc5904a3987d206c216dc4a51ba906c60d8857d0afe28e20d8cae105b62d740d88b1f07ee312459b84d5065e125a16dcbd7000a125c5b98c4909ae316416d8c6097af0c8c6308c490de22f5a59bc57d0afe2cda16dc04d063a0c2c16d8c5d167b0754578c13502b52b864778c4894d70f7c009937485b715f42bf8c64836327cc6b889f305b634946348af1184a06c43c9c329092d06c6188831d18ba06c463042db93e632c4331877d0f1e19dc6348af115c2168c2bd8c2504fa0b6c002849716e630ac6028b4d167a35f46b5851f14d6094c147936118c20c2c62e42db93e631a4612805f15c216943c98219062e0c8c62e8c6106760a3c180837705b52bc64f98c2516ba0cbc6348ae10b4a125c18c832518ba318419d936495c32bc46128ae118ba327c6308af118d231c4192831d000a125c5ae8d2516e604d40ea8cad26892b865788ae118c20c2c6124ae195e2) (ReplayFast.packedGroup 6 0x3ba6979933507e23ba2bb0cddf11915d7e496836311d55d76496869b12615c9e1009726ae7b5cf44f0575b857e0b0c1ce82b0aeb3277410f8a22aeaf08e415f5743ae862b32baac0cd023d52662cd86588b5b2ad456894991445169e2d385acae8b1e443c1878f0ef65d12ba9cac32e32287a04dc09b0132086aba8c013002a03daba7c13b06f20bfaba6c06507c15d2e2f78a56990f04dc643574985e25432ba3c9892b1225daba2d41104c15d0e56a971914495d0622b8918ae7f1504542573d93c65c644d9573b829626eaa6fc1ff29bd5ce60ba96f506a15cde115941303bd5c961df83bb08655c062ae8532adff0804b9255f1828a087c3cc869b2be14ffe34d87a127fd231e2a18191118d54b62ae95789033059c35f83632dfd1a6634c95f08663206419841bf8a7a06faa1fc145144d50b6a1f81ef285915862b09700a85b051ca1643fb88b6089403a83fa90931d3c35c4339aa5a0ce2279c083009610d21fdc3d102ce523c42487d7106a21940c083fb095213cab9ac45707a25cd42c556d98a9a051c112807508ca1614b83887f03de5b62b9ac84b291d5cce01083e082d7038c22b816aad9b04d4ad756a9ad9a5aa2b98c48d0d295cbe2d285ab0cb157c60b286c12be15cb625b83f70dc15cae318843082e30d341a5817104b904b63ce812cae531e740a2854f27495c9e10881228333032c2b4811f0242504c0cc81df009255d2b92c21102415c5e3c1878905f25c5c1a857238f06120466b85330bba103c92e572189061422b8fc15f0a195c760a29576ae370404a7047e58aa21f92b8cc79904465c322d6c5ad0cb11b0e0c783950d8504b611381490a9604b2a1ed43d28815c5e1048390ae2b1a9c3aa5713890e103c2995711809a054ab87c23704760d2aa12d4250dc15c361cd970ca74b087ca20888110fe1f5c9b493a503055c362a7869b27ff4ffca20570b8c265a6a36fc7a30d32152c36f86e10ed2197c39557098bd61b82653c653194d1b7e3cc86990dbd5c1e2a681470b0a5c16a1e8180adfb05d4b7e8cd6ae07412c32f9048ae03121c75e56ff82921a74af856fd8d260d42b0fc165044e0d5cb0f56fb84960d9cb4556f984960a52b7bc3c1077a1412b7ac23b07821a4c2da5093a12636dab79c047010d5bc619690faaddf0c6c84b543f844e051ca1f9422addb49cc13e90aaadd7435c1f590caadcb0524b7256e984f643dab73c69309cd44e611c82372bc1418e89c9062adcb1a740c4513984fa099489c46e58d0e1ada370c6e50ec61b82b71c7510d694f469e882852ac15b8607b821aa7ff220443f88bb11521b7c3b493fead5f142cb578504866f54b419b56dfa62e4b041f492e8adbb14ec104850cadb7052450256d9a6d23172a51c0e302d705aca5147e58e5e1f940df54a387a21b14a5156d782ca5b4ab6ac27d04ca39a2b69c79d292d5b46933925507d2491ab67c4bb0a195b366b592e307da4aeaab5d56b21ce0994899556b84fa55aab65c28904de09ec8324587844e161c34c87692a051ece3d980b4abe357c436f41c3828a070ab64c7a10b155b1e4408861096906f60a283630f4206f4b0e56c582ea0d42b35c4572cd553860a2839b293e153c440887f0fae4da40c081ef18b9070e1cd81c28e67538439956c3a64a09f487556c1ad6a34ec1f88db6abf3118cafc56bf828a052451a56bd80da0a520ddc2270b1621fc9b481452c3a530c0f78101037550aea158588ad77092c1495093851209ec84956b9ac8e198cb5acd312127424cb5a9104ac8f351c8758f95063642526dbcdb72c8d22fe82b83f320391cb634d87990faa1f6c45488bf0e5a1da436f55f98bd657e2711ce231eea0fdc7b048ab8cca22ac37256b780c2113ab5ac31b065e426ab59c3e721955a6e231969a8eeb0ea4362877506715aae23196aaa947528c22244f588de13d2b58cd7121cd51461158ce2a7934f240c3482788b21e7c2f58665104e5142b57c16f09355ab680a902307d24122b55c2272d35456e8ad83e922ad5aa66b592c89ae335c486141bd83de06f2b52d6a5051209f472a56a784120d42b52d0e704f63b72b51c7a30b15424e6988f9c9a7734ec84953f38a9e4aba9abd3f326ad43061fb83f121815a8672a90c307ee439ab4fc04507895a7622c8aaa87030e0410d569b8bd65a663d195d70b155a5e09d821aa71f4e3c0c356958f46118ca4b5677acee0a52b49c51b09021462b48cec9065e38d2b47c1a90342126ab46c187271e1b7ab45c175069d5a263fa881505d15a1e2688b22ad0b0fd4779568380962f5a657ccaf0fe15a069d3967f803e020a413c8271161225644a861ca5df3b7c99183f125dd59f62fd8619112b2274453937f0ff6225411e567b8452162cb3cd371021938862ed8e20acef092c1b55675a0920c5c915563d827658f2b39c8130fe608f2b38c03d1d32576ab37c22b024148d601e80b31d33564411e4e439c860c5c74c5055a46a0c5c82a4db79b6e391418b8e9a83d307a472053a1a742102ab36c041047959ae3d094c283d30c5c74b41898dca22fc3ed8185831207a40c253a583de06fa0e1c54f293e4e940e147df8f3a1f7a53aca7514165264532566987c203c416b557dac9a01acabe56678a36146425c850caccb0d644b9566383421aeab30d08d06363e2ab2fc28704db09b4832565da1d6))) (q (ReplayFast.packedGroup 6 0x6ec085846908be530455b8aad0c7a159ca2e85a7194d06ee11387a10f061dec0dd969b03795b760af80ad0c662b5c1a98ac1285e5aae2318984a85f089c3c1877b2d92220443f87d726d2255c0de942f2d3714f4b4bc3932cf718f43ad4ad786a62b041138ad727f71e84b0c970d2ba12b5e1a993fa93231b74017463393c203540af8ac90c9602b44c8815f159218cc339499195ae089c4c881c3144d59e6b3c8588acd704d4b8848c98f12117c55688c9194d599609a80d52e212326b8780c101a62322b31c13d093558d64c383631295503e1b1940ea92f525c54c5619944a57e61728a10aba32b541728a8cab17011c0415499acca261aa4bc2e514ed1b8e3ce8ed0835f1b8c0d78da08dc71e842b9897f0d7e1b8cba388b8a87f1e7c4c2542f843e0514b0c540f8f4201d42328d2503ee59ea9fdc9572e3226229d2c92705ca24229c9c8cf273537066d0897e93d327a44c14da195060b9455f41af8f42089c9c986bf021606ba4f4c9e915992b264c3940f15a52b064ef95d1129527a61728a869163157424e84e6904f04dc27046659db25dc493146599b8236822d7d0e3206a0cbc98d45a78f061decb8a456b83c613440ee419b8f061e24b6e415f82be18d40cd43719f3200f4782419b8ce6057a0c4c3bf077610d20afd75500fa01b431f81890c26057c2b5822b0192066c32c8df70b4e16bca6689df13c227743d083710bd619944ea88b1104e22144ec858319ae4bb429e851b097e077a0cdc15f0312184c54d863f0336277a32cd4610ad7057c0c486130c7e27744f0977d2d36277a1b8c46308b227a20cdc9dd13c257e44e8415faeaa06242ff856b01922b040af89bf2dfe08ac03f807d0f221e3c3c4834d0cb203ac67195470dba066c464830482bf2b04baa815f0ad60324b7f8ad3051e0324115807f00fa1e241b8835105760e8c1ce88cf28c237dcb9794990a1a1acc2ad83050a325484b228ab695835d5403e836b2f3515ae0c4863d02be5714ba18ad302bf062431e975502be1e0c0c48613137e4e94a17856b04562b0456885eb0d3649fc2e686b327f65cba560cac9031115ae064806d159e1e8c2318ac129860e8c0a0814903ca15ac55c542fa74a032411597550312057c4df85ff0f225d7cb7f94cd19c619629d2d3a506c65d540c4806d144e2b3c10f846329c218f456b415f83125d540368353274a50bc0af4371847208ac3c8878906a20dc40ce94cf19c6169aa17c79f04562b242f596e5124624940cc8ab49593184c31f96aa82bf0d4c9d280c904565d540c4861300da1e0c567892b0f465a542318ac102be530c1d181410576562c0ce837095831e8c113822b00da5a542318167298605040a48ab9125a2b5c56094cd1d96077456483932aad4e960c4975500da18fc9d286130c7a5e34bbe969aa74b2b3ca1f976c8dbb1e443c781392d2d06fe82790fd062e48c20c4c6dd2eaa03340c4822b037e319606696fe8dbb51840c441bf80fe0afc16181bf06e1162e15580aa86e31e443c797772f0a50ba167c1a52cc506fe2d397570f120afc30482ab06ee1964147836b26d60d420c4c0cd2eaa01b416781892b8a0dc40df89df2f022b345128145274a59ac2a18aad282651a456341bf819a06fa1b8d5c52e85062616780cd0f3e062463289dd13665df42f584630b16220443e88bb1046525c1618393073e274c0c7947706ea0dc43b4830f0db9525ebbe89b313c65d9434d854f0dba1da4a014c6583120d8c16741bf87260b0a0c4c2cf0f3e03340c489dd2efa17ac231858b110222ec37086970d3a5cf41618c71073e26cc4e989d718ca157c4ed4189aeaa0b3c3cf80cd00da5d4c1618393073e5bfc15f829d2eee0394090821d292e17ac5118aa3028a063c0c281890faa1a5c9b481bf18e1525e3cf878908c601b4a61858b292e58d443e81ef10465e7c1b882ef2f430d341478350af3f051450c5785814a5ddaba9d755059e0334bab806d2f0a504cbc696ff057e0b0c1d282ab06ee5d4c35d578d8f3e2b442f5869b0312051451157538f3e118ca619497028232c40b3813f090a5d4ab1ad78d028a58d451142cf959e50fcbbe8ad32eaa278456780cd00da18fc3c487a32eda0d4c54d8a8b08c6162c440887d0fae4f0c0c081f702be0d3c11f9477059d5db63d1846329854e66bc08acd15125db45528ad5157e15cc2c583ab0e0a1afc9cc54a58a36185a32cc6590bbe0a4a1ffd4a507fd4cfe330933eaf3b5ad41f68d3aaf375d1414945af8b5216bc32c5785877a5e12bccca2315460e645685797a54a5e56912831121d55e4e85b91f906324a92455c5eb0f3e22aabc8c5dd07c94a8e951865f25415e3e19d8294af1b051450b543fa87e2782bc5cf9f06364272bc4d7890cc6197c76f57899dba198477957878d120c0abc2c3bf0b4e5e0e075844eaf031e84566577f86323fa2bbac78305660e34bbb5275a4ea197c9395633890a1422766d7752c660fe41f68eccac673bac1f792f4a67758cc331866126755df61118227136559d6b3a90f6aef74b6418c9206aef34aa494383f71d695dde30482b0aeeb3b6498b83f125d15dce76c92c107ee4c5abb8c17b20695dbe3d193a4aedb2b3411389deaed717741ee56138402584aa4cc59929315da6ba28294aecf2b54512839915495d964d9839b13c55d8e51485431595) (q (ReplayFast.packedGroup 6 0x5d6657f8b070a922902534ca6914e615245044a078a9a281ab8dd75914a9199e2f68666ada35b44b8d924f07ce496aa62c1392989569630495a4af47172cbd153d783ae4f5a8f5c22523d55c863679720af031e7cbc056fb8d9a5beab7ec6d72df9523e322948e931f1b3c4c7568b8b8a55622b0c7110ac1595636b968aac9b1794b2654ad8e2a52b220bd513082d1f3623387cca22b0184b2a4267a22a099c843557d8bbe55f2461c8c3069e011cb7f57c18a1a1462885c26b22155efe2ee85b4ae0b089cb8257bd802e007c0435739ae724e6a887d56b221d5eee00c8021010d5ee695483f3250d5ede0308df6af6b438c8988f7122ce4c5c2df826b2ce1507e84191d904d644427d5cab5143a150c5594fa99f563ea41f9941f2ec95ece1f383f325255ec68ef83ed23715ebe2ee84472b095eb602f979aaedb154c416c87310595d9699984a920ad507e25384b3283e09ac8214fa99f565d947d4826b28624b8aa0fc4a709663e5a7d4cf8f1f5209ac80c48d3aeda234ca0f57ab9382530452757a9af523f542568fc4af5312c425791aea21f41fc8e6826b221d592e074811aa8932a5c1ad89dc8cd31e8ca2486689cc3592c73055d78f46575c2c455a58bbe5692738d18f23060fdc73857a7895a0f12645d60f19155e961fb83eb25f9574e04b95d29dcf12b42508ee6adab3c2c7c381b52109281e29f8a06ad9708e415e564bad965b54b2550658b8e44127facfef1ffe129c7fa4e6988561d52731c5c923d1391e2df934284e709cc7318e5d1c8e09d47264e639cc60a041338e689cc7398c7544273af4a0a2c139827f20c95e96bd2905d04ee42babd2c28304d24482bd1c5c30b7a440abcfc5bf0b8a172c970579b8bbe0972731c26b1cc55e36281853aaf0b5e1425984a924dd5e1692984ab249131e663c8c16aefb19747415771a3ba12cc7e653d7809a1314a1d4e61a7ae3a047308e48a7af5dc49eb905aaee30a0c1349114aedf3a041408e48aedb507c25584b323493986141826b1cc15d968628f8f0956433abafd1b71cfa0fc48ec5759959a0b8c5435567aace5d4e73c91cd2e8f0fdc8d15567aace0fcc1fc8e74aacf3a041fa91aaa34346847408e7707d239d28d0d56707e20fdc8d051339cfa420c14191d89ccf44cc7335743a48e3a8c1fb9266ae7f40641fa8e40a26744cc13b828320c144ce873826922655cf6b9e8eb71d5e0fcc759573dac120fe41fb9284ac135824944572d9f3205ec8555723888e49724c8c23b1321598e3499662ac6b010471a51bbae4658d48d583e723755c8e8d191b307d24732b67c51b2d9e1462b8dd6d107e60fb49225719aefa5d62b8ad6a30bd6511ab85d041094e405ab4ec1910a863172b24d64908c65a72b72cf3723b2420c89f967b8b7e59c2469c8d31f9558d61f683f3234132d60a38cb4ac33103c22755f389a2146a05dc2a701760afaaf7c0cd0869554e28d84850a3153e609e84e6a9670a940ce839d071d514e05682baa87f17345a647e1872a2284a7c87e0a85b3ab40808f52a74b57441cd9618a7331e443c7860905625e14050821aa5734ae40f78372a71f157c3aa4ecb8a1a247275ec0830529368631a9756966308e415d46df873626220ddc2270375161e4678cd6837b0164124415fa906057a0ddd71b0385057e0dd85a702bd06be0b3938f2aa5057e0af81bb158206bc1128ac913d21b7cae895c5037a4e942c393ff0a822adc3c1863f158e3b2ca29939908be2ab20dec15f03762b040d789e9159206f436f95c50f420e7459881e5028255da598c15f03762b040d789e9159206f436f95d12b8a0e7434d87a1044a14f4a20888110fe22ec454962d0ed252cc39546df8f4208943c182e508d25744b64888110fe22ec45483630d3658b436f95530dc21da4af78da10cbe1cac765973e835f06ec0d785a787461e0c3bd856d2cf506be0af81bb2c6a2b240de89e913122b043c1863f044e26142d38393073a161c9ff897d0a7a15044c08ecb1d7a37040d7846d0cc62cc22d3cac1044e18fcb8582c28377169c0af8ac103762b24b0c814506c627a4bc095768377057c56085a7285a58640a28ac90f3e0d8c4f48469298604040dd542d82be169c5608ac92ba25b94b0c466d8aa219b22d3c15f130a057c2d397152c6a2b048f58957028a5c64564943f0f061dec4f4942d2ede25f429e8543130218f4b9187551b821a5caf95719958258d44ab8393028a2b24a1f89e92e3225f4a60854d28461a74440886111765cb2b8cc7830ef6159cb3d571582be2b04564898912ae5b961cd96e513d15c364ab839912ed5b961b19728abe30d74af85497809204cc0aa4fbba92e25ca7d6cfad058e3eeab6ec395072e28a20ded48303795a6e14d8341052951763318661268550be194903c8b4f0dac2d353fbabde2ada8f5c21f12ad06f60af81bd13d12b5e931931b0db64c5a510c54114412326546839714f518ce7f691eb062e42820ded4830c66057c5609353037a2b5c06a88c8a74b0e5c55248c986c626fc11387a1015a1e0c3bd87892c324fec2d38ddf0376042c23488c92982517455b4ad781aa2b5a9b1c6390b692b5e0de815f1582089c31987a1015a58d44ab89852e1a2624a17863d26c5169e14d829300be5d120dec0d506a618cc0af8ac126a61e8405687830ef62b5cb6e9619274a) (ReplayFast.packedGroup 6 0x155e2ba857309462c2442b88730aaa0cbc0d5808b17f10f2e2ab8c470b6e0f1c1e5884f083a37fc2a98ddd065e56845f9484f9b3e17e4202884127061ee444e88591a5e213c6ee8c231bfe1c8c9c54c239c263822427c5750aee19f42a98b0908fe37fc25581272bee2fca2abc5b70aea15dc1f683f90cba155c611867d0796154c1e38d891682366c6148d6900c210ac5c8803d065e213c5ea87b917ea11fc1318083024e03e40aa81ab24693626202861510821ee434f8b08984716646118d89276610149c1889d277d4ece5a08d972b8635a230ac5f9080a202430a4d899b2210149c1889d2a2d334e2028cd31619155e1fc83ed08424ecc2ab4c3b897635ca2abc599184616742db83c7079610742ab4c239636308c61d95c31869155e6c4941b081e155aa0dc3dd2b0a2d4427c8b4a9b132cec6bb8d891ae5155e2ab8b51169613e424a4557ab82510c2ab8dd328360cbc5f345578e46018432e85750ae613e45cc803d109e21d42ab832f0356022c5f054439bb213e46f453b3884219741fc83ed0b42167c2db85990aea15dc33e83cb0aa610745d18c4116aa35ec01e80612b0a213c20987b9276600ba5f6c553065e37a426a8beca767049c23f4e1788925d32704c32f1c11384e197832b17e607646974e09a8762fca655c471195537ee2128d3e90871a7c4214d638bf6519a691c32b065e0c646918bcd19c232f60ea966a90ab21545714b498af215d45a44c53898a506a586c5750ae6358a584c5750aee19f423b48558b42167c2db85990aea15c42bb885507ea0fcc1f38b5b161a37bc6c095852c7e0184ae084f91bba129c33e84770f7220bc58480eb078a4e7c018803f17e62e9c6d38c529613020c01883c490ab35641f683f91a722cd40308855197a020a42acd5907da34e41fc8b351a9a1664ae084f91a9219f4ac280612c7e15e42b980f901d62c2465586631bf62154426846a9bf715d42bb847f08ee049c095849f2a9a2f32584cb090b42167c2b8822b0436532c65ec049179a0cbc60e45538aea15dc33e84a30aa632f423b45538aea15cc39184a30aa5379604f802e975f012433e85750aee00f45d787f10ff2214c3e2847708fe127c0068127276602d25d7c049175e5a2a6d3c09b0232562a5ffc5750aee129c33e8bff105136261978bd1097e56c26b1c7230aa5314e017811927112ffea2184768133026404f9384880b15e42ba85f908092ebe13180869693024c2034ae395c660146b14ae3b00e2b8c5ff804b3012385c5a48baf1bf6369c2cc85b71c26314c1f6865d0082362403095c109f2379470487b9109d369ec048e170af215d49ba8421093e12ec6d38de50bf210149bd980c9c136034252842b1c112d265718bff0096602470b85790aea15dc01d980b26ea384c2cc85b718a60fb432e8d891bf60184ae084f91bca04ac42787b9301a11fc25285951c12557420e889d1692369a427c5790ae61fdc427823d08d6098c07c8084b0172b8c5ff9811109e602ac0ac1b5301a604e65e8554b0172b8c5ff804b3012385c2bc85733015604624f85750ae61ee443a980d1bca1304704980f836a1552c06c5750aee04ac23c58098af215d42b985cf085a4dd45d78429083e127c7048da7036a024c2aa9803880e334e9c1886e95c7384c57198051ac60144c06937495c72b8c6d398051ac615e42ba85cf1c2e17e42029383113a5f446694b65826e00ba571d80f301260442078dfb0af215cc70b8e130cba2b8c28d87a930060fb43378b652f6e3622c08d8091c2e15d42b98e130cba19cc57f580fb00a358cc06c4d51bf5602ec06980b08d560363308cd2b01704246695809b00a107c6b15807b0062d92c02c3f31c25600e1fc8e12812b4dfc04a82a303261eb2205c5f908152f1e2e58bc6a9af5a8ca6b84f6b0031a8c3548ca6afff0ebc3668794affb1934be956eb80d65ff2a0fc6cb0ded4d1e9a38260a123424419783191fb54306a0f90c12dd55ff62f283e0a83f397472883e91ca5418e831941eaff71b4c28550919f1e0c6c84857f9a96e0c02345c68f0d161e52862c4a3218943b625390ecad1311c413e9688ace759cc17457f785e21f82b89c6850d061e5268ac7112e25344e68a8d1304355fd636486c70b694d8e31393628c431ea431086c70d461bdabf9c6cb0a1e1bd2a98c2252a6152363d1948cacb31e943aa548d84525232834d65920d15fc65898c3904d637b2281c50300d20f8abf7c6cb0a155fb6bf28a56a7f74fec4be510ba216099e133828104ea416abf5c60308355fa62f08794afcf10dc5c68432afcb291c1728966aecb53ac16e86572ed54cce25084ad266550c6ac3802f286a017c16e4d83aeca50c46c1512184ca09e489042df846e0b7a615c4eb1856138aac8d59118b55f36be69038afc74b6c25292ceafc3169435b406580ca1132bb2d76525c55dc6bb891a6ae6716a4b9957a98b4a5d327e7d7a92352478c2598fceafbf12bc8d2510ba31e442c83a406587c601949c24e7787f20fb473b57dda3520fdc73f57dba35247442548fceafb3159c3ae57158f3e118cb8a57d781aa0792bead349232d06c60d880d0afa71ea433b57d18bf2318abe7c1b503723f0abe6d01107d24082bdfc3bd2f7d5f2e843907f07da41eabe4ca0314b60e6452557c78f461e7456a57c594462b44be1c5491589))))) (q (q (q (ReplayFast.packedGroup 6 0x12360d4948a890f066c2ab83cb15c6158c24f88588337028c2bc85770ae6066c4c8848715ba2b6c57384810abe3612243c5770ae6121c4c8819b01460f2c2b9848d0a1e24ea246c93712722bd4451870d194e12344cec5630a6524ee1e580a31322066c2b9851b2d2624ec9c2844d04160ef429a88a30abe251249dc9912d26146c05187832e01066e57185750ae624ec0cd8aef0a1e1a6c58049918ae615d4562419b92762b8c2bc857303362b6c287869b15c9066e1e580a3127615cc0cd9385089a082c1de84f9114614d4462c55d126d066e051893b0f06066c24097008337192c3c187890796028c49d876d0ece15cc49b893915e6329c233848d132e066c2998d270a761a5407583d90a7a28cc0ff81a703520bbc4c88aa929a2031c1cc882327aa23141e687310c2610d249ec48d194d24ee2bb8573090f2bac2bb8573014615e456e857515f20f2c243938501d626742338afb0aba54044fa44878aee15cc49d857915ba15d457c893d0f06329c2439700914711349c284f907ae082c20a853a8e23066c22644158e221c542da40a38af215dc2b98415081e2b7420a840f0146155c1e58ae31bfe21642ab849f09022c3c6ee48598af215cc42c8ada882b028c2ab8dff1146105428d849f161e377427c84bb167736041f38d58961f155c5718553161238343dc841f084e20bc6ac8ba70b8e55224acc0eb08a5228e05184150aae0f2c57185750ae6143c57788599bfe12b425884fb9ab2565c5f944158aea15dc2b98af8814715d42bb857301462be42bc85770ae6103c56e40a3814610742ab8d58814f12cc2538be1292e2d2a051c4fb10b2105459d80a3014e106c1058209077e0f2c571895908a613f41eb8b0f09a2228a587c5730aea24fc106857115de2c3c25984a703922f8259dc859077e0f2c57185790aea15c42b982010406081449f8adf09f6256422984fd07ae2cec57784b3094e2f840e88b0e967715cc42c857507ea155c28789f916020d8c3b881ed03f21d9c9c84b0f8ade4f6c28d49598f12111c28644fb8aae13e41f38d80814721642bc85750ae62b7c4ac84f90146085c3c88452814721644ac84b909f613e41df8ae30aea15c42b9821b014624fc57784b30ae20f9c1fa8bd1167604dca71495992b221642ab8ae3161e129c6ee4b0f89a215d42b98aee92b32b8c2e3842512b2129c58487b9105e4e7c1e2803f16d525665718be1065e30d2451c55715c637745f984a716121ee45ef487187ea2d6a42ccae30af215cc2b1840f0aba2b6c426c69f15cd20f600c802b02a9180e00a8958882b10542bc85750ae6104456f455791462164438855707e6180c5c38dfb07e619742bc8573080a20f41fc884d166a11ac03080472781180e451885910e2180c571855707e630741f983f9166a01841978bcd09a22ebc5cc48a390b2180c57183cb099a0f349ba805107f22c541978b1a90b3180c5a0855715c6216445184bb1bb22fb462048a3968221641e583cd161d21661fc83cb15c6228c24f84b1079a2162451cae30aae19743918b0d10ea228c30d4b81809652ba5a0c8710c062b8c2ab83f30cba16ec6a985530e46352430a8d3f07f22e4459a487190e2180c571855707e60f2c1f683f91a7235ec59d855318760f32438c60307e60f2c1f683f91a722cec26683cc8c072b8c2ab83f30c0635344388de90aa6374a438c6030aae0f2c57183f916a2374c1e6841d093e365c584937b0809180e1f98d4d0c062e7c438842b1bd121c6571855707e6353432e85bb0e4618542108d968c072b8c2ab83f31a9a19741e585790ae60fe45a883cd093e13046f48b0d10e221345a0846a8b6f014426493748aaf16dc2ab83f31abd155e2db8ae30c062e04217842707e6354c1f683f91a722cd4023806117aa155c6a484f92b8654cc2ee8bf9a70a03ac0414bd5893e128c5ccd5bb1a912e062db8b8107e62e1c69f8b49173221125d1c3ed1a712e061f98ae30b6e180c5c08b8707da34e45d18bad87f22cd25d1cb911a922c2442e8b998ff632ac60e4b918aea15dc2b984f92a66103c57c4b8188460fcc6a984b109462f346a483ed07f234e459a94b50b4a570a5bac049295d180e2db860296830424660460387e635322dbc3cb15c615d42b985b7085a10a420f8603173e37a46cb8b4910821ee443a83f916a20f3424f8555161206d46e984c917cd180e1e58603093e0f345718b0f09620fe442c4b0f87f22d52301c3cb15c6180c1e68b4107f22c3a5a0c3cd16ea2d241fc8b4096eb0f34420887507f22d541e685750ae615540da8859ab2e2c52301c5750ae6135425d860310ae2c245cc8dd91b222f845a481b51082215643a85548c0715d42b9883f10e6180c5d18b9116d6155404b81b716ea0ad45c0460390e620fc2ba85731692366cc078bd48b6f2b8c2ba85731bea180c42a8bad10b22d246d2841d1c0616dc26a84bb17f237840da9813161116de1e585b690b3180c6fa83cb15c621043dc8b091bc212ec2db4855809e37d457183cb26ea13545fc832f1899213e02793748c070f2c24f85b7879a0fe45af440d8c0616d204bc5790aea025c2fe840c8aaf3074584885d0ff632ac6918b8687972b8c2cc88550b9e0f2c70683ed07f2361c5af8df52b8637842e78c4d1c1a0f1c2ab8e03085610745d68da5169221143fd84711999) (ReplayFast.packedGroup 6 0x24c1db810109e200f411780b10f821eb42b8800489e315f42bf805500ae13c238ac3f701a11c462168e048ae304ac09485708b1b034413e8cc68ae333dcb0a8dda8abf1e7439945578d5631a2285c12b0956141633e847c8a0314047f584a71fc1140625984a9244d091e04885010b1e163412382a08a0308f427d87f10b224dfc15044fb995e08f2243c9c7028a282a1acc35905e21b043828487117258b2243c81b10464ae2225d64d01ea5baa20cc54f0446500a1e5c6ad0d4a16d20fac3b10caa1e520d3c1a70a09066e0238de4814715cc2bc80a31555029e4168554814707d449d80a71322066c05195050e86157435c41f59322029c05186ed2a0a1d0c408419b8336028c34385b30b621674053877f0ef61de42ba85770ae62be40fa850927360824100821102de2a7c4fc938508264db41e584190d4e1a94a4a8b03160257c451d44198aea15c42b98aef1ba62d441e694e31a9a12a45f343cb8aea15cc0368075090e2684210961283eb066c05380a30dda07d40fcc4d30a3507d62ba857301461dc40f681f90ece14040368b010d2e1c544fc419b81461a1c053877b0eee103c226819b2709029e0518573014e21c42af81f50d0e1a0c20c8859079614242678ab4883315d42b9840f158907d62af8871014e028c2b988ed08961064267893703ea329c20788a283eb15cc05380a30abe106426788ed0b9a187c579840f014617342e8853d0d2e1db40fa81ed0ae615942b1843514662bd4056839b0a15106649d887111da112c2af80a70ae215cc462841888970f041df83bd0e211066653855709f610542da8419270a085c225879491db157c0538859814615d42b98aef09b2133c42c455f8aea15cc2af8ac48e2b0d8cb46455f90e2029c0518573081e157c42683c10d0e12041eb84f9126e23b4a7f8715082a2aa42e6843091db028c3278aa910b121c643880a70ae615dc57585750ae615dc57c840f0aea15cc2bb8af90146157c25e84c710b121c62bb8573014e2bac2ba855d15f1142ea7d93ee818f0e94207848c814f029c2bb85731579029e053821701d6031c28580a30aea15c42b98941127e268458086cb08ce2bfc32597130f2a19bc2e686010b6a0f5c49e841f0899142e2ba8573018e029c07589a1093e028c2338aff0c96142c2e6866e8a17085c2b880a30aea15cc07589a108ce2bfc32597130db25164358450195ba21c46ac444b8f0214040cd40c7818e029c1059469042e15c40519713093e112c358851b1271112e063840f089a0f5c1de80a7041651a410b857101465c4c07980eb0422127c3b681f503da1d9c2b986cb0f6a1e5438a8aa90896142429584332b16121a225c49f07ae0ef4554840f0d2e13e42af856511da16d42e684352b165e641d2973c818f029c108849f01461e24329864f089614341e08687155224f2053c99126ce26443c180a7093e586427c84470a76068c0d3848d0abe349c325864f07b20ef44fa80a30d2e1db40fa81ed0ece15cc2b188ed005e2b8cacf8aa900a2031c28583f913fe5afc58a48ed928a23b447d8adb122d2b8e1de802f014615cc06984350b9a5efc2858acc95bb0fcc5d64adb8aa20e64a79866c955317449ba80190b6927d632983d708a524f659d83f31745031e05186870d1219ec063450b81461a1c344867b018e19741f9866307f224f45548ce10a1627d2554c6870b3a127cacf937508522d2c0288b55094a2c524fac5750aee34fc6a48b87025e11fc9bd8b488a1715d42bb850b085a34fc6a48c83025e11fc9bd8096927b357cacf8b5e8a170adc66640c78aea15dc6cf8cfb1bba04bc23f8857107e101404b8b491c1a325c15b8ba6814f028c2bc85750aee142c05387890cae24f433d86890d0e031c28484470412365c6e98cf1025e11fc42b883f012e101c5a48c91011a5dd45cf493d8f12193c24f80a32d5e21642e8937500325efa053c49f014615c49c284530a5a0f5c42c83bf0ba24dd400c80a6881b0efc2e6840c8a17142c9b3452dae261a1c34182130a11142e49d80a30a5a1a1c3c496f70c9e194c28585b49277028c49cc5d110b335341f98dee8a5b1e240638509088e0f2a285c7830a160824207978d089d142e00c864b0f221e2424f85730a16142422393751286119c46f885919c614b4066843290b316cc24f80a303fe51a435c45578b4a16a41eb84fa8a0b068c01744fb994e1134229841904225fec2da44879a9a0fd45a843cb84120844651853a8337082c224853a818f141c28282110f12114a051c0a30aae37ba053c4110b69028e2bc85750aee15cc05180a715f22b7c06384f9089a5e0c32589a108ce2bfa063c19b0aae0f2c571849f1bba129c25584fa814f121c05183cb0aee15cc06380a70782216449c8afd128a24f249cc487014624e42b1884c9273029c0cd849f2b7521662bb8573270a113410584f928d22bf2053c0c7090e028c1e5857310b21c441de80a7270a228c10589450e1a14ea053c0a30f0614ec6938487018e216438883d90abe066c2ab83cb15c615cc49c84670ac626a44a280a69273028c243864b018e157c2b98563160d21662af85770ae6158c57e40c783361a7c57140a78346069c0ff83bd093e00bc06393d500da0f340538d58909b1134227878329dd157e29985350f0653f2243c5790ae62b8c0cd84871099)) (q (ReplayFast.packedGroup 6 0x17ec6ad8009054113c62788ac098374edc30d4bf38d9614225f7d4e717d52fb654082e3156d2fae01f8be497cf13745914be58212576a5f0cf9d0626426a5efcbdf20be09c48654bdf84fa09948954b558b562d52170c86d15120b844c24bd5979a417413890ae97a31e9c33b48b1916213aa5e6c27d22412efe326815e813b0b0c04e82bc977b1de43c48676975f438c33190f6975b0a1c13c90f6974f192cbc84ba581d20b725d1c84b29192e7e5ce8c689723118c5c896a2973b600435493da9723220441a8b9097330f2cbf94b9188c655425c3c2292d912e162f5974a96e31b5cb624b6ba2fe0c5c7ea4945928a433a5b2c5292cc52d5e75d8101233d2d5615488c0922f245ca1b4b4f89861a1c294849a96970c64195832f1fb1225644a83170652480244ad00b06223faa404c24b05b91d0e404840a8383063c1cc81c08b0f161c9d8461d8b3616ac35c42f5802a011ca3c42438486296a179d3350cbe4cda121c2e7131104a69f386b280ab01546f98c3905ea34ac0948b9d0566323c5898db1197e171413282c70cc259f2094c129197d084e26c96e2825301546f98c39007a084c58983ad07620994b4587f10ff24dfc3e28b55191e5754ade8d9480ab30e4094876d0b9e0bd46958b13075a081410682f30e9e0e9465f82b904ca2e7401e824300aa2d3c9a283cd09b2077a179cb4b1bf1084e17a8d2b075a06ac1d282130c7a37ca109c2f51a560eb40d583a50e3a2c4c3a18c390b8a084c5ce82b3191e32fc16382651129084e61c85c505e60eb417a8d2b03560e943a18de70e3a084c10b8205041a0ebc0da861d17ca229ca8c87fb19de5a2c1858beb1a250bce17a8d2b075a06ac1d2875105e52d5616393c48e870eb41d885fb0bf2323caea8d9485eb1d0c17a8be506262e4c677488badba28623a1c2f517ca0cb46fc42f598720eb41d79519062233ba121cb13056a323c3a18cbe825304a46f9824305ea0ae45ce42f5825237cc12182b5191e0bcc3a78c39008a2c4c1d683a5035632fcac88bc6848730e41218cef062234aa179cb551bf10916256954884870eb41d78b931bf20cbca8c8be482530eb41d78b551bf204a462f8cee825304a461c41eb8a52505a094c1eb015a0f0c5b48129191e01142e18213075a085c102820d06220c2c6958d1303aa0e945f5871d1ac608f20f5c129191e17ec2e183b316262e7401f809103d606ac62d82430f8107ae0948c8f173a30e41888d2b012200fc2fd85c307662c4c0f58243a6fe33d49e2823105ea0bcc44582430f5907ae1d6889d181e1c741d24129825234ac1888c3882530ec41d695d516aa37e430983c3056604a45ad8751087104a65aa8df907620eb4aea8d95162608c41598b9d16ae2f942fc85c3025207ac6e8803f040a08340ef84c304892d7e1868d12848b1d446f686b50db230e4bf8823d2ab632fa094c3b1075a57545ab8be502520acc5ce8b551bf2184c1e18b1308721d445ad81ab16ca09141218b5e96cb0ec41d695d51b2a024c01f83b3162608c43d94b5f875e0ec453b4b5b875a0e925abcd9516aa37e43c3820d177e14e46f394171ba2147c2508c7896ab30e45a5c3ad075e0cbc18c8be52a3233ba301c4db0c052d060d89712967715f4a5d4b19890254b2183d4b7060d2c3e0ba86d727620d44125836c8913068c244853496034e240ac41eb87662dc434093ca822b01245b2410f821e07ac08a4afb875205943f5426f96262c641378c0a95d743d425890fa90bf510425b885f10fd2b961b6834e95c70c6c8454add9d0a479c1fb91ae95b716642d286b886b30e5c1ac4a9f85ca190c3d1948d08d2511a53ec52b092929e6bc28ff49417598c66b49f98f125eb41a749eda5124a141f69282939b10ccbf5843a938f275422c89de93235bdc284821b026e55d24a2d091241e0c5c80e493d8b9616fc927493b8b8616f42e39342927316f483249378cc24ef216fc23905bd245e9cd870091db1b341a6482da99607723b8d4270ce11db64768b3919be32a4416876d0ee235741d687910efe0ebc1d88d570ce2197c53e82f114f123b6416877129d9231608080b0905b306c654882d170a23141d883ad2baa34f43b88d5d0bf222e432f8d56918b32a45898265183522e62e28b332d15228eb458871807a58343fc482d98360acc4168d2090b3009400a81528ee3306c3b883ad0762216464086050562009461083ad075e0bfa42ccc1b07260a7415d882d815a30ca3b8cca91a42355c15c8b85183600f423887f90f8a18f45c295ff075a32141d2476d96260b1c6404733a0964b5c254932a8e231914a51458daf9e3be40db8f2a8ae304844c644f186ae3eea1dacc431b7603442788d550ae235f44f98b5718fa1fd49db83b508423674a8b87108ae303441f68dba89e313c438a8b5689e303441f48bbc876b16345d287331aaa0ed46ce841f1c0a5a2c3fa93b7139a32542fd85c50c3236ec3308cc6876b13c45ab87331aaa0ed42e48e0b2b3e37aa1dacba5012613c45ab803d045e08f400283b5065e382a1dac7f913e635f41da80050ae2004402c81b08e672e9401e85cb047a1fe441883c5093e1ccc70595b31bb612a400247338966129c6f58bef13da376a278cba5198e13c46be83f101a113c613d84f1007a15f42bf943718ea1ccc6ce89cd192a1d0e16382468e67) (q (ReplayFast.packedGroup 6 0x5baca7585e52afa1c04a228cdf02ea0abc2848345173e2c3c1b693850d2633dca0e4345868a33d4a75870102ea337c15785092dd6022403096f3010e012cbde826d288a55f42f2844b024208ac9c2946308762d3c2b785d32e4250721a2ccf52dd655f4225855f0e760d141de826d19ea08dc22585e529d61c040ba8cdf055e14241b2808900c25bcc043804b00925ef44f9806d079e13ac5c88b9d15d627c45798af70f422f325cec9f304da33d43808cdf01120184b7997bd010e012402582af068a1cec5c883bd046e112c2f294eb02ea14241b286fb279e591a5c8d6eb288a51841de823708961794a75870102ea14241b284eb2afa0ec4a0993850e8e1ddc3d586fb279e0ad41c697672f711d1e3ca853119dd1cee1a283bd04da33d411b844b0bca53ac380817519be0abc284836500c2021c02580492afa0ec44f98c690e7613ac5d68aeb15ee17bc93990f7279e34c21a2ccf508965bacabe855f06891cee3a3873b0f29157e2119384868b0ef41368cf5046e112c2f294eb0e0205d466f82af0a120d9403080870096012403684eb079e2bac1a243658d0e157a157ccf50e0209b422582af06ca2e441b685e529d608dc1de93b10d12311c2afc5cd0abd2e4667a96eb00c20abc1b2851b29d613e4043804b009255f422584e9173a2e449c24b9d80c2021c0248cf5173a0aba1b2d4eb09f25bac030808700960124abe85e5089608dc13683b113e601b41e7850f068a4e141b28d2717222e769e796b89723108c62343658de21bb4b89840d188d0d164eb8ab5044e2e42157ccf50896022403096f302420ef44f9826d19ea112cb7585e52afa1c0466f94eb02ea022403096f3010e012402584f906ca143c15797bd068a4ec44788d21050e09e47ce832722090e1e3d28b9d283d0d161368cf52dd65114abe844b01124e1430783bd13e617943808cdf29d605d403096f3010e012402584f906ca143c157822b046e0ec49e786f1068a4f6c64b962a868b0e9416184231a550abea2283b1055e348c10d8345070e34dc4764d2384564e1469188ed0de21bcc3ca87b50e1e15bc695cab71a4f502413e8d829a4708dc19d837705f20e0c2da87950dda174c2118d21050e09e46c18f19217a43f40dc8a349a4329e455b436599ea53ac27c96eb00c2021c02580490e02337c13694452afa179411b83b113e60ef428d8365055e2c3c17c83830b6a1e543d58cfb8d5e13a43a385d286cb33d4a75870104da0d945874bcd844e2f321b2cad319ea1c0419d8061010e0124bde83650bde3fec857832f11e249fa67bcbad0c2d33d6136806119e354446fb82dd01d20222136c26d011133be345849a99c3575421c4c85873a44b263eccdf069d0ffe31a964884db338431a8c8504da31f452c89c100da0f3c1ff4ce1990a09b463e806d079e19cc4e08a5907ff0ffc5c2c46314ad0ffe3d08227170a0ffa66fc5e10dae5702642ca5518fb09b4b26836d0d89162e0d2858a97ab4b0498d84b320692f362f783fe94c329845314a498bc21b2cae048c38c1a0dfc15846c5979a597c5ea42f580c2553a136ccdf19de03ac0308c7d280a27cc04396f32f7a012c090820504da1bc437986eb05ea143c1f185dd270a1e542d2840f093a13a42b384230f960afc1bf82c285eb31f413686f100c2021c02594052c9a144c27c8cf519de31f403096f30a260f5c37586f306a603ac090820528c25c6c04397bb2f7a59344f9806d06d22dc4362864f05ea296c3ce8c8485eb012c46182f90c7a0bd2461c3bd26c658acbdf46c58f2a52dc670426d99de518403097192e36021c0258c7d2c9a09b4362850f19e11b164e0964d00c20f3c1f18a510bc2059c4618a490d8a295c23194d699e359340308087009609b467794612e325c6c63e85132caa33c2136d56b17be2f345ea83f304d933d6ab58fa917d933c603689c11492280c52b816508c65c1c5274cefac9a0f3cb8d9649221e27041138a57148e2934b51884b291d33861b48b71060a0e0c1bd82ba98fb31f466fc7a90cee320632597b6928b42444a24c7d80c2320408c964d2e361b6466f8ce118f9337e04380492e3603e466f8ce188c6418c52b4c81ac9a01841de80cd2dfe048407580e52e6654cc1f085990b46320402583cd188200ba640d6ff17e6048407280eb19c257bc640843a99c30484075964901ca5bfc5f9811501f2337ebda90e3206a0ad4194929c999b0d5c52444178aba105a533c5ff0c021e52530ca672aae298204dc09b2dc1331e36b973887031a7c1c04cc193820b9c4a54cbf8b9a32be34386b8995741347cc83191fc532a631d86290b69157e9fb85b50c0a4e1a1c0c54b0abd0d161a2838099475afc0a589bc99331ddc34a4c978bca08dc1de86390b6a332434a4aeba85209f45758f98992b14a42b74c91884613aa647c56f08653216bd58a02922f114448b4c83919a0b0c15483a5186a31a2640c529083531f698c90e3262e3dc4aad847098f3166caf44c758d8a059c9e49484989b2a641ab89de988f569c13c9268988705bc5f94c418d9658ca61dc7890ef61bf261cd79f2f4643342dc90ca986b1a8c35485b4986730cc331963098674b1433092e0985311a43ef4c2393c60e5c4e9498794b22b4c173898698430b9c5274aa787362a9a60ed3492545061e0b282270d8a32640c342a1858e) (ReplayFast.packedGroup 6 0x5b7c37f891c8b63249400d88f514d224842a08455028e006c47a892514d224842a0822b0f3a0e64a9189150b060e5ca0a4147877a0efc22e814688ab043448686430cb6236c9a9822908d219a200dc01b1249110666b891102ca23aa1ccc3bf07821c1447b401b805a006c49687990382043448683ab077e0f042b982230a9e510443e88851122562447b402d821a24341de83bf0c7e1914226891880370e64492879d003600b449082e9123a043448683ab118e059c4754399821a24341de83bf01ba038c46d8147af062462016c01b124a0ef41df83c1091a157429995130f06082c22a8919122a0e642a781ab0e3a0ef41df83a50fbe4a4421f929680372494111879d077e0f0448d801b091a24540c783990e0a1f9200dc91b124a153c11181ab0e3a00b41dd801b077a0f04490856f0882247466b891111d605540b28147204a405c1f383eb2e0d11062a782230f3a51344359440821b16c448c892508ae19b422088f507820efc086848d1242064449889250f3a0e6c111854928560514475410d821a19b42208915126223d42d8891907760efc49287df08ba24a431a95ee8a47251469d83e92d6911064ce89250dc616c448c810d07760ef41e0844108ae10bc2b396ff0fd25b7a220c66d11ea249437185b1123206442a182230c2615e41dd83bd0782115c2c2887d1112208431889290c821e8cb4c8895259a354495b852308820f4444787eb123a1af4b8f489588ae150c1de83e925d520862a183bb077a0efc95f92e707d24c223f4c5130dff347428646e3821a0eec1df95ee8d874da4361466da8ea0432326cb4b1129169e0b283a90fd254ba292c78905b1008e01183bb00360ef40418d1885d3143c17444efa2f2478c18c9084874f1904585410d821a1e0c37f83a711ea236c326877b124a0f041df85331242064411089290b62246423087a30a86162443f93692e4a02b42778c492d2e24c2277c9290f46150c11085b1123211840c8858910fe4da41cd951a874f0f041df810d0f061bfc29989210c9a24a446d85b11232118431f878901be0eec06a94b30b4e10e448a89310c260e9c38381970f3624941148579077a0f04ab685410dc6555c43e839310d2223c9af852509de3b2a174c6cb2ded07061de83c10d821afc4888cd712390436336865b11b616c448c82c507760efc1e089250452117c37f8635087202b406a88f5021a24c446b854f10fe4da40e09583104104361df83c10e3a04342a18b4e821b117c11480df0b0a220c9b794d5021a01dc57b82e90c36204c44f4af787760ef497c83eb25b9235ea4f956d11ad1bfe33686350dfe0eec1df80d508691bfe29e85b11232236c336892508be08a447a86ff29a61e5c498858910fe4da457b4af38f521bfa410c915091a2484bae88208fcb052c34f87e48cdb24a446d85b11232190423080df07760efc49282290f462bcc47a8b911262153ca4f86e310fe4da457b86132bae2e741cd84330cda555c4904b9d845202b41f8967895ef153c1dd83bf07822bdc21a4b9192521e8c2d8891908c20eec1df863d086210d429e85630ace02b4490891b032255a25a7cd8512412bde05681c1122a1234490839b18c119b61df83c1091a157448a891b031e19b44754af38b62246449480d50f4608a423083bb077e10d421986130c7a14f42b2856912621624490891b10fe1c0c4548a758d3e1caa4cec8ff1241251e114811312834dbc441948c91ff0efc1e0870d133916c632b85b091ef2454381848d1241235e4908a6911e916c61de83bf01ea11522cfc91b11ae23dc2cf85b091fb4cbc254904e8b630eec1de851325e64b4c1f493348b3f23f41de83c10b3e1b2c2868209077a0eec68c8023003655ec041459f91ee16c42cf83bb07821ac428d932925a6129c99c48fd8c621e9c3ad87830ce123de53483bb077e23dc4a085452e56251a47bca690a7e248246bc8d71235238e325844c91af23f41dd83bf11ae152cb9588fe91af23f41de802d0036055446b934f11ee115c1dd92c3078240dc254930e91af238c01183bb0036235c041807514ea2bac76284a91c7d2bae25284a11c6929d61dd83c11c763b942578ec094d3067ca89475f81ea1d7a530c32b212d233647888cf0276055a225c5990b4a1dc2157c7012a2109b61578c810cee09b41578cf508963204466806101125bcca55844b27fa1e9c1d24a07a4d643ac18e92a4893753aca889532855f09b403082af19e10e1e386855709350abe04494eb0e0209b41c393cf161e0e1c15786f1279e0184043804b00920d96b2396b507e62512157c387279e5bac03083bd13e609b411b844b29d655f4380944519be5bcc043804b009205d42f282af07621424090938504560db46418b9f06ca324464a96b914e91cee39d832b11291cee39d8fa1062a3e2239dc313065a427a1c3c26d29d655f43808cdf02ea4ec41c3850928fe233a1c3d57d08965baca75870102ea09b41d8873b19c64e14115821d276201841de89f3288a337cb79808700960124bde85e5055e13e41c3947f11e2339c1d297c90f560b0c28786130846518c53a8a070cc642f480483232481281e94f8a61140e29a21c3d3b1046e0e1c28d8aeb05f20e0ca0e8cfb0f292bae478856709d11cee03096f328250d16a888df705b90abe13683b113e60ef467a82370896)))) (q (q (ReplayFast.packedGroup 6 0x1eb41628c3e8037006c61a4ca9803632a265cc01b26c5112e00d844a994f006ca8a4b5580362d525ccc01b1731045600d81148797006c1e54aa980362aa20cdc01b0335105600d84148ee3006c3b841a78036069a416c01b1059325e00d9430992b006ca65462180361882646c01b2fe9320e00d94909903006cc004c6f8036533a167c01b059d318600d94cc988f006c653419980360662620c01b2afd20e600d8838985f006caba4c218036558a5edc01b2a812f3600d93f69797006ca714bc78036509a460c01b11812e7e00d93da973b006c93b4b9580364daa5c8c01b26d91aee00d86ba805f006c01745b5803616d25a7c3972a392d2ea0980aa8d1f1a3c295849c968f2d047cf8b41116a3c6a5a0c7230c352cce16982be95c72b8c8394b3184c608dcbdd8e6095ef35d472e4aeb873a054a397c69f0a961cba53ec4330a6612ecbf343c1878210d253ac5371399160e10685828adb12842b6445580921152164c2c9120529a6075855e8e770e4c39d499d96262d02296c57d0a592516386938e928701145e3486d90da5f9246cc5b311b106260228188927f143c62049398d1e29f2137ccfd04dd09162e38244926b172c49c49338aba3452051c0a317b524c60518cb8925f028c6a2492d81462d1a495c0a31b7d24a60518db8924f028c6374925814633aa491c0a31a1d247e0518c8c9237028c617491381462e52487c0a31b8924260518d8e91f7028c6d648f981463732479c0a31add239e0518db291c3006c16280812869160625285808447088ca1548df845259e246ec22329c12366368976091a30e6cb9441c3843e070a3bac5770ee91c669ec8d708b4f1194a3843c18876159420d438b81d64e121c4c021046e006475e42c981020b8c493418b831618f4b65424191a2236447c41a98a9254ba0c5c241047608e44978b310e32237448981a907120e2c1e0891f0316243c2ba88df11e6020401582370032239c0a9821f028a169c7e182c91f4d237e2a480d511e5237611d823711ba243c46f83670881237e49780810b66168411b823912561acc34d919f22460b1c8a848dd85e2020411d82370472450c8b882c72231232e0518d288e331c6449783c1073623ca38cc71927e91f8e0cf85652af50906120871911e5090612087e3031e244a3f1c24103564fd4497802b00321f8c41288cb1226248c38294d10f3a153c397831b063223723f1c7e3048206ac9fa892f0472248ca29951a91bb054c7c64241925e08ec11c8389033a23cc1cd808111be2374120890291bf0e2c48748dd846e0e2c481835506d2447246cc54111f523462a78549127d0e2e11d823704720e2c1c487812d4d0b7e7cf830d21390206484808122722362040c081120608dc07c891b0529020648482370472234448482df2272020446f88dd11c2117c49a48df846e443a040c9092272098c11b82390032250c46f82e711ba020493848dd92120b7c49288dd11bd249648482df08d211844994921a12a429c1868f9491bb117446e42df81ea195c16f4073828a01cc0c2491da55e42ec18c91fc8e33035459843c1847608e41ce83c0835306a438c491b80320084041491989f253aa48ac6e70dda1e52488c4af095249b2486c7890ef61bd247fc6c90bcd033e101820b019e077a042c04b010923de9a8919e91eb151c2a8854d160516362c6919891d73d5c94f81b52009238e111822113051c6611d82390e320e4246dc2e12fd9235e0ba86d72cce4bb2463cab7184225f244accc113bd22464488eaf07e24a22448c3eb07d23ada447c01b0d4a1ab4ab1486b8a1a144a410caeb1c7d15ae115856a82d719140b54809a48a493c1f88e9e8fd73a841f48ea88fd30fac1fb925a8fcb1b341a747cd8f3a51023dbc16506ba53dca6346c384461534a1186c310fd1cc67b28f7b094e3e02395c1452d391c7e113961c8dff057c22646e384560324b2546bd9f0a3ec418c8fbc8cdb03a4404466985ce1f322d8c44d1319167e36686f88547024c2fe82a28b07083c3ca456d808a172c5e587b688ab13740ac44418d9a0d2a1e0c19d07110efe94783e925510ef6b6f83e707e64bd21ddc5770aea11fa1d0c5cb2c210e66195832920990ba69ce853282d305a4234923e848f00f412341c1806e1714599823c837b139c3a884e28313172c11e41478bb606f2086d12725b24134254932c805b1bdc014c7810ead008e362910a803724941de8023077e5e0c48c8457021a243407186450ae6006c49883ab078223fc0168029124223d42a182230b0a21f442387bb088a0f44220891c805323fc01483bb0ada032c4e6402d803624c447f89210046062c0c8819711ea24542b683a12af5006e00d88f501aa00b43098188805b24943ce801b11ea0e6422a85b114d224842a0802d293a1caa016c1471236043448683ab0732249401684550b62006c47a8a69124215042c181c1125a0ba448e83bb07821a5c274814111d6089c38f832128dd160e3ce8573293622420a3c49f124a006c47a85b114d224842a08455028e24a43ce83990b0621fc45487310726167a2d8c9250f3a006c47a83990a7a15a448d8a750a7a1154492879d293911560a38929124a5d041de83bf11c5051e1dd83bf003623d449285b10a7a11540658569077a5e0c48c8147021a2434321879d07825bfc47582272e6a) (q (ReplayFast.packedGroup 6 0x2c7210cc2070c620f545b080d0841f18c41078d0701a20fdc59683e90e29083e31882db0efa15f43c58b0312c1081e31882db04320854103820f04ee0c6c1d984d31a250ece318831b05b6127c2b880d104ee06c413583b30b7e01045ac8d0687670c6c318878b042a09dc0d8823f069e03442b885bf045e1fbc16d849f0afa125c00284df2bce4d845bf8d071a2233641d9969f0ada1a044158b1f1a190c6e318878b042a09dc0d8823f069e15c416d89f7092e135c4f242778ae209dc19182770ae2125c0028325063a0c2c5d88d01197a34d213bc5710c62347c3e88b7f04ee125c18d831919b10c6e3188d1f065632f4681427785b618c413b853d02820c6c274961519b11f4606885710b7e0b6c24f863104ee341cb4f88330fa22bfc00242778ae218c413b849716220cbc68f4b1184ee125c4fbc3230ae109de13b89f30ae20b6c26a8961064a27da13bc6310ae209dc596832516cd2c0e26995e295ff18c416d849f0afa15ec0da803b029a0c6c0958b0319b127de6c580d107da373a2b8c9f704ee18c458e8c15183e2bfc62a857116de0c9c0024affab3e30f24fbc0d104ee2c744f983e918490c6e318830d0636347a38ac9f31a1509de13b84970e2a15f428c8277092e27dc3188219042a081c1078d1315fb30f41928dfc93ef18c416d82150f1627160d884d7047e0d3c4fb47158c620b6c3be878b2bd61bda13bc63105b61df43c5814104ee1c544e28d7f0ded27160a082770e2a585410382150c6208642be820f0a322d7c679471585b62b7c38a8d4b09a6375213bc06d0c62050406882db0efa1e2c2368adf036209dc4e2851f15fa2bfc37e83f709a6341c582c323183d2bfe068857d0a32585c1f88d7895fb0b6c38a8d4109a6354a4e2c631036208fc2bd829913892b7e31882db0a7a1df42be878b0dee14642724acb864a3002522d38310a621da521ca43148a2f1418e8bc8948b0c8c1948d02948730545da831f183128ee1928c10945b0c3c1858c5494570b0c15f82ad074927de3188219042a081c1078d13187a27969b0830b19e526de1ab8a9692c318c41078219042a081c68941c184f607021eac219042a081c10783d492bf0c8c5f447af8092054a282c5051a6a0c44680463181a2001c16d863109a631b2318c631000e15f43d786f10a311ebe0a082db0a7a138cb0a8bc08c63001c16d849709ae137c5a18d4f07ee18c45a9450586320cac66e440b88160034282478f8bf61eba3c2d615147115c662a80d10a7a1e3c3c2877d0af615fc2168c310eaa19bc627898d0e461974065800a800f03446a682db0a7a2584003857113ca257c5b7800502820c6c27496151821257e4af89b71711257e06882db093e5a7c41987fb08e22c422b8c9f701a22584003857f12be2c9a003c0d10a7a1e143be857b13ee15c42168755000e28ac6e3865f0e462c1c58280d50a862912515c57f12bd001e2bf8cbb199e1974391800693cb30344db8b788ae327dc4f289b70432081c2bf85711861279610c82070afe15c45cb49b7865e00124b0c0d11a9a335462a827d13ee25845d88005036a48d40848dce92c315fc6e7895f819a26324aec96112ba15044af48ef8b7a010c1e242db91de573c06882db101f2d0c318c9f31af10f566898b5302f62fa216dc3d5092e23bc4db82db0c622b2c3c78bd1101e36d24dbc2db159626da407c57f028a5afc519845d14550f5640783d485b70f544f285d105b6129459b49e5967e0b6e1ea95b315960b6c6a584af01162f8a16dc3d52b66174416d959717c50b6e1ea95b316420b6a1eac77d0f0a14f431883d50ea918c6565863115fa2792318c57b11ea18c429f8545148518c62bd88f5147e152c51d43d5959615ec5cd83d51aae28b456f8d5511ea15343188afe9aab15ec22b8a3a95bf14fc2a28547148618c45204a2d9aaa151c2bd857f145a153456f4d5797360f542bd857f1aae151c2a6845915bd355e5cd83d5159611646aac57b0afe28bc29f8a2c87ab35546d795ab1b9e12c41ea4d558946373a5cdcacb0af63eaa581d59d1a212bf655a857b0a822aca1eacbe91802128c2568be307aa2f3a565cacb0a7a081c10780d503bd2b2e58183a32b562c0c0ea81411aaa355c2a28acb15fa00145cd4d57959615ec5624acb9aaa2c0c2bd854b0a7e0e8c5654d558af62acc6aa8abb07462c0a6aac54115692c0e29e8207041e03540f14afd8afa15ec57e8b0308de2bd24cac9950a9626926a9cd990a3e37526a8c1670e3d2f066798317187928e651c8c01176a0c645e04a399472340418b8c549a9b16ec2df8c549a93159c35591368c5b5e2c197977e8c47188c31685b49a8b189431b8c8c9a7f0a4c0444d3d825612a423d4d39865e3f5a69bc70d2c9d34c63e08c5a835306440d44d2f96e20daa695c23b1a5345d48e7831920fd349e7858f271a470c6479f4b31a32641d418c916e87130e245988902822308a40884d219c9254ac7374b0b8c862c2a68acfd51f7e0c647c348498b9a212267ec565033e33f2034c0691be1343e64a81de99fb08ac9e94cfba17e0c6c8474cf781e600ba67ac7510d0e5a3ca054cf1ac9a1144b754cef88d208a49fc4ceb825611f2388caab150e2a5c3888abc943f284450b8a1b0e22287a660c7890ef61bda61fc051026e13240ac4c358bba5fa23d6c7fd1ab6) (ReplayFast.packedGroup 6 0x15ba5e2c42127092f060bb8198976b4a4c1fb8eb09763490c1978fec85fb0bf42da4a5d94ba4a925d0c27d04f63ada5cfcc8d04292e6e2b685b4972f0a3ca394b8981062d844c64b838676571a5bfc4d70d692de672783f721792dbe17c93b096d73d5470f83f71eb52d9e19390be96c70184ac54b11826a00ba571cb1115c52d8602d96b6929b17442638cae929325340a4814b129125364a6814512b52d7e5af8f1b0b723c625afc5bf0b8a3e0a5aec7a516b72e743aa4b5986460c9c8454b53882a182a5a2c5ab06012d0e5c8850c967f069c29b4b37840a085c0904b2d818210dc05482be964f10542994b2180ba31940414b1f864641fa58ec323064e43aa58bd1dd21060c648bb437d857e0df41614b11865e2daa576c1b50b8a48d22c7caff0b1e2bb2582d68b16074f345a04b018b2a17cc23e851d08352bfe0848afd807a3a6456c4aed8212024c5a28ad895c30c9481e4adf8cc22d0256cc03d1a852b2e09a80e102a529ae7c383251fa9299e2fc93a094bf438c98d831924392976197900494870cbc9564a3b87660c0a517c459145d28e61958311244d182e305841a8a73105429c458180761602516c5f9076e170433e91ef277922368418fcd062e45da2cbc67d16c5102e2e085f9076e147c33e888d0b2e20fc3dc840a834b069401749fd86520cac7ea49f7838a1d545ad49f399560cbc18b922e93cb2794191830b1fbd27967f9831723d9271681a90e3062e48724c8c1a5034200ba462c033118925868dd97b72acd19363268cfb1f19115e22b846308b225ac4ac8a5c88af29bc4b6845712b2297a4afd41d0c0a10d23cac79504f609f477a491586ee233a033c06700c6066245ec13d0d26336a407c67d1a79201e284816f02b11fbe3f78807208a12b480948078942128c80e47efae16414a3e8d64d2b8e0d9c9d84795a116479c1418e848f270b4cbbb478b8232045c06881988f0b1e242f0838b07c101a6b968e58800b0014034477d800a30d23a3c00512291c5600297f88137001404d468b800a299a33cc0050e8d18c60028b008aff00144c84307800a0c1a0fac00503e915f60028da68af700146734571800a1a2a2b6c0052e2514160029346892f0014a2743e5800a5ffa1eac00527690ed60028d8c87670014a5b431b800a54ea16dc0052a8d09de0028bca84eb00149bc421b800a504210cc005117908560028b9e83b7001433c41d7800a4e220e2c0050f290666002821a82f70d4c6e193d12edd0386115819881a300140e28678801b001403483e08007003400180b0800f4f349de4005800a001c1da8c732d0e03840bd80d107da30c20bdcc73000e0ed42be817b099a144a0bdc17b01a20fa4070cc73042a03844f980d103ae076c1fb817a83b7001c1da857d0afe076a10acc73000e0ed42be857f184a27cc0688b1d07ee307c0edcc9b099a166453540e181c22f4c1978d8a83af03845b3832f162d05ee0708d65065e2f3a0adc4db1645038600280e1000e0ed45e180d102f608640028007076a1d440708bc302b613642e886b90d1233ca0bdc00501c2001c1da8bc302f6001c1da8d4f03631364aca417b81a200140708007076a2f0c1e1880e800b05ec00383b5000a133c26e8d2d0f2630f2002c17b01c2056c00383b50362075c002849718b233ccb668ba083af05ec070832913fa34b20d8c17b01c227f461e417b82f6315469a83291bfa056c6808c01026a001c1da84d12b5e00145d8417b8362056c66e8c19065e2f2409a8007076a00140bd8b828363056c00383b506560cb46088bb5026a00145b7817b83ae5c42070c0e1182a03840bd8d1f01a216ec3f7857b0afa056c66c959d1a2219f41dc8007076a08bc1978005042a2dfc68381db094e109468d969f0362343210ac007076a00142158b7e8363201c415417b81c2056c66c8007076a08542be878b0afe1a2406881b1047e0d3c9b08303003e290c3a8817b0b3217441f28d0707d2342a0bdc689000e0ed43be878b169a1ae426786fc82b7056c18a83130622315400383b5092e001426e8c5716dd056e177815b15c2056c18b80e1182a05ec0ad421996a60fdc6a7420f958205249fd417b82820bbc00383b514722f0c5e0415b85de038400383b502b605ec5e28a3917862fa2103c0132a1105ee00383b503b230140bd8319272a37f20edc007085e0ed20bdc007076a076400383b5272a30f20adc15b0a0a30620adcbc901c2340c62c8d2c828f13449d340e1800e0ed40a3817b01c231541908c1903b24e540a38afc81c3051c0bd81db026a0384192831d16ba34d457e8007076a076426893a702b62d9c02883eb1ac9076e5168a3b1a01051e0d880e186a608543c5823f069e051c070895f06a61e2c10a823f069e051c61e80e186a6290c00383b502f61d44576857b099e15bc24b81ab03b60c8c1868b6f186e304401d86890d72314418085d1189e0ddc60f8c09095203820bdc17b18aa0c9c5da417b86462b2a0a3c3530f16085411f834f0efa051c37b8007076a2b641a9878b042a08fc1a781470efa1be41a9878b042a08fc1a78a9a828f0d4c00383b526c2301463d8c1106123062003c2150f160b6c3188147138a001a0a3c1470f0a2b7a0a3c207041e0d5c16d821909a6083c06881b104ea081c24b817b093e2c14477882b0ffa051c1918c2513e6))) (q (ReplayFast.packedGroup 6 0xc5c8044da19fa2421c18b917a8f3b0dc401d8f148c8b437490b8317205d0fee32283fa8e5f1e74397488f8f3e223a5a5c0e516951c26113961a86bb1e641ae43878e120e1a416c18b105933d62e28c0e994f130c67a4c6fab0e329a5aac59b16a930863cf8c2091831e7c46048b38d223762311c8b30c4524fe230945682df05bc49f48b39b420e223cfd1390711086e11f821a8d3315dc459435d86ba1a622bec79f2abd0e1e3c08386846700742be4095846602525a9c23b18dd29d62118b5314e937561978dd51fa13ac6194832b1ffd0bf60d082fc9d4f38dc2d588b09d3b3f1483c831722e53a6622680f692bf16ac4af4e63a35e41e41978fc49ca7476c8d3913f27c63cda71fcae12b0138ee95292850966401271bc4350836157421d4ddd8d123772709c18f2a5d37ce6f98ad09c1b0cac18a90989c1727741af8a549c130d34b878b949af75ba477543499af608dc1a44e05805e30bc5a54e03857e37ec1584d1f894a347c9684dff84f239f26fecea304f6429a6fdc2bf06ee0b0a6fcd7bd05760e0c2bd4df584fa499a6f9c39b144537c655d839b143936f601e8dbc99075c3c64141bd873e233c0de4def86c62ae26f0cde124b1307e60f9240871f0e7c15842fd83160bf41c7413b827606626a1cd43297a4ef26f6c18b185d37ae8c783f3230537a66288cbf0a261694ac2850c9b63288c1ca8aa297bf1c64887827d04ca2f7c1f3912e931f0bfc4c78300954f364c6d842cf859e029217ec2ad05fa0e323d3d6dd154d191e5c8850888971e9c22586710c8e006c48640a5814a0ac268dd3311a3650cc3f74de787060aea6d0c0cd1b41379613d90fc8c431e9c33b86730c923304310874f031537861f492788da71b4c0e24ae382822b8a36ec6dd05fd3776343813e9bb7430466a8329112137661bd83009bab09ac7d140c38172030c0174a5d94ba42da6e9c28904fa39626e8c37b0af5160e0cf85829b9f0cbc7e04dcd8f421a74a1294229adf0fb476a4583841a160c0ce8d6e9b8f3ad495483f92539371628c86d72d9d370e855927305063a9210dcb13043536fe4d381511b5d00163be80049b7703944e64db987e239526dad7f30a1e131c5f94db38316078c0f280491929069e0d385349b63401c8fd831721712816ab28a049b5f08240558b949b5b12640864da782ca04b2557cea724f20a0c856416b955e2a74561816b151927564ea89dc941f15342a58a0e82f705ecab046b18ada1ac21ded6df077a4ad41f692d493c3010c77b436186be0d844f04a3d82de28f2249c49302ad369683c91af063245ca6cfc8b71ce90f5602683d4947f3e7425290fc8a7f14fc51f4d9dae8636741fc83f5249d367674f83f31d51366e37b959f0df9235e46b85189b33134c35a4d9787f2394a6cac3ed07de39726c8d2ef1b224bec1fc8ed29b230fb41f78ef29b1f30d49ba4d8d96e2146233fc67f21d5362e87b828b1cb136261fb8e829b0f466c73983f723293616843907b07d241e26c1d077233e0cbc7e14d81a3b20fcc8d34d7f80863e1a6bed1d9236e0fb48e44b1d8b8a398a38bc1190e2d2b86b2e8b1d15c135ee368834c9af31b441a84d75a762571a51ec4850a0d1c5e08b81d70d751c4e1c887130e2d15c62b6857109cd002e005854f0a8228f2510c713072118463c0861093b3153c51049d593a227644e4816b13a935c6a3095848c2318443684d6f8d161c6a38cc7192d625acc86b4d698bce16d26b2c56d2a6905de00e81769ac74ec4a754d5f88264e12651d6bf194627c2002c00507c5357611581de9ab71eac0e2474b8f020dec1a8473f8e7e1d2a6acc6d10389355e1d882d9270e018c69a4d559a92155a6a9d6612165353ea8883e09a9b00141ef4c7ba16231ec7fe4d4b8f4a0f926a0c05126ed34f616883509a6b086c12f4d2d8686071268fc4af0fdd346e3f784b3266126de4db89dc8c03180438985b48da72cec36985b49a2726244c09557130532ae9068317203527ce65589f32dde43ea688c51b283e144a1c0c227070130de2a28ac493372a5c61b8ace932b265429f854113353436113894a9a17006c6604d07a9020e4438bc7170b69340e20a97309a031e9469b45298a52272a3a5c74b038933ee4e5843099e754fc4e54ce799ce12bc258925299cf4934259927a99bb12b47fc4cd98efa0f8266accd5203239041f5902699ab33541fb83e91c6d335671a83f12019333e751926707e24952368c6d50da216d265dc2c5010219543288caf8796243264dd7052c4931ee18b91f298e71ba437781c498db3da47b083e91ee931965d2950705b9316630285b482ef00940bb4c5786323d125e0c13f11c126764ce924a8e930c6c0e781c717811cf639e8749038931561b58c4f8dd61bcc0e24c3da762146261bc35d13b9028605080f6986b133421b4c31a6ba04fa612c6bb185e02aa60fc3f3247527b64f697b325420fa49464c19a2b645aa60ad5532f8130366068eb7182a3aca606cc0d25260fbc9504c0d981a30561f683f91d6130469208e9d07f248f25dacc8d0ded22464488bb5250530361f8928c97974e145e54c05980a3d5a604ccc12b05301608481011d65300611f8b1307660d1c34585b497d31e943ab4be38a1e53aa5e9c7810eee1bda5e7d6a1179e39441fc90ca979f0fcc1fa8e5c97975bac68c4bc9891e) (q (ReplayFast.packedGroup 6 0xc0c679c323061a41ca657c0892dfe115ca418c2b23765bac532ca6506c130ae22b8dea96b30f2c00d856e94cb008c3f29090948341d47e0831722dd28d682f8d8093eb3f141f98fd092b75cbc2b64871946a256c2348a328d1f181c3298cae88af520c438845704da19e6b24953f170a5c6a22bd0650432520c438836d06d20224aa596ff28261b34bdd97bd148203e433c868f08ae54fc32994730d9a5bfc1a8953f082237548dd468f86da1bc437997bd06d20ebca4182f50d1e5ebc4fa8a6508c6298a4fac369075e0db462786f32f7a143ca7595c12ade37446fc46799afa02241b496ff28260db436697bb2a965ef4520821910e20bd44fa86792ee2293a4fac2192f5e0bd4832836d06d20ebc044954b081e104407586cd2f765ef4a0996ff1482127c2ab8b5918e60f2c3e589f50bca0dbc615956f084633ca6f3ca6314ca11a44b44cf38706394a5efc2fb06a121c61b683690d9a0864438826d01125ef4a098bdf083e107402580872c520afc6fd952919e657526e7c6f107792f7e04494832c9209b44ac953f2f5a2f7a438c36d06d21b341d780892f76552cbde94132dfe290443882f50096021cb148dcf0de235f26e7c0892dfe504c0258087076a573417a954b0432520c6e789592a7e193c6eac41f1c05373e4e38a2f191e05146ea8f8690e308641b68369075e0224aa586cd2f765ef4a0996ff1482520c4388dcf19c608ac2078de70cf22564a9f8c812f5a15bc1a8843b0d12314233cc6ef0de21b341d797af18e615b433c939b29d657041a8859911e21c3c35c4de7882203ac37886ad0d4a0f2c62389f512b253ac8314dcf8dde1bc436683af138e373c6f391ba9bd3182c70083e49bcf01846fb95330cf22fca6e7c0e1145e05147e6487186da0da436680892f76552cbde94132dfe29044384c91828a0612520c3af14812d6648696ff09ce32445ac89590822174c57196f507ae3e9a5accea71c6e5fbc2d1958495c319748ed4a6b85fe591a400c8010865240e5ac8a6a90e3398c1f98c8e85930cb48454219843209b4438948305920d4c1b08ae10096567cae680892f7a330436280f912052b8621a8089166e504cb7f8b1f05920864136871915c2363e19197cc95c30864164826d0e3209e404497832dfe0d841a9948310e210cc04480f904da115c3c48cc10c7a133c6f44287850e09e487342c990e20b246e78ae10096567cbde8d8f2bf616747fa96469b9f0b24a4184350096021c5b096488593520c10c82c910e201b4570804b0b9e10a41e680872b9a022426a80e116c25924ab5863d1b9e0b8c76a81451381373eaf082b5054a5f244758a0295c3086413696d110e2520c10c826d01122cdca0996ff163e2b841b686f11b9d32161158c849b9f1c64b548bb5865e5f3258fd7bd1bce0222570d7832c910f9e1f3902692c3180434a4625862a0cac84a4267830a089ca1e421990e2520c10c835306c20224bde80f90c4a0bd4025959f2b9a3304133890388ae57ec5704637963e3f2210cc0892f7a2cdca0996ff1bce0864bde88710c4a012c6c7959f010e16741ad836d06d21bac7fa96288c4b10d410cc8710432022402597bb05ea5e0c2e783cd01c21354ae684292b3e520c31297b1145e323c1f68f2f036a3f1a312cf331f92443c8e581b514050d6e83a8dcf2325086684e835b0f4a25841a990bb19822f4c6a582190c4a18dc13389031769258604496ff28262cdc4b097bd1bcf50141da87ae92c342741ad887112c234567318c8f07e63fb2647cd15210d2586378874f20ea3f04194918086b70d6c5fa91ba86b725841a980892dfe42744389483237633c485f80230fca13e4287835b189a2954765846306463f22520cbfb14820d424b0c0891f560da4438909d0de61bacb7f9413166e46ecbde806119e242fc1a884f90a1e25841c58ce30f0608ac29d8c8e92c346ec4b08cd90af637446f350bfaa665704329838aa1771d34219509d86da3eac1b0c36113820d8c52c5099a8ea425e15283a4948301245208472a123583c626507b826e1eba82ec6a9042921c604480f920ba09b4bc1887120cb520cb244871a62e438c7b8930110e211c26facdf5214d417e13683bca0bb406c17a8d7ca03736048e45017826a53e2809c44f089a54fc101821127313fd66fd83049bab09ac6ea91169fdb41fc7f0cfc91fb30cbc8e74fd78c1a18246394fcf9bf623c268acfd1065e479a571cae31a293d9650d94b914212b4e0228f648bdf17bc75a8ad29f873ad452b4d59875e35620d9d29f1ee606cc81b42af855e54fa171c2e314493ec60cc82d10fc9257e2d1859b12bd3eae8c1918907e6463a7d4d189231e0fb48c24fa7adce22c27c0c78309760f1c29b8695188e272a7bdc1c5174a230a5f6cbed149d3da62ca8c6293c300fc4f04f65807a010477f419d833a029227dc03d09f51a3e7e7868f11a53d6e3c087770de93b163c48ec49e37114c779c7890f061a546234529886a14a421d4ee589424cb276aca5513825f1ca61435b949e2a441ad89d69da7173c1e64a41845609da347d5c30efa13e43474a318b7e48d2517ca31145e2902765d079210212a47c34ec58f061a5275ec8ff19512eb65d696ec8a63311c229452b8a6214ac2194eb58bda17ac52c42e394060b8c5084dad893e36b26eccdd906520c447f34dd9a3fe) (ReplayFast.packedGroup 6 0x34be65c8b9d0d291c0e697851485c70b8c562870315a145c6a1f8bdea2df27a45608d511b812f7e63c8d7906d52f0616b820b04222f02292c52517bd45ae11f8b12a2b70a541b3850495672aec5598ab52ca2275a389c24f049a32a4a408838834b0dac19d825104a60e9431d8ca90e2652040d2515184120de41a8514399760b6261bcf5b072114fe29f8c36a27f5a9483f91cd050639e289cccbb225f23849c3512da10a477c1418e7e97bf230416b821117be23825fecbcf17fa42ec11e832b0ff243ec4188b7b22573b241fc92e2a24f24d45bc818929265522445c3131f291e9e3d3888aa24742ecb3844e3a6c2079c27151218a9e5f0a88ec46508c625b288ccca9093a0f5c976510f8d26138267bc0ef19ed442e0318452a1f755cc992501d9eaa0cac86046258da614220e8c6252f2507260e881c90331403e194832b20392ede00a8bb68547403c77f82a31f6943b69629311094e4c9286bd0b523ee0c64945438583320e147d450cd972a0d42864c3010b0543160dc8a30a17724d42e485bf25c53b9e77390bb218942669999098a18b43148675099a59e128c9714ee7a20243b48644ee5a6824b6c253932e9d833b9c76084a31d91298e53184ad2131298e77292d8940b28145314535833e14d2171cad115562a5c56682e3157930de61b8ad09c1b1c3c38a491d9c1a247251cc31114720cac250920ea17712b425090f2a1430c04b978714a13b00fc78946258c4a5e52706ce0d22020c449194a61a13a428418a8a60a14348bc18890faa13b4ab48fd831921711b4e3c087890f1a1b4a84cc4a3259529763be85b4932729744c990eb065a3e52145d65b151509fe13f828b21f93d56b2097a525760fc49714a098aa22822757cad128d62b1270fceaf02023d52602cc050212042c70f4e0f9e56465c0818e72901337cc23286de8fd710ec70784348fd304d42bd467590121fa43f5461f8c3e19d266cc51319b2143284bc9db2aae277207bc01f01ee04ea775c6c91dd5424639c8746a0ef0f5c289460d80ea08a49f2962487070e0c3064fff89a215ba673c0751381187e30f8e008dbf1b7c4ab4cdd99ce3fbc66e8ffea0e354444e5499ba93211944cd4daf842236ba567c9dd06c62b3a834ca4b072e296a831c6a70d5e16d27d5c44104313e9e756832f1c610a1615685b484f309e41428e5496071714581823c843308647e54e0f881e15ba306c60d0e350d3eb75834e9bff37fc8f643dda69a3e9c7d5919e869f59541ee8e0f0bc20d3a775c6cb07c5182ebb9860b1dd60fcc761460b87f20fd496a409f813e182a82fc7652cc5409e195923c8c471b243114fcb920627026ffd26b0632429a6e1c5491341362e6e18d8b04fe37fa311c6c70c453f0e187907297632ec48504fab864a41da7d4c13b06093e9e9a6918091eb311c226453f91ea152c29f4ed59daa405258fc31723ed1af635e8b1f062e0cbc8a44ed5a18e0c5c903464d8dde15b43264ecba02a40fc25090469d4f488418b90e69a0f341c1f14b85970a2952729caa3072e2b42574d0f920960c5c9164ae7a3f20c5c8024993865650ba22ecae908ba26a42308ae688bb11742348992853f4eb414f4497809207440e484969bf35dec863473b8e7643222c5c58b005d19fe33f90949bab4b2418c92048e774b7c18c9208874f11741d3464d8e3631ca2c1c73b0c9907762c181dc9b1f376485e4af58f461e6c57a4d078f961df20e9c6572f21072e0e981cb0331021e04480cd010d20f60c581d5107906860d08d069b0319748f04d1f8cba3f4a68dc78d0efe1bd248bc9172c992b868e48ae123b118463c48610999b1664a1c4caf860a5cbc2bd4ae9935a2c1c22f8ae885930b247c3413b827204ea324c6230c92179a13bc05504ed1fbe68d87ef0962347a291c2ff0a4531f62738c2b83ce27ca5dac14514052c7e83490708bdf17bc7e149d19ff642bc18b91f092070d7c666477584ae23fa362c2bf212e0b0a243cfc509423f2a22bd1a71f9a12bc8eb440d86062b8a1aac765119d0b8e3cd86410ee908661af835513a1021e04496ff28262cdc22b8bb50d8a012c2068219290601b420e80872b3e2c7cae68d5d2ad60afc16182e3076b2e94638909885c70b8c51a971b12062702043c6c501125bfca098b3708ae2ed4025840d290630ac04383b5040e4cec24390349857012cae6956a976b1b1420f82189207237452d46c58d8a115c2068089166e504cb7f890293f31e9437b490384da1c6458f8d8e8d8b115c13696d106da0da436286f10112504cb7f8719075e09b420696a9163e2ed2362d05f08af103422b80892dfe504c65b8b1f0c6d115e20680892dfe46241b6941308ae103483f8cb70de2473c58f8679865e3f2222bd1c9081b240c206804b05ea115ca4195cd0d8a19e2481c40d05ea115c044890313f225641b08a658f121dec6cd49f992060224b7f840d08ae012ca4195cd14c9240e20682f508ae3ea21adc90306b5103622b82192906022459b94132dfe1034136906519c654fc4ac822b2e360b8cbd689f90d8a270451a8a5b199a234251ac63d057e0b0c1cf95d493eb1a2435c440d81122cdcb7f9413195e338c1158a3508ae086461583612f762c7c8dd97af081e27d428983d712061bb42b6841116b2103421d49f580c25ef41b0850f07c653ac2d28c7d13ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334a098b37066e021c03f828f06d61eac1a881c504760ecc0708ca908e613a4211855d0f960bdc5a98c24868b0e841f99104830f0cdc0868087051e098c030863d06a6020c02484950de20d9c0c384f90a1e0d1427184e791a6394a271c9e927f62b043b18da71f750d1638f83452a220a9415a951f131a1e9c71d849c892b138c31d8337021a0e24043828f0c7a1252271c10d066e018404180490a3213e404382630c7a146c24f84e90ad2138c729851b0ad214f41a984e68a5728ec1b244e7ae3227a456487630dbe4ffa271c33700c2043404180490a3613a4043828f0e3e544415a898d1c1d126e8d183a120fd125628c84ff22e110361d682fe830f01840418049002e0f3c03680f12b8216940c3840c821b043419b849517fa5ebc3c4808700fe033459084330a122ecc08685ff066e1774bdb8657172e18ec5fe8cc7121a0daa24ac10d0bba0cdcbdb8657172e2ff42ff863d00da0d4c31d8cc70a5a406a094c2a711c1043619b812901f2018431e808704c60a3c03f810d019a2c8424a8a4906ce1bbc273849f093605bc5f9817f176610cc2958239070a272a24dc06109ce127c06680f9217e108c271849b056a14aebda852b218e3d8c96a967b22b114ae1f983a121ed127694283a1216d126e45883a121c60fcc87b4495aa6a333435a972107c5043619b8087025201fc030852b06ce0334590810d09365c845f9816f2c72079c24e84eb14d2108cb998494893b033483d8c5327fa51846dd449ba17e54ccae08423081e169424e410d82520cdc043828f0c7a098c03f852b06ce0334a098b210c5218ec68d855f021a30ac5f944959c0a0ad42c1410d819a504c07c90bf133a54ccae0840f0456169424a810d1be22adc2b897b9056a126cb7283a1175d15c64c982b52f6914ae09483370c7a033459b808700fe2c842958061010e0dac3d58cdf2f42071480b857b1ba22d4c15d452b819a2cdc043807f164201fc1b587ab19be5e840e28571273614acb3145718476018485f9533081e0e1417b8d068abf022cad093a7045600ac4ce857f0ef2189224dd0c71ec6448c8ac4385805e33dc6af4129866e018431e806d06a6021c147812906ce020c00b8049070a5e1c314849b111a14b65608fbb13d20594be394e52d2a2612273cadb18a214b41f1449b8dde292403083b109361c7c1a282a50ada0844326817f18a10e1603080830092139c2b88c7d1a99061e5608fbb13d2061c6e04129866e018431e83850b9a54d466686830d0e020c1f083e30092142409482110abd22c6863920706224a1a2b8cc2b0219139e24d871f2a220a9415a898f0b050e1619b80610106012400b8087051e098c1c4863d06d60ebc5878cb909ce13ac31d86290ad215743d5822d0ae23564458911916e205d4ba88384997332e49fd8e539cc6323c1d083f320fd35369fd8e63191e0fcc8e44b0f89361c7c1529393161d32e6bb88ac12c8a2b22611d019062e482a5fec5dd2b81066e67b819b089d2f2e13697b72a22057a4cecce31a991cf614a836c866f5d5419b407b806e01ea1a1c71f2b8d0cde19b82b52ace346438f8343233e236a1a1c337056a346438f956711b60cdc15a8d190e3e559c14a815f047e571cae483430e7a209c3d5899d13112d5e378935694730fa4746482795921a6c3b1449d89c2209c24e4989a1f61e5689583f307ea3bd23b1d5d113111cc680e88908e3f51148bb40f1aeca03c407a83de8c4f2304a4088e0866f0d4cab3973d0c16308c378862711b627a41b38ac11f760cdc23296aa866f059411390fb065a0c5438f81830ec60cda313c60b18461bc48fb973d1a32559c0d591fb056e2f3c85d8627065648043ca898d2a2211445fe842312324f3c51c87308c4f47ec15282b70c16308c37986eb07621a2c37891f71a3206ac1c482950c4e0b4416985e529d65bac5e58b99084647cca318b5698472dac1c4956711b6559c0af860b2e7a34645e7829506560c449aa8cb92b921eac6b2979716f348dc1f9920e96d759dc1b64b5782820d4c13183672a3224746118b6b21ae2de42e59127095a2d5c91a4c239ca6308cbe39577132947de8fb91fb23f1480687d832b179d47fe808903907ee38e28fed7dd23bd47eea228d1922ef45dcb7585992cd147de8fb91f98c7a559c36f973ca3ef0a9431e87a72e793b2676483191d15424e845911704d23a12707c4cf272a264a602cc051c1d1806300915105f20e42809d5d5202506de0db81b91e05209e41384ea9dc73bb42538ee29fbf465c8e7832b20fd2b9e573832906223f7a72fce610676424a6b0c795220a358472f46ddabbe1c5416a86dca127424c57151f3aa3e157cbeb4a0f941e28128f7c8c10916238647082d693430b4c41c4997932e26a42a289a0a3db0a2413e8e5aa36f426c85e8315220946a68e58f7302023b6a36fd3a50dbd0b6e16d82b0814b078ca0080a4a34b46948d784a3235118e6bed84a52fbd189e1d886270c720a5415d824b173e0daa8d3c039008638a25cfc239049e0b4c5cf519f852a0d9cae347318e6248d440581010e6134be19d95de99730db428d86270c720dac28c93550da2094c65c9063090634ba8ccd4eb2736571a550caa1072a28728c2c44f089a03ccbcd518189f212628bcd7672f92090c173970ca2ef5114b7588c12f520b5a8b9c3f71cf1) (ReplayFast.packedGroup 6 0x6ac24f80510852173c4868f5b083e10b4314805718de236c19b4057810e572c48b85b107121a5402b85b511b6096441c40ed81da014c070853b0992135402883892b1e24347ad841f06d2054c2398207045a1b34012813103ae1a541a88ca9122e095c74c40ed80a60db2055c9611951019e7428e7f094639ea029c0e100a2014c033813502a62e2c1ce85712f1e5462033c053056a18f4070842d083e01440a08353187e14ec26a81a5029e071c0e780ab052a0ff4033975e81570e249d1827680cf0e2411f83fd16261154033898d005e02ac10880ed0a0e12520d2c2b50c7a0e24a858153074a0a540998c3703490a8e9fd876315820e044f4405381c210a402885cf085a16dc15194db09aa18f420f847326be014c27d85ff052913ee147856480a711cc09a826302820d4c2bf82952a4e014c5b08061131a141c24a82c521c64ba4898931b1ee217242ed84fa8aff0d4c1fe833b19b6115428382ff0d222634a59849485470a8c070841f0a7613542bf85ffaa4e2d844c691c88aff0a542b2c3fd2ebd14ee5d480e0854718f4070842d083e10a42e78c3f054514b612689a0893b152c42f42a380a205041a9849d052a0f3426a950b2746549c2738b2126b62d8403085070546263424a449d857601440a083532b2e13541fe84552b4a12740a7935f0a0e263424a852b849a20e224ec2bb06a6054c51e823f16260504116898d03ae0b4424a4455aa7e1134486815e87fb5bac2289198877f26544cb43379cfa47648888f371b521f0c67241fd9d0a479c79f908b020628c202bce7920fe46cc8e5917523823ccc8e3803700ae07f2151cc971d8a3082070c33701c2021a092c3bf250d0436152917881c30494086863d01c216cc29540e1893a0a8c31e812501921154a308337051e0ad4af083fd0dde2cdc070895b18a1115611580c9066e01f403f85cd051e062c6d9882d08aa27ac09884dd004a2f7c62895fd0dde5184a3a895a893b0a8c092810d0c7a127415c82b5074a504c9f6852b9b9e54d224ec2a3019a062c1518125021a18f46e783fd8b9a0cdc14796ff22e10a8e09285cd066e0a3c086863d07120a8c9d183bd0de20dac63c8b4d0da258a4ac585cd06d631e48b886b50da258a4104820117b50a8e1c481250b9a0cdc147810d0c7a0ef4378836b18f22d348b89535199a1b44104868507fa0e34296429f91820b5c1058a20830b1e9c15286de824b0614092810d0a760ae459b9413053e0a8c1ce94611aba0ef42b283670de642841b242a3853e061429d82b92dfe0ad419b8125093a0a3c131810d0c7a0e941b783bd23761c64b548ad3047a1fc43fc937f106215fc1b386eb06ca079c28685ad09d20cbc211852b054516b628983bc8aff5bfca098b3706d6057c3a58391067e356a14fc1850a760ae4b7f833700fa01fc24e828f021a0a7c9fe839d01ca221c1de87190b5a1c0c375857e8b5b06ac07c8263093e48d41d08f611ece0fb47ae457fab4221aa14fc1850a760ae4a0982b5066e01fc147810d0c7a0e940a9847307225204015829f0f063af41b54185824a043431e818506ce46ec41396a8830b049419b810d0c7a01b41a983bd23761c64b548fbb0ec62b04197882706321a7c0c286f327f61f4cbf9881b2a1a37022b8d5270a47073c0e38274824b0cdc147853b056a578416b805b2a4e080c10582b9021a04941ce81df0ae20d9c27385228ae30ef42b2c8d706d5049619b828f0a760ad4af082d700b6549c076820b05b219543c182b92a221e7c162849d04c6043431e83a5072215941b381e709ce020c18180310b3a29d48dd87192d5208f43f887f90f8a20c429581251ebe4af45f291548acb0cdc147853b056a0b6431e83a50caa1e7c1b59717195114ee08689ed0e320cacb54452d8f4e27b2295d39f2f9a0f9e1f983e689cf005cb3f449da17624d486785bb219512564f497c722dd04969bf87fd024a454c710910888eb4ad4710912887fb0ad430083a4868b33dc229429f8f5e0e9409981310e960e420c3d001065e4a2a086c337021a0a7cbd78187068a1bc40668800868b0cdc14f810d2f6e061ca3085dd2b862ff4bd78783010e0a3c131863d019a10cca09853b0ade143c2688bcb09cd0a7e086863d053e0cdc378851909fe1734043828f2a6a2d342d98bde853f0cdc0868087092a0d9c52486f3051e061c03f80f904c618f41a980cd166e313c14f84ed09f2143c1a295852e6616941fe81ab27fa30bc093849d26b622ccb2484751dce42ec91a8c571ef1127606685650f9632141ce94db2c9207421fec3670de6022c1fe87b50ade2734012852a87fb0d9c1d290c8868b5184534808b0fde2adc6f8834508c616b21a2c49d1166591a14fc0cd166e01841e7806d2a66570428990bf28c229a42d28403081e341c1b7829f296a079c1b2429f893e13a40a08473053e14b415a8571137206143e987d910d220dc1fe83a107e60d148438f1920de2fbc12243fd9b4a0ff4331800b1d5e288a2b8c73b07420fcc87e455f88c6002a296c91d137206143ec88370abe369486b83fd0a5a37ca2afc3a107e646da296c66300150a7e24d81d1056a138c1d090eb20da3c4c83090e5048a0b1c14f4495821a0cdc31e81870a3213fc27c84fd00c2125428d447588ea138e6ea90c288eb24d41d0867f21c23c4c23a847a892b)) (q (ReplayFast.packedGroup 6 0x3fe213fc27f155d26862cc97e0933b14d42864997897204fa49dc93b25c9265658f90b4931f0fdc904496192c23a5c1f98e8a92c30fe41fa920a92b73b8472a83191d2124864f28920926b19d486083251ea9245e6ec8be11b1d23ae07082be8f1747b43c548d9a266374c6bd48b7916e440c2e09104916f16fc2dd85b9220d22c658e90890b72421a445d33d110f0c64915487ba4524ce418c90f490e337ec5a28e0290d73bd4720832f1cb9219e5739095111642da431c543158d209e4138225130520de108813f19ed0ab615682bc904f20044ee481f93b25d8a132cd9f116e39441328e64890b009424286468f971ea43e5481b8496544216ace2d05aa3a12405cf1310133de41978f02900308a4686440d881a28ea3eec68b14b91f6e25684a123a91f4e0e381528f972e9c33b46d58daa07d23e1c4a524911ed67768e9306323962143cf7f1e8e0c6478a427984f237f2140c281050e37d2140d1cd20fe0a048c447ad941e2824539478b9bca3bba3bacee11ef204048e7475f8c6a03823a5c21b04c1160629a8508834b46a42c081a48aff0564ad0857e8e77474425391e28e5b18d400240a185a20282393d0991dc9087610e929c84ff09fc77782811cb51c4e3448ca88e074bac76d83f126390836196855b23e9034610680d0854309c41504655aa720cb224ac75f092917fe32a877489271ddc2ff41a18056068205fc0bf2a79068e0d184928dbb1374b7140c981923212369c79f16a91afe11d8b108d3308e462c469184621eb20b4c7a302d119361088dbe8c4f01fc612440b8946102a312c23b180107fe026878a81a307fc0684601875e076a1d4c3a90d3117fe3c18dd08bb729b42a18a708b6323642c6c2531951162e25f9180869b1b441a641e3992a078a0dbc151029e00ba0d9c1b70365160608581091c4d15fe098850c8ae34d64929434d9b5e0d32199c333222d0c5618a90728a771f7412a878919050d8e1728976865b0cb41b1853b16ce3e3229dc321063e3e82196cbb11d6242cc1968f8a8a6b1de436943998732281c1908325216d0e665039027214d0d8e191831d064a402a17ecec110150b8e18182fd06010a8e56483631581019e03383992de23e6210ed0350652438a0c2c2170f224e12067ca7d09124e72033d007148642e2029d385089e194c1f1400581c218f420f8185056a0ae405580530b9e08742b882a315c63fb40678c8f000a019c0fed05f119d00167f68c8f0de62b8c1e4850f171207f41d6839d06f60de411680051ced07f664783a51a5e06ac73081fd07f238b416ac32f1c91019e1e682d51a5e398414a80671bcd0b5616a806787f2019a067c053030a038431e841f0ae202ac10e82a31fda263457183890b9e033c1e484e5027b1a4c09e8524819f038402980ab030a18f410e8571054613ec15a841f1fda26342e7937505aa0e94067890d27090b564c6843d06de0e743b2858110e20efca6e846515dd0a8e20f83930c260d4c15189e911b65f1c1b38fbb158205941e482d505de079c272850f1b82543440f888510ce1f6cb12948707de555216ad6471712467cb60421d81c2014c0c2863d0ae2184c05582b5083e51144c6857f0792173c2c5858d09ca1bcc287821d073a189c29d82d506d108761e4944507620e4c1d28535043a238416b82032a4108761a9898d047e0cec36e821d05c6344cbe385b1212e555ca728a948b635f1c4f194e51539163645e91ee8b17014cb234581a28221ec8e242d5871208b416a457f872632b42bf839d2c8e233c29a8ab301db03b425884a3206515fe1d28765195a14fe29f8a1d22422aea1c0c5bf15fd0616070863d083e15c405580530c2610b4beb8381079206142c08992830b0aec0c28993131a2e2422888db233e30321c0c57f0b1a0e042c0c8091b0515fe15d81851326263422882a28ae310a4070456586ce0a54169974487030e048cb408580be021229dc33b05f2230227dcfcd23ba12c48eb42d58c7a0ad415c824f049a32a468783a50e26520416a858a815702ac1b643819f92473c8e58381096228da27bc4512c9a4612055c62901c210a4216841f00a60e242e780ab06d61b4427d84f7056a14ec1ce89a706a2233c14a804b09ce020c18280610cf65f2c7f097b1191e0fb4797913d23623f1c2c091b48a7713dc07085cf0c520e241b586d1015618f41d29151075e0a540258083045a09d2292ccf7188e4e1227dc0e10b9e18a41c4836b0da202ac31e8429085a107c029861306a613dc1c982b509f60e744d38351119e0a5402580830a4a2d8488a876315822b244138dc10f321cb419b816707a254c44bd44fb86d6173c1d283890da20a5402580832c52149403082f902be35a227bc0e1083e014c27b804b01062d844c6899289ef02ac14a4381a39e1c9c8e540ab8c520384216841f00a60e242e7828f07020dac9aa969b0da2094412989f31b8a32a431e96eb123202ac34a83a50f064e1428d820b040603bc5ed4495889a113c031974488ab5ad4b2383f91b6d0e0602993550b050cde35f816710c613da199cfa3065e416a13bc2770076010478942779f2a00f478141b7836e23aa121c24315a90966076930f095640da0d2ce7f02063ce2076d03d262612949904057a08e4ce4255932880a7038429d84c909aa014c076836906da1b341998087029e) (q (ReplayFast.packedGroup 6 0x2d9c82b4ca1913a229c9c187fb26fa31aa5f7c2c523312f6613e8fd49723098c0434b6787f240f25a2c30b03992cee48697d2967336d41b5414789ce051a367c6cf1a051a2e5ec832f1b95077e105820303bd18969d886252ca908de2e6806b0bca0f8c27e83e12b9208dc376868b0b6a1a143448b3b0cae1f42595c4d7016d26765c8899c8017002cbac4a958a9e370a2b8c3f71dad149e293857124f5149e293926d094e4932293d3590946492222ec0c10d7d0bd651295f912ad09beb1183a08197015422e968708ba4f5c065876d015a0cd41378b3905ea149c33881cd062234ca338c4a70741149e06580ad066a2ce417a8de3063233b222ec0ad01962ce417a833508ba19c4668445d85ea117470380ad019609bc3b6804d16ce127c253852688bb032c3b6826f015a0cd417a8b1312861fe4418804d16ce2d1424f84ad2b42378a137c263010e09ba065c0cb08ba1bd610b82050245117656a83b10196236c17a842119a20f0c3c38791042e1dfc54a842b2c0e32dc9c28cc50e461172065c0cb00aa135428d40cb85ea1dfc3c686f5009a135404595e503aa2fbc065808295ab1e443bf86768ce30c6464e42f585ea0ebc56a821905ea563c68b80cd0f221dfc1d88b2b19420fdc46d876d085a19c256ac08705eb2c4c11f80552b6e0a4a0aac04d02aa0bd42734527ab42375a1ead5d90561065e0cb852685eb046408b83d522d630d20c2c4d50115032e26a80cb04560f342d0859915aa0bd403095852c7e31846d98ce3083a061256ac4d50092347456a457f9a1a13541e685991a3a144c0248d710afd343627395fa9a0f562c02f8c3499ff12e428d43c181aa0f02315cadb0c551f4e09987d299b73ab418c8e86998f00f4aed4c03807a300cb454aeb826a2baca8c481f903e5f12644c1452db52de63bc833f08192c46a75953f162114062e884d3109d0e068358501070245848aa83f322b923be26980b68a0339b4477915c87030e048b1959f22bd0e061c0850091df0fe48b045018656453a1c0d06b07020cbc7db4381a0d60e04280906b1912148c0ea8f230b92021c131923501f2549a280c1ab20d60e06025832f06323edc239914683ff014426a94da839b489491b8381039a48dc9128d07246e489466d920f03fe012c1c0c3f91d3507fe84f8501223648dc13585bf244a33fc1fc8e9b245e0e0491c88ef2cda5a2c7f58f4b2bf604c40ff48efa44a48dc1fc8e9b05ea427c2808293070248e48bf86632236176413585bf0fe21fd43f9937f0ffa4edc3d882a12a2e17c48a492190db208e4054836b19be4332409c04926e5140691b909f22fe09f45bc920f03120fa490a85e50ff220c440980f911de580428048efa46e2de4477920e99330adc38f4b7996f248e4409917f244a042464c4b79a46e2de490a83ed24492de65bc9225198e486484f917f246e09f4a8b889d1a1a229a663c81322fe489408484211e95204e6638e9b010e48dc91288131a0f0fb490a4813998e3a6c147923722fe341c91c865f00be427c13e85e507c64ec4ae38343058a0bac40987f308e23d2c15991f49a1b4e0c3fd96eb18d610f49be4d07a13e45fc91b827d0b7e336c907842d244a3d2c20f8aff2431336e91b83f32449331e91b83f9244932e636689f891df0fdc74d45019fd623bc28083e9245e570c90a41cd839a48da64cc42d1e950e069128b79085a3d2c20f9219246e45fc04382630702427a5bccb792449325e1478086839b48941f683f3242a2e0490740d1840e016c00980d1039a09d264ad68b11721fcc2c895f4990b018428790bf010527f62fd8c628593360c4fe82c898fb1bc446c4c678e0224d262dc0932a8a52f4a584c599bde275a629cf8b214612a48544c37979a5dda28ac36d0a2900a63bc80288c2f403c0c3451586c2145430b47db93c20f1239dd1a50fb61cea61ac293010d30be5e9875498570d3c66b4c25807a566caac4c1d807a00dc70e4c0184c6021c0bd47e78de21f9a5f9cc5b297a303a5f7d16b05292fa6024968097af01240438bd705252f962ce859918cd06460c8944a97c308fc589823720b91c260b283570e111bde0b395308cdf021c73e46238dee188c3374bb381163f325d8c087023d048e0438122975f12fcad044c5898a56821a5d70f06961a242da4ba79f560d824f0cad313c1157e2af97c49737144c5a1c6cb16852e5eb90805297130afc04e82ab07492d9e3b683a106692d568c183a120e928168c19075231a464c25683a08f5b1eb45024b4589422dea58fc1c5067e1c5258ed17323452c46ae3910b04c12c3e24f83a095df45ec737828320e520de105883695cf544432b8d2c95ab15fc2894ab38ef23262557cd8923591dbe3b7962094431e945108e0d17d12a7681c9325065e439a0c3c18721692a562168e6894fb198c6c04a75986a10d2539c5cf01c129c62ee972294db29b41fc83ed1d9d29b697b83ef1ddd29a653483f91add29a697e83ef1de90966770932507e24bc2076c0ed04b1297615983429487197c1754a3d8cc64cfa1c1c3b30706071251dc5d9049128de0ec8ded039128863bd87830ead283e2e294672d15283660e97d4941717443778fd7173528263be83e28bb7176c5064a079d8e03824f2ca0b27612766b4292e08c5b18b491c9107062e41624e6c23700d600ba4d3d24d1222) (ReplayFast.packedGroup 6 0x3422539cb13047e30d414ccb13047e0ec414c94832756236a4bbc39512ed2676056899c94d31d7c1614a67a77a309a50fcbbb143e2e4c668832f1815287e64e83171815283e61295992a8927861d0849f164527564ea8b8b19f22784622805516560c2c68b49e1988a38444ea8b8b063233e24eacc4517e227547088b93062e33e24eacc45065e2fc2288c4f90a2126760658b6893271a1ca5a48dd89f2501a45fd0712ba9214667b844e905b14d432346e5898e1b92413c6f11b312006674814c859f0b3c2da47e380ae12c4252932c88d747fcb9f91ff07f211aa3e6c4bd0a351f2e66f83508f5f0d9c4598c4e8e4313dc4c64717a26e31a2388c9e70b32570a383cc4327360c0a367c0cb0e2d065e38381968d67171450745b380a2580a068c0cb01a1151e11c8c368323151c0c84485802e1212167c5b3059d08ce0658232843b152c10e46998f122de2341c367010d18be1e189e08c0b200441340a180c60282249c787092516063178a72814b520c052456b9a3a33622aec4d31f01033e2ae80ce8acb2d345ef44c5a2b60a6a0b4c22902d112462b2829a8337011c0cd439987622e7a1c6d19f05350b6e1d88fb083c7062c0f1407386be01ca09ec23b02790b3e2d286ce84b3103c1c5401b80365962124c6ab2cb1089ea4182c3014a0aea10ec2270f9907769e6966c834f0144264943a833b29a412c417395ee05cc6ca8d9682e736e4869416b82d6496c1f78ea882d70fb41fc8ea08193569414c40a58e42021c03e807f0c760adc15a80a502d6181411c94132dfe032436897a116a6233c9cd817301c21accb5d839929d65754bc1906482e710a41e6957b08e61392064c2b72dfe021c131863b056a02940b580f90c0a032461a86b3083e10a41b5890d071641948718f71262e4a7486293148193325c04380c500be0e6483280eb0192039eba295c712b1032611c824918420b4c41c8b1109221602052c0a501920adc88f40a5819202940b580e705a6195c15a86b320ca06144c940e78192021c07482dd192e092c15a816b054a1952064c16b014a0ad4064842901c24e5419640c9856e2ec415b811f019230d406296ff28260ad4052816b0c0a039c3d7885908e60ac41c6878117a638240b940e781920ad40b5832c81930ad415b80a502d629cc070841f023e2ec406283cd030a0324642978301cd032615b863d14e603845d880c5083e08e408f807d13ce069c05282b5030a2cdc0b580c90f021ddc3c183830b05032653980e1056e18f430280a5056a06140b58bb1166e08e406487ab038a057c1644173ab8e3052073d0651325032629a8c8d0a310296a3a82b70192029408f40c98c0a067415b82b50ad5029606486050a26039c05240c98c0a005402480c90561039e115801d01ce05cc16d40a5856e08ac30281dd056a20b426280a483bb2e342898d1d056e5184b7f850d2dd61aca0b5c6050472173415a8721010e01fc31e82b7043a0a3c34187810eee1e0c3428699049e179416787cb02d61f8c115856b03ba1c6ca0b8513055626720b5c721010e18f42e6821d051e1a0c342869904a6093c3e587830bca256403690650e2205ac4ea47118b9a1a1434c8adb0d0a143ca9a416b8e2205ac46e8a1e8f971a149f89534843b0adc390808700fa0ad4359841f2b3e56e49ae96ff043a42fc3c285088d071c8415a8683083e567cadc935d07fa0876bc1821c8d0708fc58985cd0c7a1a0c34c85df0bca54d43a383bc8d070ad43908087047e2c4c31e807f04721a1c34187cb054a0a9c169856d0f561bb432380f128ea1e9c09247cb8d061a242d28721010e01f403f826116425e8210ed06504391c8615b811e8d67038461a45f5988e0e2a2c8ce370a35141e28485070bc20f822a4c8590d7d13ce21680e088d739041f98e3481570ea405583dba39247641fc8e7c8753194c22683db071611ac5c083a907ae17943e584f28a8b151487385bd218515162df85cb258913ce0708d3e88d7194c22683db0716562c27943a98ca611341c5846b0752022223fd0a70742491a23ec32f25c511ae329844d07162dd4055938501de0f6c22885a50b461664235847d08fe380c3598ae288ff18d471280e088fb168c31e838f85860e3c15f446b8ca611341c583db2b150ea62f282928157194c1c584510156520c46d40aba906194c9c280ef089a0f5c1ed838b08a211f423583cf0bca0ea414a8b75159237041a980ab0d2e5e0419b8ac08157168c14a80ab13e6562c701446b8ca60e2c22685e508d511f6329844d07ae1464329844d07ae17941e7838b08a20ea66e083a908d734fc14c43a993d20d4c1b38fbb15822004b5e8c74849354442f2953e81fb40f407e88be820f574c9cb8cc681fb40f482b83ed205203f47848b671c8a012c06694ae81fb2d9c7228fa10096415c07e826304d657347d740fda07a03f481890571f4216fc57f8fd481fb107c82c80fd083a414a07ed0571f422f6482b903d0cba2d9c7228fa1007a012cb4583ed11721fc43fc87f5205216542fd85f70bea1ff442987c510a24edc0308fbd0c3608e40548721209a00bc09380fd079a1664ae095c309da411423f854508f503f62ca8591093e12ec8228b0108f611f421e84ed0a921504290846b29d602d407e81071f5e00241d48248941f024cb458a670bf230942a48a0e96cf)))) (q (q (ReplayFast.packedGroup 6 0x32e340812f0775025e06588f91226069c04b840511f6109449784b327ae028a212c0cb122610ac0d34405894e101204bc1a70196244c04b8405885624ba04bc1a711f2025c48785c10196244c48d8045078a20ac9c18405084a24220d3c8f9012e243c49481a7096224bc586855390ea20bc57f44b18196244c49481a7012e243c47c842119a624220d3c097121e23e439185c10196244c256892f1256108448486150cbe24c2065c09711f2243c0d389291236032c19780a28197239c3918b01125e154c47d84c90962032c47944b18aa623ec3918b01125e1324ad8892b07e224b20d3c8f9012e243c2a988fb11ce12e448d81a7125e12c44848b6506322492258c5c10af212c441d41a7883a24242bc8409108a1f1c2a988fb007a0cbcade81a70145154e409892f106624242a9841d125120ce2bc840910821ee42588b08902700fc5ff41a78356069a258c5c11085125e04985790aea600c5884245892e506204bc4b1125e20cc05185790aea091404b8093080e21143e388f90b8e20ec253803f11ce23ec498891f2b7a24b40d58812812f025c4894245848a2422419c4b1048a025c41988f8962315d42b9980e90ab20bc0da88549067244c484892f0b8e12cc41d44b1848a025c47c85cf122624242588429125112c62ba8573169221043dc88751066028c258980e9067565c264849f161223ea122c09711f2244c122841f125d09164958b11048a20cc3fd891b08e224c2588c42312512c062ba8573048a12b4bb6491f81262d249cb88c490772d2441d9548885f09f41d0442781465a1c473409791f20adc213842f085a247c484892f1252025c256938310562bfe5bd891a90df21bc2aa4af784f608f24bbc09101260e02463c97712ad03a65f688c7058a03a255dc075044a220444187d726de543a55cc0e1058528ce030834493df27bc0a28a32943b03345d8411b8c620124026811a843f5c0c7e640e993ae520c5408ab701d2316455c9475143a022c658821f157618f455a851b2e061a2a55dcab90d6a2aec34d80fc949f0e5470940e9a9062adc07493fd143a022c6588ab50f46275c231961f206a2a4428996fb149e021c03c8e388d67420c8ed8f3723ae1acc8e14ae7a76e545a56ad0a52152147c8564a739e3a06d48804a6fad060a4a51bcd53146e03f4533c317039928de18c8d388fc7040445a40578fc6015c07e84a3207d22ce19d88b28f5f34ec1f696468e871d0c30d405580aa1eba510c05528a1148e02a8522943f01545104a0f80aa2c7a504c0551411282e02a8ae693ef015451b438380aa0e0a4f2c05514151f7602a87dc839301540e444c580aa13123f4c0550fd1275602a90908ad701542b5499d80aa3ea224bc055092d04ee02a813a839701540e5496b80aa3f5a471c0551ef51ac602a86b08e7f015439f489b80aa35923a4c0550e91226602a8c54912f015469a47f380aa31ca3dbc055189d003602a800c8efb01543be474780aa1d1a38ac0550e29026e02a809a8c630154318430780aa0c1a2bdc0550af515b602a856c8a0b0154282479180aa338a1d9c05507650c6e02a831a84eb015413a421580aa08520edc05503b5075e02a81d6838b01540e2419980aa06620b5c16b199d0a6625782988f1b1a7407e478786160c8c7f341a3804a536435b81a308351dfe26994a68edf0c9407e40f780aa32bc01280f68edb0e5413846f7844a528237ad11d12d6119c53746cb9ace17c2345d7150bd6118c3b7452b802a00942954129802a0094094452b8a5631ba33bce3f18be248232dc50f13c905fe28786cb02fd0ec611287b6875f098c0438e60875b2f1cac14335a9d605bc4e64271a012401419a82c7200209c41f68b8120050cd61fc8e32858f40241f9900485434dfc3fe82a0853312b407e4271819a089a10bc31d06120c7c7c4420582ce53dc37b41898b8a16fc8f24123829626ba065d5970b3a52d202cc8e323d626ca02ac05500b2085c10281890242032c3c88123178a4192091c12300b2134c3458c2c831306241d8879104e21dfc33b8ac1075e3eec0b2812300b22c4c11f8787042e27a402a84cd09a60a4c14a8353000a01b45c0875508a61d8c4c696d284e30ec40c486f515aa236a091c189042e08141d88ad504e2048c46d427184e2033459b427180b22c4c11f8295079a166c0258b8d2b2a0ec43c383ad0f221dfc3c693a305620afc15e842b01aa27da0c4ca1f0312302a135c57f030906265c58c9d00b256e418c8cd080b32c4c02c823f186a09c202cc99d0532038432d8059162627542ec876d0b7a0ebc605826b03121fcc3d895a90be10a6602c8ccb0eda2ddc4ea85bd16260eb41d88c0b057e0b0c13581892baa1fd465993b7141d09c602c89d50eda0fdc5924059933a29cc4ea83b1075a0164aea8b1304e217643b685bd075e0a6432f836b0db217c444d88970ff64edc4a18a6685331d7c4ea83b1075a0164aea8b1304e21db42de8bab1896368c61283a1058610e40a5849f16462fda123c75f057d01663b68299066a301c02c88990f8a2fac6164059962601644ea82710bb21db42de83af048e0daa14cc059075e0dac58989d50bb21db44a187f30f62016413885bd048f1b642f8865b11d5016612389d5162609c411f8293053231fc5be8c1304da0b1c02c424786a629ca02cc24700b2) (q (ReplayFast.packedGroup 6 0x15d67878eff062e3d0a000c0010e85155696090e317aa0e822a9c2c3057e0e740ec8ce08a8f37ec1d2452380462d3214cc2990741145601b963487630ec415f44bda54a0cbc85b44b190a6165a003c0072cd9126652287c12b79111e4ae8a95134a150c4d4443987663fd21d8d41d0c1e380c34a433f8092549c17bc52302a50a5e191876e84934454ac541bd8b8e5e9a0d3c6a90d462f346a541a3acc6329a0abca03072a292a08ed3550e7903de9dc8cf48137009417b82b0804703dc39c874f00461d14354855507ca026c15f40f7819a12c204dc68906ee0474012854680471554344963d0ea20ec404d86af0932055c0118423068e0cfc12487450e7203da04dc02308460d1c19f83b104921a24b1e87510e8a1ce404d86e502ae03de1d1839f060a007c5049483186a0a5c6c58ee906c2176c93985eb14ad026e34481a280470ec43a78689013603dc01181a383461ada011c74f01ee008c344963d0ea21abc24c8157073e1a241828025097a10e20d1c249073e1c940de409b87621d1434487390346069c1cf8789060a007c09c809b15c9069e344823b0102310428a41a3888e09243a286890e9e1ce411d81a7067635f40af839f0da61b545058c4103462aa4af741a78aa601fc1d882490ea21a2411d96bb02be15d462386af0ba2529424c94db034e31622bad06502be47222a9d78f0535111e1d887510d121d3c11d976b188e111c2e88430876309249cd839f119d092639c87450aaa0ec43a28751290615543a787390d1208ec2a98c47179a15d412486f10a260d3c2c396550cb6086c92e87648aeb146428d8cc30efa56141a796eb0e790ec61f283b08aab0e7c62f44b18e9e12c20d1c7510e8a1a2418288cd0345154e35786a90a3512c607b80230ea210ea07bc689073e0c1400b877f01ee1a241cf83010962108c1a385d10e8a1ce411d8d59141e154c2aa857319be104447a4573852e09cc37a45558d120e7c18084b108460d1c3a28739141e0f942aa829706c2498a2aac689073e0c042588423068e1d1439c8a0f186903de344839f060212c421183470ba21d1439c823b1ab2154ca9b86d3045a03da258c689073e0c140128751119a12c22a9c6890ba21d1411d877089631744011823b188e380421b4023873e008a20dce750742392204dc21b04b9008ea9b8689060a0acc180816d003e58f411d80230ba210843088423188e0204116809a80471a2418282b3004a1d444668301119e1c943a28739047610c430f841b0962108c507834705b20a4c46d81a700460d845aa44b18d120c14159875108622334012823b0602106c0b6801f0f12181c70084470ca6418ca2284b102be46ea20dc7450e720f946408de88347009420d8de90b36068a25ec689047610ec70085d1188d02061628081179912c61b689a129e9125e149829b00be1d2a243d17d21120c5c7e943b18a321b5c2114097812e0ec2102c097040911e604b8afa835b025c0d640ff812e03fa213c09729e1109604b87ba88471d1439c81c4880b10146bf9078880b01140208fc487771afc70442838f4a30ba0fdd29d21c60cac98d41b995c60cec1ad41a78c72121cbed41559a921aac4fc412f824203ac83240b9a8c24192051cf750cbe3dda04bc09711ce24ac05183f7125d029e25e88dc814706e4053409783f602e44968097014604bc47388fb0de212f4288412f8146069c04b8d771ae61bc43e640a3834e23cc053809700c2239c48d96f316560a3c0518931124e04bc42d89428173248c05c8b1b16a2029c04b832306160c7458a8b29165e013426b8b3c8173239c0d388f31236018405c8323014502e60538087012e135ca93883d02aa02e436741fb812e239c0fd959f125d07ee47380a7012e140459a41eb9ac60d0a0d3c8e7014e069c0dcc04f0efe025a0d3c92f07d224aa097c4a93019032e4d083e0814f04bc04b80a70146069c26e81fb025e06e41e184350372243c04b80a70146069c097891303d623ec065885d0ff624ac14183f711e624b45fa82632d16246a0fdc925026a24ac1fb83ba8373029c0d384271196025c05189eb124a137447395ad012e1bc41848922834f029c051812f012e15d42bb8573034e243c20281b911961d3c211891b11f62dec415885308ee11e460b867b024e2494628936111e2135c9cd957915f106e62028929025e244c2ba8573037207ea211c4cb0d0e2122202c929025e128447d88e7014e028c04b8687296a23cc24f813707d60eee9d3892c834f04bc1e1946c814f244c097803f0aea15cc053890f034e24a425788551051069e47380a712560a0c4798097034e23ec261812f0d0e0f0c27c95ed08690a0e1f4812e814f029c49541fb8aa61552053c1a711f604bc48985750ae616f40fd8929095e06d4053954883f704bc04b85cd0e9a130cac683e907ee239c479892d0dda07b603084f9127228220d3c913025e12a4c0688570f7220fc439882f27d6243c2ba857316922424211980f125104be4898097125e56e42e880a31256069caca9375125a246c00b83f111ce0a0c47988dd11f607b44948429083a04bc48741ed894a06d42ba8573092e15544848879083e1fecb45890e834f025c2ba8573093e13642638929302a23ea097c909123615e42049383113a21143fd87c70ee607b40fd87670b8a5a2c56c86692779) (ReplayFast.packedGroup 6 0x3546514679971a10ac16141d18116035404386e52dfe012c372867903163184115959513ee1e4409a906503a11b9602596808cf3062c630957a8c6709c43198323061a423a174c48905d1126e34480230d710bde1318087227d09be13791c885031744372426f84de0bdc14091cf09a6127c89f849a85030bdc83f828109aa19e217bc2f720fe3f848e6826f1cf25d1c17b81ff1a5118de342874685ef0bdc7e495b905010bde13791cd163a17440a0907f0c6e0c5c8c487e722e90a06ba9826f97220bdc24d82f7234609bc1408fc9093e12cc8e786f10a2e0a047e482f7234612a48e384f923750bde1408fc920fe567c7ec426f84de567c8e782811f920c9c8c442818f0a012414082f71a562b2c694478580920bdca6d8d2885ef2cac3bf826f84de468a140c0490106579426b801f00920bdc7ef426fa0fe0f0c14087850f1a021c61a89bf00be46eca9385e52dd658fc1199413144209ba119c2330d9d1e361e195668f0b18dc8c447758bca30d239ad0630a351b5639a86d48e430ebc390913e8ea745a48728f732cf64c723a6c08b196219a230fc5fd0c3e1d4c0c5874d1a8a27e20bcc1ef02f231723b9d089063245f209dc6bb022e04ea190c6b50cb50c7e190831f01f91dc61ab8a908def2d84712467b871641922fed0ab231617f407c80cd24e62eb47a785bf2ce211c48a587f5014a205493a82ec8bfb17f49d745a9852616a40438ea48c0706aca1d45fda4c649cc2d48ea507da2e0492b45a9a4e60fe493144ab934e24443e143d787ae50b40808f4106323c321ebccdb1c990ede0e381cf0331010e02291a6806b010c020803483bb4dc437b41898f4a251204dcb81010e3cec799802703123cf432e828f1e3e08c42ec82bf04721aec0ee8f370e223cd479f96ff2826419405c9511299228b44618f31030a5ebc208813f013622620eed59f1e6d06260438f3b1e1616fc1478f1f0bb208c4030804b0b9e107c5c680a51e625bfc79990bf0f0a3c841db85fd20ca10f41c595d30ef61e0c3de8db50fda19ec3ee823b03163c9c9258d22804f2e04030804b004a009c0c483d7095607740c4c027004a2e04030804b0312107c255c0a51c0906265c08087011a03e413181891806421c83f9065087a104c83e8c932a2d07760468189010e098c5c08b5f1e763c2c1eb8f3101ca10dc9fe8f330c06545c0ee8ef887af104c8328f3283132e0407c808704c60f5c79e81891b790f5e1eb91072b3e43e21ebcb810ee243e43b9908902821c44878812b0956133487f877507ae419487443d78bba16a4388808700c2012c1eb838507161084a0996ff058604fc02a85188eeb19f407c8087051e01841f095c109da143cad3847b1796217442b838b0f8e4edc2108b468ee71dc403090f90e2243c425590891702520c1e6859907c25184ad396bf13e11dc67cf826b21f11dbe53e91de8ecf3fb4b1795a70cbe0cbc993474fa7f62b24107878c8e7b1bcc3d5457ba06e4994193932086f707141bd857a8e53536c0e8457fa2ca4fa497f43ef87e20fbc81c45519ffa1cf4940451186520cac07e4205867629720a6c22b1a1d041672b83f921dd02d61928b44812f54fc809408fad863de401e932518d64c9caad86d9011e10ec98d95f30299023eb618f79007a4c9463593270fea4edcbe893072ab61fe43e287f10ffa372420e9321040a1444025810501fa06d445a80b501f203ec004808f0106025c02f8a3b2269041698d81050a4315fc0454511a64e4c94b618f79007a31ac3fa93b72fa24c1c20e931b26421fe43e28ee10a221f8c0d5818501f9144699385c51ef23b843ba827b246908169938f79264200f499296c318d6197c3fc87f511724edc2fd861b22da1ca4952851101fa081407689151a8d14469938f7926425b0c01e932518d61fe43df87c50a42197c3fa93b70c36556c339843b0a22154498d857f13791446b618105264e4c9432f8510820b4c9426a810515ad14867bc8ee10eea2314004807a8a2319cc4f84105a39e4c9c7bc968b06a600f4082931a840b1f143e781b5100104163fa93b70ff21f143e787f110a6135426684bb1ed204120a6cf79264e5a2c8e780fd25920e8424f84a926364c4c992955b1ad61b64288410581fa4c4c0958dc9264203b40da88b519d611ec0a680fb020a1484102474581aa0afa3a1c04705851b2e13e85bf0d95126609584988e8300ec0da84988e7b0cbc858456d8e8a15b236ac741038919a67fd8fc10cd23fbc1f98ff28d035bd41a446698cd238c45c886810cd238c47fd8ff307da2e047f846818cd238c47fd80f90d023ff421680a51dfa3eccb3d8f8a8d033fcc0668ff72b3e03f42dc86631dfa1a041e68f8b192a1b64a5246819fee13347fc8adf114e1fecb458f8a8cd33fec1fc8ff28cb71a7c07e4639884633322c1c583272a2472312c0870c15187e2b3851a8c2b1ba421186a30d522f3218ac32b0629184630882971f4d18467268e151c51181eb2a82530c49176eb00829289eb0a4cb00829a83c71f9410c41e1a89229520a8c16709e9030e11581e10316030c0f2815103c5171e052945e8b7b04d46d545978cc619847c1411390fa220c411936f06ea07c408940c98cae1c7cbdb80c88b0f2ccc0af411b811608ac08d4579852e3e6c1939100816303e44bb80b08aef32244d7814b1385))) (q (ReplayFast.packedGroup 6 0x544417f80cb07ae25b44b2896324fa0bc432f91f081970134161801309ae032c37383e10bba108c56d41758ce6045ea4181168237086402480510ce9045e02880e10092004c08b825f0e02319c9ab85990b4a178c2ef86d509ae1ae208bc01911b60144070804904e6045c38f8fcb0ce9045e00c88db009201440708273001a0a9415a81570caa4e34bbc4019809a012408f400d809201440268019002a004c0db9537022e003411396132b26046c3718a2103b2154c070829b043203a412d85a90cea0f7cba684f90751045e1b895370032005400981b7009201440268175044e584cac986e314420e742a980e1069e24d400c801700261874478811718a105d600c8015002606dc028804d02ea2ae40708b23087505f6595935682eb22540248051002e05d40be93d10cea430418e830b12ce224403a839d11e23a2c0e3ca391d2d05f60248051126905d600c8015002606dc074953704861a7c44a88db0092014400b8141069e1c7c07880f50cae0a940ba93b1039223c43f4855b0d261c9c29382fd0f2e0fdc705817d09390036a9b8019002a004c0db804900a201341b883690432236c2fe86750e3e003438082a50586544432a8df70d6a18dc628400d86e2236c02880490032005400981b706d2086407495370bfa19d407884f903b2071c0e782ed2a2200341d4cadb0a4d0bb61b4870105d90dc6028804d075207641b8843a87530124028804d15720a6a1b8c04900a2038414d42ed843219d209dc2a90731026e05a8dfe8107020c022803d1ec1020e84e90c280635e0c1c488508043243432786530795006e00d82ed0042134426a80312a4e018402d805f08a6192c1d48c3480630bb4010850f006253ac61a801b00420bb4a4184d509a20ea2018c01b00420bb426b80eb097e1354268895919820dc401581351e36160421d402185da00c404180eb01360084030813a813700c4176808301d6026c0158371803600c4b378152813700c400d82ed010603ac09d8a490aae0dc4a0996ff144241ec239850900a60ec47ad809b09b60a1c01f8df8813700c4239907b2906138459f841f09164cec04d803d2105122e005887a8763520c9a284dd0753038421d43718062006c17680830df64d1426e8371014a10ea1b8c2ed003600c404186fb099603ac09d9445233230d2041c083295e0e2409d408381e6020a176c01b00620bb4075808b045618c2176c01b00625a020a6ca3d0edd006e70c862f06660bb41b8959f00361074660878505da0ea470c862f06660dc4acf8cc12b06592413b401b875218bc1998e1906e2567c176803107620f342cc859b0b4233045e9801b091609dc21b9583029a103cb24414d879a168429f9649029a007c519414d870a0534273448b8916010401e8f0689173c5c01d8f9a87630dc4287862f066638641d4959f05da330413b95832c920ec4a758c3487630dcc22980f31c490ea631783331c320dc4acf82ed00623b4c20f8277190a330422696490f52188a176c2ed06e30dc43ce42eda90618bc1998e1900620bb404183a9083e2d844c682768753386431783330de20bb41d4803127460e245c08b430106139c3758bb92906144c13b898d2a222d841a28653078e1e0c1d842ed9c3218bc199808700fa1bac3798bb929061a0c13b941305da143c097964904065444029841f08260b0c26682bf2eae21c42ae88e285db09dc70c862f06661bac37986f10752520c3418ed3091638643178333079a16742cd8ed32dfe09dc07c8bb91722144cb2480b90a1a544424c94c904ee386431783330e3a0e7c1c78301004e5ad431686630c36229c40b82ec893315bc16182bf171210dc53888e2891734dc67e9649018e0b0a1d4ce19075218bc19987110de21a0c0f3979d04ed0ea670c868303ce18bc199935d13e50dce4ac906486e301041b8433395a63c3c01d8f8e84bb304404c8c1e8467012414d41d1910a55b20dcc569079906ce38282f1072e0dca0c5ce3d202a0fdc82441178b4a167412e8d7881871a6cb8440bd83720cca04cc49903a2030c26f80990316045c04380bd20ca219a0cdc98d04dd045e0d980c32b3e02641d440c38336030c08b817781aa542a08bc19b03a2136c26a81b3010e098c2fa40c383a2066c26d84c909aa0264025808700fa030c08b8507040208440ed411783a2066c26d808700fa030c025818b093208cc08b81190d9e18040bb43a9a53a19cc4c6419b813209c483284bc811329bc044413b889e1a3c229409983a2062c24c8099075204ec1e3804b084210ac6238b6103361394245848319ee014a0cdc42116c21e2402584c91de61eec09a8bfd033504ee1d4809909320744025818b09760f1c2108ef316c2021c04180bd823202f409d43a98932012c2108b6117f1026624c81b303a2012c0c5959f2b724d742e884d908422d8433c83a92b821eec3c480988f77191c05e82488133062c04c83850c8e20b40b794bf18f11e362e28c948beb28349558f59254e4ab458290b889330b0c0d9c1b3083e10b40258b61044e020a1ffcb611642020c1c597830bea5c845fe41b38c6a592494e81d1093e10b420f842909aa12ec1ff8271253e3d5c94a81b3253600ec24c478587162e0422646e5972e17d233cc8f5089e1a1c344883683a3012c33c81d1171a283433986e508420b0a372c271086e) (q (ReplayFast.packedGroup 6 0x384002810d0712567c2e68085083e1bdc4c6863d00960a3cadc84e7164215941b39787138908d63d38098800b0434002422f845e08d484a412f9ef2315c789410d89e60294042858101c218f41138429083e2d2c08f807f26ea0a3c03e96ff047604bc83282030716014c3bd810d167108ee08f807f26ea0a3ca0980f906a609bc11d8d412f6908ee13180f90ea635741d2836f0eca26e407c8d5d00da08ec12097b4853f3e5478190392cf63ee2120cd5d04ee127c26989e7195a2a7440582410162189c3e087c5024e4dfc9c188530ff215fc43b847121b508ee56897c729860514514410d8f120d4411d86bb05f6311a042c63501c2021447783eb0e59021631a83eb021a0384042841f19e23b32086c08705da399c086863d0c6a03842c08a5705da0fac1a986130e5a1a5c26986f10f562964358863f1155043617686351cce0cdc3af8429085a18f42e78a5707d6120443680052b72043415a88c105ae1a240ef829f0749043615d8c0d03ca043219bc3eb0c6a0bb47338a570c16120c31e842d085218d41f5871f000a0ad415295b9066e371a241c86d04dd1206176826e88c31e2c89642ed87d61d7c31a841f131a0bb437a43eba906021c50343218e3a0c82016c7a500590f9e04589490cd10f46230910c872f01d44e1433783ca5f220e3c1c707d60fdc909424988421132112c69f0e0a0e5ca8141afaefa3a02051d7890202028a0bbc6c70d290076009801d04aa320a00ad48302ee06bc12480e1002906be0d78d19051e092200ac43b02520ef468c91bb028e005411242ad8c821e8ca924249ada21c640948d19063a0c8c4f6833f044905de68c81291a0e05dc1128d19192e00548dd41779a3204a40bb4225af9a0f9c1124015877a346438c8c35065e005437896a8844b5f3480683ed203104a60668d19010e098c07c8129014a089483281292dfe504c68c808700fa01fc8dd9483077a54fc4ac80eb2f065184209815f01c218ec4df8cc10a6200bc9c68ddc82535bfca098d19010e01f403f83bd087610d415f823912be02a401781292a7e51841c78e030fd64e544cb4129886a02a48dd895f08765bfc68c808700fa0ef44e58529025238dc297856b002a1dec3db41299a32021c4df843500fe0ef44af80a90a5238dc5cd8128844b1c642a28c192ce231b20d7c0871a3104a61de96d11a3204a428c851b2dfe021c4df8c35035e1434241858d153506be3bc87810f121b5c2e3849682530ef4b68843b11ae2a6a00ac3bd1a32325c0d7953f2906005407086d3025203342c84015a90606bca9f8d19077a325c112878901c24e8c273851b0a320054023824911c212e42404225877a34649d184e7035e54fc3cf8087192e126416c804712be1d7c2c841af9a320ef464b81af0ce62ef428c836b2dfa19220d7cd19077a021c2ae80e109ce0e240af835300da2b24560836b0b425aa4156876316da20443cc8cc30876370402381af066e0d141e8822512f50ab668c83bd010e057c2ae8ac90b425aa407084e70712325c2d480230d3223c42f382ad0e6916a61b58c971b19168668c84e70e321a5c34e869b06564fec3b189ed073e0cfc1b28699119e1cfc2744481890233ea2aec0e11a320ef4043815f12b257bc06688eb0a3257544e58b190a35155e00694da8a9354fc37f42f98b560be4158453b8256147c522886e8a4f567c14d45258a4a119423389fe8a4b2544231894e867f139c19f4515a1d6023c137450797025b3a27bd32504de44d4150916c89c3171472344db843217f2091cc8902450ede1db820689b32a6c2fe41f783ee4f92266c7570c3e1d6204dcdff01361ffa1f7ca3707520c941f742cb977e2f420c8c2cd101a0b2a0a8c1910ed20542265c3f710bd0a862fd8c63054222720f1c1e306c112fe7718ec2897b0af40ea82be893b166c9ba4499805e0934637439b9d0a0cbc7164039807201147244315862a4d420d4c39b0351068e26181a28923004c29d43338c5e0cca0c4c6ab0311122e01b8af6890b011428a402b80561212244c7890ab9114e72f817a888f0f0c3ed444186a62e9a219c23913c9103604385db0ebe0dee26a8ed2868f10341a3837a87df0c3c1938f8887bf103c27b43b18cd242bc197927e875303f40e6830d146d0dc6223846700150d3e1a7904f20321284821434fafc612bc47e4341881e122449985250792034c21941d183a2209217ec20700921522178c3ef20410bb627b83ae859f17443f342c795ce1fd2139c323063a0b1a12dc327064a3e7a119c46515990726a88819a82eb358c220413b864a2b72024c05100920034ab340b5966202d47e1908a823741e472483f7210d045e1a082d1033103fe1088d3c801b0144006875f0092013402882c308765a1c305400da9060034024804d023e08cc02888db1a3236745e7871f064a0a943928988801b0124026811f0466003402893b12906236c0788d18801b00341b580fe8033174c16740158da6544471b400d81fe014402682470092006407f8051009a00540098491001a0e349ab87b7118629a2006c01900260124248829501fe014402682a505a20034045888f2fa6038455c85d302760e92006c0490032004c24897d3001903fe11980188197059407f401986d208642fe8175009a045c15f804900a2005c10c811b0e0209cc00c88db054a) (ReplayFast.packedGroup 6 0x22dc87285d90772128c391840b21b610fc28e84490f1e41b2224c407139510fe2ac8c16880f11241ce8096825f135404580d5000a04bc18c9222825f30fc0978319243504be0978319243d04be34b812f094619f401e968b0fee2c0c18c8893244217ac4cf43b184621a5c52f4231987e0014028813503fe124c98b913121c64c3498c85bb046217643e9815b02a64f1c29b931503563dc4391840b007a4c045f9916706ee22fa1c0c037070207fc1d4c5fd064a438a1c0c69701350a1632f826e84db199444a422b85f20a1418240e580921afa01bd483002a09bc115803718660014923871f056a4a1418e90c2806f08ac96280371ec20b141379689218500de00a80e516c6430c11592c504de005464c8c3304da098c96385b9058a3afc01b967284db0054137826d14ae0a2475f422b84564a148618381065240421c0c38104560b0c94280d50092430c1888473240908ae8618381002a08ac21d8435057e29c4aea8dfb06fe481418b830b09c6404492387f30db908ae8618381258e08ac00a83a907620a3c5c1920509c6182c18b8b2b20210ec61599157258a09bc15091248753430c1158015248e0a6c030804706460c2c808845d24090e0600292470456005407290c305360184a9383808457039446d826e8233339c4b340e5825208ac1d480e52eaa0464041826f2186287413192c518d61fd440a948301f20b140648a430b8e4b1a115ca1d07520a4ca75924701ca430c11580c52b8e4ec4239838087530394baa8119010609bc8618a1d04c64b1463587f5102a0804a4180f9000a23ac64b92c7086a090461980a9224a290c2ec82c5002a1b2c70186d902431f2c1b540e581ca5c9ca6f87911d7e2874962829507e25bac95940e5819a4b1450e807d2186520c1378f6128265bfc11393df024211c43c880e5002a0f84b7597b70b46178461a820f071e23ac96388e32ab61b643d54381864640421bdc93f10964f721aed5c5063f118c56742e181d61b92151c0dd05ca33ba11ac005057d08761d28234841f001461a412d8ade130c267850880b3127c024808b02b2536ca9b81310ec601641078dc102ce087409689e8843b0d4c47684f0841f016424f808b2a6e1d8c024837b176e536c1c48b430fa227a45b88fbb09e2369a02cc605093e022ca9b876315921e645db804929b605241ae88191f7637049d8800501aa154c24e975a80ab052410e87632a6e0bd402c805515920a8c34e89e91b9a27a4bc0854d0996530202ac49f063e083c17080550fdd0c7e10e87632a6e0bd465a89e885c308743b1953705ea0b842a689e885c30524373849f041e08743b186a90c7a1b64170838920a2413c820865f0b72261430d889f0f6217c42ea85d700ea08541b7902500aa5edc4104055843a1d8ca9b82f50292127c46d863d13d2153465a8f9b00aa02dc293405581fa31c4141875d063201547f2421d82921a7c07e849f06421c7446d89e90c0a0874be3854b044a217c823846d05be0f0c37886e7069e19a42788ddf063e31445b78512863f11b4abc83c3093e414432f83f7284220849d8958b1bf5083e4f4846d041e4fec560821d0ec654dc02c82f527f6153418f94410b0a1e8c1198984863f4feca9b82f50a9a0dec236820f1582236c440887f0fae21849b48709096a293c7dd869705be1d3c387839f06ce1e94138831f099908762a5869f2d8e08721bdc0492b410d8e63b8c4305fd0b7e53d83631549033e16f90b0815f0c8c1858fe881270014240837b01260ec42408093065e0dec1c0848301260dec07e85cf13ce0014057832324dd02be1bd80fd08520014057832324f502be1bd80fd0b9e0f3424f82ba81270e041bd85cf13ce0f3424f841f0906024c0258429085a0014203910121d603f48798a730076147c09583a9148a033c3e080af01f21bdc4c544078126107c2e783cd093e279c1bd842908be3e6c7ca8f971f3a19f428f840710821ee423b84ed092e0fb47c8440786f610a47cd85cf13ce3e5c28f8f95080e56fc21f8f851f2202945c0445f8852001422f83272159125e85f8b8088bf00ec04985cf079a127c4f38429083e00140da8327214e42a456a853b0256142c52288570f8220fc057845f080d120e216800509063c3477b83271e39120e216800509060a5c7a94483800a0cbc1d8c2970cd10e061bd841f085a0e047b68f11065e3c021c0c37b083e00141c083b109060cbc80f902b07da40ba241c29724c10ec686d90d107da43721c0c37b083e2e0405280f9000a120c1d88380890742947c9832721bd0ec6002967b052e0ec2240c0050c22173c6a04423800a0a6a1f5c1490cb50efe00282c2876f0d6c65e80b486af26cc1ab8a1686df320410a433782925cea0edc04903b50bee2558668806b00d47c742ed9c6a0c5c74542bb82561d02120c95f057d018e03183b68477320421141f784521194b1281f71935077e0458ca30cd104363b0876b0cd503ce38f801481df10b42e784292b2e0792070c0f303be03bc0db40058c6a0012042c24f2a21001600285cd01c209049ba8013021a18f420f823b010a314435a868506ce1fcc15d898d08a25da215dc005021a090431e808501c210a465f83890b9a107c56d8b27016e08ec216829504de0ff43818659077d090611d800501c2021426984c7083e0a541fe8ecc8477))))) (q (q (q (ReplayFast.packedGroup 6 0x18a4490834d09a600144c686f70536136a094d5b9000a47d4a4183c3025e04a405a800b067d04a600291f52912041e14d817b0de903ee31980e7842e19a419483132119031e37a837108c102ee2bd827f0de9023e2e484e080ff3a9c81c402190e20afc1558b8e8037162443f936911021f5c03a8179011e060407d81ac8017520c00594750032033408f8bb1044e41941c995110cae511422883e1087e325c2e3829d0806096400d8463136e49a200dca25154a2b345638543032d002e0668227020e1b6405d8019019a2ec408f807d00fe504cb7f80e72eae04a464b82bf20ca5184075801b018e127c0b1802112b20e2c1c28a49082628d40b788e32b821bcc2ea800b083a4cec0ef90f707424b520efc3f30d96431a005c0cd0176520c99d800b266e4cd487a878d1ef9008615f97570ef6193c3298021173229d45fe8413002a380c20e848882c74d9cb0c817f17f9031e066801901ce5d5c08f8bb120ca03aca30941302c64d9cb0c946917fa2e24063848f0d75058e066801901ce041c5d8812920ca5184045820f06ce0d4c0b1839f03bd083e23183372c5d077eb8c9483156e28945528a992fee2b1a0b1c0cd28c2006408f806d290615bc3f5853f2b2a0534b1d8ca32f8e099c4ef41298032520cb2480e7020e0334b7f8bb1023e04a40b1838b082610441498e0311da571a0b1ca490ef65ebc6cd843482532564532801481cf03345d8811f00fa01fca098005014a083c0ea89bf28ca10540734107819a2ec408f807f02c626fc1188107041e107c0ea812908261054ae341078462058c08380cd1762057c00c811f03be04a4832841308221dd4ae082931c0635d20efcbb100325bfca418293057e5754307839d06ee57140ef83c70692571c1b94231819a2ec40af867b00310756a4196490031024eacf809282c703345d8815f023e5bfc0028c97057e058600c9483025a57541c59648825b04b400c4107819a2ec40af80bb00325bfc08f86630cc211640838005192e165c15f95a70b1e4c2caea812d86ee0dac3e58372820f006422c8663019a02ec07c812d24d23d44052914d215e59c4083893d083e497a096c31f003100460b08163002102ee1318a1c81630014579408f91be07c4624408d931212cc2354019819a047c00c82f7025e00dc07c804b011a10a400280a50b9e2e3420f829f093e02c4047832324cd023e00c8037025e023421485cf083e0bdc07c80a5053e012c5c6849f016209dc0478c6a81633c4c87290db057643844f390e2811f006417b812f01f200dc04680a5053e107c002842904ee1fc43fc93830f8a02c47b98f6b1e9a3c94adf851f1ede4d741938f78811b006401b82f7025e03e40468f7721d24c8c81d8a310b7e06d457e82eb263d023600c803705ee03e4047841d011a3dd487388a32605023600c8037011e1074097827701f216e40468f1321b608c46a1408d803200dc047841d025e09dc17b8c6b0fea4edc04681d51ed5023600c82f7025e00dc13b8c6b0fea4edc40a87f90f8a16e4047841d290603e457e8a310162300c81581ab04720234137808728265bfc32f8a4318c61aec16285f31c0604fc2608ca2811f006417b812f01f210dc05d808f1ee6439481b967b2d16300c8b487f5011a183c40a826f14860b147018317243d023e00c812f006e023c1188f1301f23e5445a87c7114e2d04875959f21c5023e00c812f05ee00dc05d843704ee03e463587f5102a04b414f82390c1e02a4137808728265bfc32f8a430d762c0c162808f1c0630c2096c019025e0bdc01b80bb04ee31ac3fc87c501f222d41428b031ef2567c7b840bb81f23dd4873931d15da40e200cd75517225d54043807f164203341e19483044e117400c8005051e23acaf7843b048202a4bd78c651c06230c3e5836b0f6e1fcc87183a1093e2c8c5ea4019819a1174113808700fe2c8403e83c3186a26fc00c96eb29d61794a3080bb057e1c4c0f540bb819a02944af95ef0876103c3a88b5912a604b424f8cdf153611fa00cc9bf019a089c1e1845d2dd653ac2f29461088e0bf40f593b1014a257c13085d30876006429a852d01762ccc39f81371ffe20b2223c3c308ba53ac276854508be111c1d0882b21d63e54429880f0aaa2464870445fadd60f0c24f8bd51a22246428d877b0f4a03b412c856e88bb0f0c00a44499392051450843a989d60ea4274417184321e240b885df088110fe32b866c866f0cdc4f74415800a16c2203d48315990f8632b947e8753143cace43a796160e9c53f41f780ea07da175c41d260904be04d803700a256e409784d50e510756be8826e825f56e40fd40a180d60ff41f084131399026e01b82f7025e56e404d931b01420ea204dc05109aa0284adc82eb03aa2bc404d42eb81421354adc8051171a1454290826f0ce60a6c52b9269064a569a050c05117f60bac26a9687011657ec0ea831b2fce047c11a840701410baeadc931b000a4c642e08bfb1db2438c61f826f2676122c76687f523321c7c40a82c5056636a4175440b882a2cfa1dcc26f0ce60a5432f8a56876303441c0c0cd2b1508c6ad3826e845f16e4874412f806e04bc11784d52b722ea49938515056613da117d5b9263504be01b82f7070230fc002869700a208c411783b109aa5a1c045815903560c6c09790950cfe439c83090e121d2) (ReplayFast.packedGroup 6 0xe0668003000a021c147800b001e10ecaf781d528c254442078019146a15bc25c901a8033033400196ff2826021c0029757046a003caf780a90d76257c21d828f00165184a88840f146a380c2b7813f09a2406a007c00f010e033400180052eae009c35d8227086e056c147807d2dfe504c00c9065017203ac02995110716193c701838f027e13045e44027819a000c11a801900160aac013809720c9003e0668003046a001400c860f01521074007814d007a000c20e80cd2e6e021c00281ad046a02a4307828f044e5bfc00580b3054a37ec1bf80bd02c21edc58b40bd819a000c00281ad010e08d430780a9083a02cc6fd8227073e5d5c14780c5282600643c490cd06d64194486840f091214fa059c1ad019a021c0018235051e001415880b3043900f60d680cd010e000c11a828f000a089c01e83b5056102ce6388ba4807b000c0668227010e01f40029757022a00640a6839f073a55e440f400f835a03340438003046a02a4005800511620a3c131807d2dfe006407c841d001e421c82d8f0b211642242ec81e5114a227c3e287b1016617c4b6a97cb0db20394090400f800600140438263019a06b4005800f23ca479c79d8b0523bd003e04380cd00060014bab81ad046a02a435d81270c1e0a3c11382632dfe006400580f9017a445c79f91e907da00f4b458c030f1a003c8df40bd835a03340438003046a02a400580051162098c03e80f9017a3cf48f09235036a3f4c0728772817b06b40668087000608d4054807d04c6002c05e8b03007a010477c80e51a4d02f604380cd00060014bab823501521aec093860f051e089c13196ff0032002c07c91131e720fb401e968b18061e348dc800f8fe2002400786d92f5e04b43484003810e098c06681ad0032002c07c80bd020e22c40019191231e3ca483a91930cba00f457e8b03230e10748c64003817a000c083c0cd044e021c0629483083e024c0838b8c800702f461a808704c603340d68019001603e445881df210e3c2c84590890db619740f2889d114a227c9c188530f8a1ec400185f12f96164cb7594eb210610f427684f90812420483e847b0946107484241e58cba2d04a8b9085083a41f20efc1ad001622c406682270726021c131801901f2077c1928f3f23d248d4b45865d0fea22e49db85f70c36106420341df835a002c0e0c32523cd02f661a80cd010e098c0d68019001637ac80d91bb2dd62464a3080bd014a07041f9908723a619c48f341c1a35641e48d78f2d235a1b6c32e878c817b08fc0f5834305fa02f20d6c0cd0032002c0e081df1bd6070400c8087137e06b40ef9483186a089c00a96eb28c20d74a7584fd2dd608dc11d850f0fd506b60d681df8032012c3bf906501d617449ae95b92b2a070404389bf28265bfc61a807d05c2104c20886bb105a3774a758530838300640028087051e0afcbab94132dfe0704adc935d036241940cf8b2d2a22183c701813f0d750706005901b000a0b0c5e1843a835b002c80d41a5a10e0fcc83c419f886a06c421b417fa16e026472783f900cb067c03282c282df0a944ce406580ca026494490bd02fe00149208273013205ba0cfc065008e02640bf94af002901960bf94832542067c95880652e79067e0cf86131d6e42f48cd8a0d03820b0c2fc84212531067eb048eb6832f18d4032417f8016466a0b7cb75002903de07b882882c718d4604414f89622272094c5d10a4503be26982ce815716fc117408381563d3400280831ef203bc1e1843b1ee2058c0b740ab9e26053c041cf13025200640bf8f73032e020c05583291e0502ae26e8244810705fc7b98019025203bc78985cb0786020c131823d07421fe441880ab028e3dc20cbc17f1ee604a40778f130b960f0c0418f57032e098c11e83a10ff220c45f380ab9e2603bc1e18f71015600520bfc17f04c6065e043812882ff3c4c07783c3074212bc2508f711e063dbc4c9801482df3d5c1958f1282c75a1c40540ab893e3dd40778f03015612bc25486ed1ee607b47b7414f864a3de2094c0ef0786388a077cf71025e3c4c7b08f0301de134c2e881291e9a1f9c18b8f4482533c0c1918f1281df3c4c097880881c3067c0bf841704025252063cd05025e0bc471c40bb87ba0d6c05a8135068d024e043826300da024a055cb7b093e0fcc7b88f030a2e12a427c8f6e81430a6c39086f480cb18f44c6841f0dee01944c683890b9e10a41a080a101750196050842d083e0e242e7842917520f34073898d0c52038403287830ca65bd42998371034a02aa05dc0050536031a055c0050af20f9a032c0050c5226342288389270a11341058203042202ac65496f500ca14e434683710a12146c26280ba81c31a2455488f5015741dc05540a1883e173c00280a108522ea407780e709362634228835b27f6015456040a188520e242e7898d083e10b40708c4701ce1a2405040e181c24e12050c41f131a11441c485cf000a03849c2844f0ca60f24073813d014207941ad82b5073a2e0446d80bf05221054aef40a18792263426a814f0dee02842b9410782de0062073c005290604a41f780e70c66107c083892102c6134c0b7c5cf000a52240259649010e26fc1ff41638b9e0f34a444107800a04a4a4185cf02c60f34083892082c704a400280e70c660fbc1c49483085a107c15a85cf0792)) (q (ReplayFast.packedGroup 6 0x520c0098017075e021c002962b0de61bc42298257011613440798347054a020a00bc01329060a7c1a98341003a295c52a8025041a5a8c44087d7002e54dc50181191921005e009801d2906295414f800506a6090c4688a030e8a004c00b801d2906295c012820d041e1a0c00282a520d2103c15980a2804b007452a948314ae004c012800526750096a418a570f460a7c078871f0a1e0a940748a4b0d860894501953704850076009801729061a0c63e84531ac2236426a818501d254dc34f8242802f0da4009d483040e004c073801709be134c00e87012a22450cb2482a50ced007600b80e7040e134c2638013273603c200bc017040e039c35286ad01021d1c0439483053e057410c86cd003a009403483230315057600b820701ce1a94356808102631d1c2fe40e78026081ca41829f01d205240738669001a536c04595e502b254dc0988adb11da1c046a740e7a90603a414f8017040e0d7c10c81a7048629541078a57044a11a40dd8a4b2966280a009c015002e081c0b786ed02ba039c44b80130efd039ea418017040e05bc37386ed03ea1d1c3288c0114ae0a1416785d113ea23b414f80e902da039c0a485b32c5d078661d86fd1aae0aa413f416f810e3b320aec15d18760b6416e820b0406084416d84da82bb520c10380170da61b9c376828903ea05742e8834b053e03a410c814913f619a20aec20729060a7c0f0890303c611040ae82110d1205bc16b41e1810e19d200bc087040e1e0c342825f0da60b74108801711fe07940f185d10ce9005ea41820727e2097ca88878305b20b74105820304220b6c3bb82a5075e295c0438c8b03c21dfc00b804f060e039c051820e83c3520c12f9511075e1e0c16e820b04060f3c16c821105b6295c0438d9d149a083c0f08ba3193d0a26269850f01e2005212fd3f1040e097c2698be30029097e1658289040e1a143bb96eb0c561ae42e8825f29060a7c074814905d5097e3c187812bca009412f42eb810e3352165c289040e1a14a2282a9054a0f7c38d408385d60e940414289a7e21e0c3c08207290654dc5f086a90d5633249c6829f196217fc4818668841b54fc64542079982081c16c82dd054a08443f282190caa0acc14495190419081e1038cc10d9a0074012820d810e300416542078822083410c8bd319820034103836101aa0a260438c0107ae083a106cbd319821044006820706c21bec9b9817706e608341d282b5272a0a0a041c28901050dce6ab87a5074a1952103d4b3054a081c8978373026a0e42208cbd3082252cca41829f043230045da866888230fbc1b0c2ff0602007c6b642cb8232184215bc635059505fe1b0836d010e17bc08c8ea88107295c032807d081e198c15b83f70bd2020c70f820e810705fc20f9295180a2bf4041440f941a295a144c07d051201921ddc3272f0d08ce1198160804b012441c80250775103668f826e80870b4461040358086121401a440b99622a84138440986223f6a1d6ce4b1a5d0336a2e9636818b03341d6400b801603120cbc00b032d08ee066823a81c303340704089801602220e4c00b0391028600580a087ff0334205422b819a08aa08cc00b02310dbe066836e80b3002c02c42df80160b7a02ac00b00a909b6005826c828f002c0a343ed80161bda19fc00b067d0f9e005852487c3002c20643cb8016141a0cdc00b03350f260058720876b033430a438f801613d20d3c0cd034d0e2e005899a8713002c463438580162fa21bfc0cd10590dce066899085eb002c17a42438016090a1b8c00b1c490d760058d06869b03348664349801613c21a3c0cd16b50d160668b5c8683002c30241b7819a06da193c00b09cd0c7e0058762862703341a242f1819a33da175c00b22f10b9e00586de85c3033432342cf819a342a165c0cd08950aee066864c8563033436842ad8016542a155c00b130d0a7e0058894852303346544285819a0f2a13fc0cd191909de00588da84e7002c7dd4267801647aa12cc00b27f509160058dc08483002c5604239801627a211ac00b159108c60668c46845f002c9d1422d819a2f6a10ac0cd0429089e0668b9c843b03345ca4217801608b2017c0cd005d083e005896683db002c4bc41e5819a16d20efc00b12a90756005896e838f002c4bd41b5801625a20d6c00b12f90586005898482b7002c4b9414d8016255a0a5c00b135504fe0058974825b002c4d64127801625c2090c00b1295047e005897e822b002c4c14107801626a207cc00b1345033e0058980819b0e24005c0cd001502be63d80af019d030e3d1835305ce280c23395f901ee289c2f58b872c4215f444086c1106a22ec50b80c3103626cc50d8075281e0ab462d840081ef0d9c50b94e51365000e0018bd681d70514b5640c585ea4fec16f814b0ed902f631082ca817353ac14940b380062e02054c061013f000ca934045808a1c8c25680f680fb01f47274097864609c203ec0972e7a371c280807d1d75025e75980972e7a027c16140a5a906295a04fc0a5032d025eb9e8eb3012e3ae47638196812f39ac75985fb013e025c03285bf0cba186445387fb2cda56e4138409f9d7601f46e34097974239ca03ec099065e0c6413881ff1d11014e2e884d30d6d00f60e3920b24060fc4745402794462aac06f87c8803310c404f843a801f1dc44eb400b823e) (q (ReplayFast.packedGroup 6 0xb2007c00b01065f6400595370026022c164400b8106006402a86f1053605ec0cc800b0d461aa435595370f4a003c3ad8747004602042bb81710cd1003e00c80550de20a6c0bd8199001e1aaca9b87390e1e055c091827080ab0664005800f0d521aac04180550e72021400982c3109e115a042c6a900aa089c39c801901060664062800b001e1aac14a824f022a213c16140558032020c0cc80c50016003c35486ab0f4a1d6c06480cf010a098c14d829500aa1ba43f9821b109e08ec92e86b2810b002c04187a50eb6031400980850dd2062a042c0130032020c0cc80c50d5654dc0bd80850aee087a067c00b0032020c3d2875b0d52069c1da829b03c103260cc80c50032002c007845700260a6c1da8114810b328c7e64019819e03243a3870d0dce1b54acf800b0032033c06487470e161c3c35486e7042a275436a82c3057a021c04295dc81931e0c067959f01920052067c00b019e1a8c35494830102003c35595370116038c08ac05508ad038e35486ab0799015602a8240819f1aa435583cd290654dc35580cf0116003c00587f3064e0e1c765834f01061ccc651865f08ad033e35486ab27e203241e6801481931e943be9585149205aa005c00b0ea21aaca9b808b04e254dc3558cb0801703240b4953704ce003c0a486a30d5204c4a418081046218fc3a8853d0d561a5c38e80cf072a59240718585110221f43eb886510c2211c4348709096a11b40058a8914f629dc53f837b193e100c1e7848d19ae2a140a88a82801711b42c2887d108e022c06e811505ca002c1398aad088a52e41e7840319ae1234a10411581ba07742c240e3aa6e04c435486a3046202040b480c9150e36c455585630346038c1a989b7022a30ac55e411587f6003a071c081290608e41189649004d033e1338a2f14460bd40a48585110221f44418861108e4dbc25b8a1b144a0e9c7b28c5b29a903260b486a30d5204c4a418081046218fc29e800f2a6e1a5c0a68267029204540b09649071207540e387a30b0a587c071888110fa056c7688861108e0f3c25a844308da100c2468cd70192033a0b4c1210d461aa40989483010208c431f853d2a6e271c0b489bb137a26c44da82290f460a8c54f80dd035905a6a4189df04420e5435186a90262520c11889c701021d4429e8168835b0fc4768416993ba04844e488e511d2274c3d18168833354dc355808a82631cdc3d281c50d921d1c3f983e50ea21a8c35486ab2a6e0b8c045874d19620c247f1400f83321e940d686ab07ca003c0cc81ad0fe604c20d6c6ab0d461aa4a418ab7156a1e8c04082592a6e06b465881f713ad05a60b48588818b1a8c35480c4833354dc355870f0e72022c205418b8476066a0bbc18910c505be2e884d30d7105b60418ae8818b18d406240e18a1e03820b5c6a906dd057e24f832082bb0014b15415980260aaa099c2630791047e21585010eb9046614a8b84822f00dc4c490ed094e15c2088c98f246103fe2348941022103a618f869b04690396233846302290326237811e816b085c0cc409388d2251a041c08301d2001405a80930c7618f413780e5071630f45a680c881cb00140728b7f287e2902072c0050193045c14d4093816a020c0748635000a18f43d580e505265aec127829101fe032400a8093153605aa07fc08301d2226c1d9842301260f841b240e58c6a020c31e87ab0c7602d4074823502be0c7c44d869b01ca0054049819c81cb001414980ff2b8d02d631a8133010600f40748087000a18a431d863d0f5602d4b24827914ae3ad408c8edc816b0abca22865728c630f41588382810718d40418013010e02d405fcb8504dd02d6002817a810703a407286350106066c0028159009202d41ee8135056a054c1788aeb0fa6073c05f821d03310566002835a822f0f841ad40e780920562041c629000a0a4c07480831982177c11b8285022e0052041c08301d200141498be3002a024c14d4083822e020c00a8005052618f40748635123253ac2f2806b046e507c1488ab301ce090411c831f2696089416f40e7800a0a4cb7596bb29d20a6c19382fe810703a408b8005052618d412c824f0a560a4407387470106005208bc0051da60a6a041c00512325bac38f817729d20ad404140e9822e03a4009813384de18d40028c01170903a6002829b000a04ccb5d811701121bec07483bc82670014044829300be027c19381170df65e1c07d82b506860ef208bc00509b218ec08b816f000a045c1498251002a0dc47664117800a045c14996bb04a6466428186290d01045e31a8005010e182c1e18197025e09b413740ff800a0a4c30394ea81d30014149825323321a1c14840e5800a0a4c29382370029027604e80e481cf1a145e940a3ac5e10347e84083865a195400684910d7d01a61aa82e8807b520c13b401786da004ea4182770026005c312401d800a1b12009c01d2906004c04386eb0de2005c14f836900d203cc01e82a7075e114c12a81b680d30da414f95370486001407483eb001a155c06a84bd02b203fc18d82c2807b520c00e95370486295c3cd8013010e1bc400b83530a1e03c45c28a5514a243047aa832f1aa1009618c803c803b004c3758017003a280c012800d05fa054c42c8369069a03cc0998217022d0096a41829f2906295c0098005028a58ba00ec01306d2) (ReplayFast.packedGroup 6 0xe61379087032e024432e808900590026b458c03246a1fe400481450f7e01ea00bc01700160db200bc01700e600e40588be515c502c6a418017075e02fa01cc039133101ce1d1803901160e7c0588073002e2b8a058c0390746034c1b69375002e03041cf808b0db20014058871d1276101404383690d9a08741a888cf11a6032c0da83970835032e8498265078a032c417859507a501ce19d83608073021c01c836d02f6520c0bf8039a90603bc04383a305720acc009800b031202441db83690ace01cc01c818508a602fa01cc00b093e1c7408682fd008a3694833803901ed04362b383a915c503de2fd80ca81df021c00780e306da05ea071d48302fd035ea41819a819f520c18f823901d20bd417393f28197170c9dd88288193520cae240c78b0e15b2062c00d02a6020c193804c8187060c0b281671525013602680c5179d013606181410192031c065804d16560a6c0169269007a1c7c152872506164882026c12f0786030cb52804d01aa4dcc08b83a0819704bc1e18141018e030cb5283f71dbe5e241dc802d12322cac08b842e8193030c06483f907e6198c0168b2b01aa59940c28ec88193030c06289d90cc200b459580c50f2a599418c8960818b03540c240c3a90609bcab38421017a011405040bda10e0fe47244045965601145c8826b017a46bc195833f232902f61d0849f0709011600280911656025402680d5030a022c2398045093e0e846d2404581aa4e54b328b2b1b4a13bc05e82b301860c64022913a81872cac6b040bd862a23dc05dc3110399025604880950d2e0c9419580bb1c3a349c7948f2b03fe5a1c7968f39095a01141d08f2104d216f478f40bb812a0c6434b80bb03fe45ec0538d208177025418c83251ce202ec13183af2b962bba05dc095183a0244b4587f5276e1fdc44987f910620cac34b85c52342361cb4391fd0e462d040de88af235636942ca85eb0b161cec3504095812a3a1405391e6812b56e4ab34091a112476c04880b109ae47a404a8e8306560cfc8ce40b1a3ca0254741809123b602a48de852107d246b204ac091012a46b4adc91e900a242248ed84d50632536c8be409587ee4792048d1e5012a02445574095812a476a053c3f904dd025684480951fa60cbc24380ef23d102568c88fd306464222048d1db012242247e9959f065e47a2048d1ad23ca0fcc1374085852e096c883408182fa376a03ccb571ea901d61fb806480e7002c38b4071841e01e4090406f842e09d2019c669078617f466e82fb095e029c6f04029806600a48c1924f214609f404192510cbe520c52b8293127a00542fe80a9123202e433484ed2cda1fd49db87f110a619a4924812b24a2197c8518c630c36556c2ca871d0db211ec24f86b514f101562fc827d1942318a019c08900533a8c0148e9f032e00cc755403f8b720b1c11e40339d521974016c29b02f60292014c3c31b39009e019806f0f65004632180dd075608a4b51809316162a7c07f887d111201bc03893c327c20b342fd8091002202540138d30802311e42128ce50022200a013c0dd031e06340c84019801654dc014808b004e00642d78b3b07cd00a601f802780aa00660138019005254dc016803f81063552016c3371765009e01480268033520c0148239001e0e7c00c80752a6e002c01f9649028a00b403982fd055a256a039ce39064e29aa01fc00f01060e7c009953700161e9407a86572a22206ca228715049a0aa41cc85d306e2085c0ed8db6803300a400c402d8026002c1b38cb8805300a4041846500ea54dc133800f072600b4b6c814503ee1e8c0408abb00e616140bb8ab6805b00fc03a866f007e54dc00587a5005a0adc512402d88ca52343d18abb01ee167c1ab4029aa6e099c00587a5005a00a415b8a250f46030ca7286f90d9a285a016c00f0726020c23280752a6e099c00587a5028a020464895770faa1f5c3d1936911021cac2c2853d0eaa00b4aa18ac68103020c007839300160d4c141853d0b0a220443f87d726d205e40c0403f804e015403a80292a6e5c64041800b007e01cc1a9816280e71e94bfe84650f92037c06e88d514fd009e02a8075005254dc3d28081010a02c452a8e0b00e61f2401387d901ba20145439511047e0a342f697fd159902c602a87a501020214a9b82170052051403a80bb06a61f2406b80dd150e02c40e481db051e38b205dc0550f4a00a40a295372e32020c007800b05064e5433480fd061e34dc2b3839f158a2ad43f08aa2810b00a40a2800f0726004c1cf8aa3010a0d9c05d80bd047102ee041801306ce5bec0aa8512810b2a5c4db80ca80ab01544ee4081a0ca119ca2c8acc80ab00a4041948313be015401689da80ab523443e88230f46003c1cf839328b6274c056947728f900fe00783932db205140fb87a3156e143c0c48abf158e059ca2a872a805b002c6804029aa6e5c64041800f0726002c3d2871d073e00640a68a1908ca00a4a418a25291a1e8c441936f005a280c07b82830a7a00fc03a89b2807f28940a6971905460f445088a1b0392195c05d402d910622b49b78881106a01dc2f68667021e100408685c3007e2fcc0894029a90654dc0a680192e32020c0058a2501860a0c0a68465272a38fa00cd5371445003e0078019001600143ae802918d254dc29e8367143e160a00cc00b0106)))) (q (q (ReplayFast.packedGroup 6 0x2b40e1803a8087020c161400f950e2a340078042808b010c0224027951a29ec013804d00b202fa026ca7b009a30a4508404d94f6077c23187de804f075407a80271502152c9ee887f115229ec38288c90e5d009e23482290106011453d8011291a220443e881d104621a406a85691192009c03c804d00ee2a142a0947d114251ec14e82ef08060aec4764077a95a15841498253050a43640f2404d94f6013453b812d00ed01e653d801106a60d9c0268a7700ef0384ba48a82804f29ec4858907291a21f441181ab002201dc1b38a771392009c0d940778ad2035453d890b120e523443e8823045206ac38280111392009c0d9957106ea29dc177829d0d9a377c21388ed01be082410082bb14fe104c1164059814e11943ef404d94ee29ec54281d1169d010e14581d500861e844e49537089255da021c04301de1e8c4e7971d03a9011654681d5151603d4022822905161a2a022c0f5291a220445d85eb0e3a03a414586e0808754dc50a403985620d32016d0e3263607ec197809b20690096002855b2cca37ea009c08f0479000e009838f06a6004c0018141005a00e41b38295068208fc0128059021a045428780c30672043a012c02d052a1bcc3758003001a2ebc0188005049e093402184d509a22f8c079815d07fe0d1403c90c105a60e0c0124043805a0014045807701aa073c1614039805a011400280392d0e010c21d4045800613545b580588087000c06a80c4807300b4002804d058500b6002809f067e034416140138006004c1b680031802004c071400983d601ac2f2817500860982001c00900060114004817b053600e401689fb09ae01ec8fe814b0016020c3d680d5012900e6022800902f601ec01c813b1409011600480450072046a022c9fb023500260048045015209ac6c2402d810e00b4001408780f6477c843804502f602c44fd91ab07424684250899323a501ee0a3800880b3044c02c810c80ef0124048808a8077035450840118022004c01d826e80e30c5c7494011802200ee072813c8023021c0958edd002201dc038401180221b64071401194aa004409081ab014a01ec52d879b1382045c4808905041e07dc30685a70076036c06c81430f65009e0f88193032a03fc0138092802302941078011149601ec52d8a031852295203dca590032083a008ca59002201ec52d87a50016020c69b407b814a1e6c52a820f014a119c00889c1022e07dc30680dd148e05147ee8a028023294c52a80a5041e11a44e0811712022414a46801110fe291c9b482a5010601ec501839d058101ee4e08a5903521cac03d8a5a82070c5c74840edad6a06140e784d500a218c2067c3f71da902f619f8327010a23c40574085810a1542055d065025d0246048863081431abc3538c2080f70e4c007403d88fa4062003c0610701000601e826f007a0bdc210842b085a01ec26984d509762a740558767000e32b417b8421085a02848158f95207640cc3918b030a3e0002050c421065e4e0486d90e1029e2d02003d30721d64c9c00380fc80f7013c9ba803d085a0f0c2e8812f00f6569c051832f2c6d01ee1e1803d025e1084215813f01da07f4b23403d829a0284210842b009e10b406a877f023e419422883ed007a01ec05e838d019d028621684210a02005c081813320ca02840268121052a041c2a483670929041e14a820508a9040e1f69064817b36440ce872314d901ee083846508ce01ea048c4bd05a20a52016c045210d00261379567032e0f6c0a68009005a02f404a88ef073500b61379567032e00240d7802c8013559c1ed814d04de065c04883f91e76040c05e81510b8a02540bd80091fa1054613783f907b6559c0cb814d017a02547e8832f11de479a083c0cb08c6041a0a6c501002d052e75a80a482934cec57040e9a90603a2050d48301410166a418058827f520c55b413da90608ca09bd4830e7904cea4181328263520c17a412da9060d22095d4830bdd049ea418a708247520c18f4121a9062e1208cd4831899045ea418158822b520c1394113a9060962087d48304890436a41824081f3520c11c40f7a90607b207ad483151103bea418a8e81af520c0a540d3a90604fa065d483025902fea418126814f520c509407ba9062c1a039d48301f100c6018808b00622cac26f82ad0c1500c600280d50062137426f843a806300c4a4195370d6a1ba4af28b2b02820d4c009800d06ce568c4038073072607643a4839d00f6029cb2480f500b20902053d4830d6a004c1b38353014e101cbe38abf1aa2277a053c3410d2e0d4c0538abd13ba4ea43ea8a9706622a8a053c005014e0bcc2a589e2814f520cbe3800506a63544179854b158501eea418141156e2bd455a89d704b203d4b248d51156101ce06a83be806356e4595901a802f005c01c803100e6421c0228c8e80e7005c01c80a71c92011416a403188420fb406b401781ae03040398421009e005c09b85b7099200c4017859d07b2503200bd483084210ac00b807301aa09bc03d884d0abe475a03dd48301520ff40998118802f520c01c8073085600143ae8c71002e0cfc159819b052a30fca229199049101ce039804f084210ac9ba84e501ae04f45714073a90610ac27d826f078e2adc0398c8e8073022401c807b016307048c7407ba90605ec14d8a5704de01ce0cb865d0121) (q (ReplayFast.packedGroup 6 0xd4018809b07f21ed201fc005057e0b44296831b042e075a01ac013006a17440038295003e014c027842105660354060803f2df2093c126802f03420e94005836a807f00a4002803f062e00b4014800700a900fe131801f000e010c0268e2f1d1e011c020803e8087001c0214053802600d40038295000a0afc02996f9049e0b4c219836a80a7004c01a8053062e00b40038013006a00a402ac29507e246648114053805a001c0148043852a007c1f89199242100d600f89f28027098c021800300262f0c3788007006a31ac3fa93b70ff220c42df800500a60acc02a831700ae0fdc1e2804d1c56057c6074057803e3a7465589fd1f69015600380350b7e007c02a83f700ad015600f8e9d195627f48a2405380a60c5c001800708d5014e0038003006a31ac3fc88310b7e007c02a805300af38bc74a84af078901560038003006a31ac3fc87c5003e0fdc0888e9d0aea1f8c7ed404380060014131800111de001c70c8c6b0fea4edc00f80430c5a2b8c07e865f06323bec3c6869b0c35014e00f800705d9013600f80071c85011e00f8007020638e201ec01f000e07a2016c01f000e01c471e4025803e001c03e8329062238ba011c01f000e1ed4bbd83f7110e590a010c01f065602ea00fc011003e001c14d82950042599401180250676317c0008005000e52a45c18ecc8047009400080668043007c00383bf0535007e01280070536001414a88bd005a007c0108017000210ac0268058803f22cc19d86890ba200e4011812916e61ae437787f3003e32ec3a5402d804a001c14d82950676014409a80030b7a536c01691390239008601e800705360a5445e833b000a008415f8dfb05520b445ee82ff0b3a04e49aa8399074a072c2728057027e001c14d8005029100f6003829b052a00ee19d88b3000a008415f82d3113100e60b7800b00a500de17f8a010601009e02883c3062602aa012c011004e00dc0028039004a001cb7c94a918bd00de0088027000a00e40128007052a093404e8036807300440138025000e0a545c180810e6100de0038511030e01d403e402da6ca1694a8c8261298a018a012c011005a00e40ec80370062000c09a8025221e039a01cc2fd005b00440098027005a001c14a88b3023a001c14a8b73003e0cec45e86890dde1fcc383874b03a64d5a01bc007053500b600980270de2001c08e4027800e0a6c0084013800e3454009827b04fa21aa009c007002602341d04013802600f41fc803680275a44003c007076200e2003c013000e00b4013801b0132567c6c940278026001c01680fb1722009c5534007808e001c018835d0071001e009800701320ca402380292b3e012c04194a703620b0c21080692092004c04c83291f9a020c051904b206a40fc823902d00aa147c22d8072800f00e401d806f000e5ab2037c0130652001c092403b808e00e401d86f1064e0e04bc380612ca602da01dc013007619a4194825d2479011e01696650073020c00982c2805b004c28880990c2e09c4197806507e64a92009c33f002500a6140800b1299004e0098029005a011cacf96751722004c016959f0052011c01c888d26ba012c041806f0146029414782b317823eb4007406f8b7e2e44009802d2b3e00a40238039111a108418b966d02da1fd432f93b705664ef465291468073004c0168029008e567cb3a8013005a567c014804700de01dc0b68f05007211c203bc317002600b4014804700de06c4acf8b9102da1714b3687f90f8a00e47a481bf00fe042445a40398fea4edc009802d0052011c037804b036217440418b910cbe556c6318b2d014a1b642f9828f00720daa037d59f1119011e0948683077500b601480831722023c01696b515c618b432f80a5051e010c07e83191f4a011c77d82b305421af2023cb912ab21e343fa869b1835010e1978a66805b004c0218047084200b202cc4e500ae04fa026c0cd065e58ba016c3c307da419401640478026010c022c083064e3fd42ce8693079a13940dc85670a8d010e009808300520004193837100ba1a641e580338d060bfc1bb82be805302240094027ac160e82009c0330052009c64b801306d62dc4021833f1722146476a8b0f01065b8c21d4033804e325c0218013067e0c9c3788033008e0e0406a82b311c20184446813101d60432019c08318721bc45c88333047a223436c816d2ab659d2013c35d067e004c0228083015e010c193804d004e197c06480330bf9013636c8083015e17145c88333047a0114aad8026808b290418583231f7d010e009833f06c9004e193801311e20de402180831f9d004e00980298702018400a40139722020c19f80290666004c3f887fd008a0c9c34c8c97045e0dac15f833d06ee245418285a505f2544416295850a1a14646d683a108e90116041833f00520c9c341974f05fe0ddc15f8043870203540374029852e020c5c8806d0cd200a4197829924f617f41d0804314f21b6467f404392762e4414b86692cda0cbc042835b2ab649fa019c06d00522e447788033074100ee18e8096804f1e1c4e8401b80360ca44ca401b881209c200cc0d701a6032c1ac80f6801f2a1c0228a8703aa03d423487a30452003c1c989c900322a34013839d142211242a7822303e207bc0f98d250036183200cc01903a9003e543800f008627240ea80f508d2) (ReplayFast.packedGroup 5 0x8bc059837105860afc02d805d0072008417f803f8f5e03b201cc001000a0afc16180790f6e1824031809106fa02d200fc05900120d9cada8015064e000c002806107020d940198a68801300240418039005a00fc14d804f003e022432f833f0bfa5b44a7584f917c6023c09f40098012020c00fc29b06ba0b0a004c083007e0a6c193833f06ba0afc004801f0042046417f80bd01460144679400981060a6c1ae82bf067e00fc02f822f01120c9c04b807501060afc03c829b00be0e7404887930126168c2cd85ab012a00241f787470779025e1cf800b1972024a03ac217010600fc1d28a2b0a8e0df41f7809715b601d40ba93b10b59025e14280970bca0ef204bc4cf08750146051865f061a0142045c2ff012e0082003c00704dd00d66798034807f0a4c00840258116042c0848024801f00fc00740998142003a00ec01d001d025e16283ac800f001c0d24095858a08aa049c2c507a90246162975a811f001c629408d800e05ca045c0072c4d021e1628126810b1c7c0074081858a048a03fc2c5071901f61628a3480f7223c0074079858a230a03bc0f1001d01d6162850480e754440074071800e5f2a037c2c5022901a6162810c80cb0b1407c4063858a5dda02cc007179d015e003965680ab001cad34053800e4352028c0072135013e00390ae809b0a9c007404785a6003a021c00721ed01060039082807b001c8634039800e42c201ac0071f0d00b60039074804b001c70d4021854a003a00fc24b001d006e00390e280272edcaf2959700a230fc775859905c20f8a006c007001a041400983f91c52129472d4013800e28fa006c0071f2a438425290e4800f0044003829b0026003400f891700ca00c4010400d84c6009401680030062003400d801f000e3b241d0849f190e12fa00dc02d0062000c00f801b07ea297a00dc02d006200940098034801b00b41318025000600c400d800d003e001c01c8ec90742127cad084be8073098c012802d000600c401c89e1003e37e201cc02d04c6001401280030062006c006893b003e5dec143887b07420404531849f0c0648d201ac01f24160c64971402d804a004c00f803d18460fd403f4025802600940018031003e222a012c013000a007c6d0803d004a1714016848b0fea10849db807f126e1912016c013003e5ad46d08007052a008cb3a4025803e4152011c0050de2209c06380388037007c58b4013803e004c011802d003e006c1fb8024805b000c01a40238026007c0118001005a00d60188a60805b004c011801f00022a9a011c3bf0027004c01a802d0062008a016c035002600b400f80ce806b004c003801f0786))) (q (ReplayFast.packedGroup 4 0x2402c8061051e0c9c1c08bcb058610ec005851906ca13f421c873f026d007614d835d053602240418293000e00142c382c3002a002421a843b0172179470b8ef109fe13f41f781cb0e7e151a00dc083057e0cec6fd808b060200dc346802a802f020c161804513e5004e1b8805d064e001434c83ca80170a3c04182c3000a0c9c7e7836b16e2337c31c95c08013006c02183f30079001e0048005000e559c0fc8040800f0024003959f0081002657182c90012345400b800b052a00ec020400b9a2a02cc038400986b600b414d803501060d741938fce800b004400480050062007c486800b077a3b3419380268017002400f80050016004c054804906ce0a5403f8343009a0cd2005c0050152007c3054005803e00147668005003a007c0048367052a01fc1a194eb0bca00840238363086627ca002c01d003e00241b3800506a601b4193804b01660dc402d802f0016529c03d804100d201bc040804300a65b5c032402f93e6079c17f83031bf616742159604803b007c1de801f0c16007c0048005051e0c9c1178061149200bc1c08743048e00cc377896b001600e403983c1003900e603c81c5010e10d2019c005006627ca00fc00906ce56d400f80010072013e001800505860a5401d84548073007c000800900060d9cada8005064e) (q (ReplayFast.packedGroup 3 0x20c16183b100010016002800100060cfc7664005800a000419f800300920a6c3058c3f17de0214159800e800b000419f82948003007400480050002001c14a808d001600a4006c42107f9002e04689f3040a019a003c009000a00040598056800b002400e8083000e015400282c3057e002c109802900260a540468025001a53ac2f2802307fa2fbc09f939b1c2e008404c8018802700a400280830586084c2e882bf0096567c596819f0c1e0dfc02b80052b8201dc03e8ccc8017002400e800b052a023422a94eb00d6013c00d400b8012005c04182c3001200741b880b300b6004c01f4009803a020c0038005002a) (ReplayFast.packedGroup 0 0x22001404182c3000e000400182951d9a182c61f800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36478 : (runProg 6 (evenMask 217) (s36478,get4 s36478 0) p36478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36478 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7118,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z5053 u76 76) u112 112),Z7587,(R u79 Z743 79)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6168,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2731 113),(R Z6692 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3760,(R (R Z7209 u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z985,(R (R Z5457 u32 32) u96 96),Z7687,Z985⟩,⟨Z2110,Z6310,Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z365,(R (R Z4209 u32 32) u96 96),(R Z7289 u82 82),Z365⟩,⟨(R Z1283 u90 90),(R Z5864 u112 112),(R (R Z7798 u44 44) u104 104),(R Z1283 u90 90)⟩,⟨Z2229,Z6448,Z2229,Z2229⟩,⟨Z3124,Z6893,Z3124,Z3124⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4854 u32 32) u96 96),(R Z7501 u88 88),(R Z587 u44 44)⟩,⟨Z1490,Z6059,Z1490,Z1490⟩,⟨Z2468,(R Z6591 u116 116),Z2468,Z2468⟩,⟨(R u127 Z3253 127),Z7033,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7138 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z5143 u32 32) u96 96),(R (R Z7615 u104 104) u116 116),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),(R Z6198 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2781,Z6721,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R Z7227 u82 82),(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),(R (R Z5656 u32 32) u96 96),(R (R Z7715 u104 104) u116 116),(R Z1046 u22 22)⟩,⟨Z2141,(R Z6354 u88 88),Z2141,Z2141⟩,⟨Z2986,Z6820,Z2986,Z2986⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4536 u32 32) u96 96),(R Z7340 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1301 26),Z5970,(R Z7829 u104 104),(R u26 Z1301 26)⟩,⟨Z2302,Z6494,Z2302,Z2302⟩,⟨Z3191,(R Z6932 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),(R Z4894 u112 112),(R Z7522 u88 88),(R u79 Z656 79)⟩,⟨Z1536,(R Z6084 u44 44),Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6620 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z7052 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,Z7159,(R u1 Z43 1)⟩,⟨Z922,(R Z5187 u112 112),(R Z7640 u116 116),Z922⟩,⟨Z1990,(R Z6219 u82 82),Z1990,Z1990⟩,⟨(R u63 Z2814 63),(R Z6745 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3866,(R Z7248 u82 82),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5741 u32 32) u96 96),(R (R Z7749 u44 44) u104 104),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2167,(R (R Z6383 u44 44) u88 88),Z2167,Z2167⟩,⟨(R u63 Z3025 63),Z6842,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4696 u112 112),(R Z7407 u88 88),Z459⟩,⟨Z1375,Z5999,(R Z7850 u116 116),Z1375⟩,⟨Z2351,Z6540,Z2351,Z2351⟩,⟨Z3214,Z6959,Z3214,Z3214⟩⟩,⟨⟨Z695,(R (R (R Z4926 u32 32) u76 76) u96 96),(R (R Z7539 u88 88) u104 104),Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R Z7083 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R (R Z7181 u82 82) u104 104),(R u65 Z118 65)⟩,⟨Z969,Z5293,Z7666,Z969⟩,⟨Z2040,Z6248,Z2040,Z2040⟩,⟨Z2875,(R Z6765 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z315 15),Z4038,(R (R Z7272 u82 82) u104 104),(R u15 Z315 15)⟩,⟨Z1188,Z5830,(R Z7766 u116 116),Z1188⟩,⟨Z2183,Z6411,Z2183,Z2183⟩,⟨(R Z3095 u44 44),(R Z6868 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4767,(R Z7465 u116 116),(R u15 Z513 15)⟩,⟨(R u26 Z1409 26),Z6024,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2381,Z6566,Z2381,Z2381⟩,⟨(R u63 Z3232 63),(R Z6994 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z720,(R (R (R Z5010 u32 32) u76 76) u96 96),(R Z7562 u88 88),Z720⟩,⟨(R Z1814 u100 100),Z6147,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6667,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,Z7101,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R Z7125 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z5069 u112 112),Z7593,(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),(R Z6176 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z6699,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3764,(R (R Z7213 u82 82) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z989,(R (R Z5461 u32 32) u96 96),(R Z7694 u116 116),Z989⟩,⟨Z2116,Z6318,Z2116,Z2116⟩,⟨(R u113 Z2947 113),Z6807,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,(R (R Z4326 u32 32) u96 96),Z7297,Z369⟩,⟨(R u26 Z1289 26),Z5915,(R Z7812 u116 116),(R u26 Z1289 26)⟩,⟨Z2238,Z6458,Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4858 u32 32) u96 96),(R (R Z7505 u88 88) u104 104),(R Z591 u44 44)⟩,⟨Z1494,Z6064,Z1494,Z1494⟩,⟨Z2478,Z6599,Z2478,Z2478⟩,⟨(R u127 Z3257 127),(R Z7040 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7144,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R (R Z5147 u32 32) u96 96),(R Z7623 u44 44),(R u15 Z767 15)⟩,⟨(R u102 Z1967 102),(R Z6203 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6731 u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7232 u82 82),(R u65 Z239 65)⟩,⟨(R u86 Z1053 86),(R Z5689 u112 112),(R (R Z7724 u44 44) u116 116),(R u86 Z1053 86)⟩,⟨Z2145,(R Z6362 u88 88),Z2145,Z2145⟩,⟨Z3002,(R Z6826 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4544 u32 32) u96 96),(R Z7357 u44 44),(R u1 Z414 1)⟩,⟨(R u26 Z1305 26),Z5979,(R Z7833 u44 44),(R u26 Z1305 26)⟩,⟨Z2326,(R Z6507 u104 104),Z2326,Z2326⟩,⟨Z3197,(R Z6947 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R Z4900 u112 112),(R Z7527 u88 88),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6092 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6628,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),Z7058,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R (R Z7164 u44 44) u116 116),(R u65 Z63 65)⟩,⟨Z941,(R (R Z5236 u32 32) u96 96),Z7646,Z941⟩,⟨Z2016,(R (R Z6224 u82 82) u116 116),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3875,(R Z7253 u82 82),(R u86 Z287 86)⟩,⟨Z1135,(R (R Z5745 u32 32) u96 96),(R Z7753 u104 104),Z1135⟩,⟨Z2171,(R (R Z6392 u88 88) u116 116),Z2171,Z2171⟩,⟨(R u127 Z3049 127),Z6847,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4733 u76 76),Z7422,(R u26 Z475 26)⟩,⟨Z1388,(R Z6004 u104 104),Z1388,Z1388⟩,⟨Z2358,Z6547,Z2358,Z2358⟩,⟨Z3218,(R Z6968 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z704,(R (R (R Z4955 u32 32) u76 76) u96 96),(R (R (R Z7547 u44 44) u88 88) u104 104),Z704⟩,⟨(R u102 Z1756 102),Z6128,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2550 49),(R Z6649 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R (R Z7088 u88 88) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7189 u82 82),(R u65 Z129 65)⟩,⟨Z973,(R Z5303 u112 112),(R Z7671 u104 104),Z973⟩,⟨Z2050,Z6260,Z2050,Z2050⟩,⟨Z2883,(R Z6776 u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4079 u32 32) u76 76) u96 96),(R (R Z7276 u82 82) u104 104),(R u79 Z334 79)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5836,(R (R Z7777 u44 44) u104 104),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2187,(R Z6422 u104 104),Z2187,Z2187⟩,⟨Z3101,(R Z6874 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z524 15),Z4777,(R Z7470 u104 104),(R u15 Z524 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6030,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2392 102),Z6571,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3237 63),(R Z7002 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5032 u76 76) u112 112),(R Z7566 u88 88),(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),(R Z6152 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2659 36),(R Z6675 u44 44),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3462,Z7105,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7130 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z5091 u32 32) u96 96),(R Z7600 u44 44),(R u79 Z751 79)⟩,⟨(R u102 Z1900 102),(R Z6184 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,(R Z6706 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R Z7217 u82 82),(R u1 Z200 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5601 u32 32) u96 96),Z7701,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2125,(R Z6331 u44 44),Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R Z6811 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,(R (R Z4428 u32 32) u96 96),(R (R Z7315 u44 44) u88 88),Z377⟩,⟨(R u26 Z1293 26),Z5956,(R (R Z7820 u104 104) u116 116),(R u26 Z1293 26)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6472,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6909 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4881,(R Z7510 u88 88),(R u15 Z622 15)⟩,⟨Z1499,Z6071,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6607,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z7044 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z7151,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z5169,(R Z7627 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6208 u82 82) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6736,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3831,(R Z7236 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1075,(R (R Z5732 u32 32) u96 96),(R Z7730 u116 116),Z1075⟩,⟨Z2155,(R Z6368 u88 88),Z2155,Z2155⟩,⟨Z3012,Z6830,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4552 u32 32) u96 96),(R (R Z7378 u44 44) u104 104),(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),Z5988,Z7839,(R u26 Z1311 26)⟩,⟨Z2338,(R Z6524 u116 116),Z2338,Z2338⟩,⟨Z3201,(R Z6951 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z684,(R Z4906 u76 76),(R Z7531 u88 88),Z684⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6634 u44 44) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7069,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,Z7168,(R u65 Z70 65)⟩,⟨Z951,(R (R Z5262 u32 32) u96 96),Z7650,Z951⟩,⟨(R Z2027 u104 104),(R Z6230 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6754 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3881,(R Z7257 u82 82),(R u102 Z291 102)⟩,⟨Z1167,(R (R (R Z5749 u32 32) u96 96) u112 112),Z7758,Z1167⟩,⟨Z2175,(R Z6398 u88 88),Z2175,Z2175⟩,⟨(R u127 Z3057 127),(R Z6853 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,(R Z4748 u76 76),Z7443,Z503⟩,⟨Z1393,(R Z6011 u44 44),Z1393,Z1393⟩,⟨Z2367,Z6553,Z2367,Z2367⟩,⟨Z3222,(R Z6979 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z710,(R (R (R Z4980 u32 32) u76 76) u96 96),(R Z7553 u88 88),Z710⟩,⟨(R u36 Z1770 36),Z6135,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),(R Z6654 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R (R Z7092 u88 88) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3743,(R Z7201 u82 82),Z152⟩,⟨Z977,(R Z5308 u112 112),(R Z7678 u44 44),Z977⟩,⟨Z2089,Z6272,Z2089,Z2089⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6794 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4119 u76 76),(R Z7281 u82 82),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),Z5846,(R Z7781 u104 104),(R u26 Z1236 26)⟩,⟨Z2204,(R Z6431 u44 44),Z2204,Z2204⟩,⟨Z3113,Z6880,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z555 79),Z4810,(R Z7490 u88 88),(R u79 Z555 79)⟩,⟨Z1468,Z6038,Z1468,Z1468⟩,⟨Z2401,(R Z6576 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R (R Z7017 u44 44) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5039 u76 76),(R Z7575 u116 116),(R u15 Z732 15)⟩,⟨(R u36 Z1828 36),(R Z6158 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2669,(R (R Z6680 u44 44) u116 116),Z2669,Z2669⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7134 u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z5127 u32 32) u96 96),Z7611,(R u79 Z755 79)⟩,⟨Z1911,(R Z6192 u82 82),Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),Z6713,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7223 u82 82),(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5605 u32 32) u96 96),(R Z7709 u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2133,(R Z6340 u116 116),Z2133,Z2133⟩,⟨Z2977,Z6816,Z2977,Z2977⟩⟩,⟨⟨Z390,(R (R Z4524 u32 32) u96 96),Z7321,Z390⟩,⟨(R u26 Z1297 26),(R Z5962 u82 82),(R (R Z7825 u44 44) u104 104),(R u26 Z1297 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6484 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3166 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4886,(R Z7518 u88 88),(R u79 Z645 79)⟩,⟨Z1510,Z6079,Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z6612 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R (R Z7155 u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5178,Z7632,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1975 102),(R (R Z6214 u44 44) u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u86 Z2797 86),(R Z6741 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z275,Z3858,(R (R Z7243 u44 44) u82 82),Z275⟩,⟨(R u86 Z1122 86),(R (R Z5736 u32 32) u96 96),(R Z7738 u116 116),(R u86 Z1122 86)⟩,⟨Z2163,(R (R Z6375 u88 88) u104 104),Z2163,Z2163⟩,⟨(R Z3016 u90 90),Z6837,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4660 u112 112),(R (R Z7389 u44 44) u116 116),(R u65 Z446 65)⟩,⟨Z1366,Z5994,(R Z7845 u44 44),Z1366⟩,⟨Z2345,Z6535,Z2345,Z2345⟩,⟨Z3210,(R Z6955 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z691,(R Z4916 u76 76),(R Z7535 u88 88),Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6112,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6639 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z7075 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7172,(R u1 Z104 1)⟩,⟨Z962,(R (R Z5266 u32 32) u96 96),Z7656,Z962⟩,⟨(R u36 Z2036 36),(R Z6240 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2855,(R (R Z6759 u44 44) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4006 u32 32) u96 96),(R Z7264 u82 82),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),Z5818,(R Z7762 u44 44),(R Z1177 u88 88)⟩,⟨Z2179,Z6404,Z2179,Z2179⟩,⟨Z3071,(R (R Z6864 u44 44) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4760,(R Z7448 u44 44),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z6018 u116 116),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2373 u38 38),(R Z6559 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3226,(R Z6987 u44 44),Z3226,Z3226⟩⟩,⟨⟨Z716,(R (R (R Z5006 u32 32) u76 76) u96 96),(R (R (R Z7558 u44 44) u88 88) u116 116),Z716⟩,⟨Z1809,(R Z6142 u104 104),Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6659,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,Z7096,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3749,(R (R Z7205 u82 82) u88 88),(R u36 Z161 36)⟩,⟨Z981,Z5440,(R Z7682 u116 116),Z981⟩,⟨Z2105,(R Z6284 u116 116),Z2105,Z2105⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6799 u88 88) u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z353,Z4170,(R (R Z7285 u44 44) u82 82),Z353⟩,⟨Z1274,(R Z5853 u112 112),Z7792,Z1274⟩,⟨Z2217,(R Z6438 u116 116),Z2217,Z2217⟩,⟨Z3120,(R Z6887 u88 88),Z3120,Z3120⟩⟩,⟨⟨Z568,Z4846,(R Z7497 u88 88),Z568⟩,⟨Z1479,(R Z6048 u88 88),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6584 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7021 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5047 u76 76) u112 112),(R Z7581 u104 104),(R u15 Z737 15)⟩,⟨(R u36 Z1837 36),Z6163,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2706 49),(R Z6686 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z7114,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7119,(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R Z5062 u32 32) u96 96),Z7588,(R u79 Z744 79)⟩,⟨Z1871,(R Z6170 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6695,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3761,(R (R (R Z7210 u44 44) u82 82) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z986,(R (R Z5458 u32 32) u96 96),Z7688,Z986⟩,⟨Z2112,Z6311,Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R Z6804 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,(R (R Z4210 u32 32) u96 96),(R (R Z7290 u82 82) u116 116),Z366⟩,⟨(R Z1285 u90 90),(R Z5865 u112 112),(R (R Z7800 u104 104) u116 116),(R Z1285 u90 90)⟩,⟨Z2230,Z6452,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6894 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4855 u32 32) u96 96) u112 112),(R Z7502 u88 88),(R Z588 u44 44)⟩,⟨Z1491,Z6060,Z1491,Z1491⟩,⟨(R Z2475 u44 44),(R Z6592 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7034 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7140 u44 44),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R (R (R Z5144 u32 32) u96 96) u112 112),(R Z7616 u104 104),(R u15 Z762 15)⟩,⟨(R u102 Z1958 102),(R Z6199 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2782 102),(R Z6724 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R Z7228 u82 82),(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5659 u32 32) u96 96) u112 112),(R Z7716 u104 104),(R Z1048 u22 22)⟩,⟨Z2142,(R Z6356 u88 88),Z2142,Z2142⟩,⟨Z2992,(R Z6822 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z4538 u32 32) u96 96) u112 112),Z7352,(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),Z5972,(R (R Z7830 u104 104) u116 116),(R u26 Z1302 26)⟩,⟨Z2312,Z6495,Z2312,Z2312⟩,⟨Z3194,Z6938,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4895,(R (R Z7524 u88 88) u104 104),(R u79 Z657 79)⟩,⟨(R u86 Z1546 86),Z6087,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2530 113),Z6622,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z7054 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R Z7160 u116 116),(R u1 Z44 1)⟩,⟨Z936,(R Z5189 u112 112),Z7642,Z936⟩,⟨Z2001,(R Z6220 u82 82),Z2001,Z2001⟩,⟨(R u63 Z2815 63),Z6746,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3868,(R (R Z7250 u82 82) u104 104),Z284⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5742 u32 32) u96 96),(R Z7750 u104 104),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2168,(R (R Z6384 u44 44) u88 88),Z2168,Z2168⟩,⟨(R u63 Z3031 63),(R Z6843 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4710 u112 112),Z7412,(R u26 Z462 26)⟩,⟨Z1376,Z6000,(R Z7852 u116 116),Z1376⟩,⟨Z2352,(R Z6542 u104 104),Z2352,Z2352⟩,⟨Z3215,Z6961,Z3215,Z3215⟩⟩,⟨⟨Z697,(R Z4930 u76 76),(R (R Z7541 u44 44) u88 88),Z697⟩,⟨Z1712,Z6122,Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R Z6646 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7084 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z7183 u44 44) u82 82),(R u65 Z126 65)⟩,⟨Z970,(R Z5294 u112 112),(R (R Z7668 u44 44) u104 104),Z970⟩,⟨(R u36 Z2047 36),Z6250,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2878,Z6767,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u76 76),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u15 Z320 15)⟩,⟨Z1189,(R Z5832 u112 112),(R Z7767 u116 116),Z1189⟩,⟨Z2184,Z6412,Z2184,Z2184⟩,⟨(R Z3096 u44 44),(R Z6869 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4771,Z7467,(R u15 Z517 15)⟩,⟨(R u26 Z1410 26),Z6026,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2382 102),Z6567,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),(R Z6996 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z721,(R (R (R Z5011 u32 32) u76 76) u96 96),(R Z7563 u88 88),Z721⟩,⟨(R Z1815 u100 100),Z6148,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6670,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7102 u44 44),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7127,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z5070,(R Z7594 u116 116),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R (R Z6178 u82 82) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),Z6700,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3765,(R (R Z7214 u82 82) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z990,(R (R Z5462 u32 32) u96 96),Z7696,Z990⟩,⟨Z2119,(R Z6322 u104 104),Z2119,Z2119⟩,⟨(R u113 Z2952 113),Z6808,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,(R (R Z4327 u32 32) u96 96),(R Z7308 u88 88),Z372⟩,⟨(R u26 Z1290 26),(R Z5942 u116 116),(R Z7815 u116 116),(R u26 Z1290 26)⟩,⟨Z2240,Z6460,Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4878,(R (R Z7507 u44 44) u88 88),Z618⟩,⟨Z1495,Z6066,Z1495,Z1495⟩,⟨(R Z2479 u44 44),Z6600,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3258 127),(R Z7041 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7145 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),Z5165,(R (R Z7624 u44 44) u116 116),(R u79 Z786 79)⟩,⟨(R u102 Z1968 102),(R Z6204 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2790,Z6733,Z2790,Z2790⟩⟩,⟨⟨Z244,Z3828,(R (R Z7233 u44 44) u82 82),Z244⟩,⟨(R u86 Z1057 86),(R (R (R Z5728 u32 32) u96 96) u112 112),(R Z7725 u44 44),(R u86 Z1057 86)⟩,⟨Z2146,(R Z6363 u88 88),Z2146,Z2146⟩,⟨Z3003,Z6827,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4546 u32 32) u96 96),(R Z7359 u116 116),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),Z5982,(R Z7835 u44 44),(R u26 Z1306 26)⟩,⟨Z2327,(R Z6514 u44 44),Z2327,Z2327⟩,⟨Z3198,(R Z6948 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z671,Z4901,(R (R Z7528 u88 88) u116 116),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6094,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6630 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7062,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R Z7165 u44 44),(R u65 Z65 65)⟩,⟨Z948,(R (R Z5247 u32 32) u96 96),(R Z7647 u44 44),Z948⟩,⟨Z2022,(R Z6226 u82 82),Z2022,Z2022⟩,⟨(R u127 Z2840 127),(R Z6751 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3878,(R (R Z7254 u82 82) u116 116),(R u102 Z288 102)⟩,⟨Z1153,(R (R Z5746 u32 32) u96 96),(R Z7754 u44 44),Z1153⟩,⟨Z2172,(R Z6394 u88 88),Z2172,Z2172⟩,⟨(R u127 Z3050 127),(R Z6849 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z7429 u44 44),(R u26 Z478 26)⟩,⟨Z1389,Z6007,Z1389,Z1389⟩,⟨Z2360,Z6548,Z2360,Z2360⟩,⟨Z3219,Z6970,Z3219,Z3219⟩⟩,⟨⟨Z707,(R Z4961 u76 76),(R (R Z7548 u88 88) u104 104),Z707⟩,⟨(R u102 Z1757 102),Z6130,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2551 49),(R Z6650 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7089 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7194 u82 82),(R u65 Z130 65)⟩,⟨Z974,Z5304,(R Z7672 u104 104),Z974⟩,⟨(R Z2054 u38 38),Z6262,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2884,Z6782,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R Z7277 u82 82) u104 104),(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),(R Z5839 u112 112),(R Z7778 u104 104),(R Z1205 u22 22)⟩,⟨Z2188,(R Z6423 u104 104),Z2188,Z2188⟩,⟨Z3107,(R (R Z6875 u44 44) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z531 15),(R Z4780 u112 112),(R (R Z7471 u104 104) u116 116),(R u15 Z531 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6031,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2393,Z6572,Z2393,Z2393⟩,⟨(R u63 Z3238 63),(R Z7009 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5035 u76 76),Z7567,(R u15 Z728 15)⟩,⟨(R u36 Z1822 36),Z6154,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2664 36),(R Z6676 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3463,Z7106,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7131,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z5099,(R Z7602 u116 116),(R u79 Z752 79)⟩,⟨(R u102 Z1901 102),(R Z6186 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2753,(R Z6707 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R Z7218 u82 82),(R u1 Z201 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5602 u32 32) u96 96),(R Z7702 u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2128,(R Z6332 u44 44),Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R Z6813 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z378,(R (R Z4470 u32 32) u96 96),(R Z7316 u88 88),Z378⟩,⟨(R u26 Z1294 26),Z5958,(R Z7822 u104 104),(R u26 Z1294 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6474 u44 44),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4882,(R Z7511 u88 88),(R u15 Z630 15)⟩,⟨Z1500,(R Z6074 u104 104),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6608,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3262 127),(R Z7045 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7152 u104 104),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5174 u112 112),Z7629,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6210 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u86 Z2794 86),Z6737,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3832,(R Z7237 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),(R (R Z5733 u32 32) u96 96),(R Z7734 u104 104),(R u86 Z1110 86)⟩,⟨Z2156,(R Z6370 u88 88),Z2156,Z2156⟩,⟨(R Z3013 u90 90),(R Z6832 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4634 u112 112),(R (R Z7380 u104 104) u116 116),(R u65 Z437 65)⟩,⟨Z1341,Z5990,(R Z7841 u116 116),Z1341⟩,⟨Z2342,Z6530,Z2342,Z2342⟩,⟨Z3203,(R (R Z6952 u88 88) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z688,(R (R (R Z4910 u32 32) u76 76) u96 96),(R (R Z7532 u88 88) u104 104),Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6635 u44 44) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7169,Z88⟩,⟨Z952,(R (R Z5263 u32 32) u96 96),Z7651,Z952⟩,⟨(R Z2028 u104 104),(R Z6231 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6755 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3885,(R (R Z7258 u82 82) u104 104),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1168,(R (R Z5750 u32 32) u96 96),(R Z7759 u44 44),Z1168⟩,⟨Z2176,(R Z6399 u88 88),Z2176,Z2176⟩,⟨(R u127 Z3061 127),Z6854,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4750 u76 76),Z7444,(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R Z6012 u44 44),Z1394,Z1394⟩,⟨(R Z2369 u38 38),Z6555,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3223,Z6981,Z3223,Z3223⟩⟩,⟨⟨Z713,(R (R (R Z4991 u32 32) u76 76) u96 96),(R (R Z7554 u88 88) u116 116),Z713⟩,⟨Z1782,Z6136,Z1782,Z1782⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6655 u44 44),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3432,(R Z7093 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3745,(R (R Z7202 u82 82) u88 88),Z158⟩,⟨Z978,(R Z5309 u112 112),(R (R Z7679 u44 44) u116 116),Z978⟩,⟨Z2095,(R Z6276 u44 44),Z2095,Z2095⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6795 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4146 u32 32) u96 96),(R Z7282 u82 82),(R u79 Z344 79)⟩,⟨(R u26 Z1241 26),(R Z5847 u112 112),(R Z7787 u44 44),(R u26 Z1241 26)⟩,⟨(R Z2211 u44 44),(R Z6432 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3116,(R Z6881 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4827 u32 32) u96 96),(R Z7491 u88 88),(R u79 Z556 79)⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6579,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7018 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z5041 u76 76),Z7576,(R u15 Z733 15)⟩,⟨(R u36 Z1830 36),(R Z6159 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2700,(R Z6682 u44 44),Z2700,Z2700⟩,⟨Z3489,(R Z7111 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7135,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R Z5140 u32 32) u96 96),(R Z7612 u104 104),(R u79 Z757 79)⟩,⟨Z1923,(R Z6194 u82 82),Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6714 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R (R Z7224 u82 82) u116 116),(R u65 Z225 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5606 u32 32) u96 96),(R Z7712 u104 104),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2134,Z6348,Z2134,Z2134⟩,⟨(R u26 Z2978 26),Z6817,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4528 u32 32) u96 96),Z7331,(R Z400 u88 88)⟩,⟨(R u26 Z1298 26),(R Z5963 u82 82),(R (R Z7826 u44 44) u104 104),(R u26 Z1298 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6488,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3175,(R Z6915 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z4888,(R (R Z7519 u88 88) u116 116),(R u79 Z646 79)⟩,⟨(R u26 Z1519 26),Z6080,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),Z6615,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7049 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R Z7156 u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5183 u112 112),Z7633,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6215 u44 44) u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6742,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3860,(R Z7244 u82 82),(R u86 Z276 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5737 u32 32) u96 96),Z7740,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2164,(R (R Z6376 u88 88) u104 104),Z2164,Z2164⟩,⟨(R Z3017 u90 90),Z6838,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4678 u112 112),(R Z7398 u88 88),(R u65 Z449 65)⟩,⟨Z1369,Z5995,(R (R Z7846 u44 44) u116 116),Z1369⟩,⟨Z2347,Z6536,Z2347,Z2347⟩,⟨Z3211,(R (R Z6956 u88 88) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z692,(R (R Z4917 u76 76) u112 112),(R (R Z7536 u88 88) u116 116),Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6640 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z7077 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R (R Z7174 u82 82) u88 88),(R u65 Z115 65)⟩,⟨Z964,(R (R Z5267 u32 32) u96 96),(R Z7657 u116 116),Z964⟩,⟨(R u36 Z2037 36),Z6242,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2859,(R Z6760 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4008 u32 32) u96 96),(R (R Z7265 u82 82) u104 104),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R Z5819 u112 112),(R Z7763 u116 116),(R Z1179 u88 88)⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,⟨Z3086,(R Z6865 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z510 u90 90),Z4761,(R Z7454 u104 104),(R Z510 u90 90)⟩,⟨Z1402,(R Z6019 u116 116),Z1402,Z1402⟩,⟨(R Z2374 u38 38),(R Z6560 u116 116),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3227,(R Z6989 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z717,(R (R (R Z5007 u32 32) u76 76) u96 96),(R (R Z7559 u44 44) u88 88),Z717⟩,⟨Z1810,(R Z6143 u104 104),Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z6660,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z7097,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z162,Z3756,(R (R Z7206 u82 82) u88 88),Z162⟩,⟨Z982,(R (R Z5443 u32 32) u96 96),Z7684,Z982⟩,⟨Z2107,Z6290,Z2107,Z2107⟩,⟨Z2912,(R Z6800 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z356,(R Z4174 u112 112),(R (R Z7286 u44 44) u82 82),Z356⟩,⟨Z1277,(R Z5857 u112 112),(R Z7794 u116 116),Z1277⟩,⟨Z2219,(R Z6439 u116 116),Z2219,Z2219⟩,⟨(R Z3121 u116 116),Z6888,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z579,(R (R Z4851 u32 32) u96 96),(R (R Z7498 u88 88) u116 116),Z579⟩,⟨Z1480,Z6050,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6587,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7023,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5049 u76 76),(R Z7583 u44 44),(R u15 Z739 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6164,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u49 Z2707 49),(R Z6687 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z7115 u116 116),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R Z7121 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),Z5066,(R Z7590 u104 104),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R Z6172 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2733 113),Z6696,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3762,(R (R Z7211 u82 82) u88 88),(R Z190 u100 100)⟩,⟨Z987,(R (R Z5459 u32 32) u96 96),(R Z7690 u104 104),Z987⟩,⟨Z2113,Z6312,Z2113,Z2113⟩,⟨(R u113 Z2943 113),(R Z6805 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z367,(R (R Z4211 u32 32) u96 96),(R (R Z7291 u82 82) u116 116),Z367⟩,⟨(R Z1286 u90 90),Z5867,(R Z7801 u104 104),(R Z1286 u90 90)⟩,⟨Z2236,Z6454,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R Z6896 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4856 u32 32) u96 96),(R Z7503 u88 88),(R Z589 u44 44)⟩,⟨Z1492,Z6062,Z1492,Z1492⟩,⟨(R Z2476 u44 44),Z6594,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7038 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7141,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R (R Z5145 u32 32) u96 96),(R Z7617 u104 104),(R u15 Z763 15)⟩,⟨(R u102 Z1959 102),(R Z6200 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2787 102),(R Z6726 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R Z7230 u82 82),(R u65 Z237 65)⟩,⟨(R u86 Z1051 86),(R (R Z5660 u32 32) u96 96),(R Z7717 u104 104),(R u86 Z1051 86)⟩,⟨Z2143,(R Z6358 u88 88),Z2143,Z2143⟩,⟨Z2994,(R Z6824 u44 44),Z2994,Z2994⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4540 u32 32) u96 96) u112 112),(R Z7355 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1303 26),(R Z5974 u88 88),(R (R Z7831 u104 104) u116 116),(R u26 Z1303 26)⟩,⟨Z2318,Z6500,Z2318,Z2318⟩,⟨Z3195,(R Z6939 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4897,(R Z7525 u88 88),(R u79 Z658 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6088,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6623,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7055,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7162,(R u1 Z45 1)⟩,⟨Z937,Z5191,Z7643,Z937⟩,⟨Z2002,(R (R Z6222 u82 82) u116 116),Z2002,Z2002⟩,⟨(R u63 Z2826 63),Z6747,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3873,(R Z7251 u82 82),(R u86 Z285 86)⟩,⟨Z1129,(R (R (R Z5743 u32 32) u96 96) u112 112),(R (R Z7751 u104 104) u116 116),Z1129⟩,⟨Z2169,(R Z6386 u88 88),Z2169,Z2169⟩,⟨(R u63 Z3037 63),Z6844,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4718 u112 112),Z7413,(R u26 Z471 26)⟩,⟨Z1381,(R Z6002 u104 104),Z1381,Z1381⟩,⟨Z2354,(R Z6543 u104 104),Z2354,Z2354⟩,⟨Z3216,(R Z6964 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z702,(R Z4932 u76 76),(R Z7542 u88 88),Z702⟩,⟨(R Z1737 u38 38),Z6124,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2548 49),(R Z6647 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z7085 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R Z7185 u82 82) u116 116),(R u65 Z127 65)⟩,⟨Z971,Z5295,(R Z7669 u104 104),Z971⟩,⟨(R u36 Z2048 36),Z6252,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2880,Z6769,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4077 u32 32) u76 76) u96 96),(R (R Z7274 u82 82) u104 104),(R u79 Z328 79)⟩,⟨Z1192,(R Z5833 u112 112),Z7768,Z1192⟩,⟨Z2185,Z6414,Z2185,Z2185⟩,⟨(R Z3097 u44 44),Z6870,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4772,(R Z7468 u104 104),(R u15 Z518 15)⟩,⟨Z1414,Z6027,Z1414,Z1414⟩,⟨(R u102 Z2383 102),Z6568,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),Z6997,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z722,(R Z5030 u76 76),(R (R Z7564 u88 88) u116 116),Z722⟩,⟨Z1817,(R Z6150 u44 44),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6671,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7128,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z5071,Z7595,(R u79 Z749 79)⟩,⟨Z1897,(R (R Z6180 u82 82) u88 88),Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R Z6703 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3769,(R Z7215 u82 82),Z194⟩,⟨Z995,(R (R Z5463 u32 32) u96 96),(R Z7698 u104 104),Z995⟩,⟨Z2121,(R Z6323 u104 104),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6809,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,(R (R Z4328 u32 32) u96 96),(R Z7310 u88 88),Z375⟩,⟨(R u26 Z1291 26),(R Z5943 u116 116),(R (R Z7818 u44 44) u104 104),(R u26 Z1291 26)⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6905 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4879 u112 112),(R Z7508 u88 88),(R u15 Z619 15)⟩,⟨Z1496,Z6068,Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z6602 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z7042 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7147 u44 44),(R u65 Z32 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5167,(R Z7625 u44 44),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u102 Z1969 102),(R (R Z6206 u82 82) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2791 102),(R Z6734 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z247,Z3829,(R Z7234 u82 82),Z247⟩,⟨(R u86 Z1058 86),(R (R Z5729 u32 32) u96 96),(R Z7726 u44 44),(R u86 Z1058 86)⟩,⟨Z2153,(R Z6364 u88 88),Z2153,Z2153⟩,⟨Z3005,Z6828,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4548 u32 32) u96 96),Z7361,(R u1 Z424 1)⟩,⟨(R u26 Z1307 26),Z5984,(R Z7836 u44 44),(R u26 Z1307 26)⟩,⟨Z2328,(R Z6516 u44 44),Z2328,Z2328⟩,⟨Z3199,(R Z6949 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z676,Z4902,(R Z7529 u88 88),Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6095,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6631 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7063 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R Z7166 u44 44),(R u65 Z66 65)⟩,⟨Z949,(R (R Z5260 u32 32) u96 96),Z7648,Z949⟩,⟨(R Z2024 u104 104),(R Z6227 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6752 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3879,(R Z7255 u82 82),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1154,(R (R (R Z5747 u32 32) u96 96) u112 112),Z7755,Z1154⟩,⟨Z2173,(R Z6395 u88 88),Z2173,Z2173⟩,⟨(R u127 Z3051 127),(R Z6851 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z481,(R Z4744 u76 76),(R Z7431 u116 116),Z481⟩,⟨Z1390,Z6008,Z1390,Z1390⟩,⟨Z2361,(R Z6551 u44 44),Z2361,Z2361⟩,⟨Z3220,(R Z6975 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z708,(R (R Z4962 u76 76) u112 112),(R (R (R Z7549 u88 88) u104 104) u116 116),Z708⟩,⟨(R Z1762 u100 100),Z6131,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2572 113),(R Z6651 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R (R Z7090 u44 44) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7195 u82 82) u104 104),Z141⟩,⟨Z975,Z5305,Z7674,Z975⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨Z2885,Z6785,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4106 u76 76) u112 112),(R Z7279 u82 82),(R u79 Z340 79)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5840,(R (R Z7779 u104 104) u116 116),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨Z3109,(R Z6877 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z550 79),Z4781,(R Z7473 u104 104),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6034 u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2394 102),(R Z6574 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),Z7015,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5037 u76 76),(R Z7571 u104 104),(R u15 Z730 15)⟩,⟨(R u36 Z1824 36),Z6155,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2666 36),(R (R Z6678 u44 44) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3465,Z7107,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7132 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z5100,Z7604,(R u79 Z753 79)⟩,⟨(R u102 Z1905 102),(R Z6188 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R Z6708 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R (R Z7220 u82 82) u104 104),(R u1 Z211 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5603 u32 32) u96 96),(R Z7705 u104 104),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2130,Z6336,Z2130,Z2130⟩,⟨Z2961,Z6814,Z2961,Z2961⟩⟩,⟨⟨Z379,(R (R Z4472 u32 32) u96 96),(R (R Z7317 u88 88) u116 116),Z379⟩,⟨(R u26 Z1295 26),Z5959,(R (R Z7823 u44 44) u104 104),(R u26 Z1295 26)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6476 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3164 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4884,(R Z7512 u88 88),(R u15 Z632 15)⟩,⟨(R u26 Z1506 26),(R Z6075 u104 104),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2518 49),(R Z6610 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R (R Z7153 u44 44) u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5175,(R Z7630 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6211 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6738,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3847,(R Z7238 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1111 86),(R (R (R Z5734 u32 32) u96 96) u112 112),(R Z7736 u44 44),(R u86 Z1111 86)⟩,⟨(R Z2159 u44 44),(R Z6372 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3014 u90 90),(R Z6834 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4638,(R Z7382 u104 104),(R u65 Z440 65)⟩,⟨Z1343,Z5991,(R (R Z7843 u44 44) u116 116),Z1343⟩,⟨Z2343,Z6532,Z2343,Z2343⟩,⟨Z3208,(R Z6953 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z689,(R Z4913 u76 76),(R Z7533 u88 88),Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6104 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,Z7072,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,(R Z7170 u116 116),(R u1 Z91 1)⟩,⟨Z960,(R (R (R Z5264 u32 32) u96 96) u112 112),(R Z7653 u104 104),Z960⟩,⟨Z2029,(R Z6232 u82 82),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R (R Z6757 u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3886,(R (R Z7260 u44 44) u82 82),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1174,(R (R Z5751 u32 32) u96 96),(R (R Z7760 u44 44) u116 116),Z1174⟩,⟨Z2177,(R Z6400 u88 88),Z2177,Z2177⟩,⟨(R u127 Z3062 127),Z6855,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4753,Z7445,(R Z507 u76 76)⟩,⟨(R u26 Z1396 26),Z6015,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2370 u38 38),Z6556,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3224,Z6982,Z3224,Z3224⟩⟩,⟨⟨Z714,(R (R (R Z5004 u32 32) u76 76) u96 96),(R Z7556 u88 88),Z714⟩,⟨Z1783,Z6139,Z1783,Z1783⟩,⟨Z2594,(R Z6656 u44 44),Z2594,Z2594⟩,⟨Z3433,(R Z7094 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3746,(R (R Z7203 u82 82) u88 88),(R u36 Z159 36)⟩,⟨Z979,Z5311,(R Z7680 u44 44),Z979⟩,⟨Z2096,Z6280,Z2096,Z2096⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6796 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4148 u32 32) u96 96),(R (R Z7283 u44 44) u82 82),(R u79 Z346 79)⟩,⟨(R u26 Z1242 26),(R Z5849 u112 112),(R (R Z7788 u44 44) u116 116),(R u26 Z1242 26)⟩,⟨(R Z2212 u44 44),Z6434,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3118 u116 116),(R Z6882 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4835,(R (R Z7494 u88 88) u104 104),(R u79 Z557 79)⟩,⟨Z1471,Z6043,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6580,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5043 u76 76) u112 112),Z7577,(R u15 Z734 15)⟩,⟨(R u36 Z1831 36),(R Z6160 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2701 49),(R Z6683 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7136,(R u65 Z24 65)⟩,⟨Z758,(R (R Z5141 u32 32) u96 96),(R (R Z7613 u44 44) u104 104),Z758⟩,⟨(R u102 Z1955 102),(R Z6195 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6717 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R Z7225 u82 82),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z5607 u32 32) u96 96),(R (R Z7713 u44 44) u104 104),Z1023⟩,⟨Z2135,(R Z6350 u88 88),Z2135,Z2135⟩,⟨(R u26 Z2981 26),Z6818,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4532 u32 32) u96 96),Z7332,(R Z401 u104 104)⟩,⟨(R u26 Z1299 26),(R Z5964 u82 82),(R (R Z7827 u104 104) u116 116),(R u26 Z1299 26)⟩,⟨Z2295,Z6490,Z2295,Z2295⟩,⟨Z3177,(R Z6916 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4890 u112 112),(R Z7520 u88 88),(R u79 Z647 79)⟩,⟨(R u86 Z1534 86),(R Z6082 u44 44),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),Z6616,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R Z7157 u104 104),(R u1 Z41 1)⟩,⟨(R Z887 u22 22),Z5184,(R Z7636 u104 104),(R Z887 u22 22)⟩,⟨Z1977,(R (R Z6216 u44 44) u82 82),Z1977,Z1977⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6743 u44 44),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3861,(R (R Z7245 u82 82) u116 116),(R u102 Z277 102)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R (R Z5739 u32 32) u96 96) u112 112),(R Z7741 u104 104),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2165,(R Z6380 u88 88),Z2165,Z2165⟩,⟨Z3018,Z6839,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4680 u112 112),(R Z7402 u88 88),(R u65 Z452 65)⟩,⟨Z1370,Z5996,(R (R Z7847 u44 44) u116 116),Z1370⟩,⟨Z2348,Z6538,Z2348,Z2348⟩,⟨Z3212,(R Z6957 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z693,(R Z4918 u76 76),(R Z7537 u88 88),Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6116 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z7081,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R Z7176 u82 82),(R u65 Z116 65)⟩,⟨Z966,(R Z5288 u112 112),(R Z7662 u44 44),Z966⟩,⟨Z2038,Z6244,Z2038,Z2038⟩,⟨Z2871,(R (R Z6761 u82 82) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R (R Z7269 u82 82) u116 116),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5824 u112 112),Z7764,(R Z1180 u88 88)⟩,⟨Z2181,Z6408,Z2181,Z2181⟩,⟨(R Z3092 u44 44),(R (R Z6866 u104 104) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4763,(R Z7461 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1404,(R Z6020 u116 116),Z1404,Z1404⟩,⟨(R u102 Z2379 102),Z6562,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3228,Z6992,Z3228,Z3228⟩⟩,⟨⟨Z718,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R (R Z7560 u44 44) u88 88),Z718⟩,⟨(R Z1812 u100 100),(R Z6144 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6663 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z7098,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z173,Z3758,(R (R Z7207 u82 82) u88 88),Z173⟩,⟨Z983,Z5451,(R Z7685 u116 116),Z983⟩,⟨Z2108,Z6292,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z357,(R Z4176 u112 112),(R (R Z7287 u82 82) u116 116),Z357⟩,⟨Z1280,(R Z5859 u112 112),(R Z7795 u116 116),Z1280⟩,⟨Z2223,(R Z6440 u116 116),Z2223,Z2223⟩,⟨(R Z3122 u116 116),Z6889,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z582,(R (R Z4852 u32 32) u96 96),(R Z7499 u88 88),Z582⟩,⟨Z1481,Z6054,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6588,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7027 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5050 u76 76),Z7584,(R u15 Z741 15)⟩,⟨(R (R u36 Z1842 36) u44 44),Z6166,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u49 Z2719 49),(R Z6688 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,Z7116,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7123 u44 44),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z5068,(R Z7592 u44 44),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),(R Z6174 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),Z6698,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3763,(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨Z988,(R (R (R Z5460 u32 32) u96 96) u112 112),(R Z7692 u44 44),Z988⟩,⟨Z2115,Z6314,Z2115,Z2115⟩,⟨(R u113 Z2946 113),Z6806,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z368,(R (R Z4325 u32 32) u96 96),(R Z7292 u82 82),Z368⟩,⟨Z1287,(R Z5870 u112 112),(R Z7802 u104 104),Z1287⟩,⟨Z2237,Z6456,Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z6897,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4857 u32 32) u96 96),(R Z7504 u88 88),(R Z590 u44 44)⟩,⟨Z1493,Z6063,Z1493,Z1493⟩,⟨(R Z2477 u44 44),Z6595,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7142 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),(R (R Z5146 u32 32) u96 96),Z7622,(R u15 Z765 15)⟩,⟨(R u102 Z1960 102),(R Z6202 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u86 Z2788 86),Z6727,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R (R Z7231 u82 82) u104 104),(R u65 Z238 65)⟩,⟨(R u86 Z1052 86),(R (R Z5662 u32 32) u96 96),(R Z7723 u44 44),(R u86 Z1052 86)⟩,⟨Z2144,(R Z6360 u88 88),Z2144,Z2144⟩,⟨Z2997,Z6825,Z2997,Z2997⟩⟩,⟨⟨Z406,(R (R Z4542 u32 32) u96 96),Z7356,Z406⟩,⟨(R u26 Z1304 26),(R Z5976 u88 88),(R Z7832 u104 104),(R u26 Z1304 26)⟩,⟨Z2319,(R Z6506 u104 104),Z2319,Z2319⟩,⟨Z3196,(R Z6946 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R Z4898 u112 112),(R (R Z7526 u44 44) u88 88),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6091 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6627,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7057,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z7163 u44 44),(R u65 Z62 65)⟩,⟨Z940,(R (R Z5211 u32 32) u96 96),(R Z7645 u104 104),Z940⟩,⟨Z2015,(R (R Z6223 u82 82) u116 116),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z6748 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3874,(R (R Z7252 u44 44) u82 82),(R u102 Z286 102)⟩,⟨Z1130,(R (R Z5744 u32 32) u96 96),(R Z7752 u104 104),Z1130⟩,⟨Z2170,(R Z6388 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3045 127),(R Z6845 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R Z4720 u112 112),Z7415,Z472⟩,⟨Z1382,(R Z6003 u104 104),Z1382,Z1382⟩,⟨Z2355,(R Z6544 u104 104),Z2355,Z2355⟩,⟨Z3217,(R Z6966 u44 44),Z3217,Z3217⟩⟩,⟨⟨Z703,(R Z4934 u76 76),(R (R Z7546 u88 88) u104 104),Z703⟩,⟨(R u102 Z1755 102),Z6126,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2549 49),(R Z6648 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z7086 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7188 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z972,Z5297,(R (R Z7670 u104 104) u116 116),Z972⟩,⟨(R u36 Z2049 36),Z6256,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2882,(R Z6772 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4078 u32 32) u76 76) u96 96),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u79 Z331 79)⟩,⟨Z1201,(R Z5834 u112 112),Z7772,Z1201⟩,⟨Z2186,Z6416,Z2186,Z2186⟩,⟨Z3100,Z6873,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4773 u32 32) u96 96),(R (R Z7469 u44 44) u104 104),(R u15 Z519 15)⟩,⟨Z1429,Z6028,Z1429,Z1429⟩,⟨(R u102 Z2391 102),Z6570,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3235 63),(R Z6998 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z723,(R Z5031 u76 76),(R (R Z7565 u88 88) u116 116),Z723⟩,⟨(R u36 Z1819 36),(R Z6151 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2645 u116 116),(R Z6674 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3460,(R Z7104 u116 116),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3525,Z7129,(R u1 Z14 1)⟩,⟨(R u79 Z750 79),Z5072,Z7596,(R u79 Z750 79)⟩,⟨(R u102 Z1899 102),(R Z6182 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),(R Z6704 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3771,(R Z7216 u82 82),(R u1 Z199 1)⟩,⟨Z1004,Z5506,(R Z7700 u44 44),Z1004⟩,⟨Z2122,(R Z6330 u44 44),Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6810,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z376,(R (R Z4426 u32 32) u96 96),(R (R Z7313 u88 88) u104 104),Z376⟩,⟨(R u26 Z1292 26),Z5955,(R Z7819 u104 104),(R u26 Z1292 26)⟩,⟨Z2271,(R Z6467 u104 104),Z2271,Z2271⟩,⟨(R u127 Z3154 127),(R Z6907 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4880,(R (R Z7509 u88 88) u116 116),(R u15 Z621 15)⟩,⟨Z1497,Z6070,Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z6603 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z7043 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R Z7149 u116 116),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5168 u112 112),(R Z7626 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1970 102),(R (R Z6207 u82 82) u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u86 Z2792 86),Z6735,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3830,(R (R Z7235 u82 82) u116 116),(R Z269 u38 38)⟩,⟨Z1064,(R (R Z5731 u32 32) u96 96),Z7729,Z1064⟩,⟨Z2154,(R Z6366 u88 88),Z2154,Z2154⟩,⟨Z3008,Z6829,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4550 u32 32) u96 96),(R Z7367 u116 116),(R u1 Z426 1)⟩,⟨(R u26 Z1308 26),Z5987,(R Z7837 u116 116),(R u26 Z1308 26)⟩,⟨Z2329,(R Z6523 u116 116),Z2329,Z2329⟩,⟨Z3200,(R Z6950 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z678,(R Z4904 u76 76),(R Z7530 u88 88),Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6632 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7067,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3692,(R Z7167 u116 116),(R u65 Z68 65)⟩,⟨Z950,(R (R Z5261 u32 32) u96 96),(R Z7649 u116 116),Z950⟩,⟨(R Z2025 u104 104),(R Z6228 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6753 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3880,(R Z7256 u82 82),(R u86 Z290 86)⟩,⟨Z1155,(R (R (R Z5748 u32 32) u96 96) u112 112),(R Z7756 u116 116),Z1155⟩,⟨Z2174,(R Z6396 u88 88),Z2174,Z2174⟩,⟨(R u127 Z3056 127),Z6852,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R (R Z4747 u76 76) u112 112),Z7436,Z492⟩,⟨Z1392,(R Z6010 u44 44),Z1392,Z1392⟩,⟨Z2364,(R Z6552 u44 44),Z2364,Z2364⟩,⟨Z3221,(R Z6977 u44 44),Z3221,Z3221⟩⟩,⟨⟨Z709,(R Z4964 u76 76),(R (R Z7551 u88 88) u104 104),Z709⟩,⟨Z1765,Z6132,Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R Z6652 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,(R Z7091 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3742,(R (R Z7199 u82 82) u116 116),Z146⟩,⟨Z976,(R Z5307 u112 112),Z7677,Z976⟩,⟨Z2084,(R Z6267 u104 104),Z2084,Z2084⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6793 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4117 u76 76),(R (R Z7280 u82 82) u116 116),(R u79 Z341 79)⟩,⟨Z1235,(R Z5843 u112 112),(R Z7780 u104 104),Z1235⟩,⟨Z2203,(R Z6430 u44 44),Z2203,Z2203⟩,⟨Z3110,(R Z6878 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4802 u32 32) u96 96),(R Z7489 u88 88),(R u79 Z551 79)⟩,⟨Z1447,(R Z6036 u82 82),Z1447,Z1447⟩,⟨(R Z2397 u112 112),(R Z6575 u104 104),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3241 63),(R Z7016 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5038 u76 76) u112 112),(R Z7573 u44 44),(R u15 Z731 15)⟩,⟨(R u36 Z1825 36),Z6156,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2667 36),(R (R Z6679 u44 44) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7133,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R Z5116 u32 32) u96 96),(R Z7609 u116 116),(R u79 Z754 79)⟩,⟨(R u102 Z1906 102),(R Z6190 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2775 u22 22),Z6711,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3795,(R (R Z7222 u44 44) u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z5604 u32 32) u96 96) u112 112),Z7708,(R (R Z1020 u82 82) u116 116)⟩,⟨Z2131,(R Z6339 u116 116),Z2131,Z2131⟩,⟨Z2965,(R Z6815 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z380,(R Z4498 u112 112),(R Z7319 u88 88),Z380⟩,⟨(R u26 Z1296 26),Z5960,(R (R (R Z7824 u44 44) u104 104) u116 116),(R u26 Z1296 26)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6482 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3165 127),(R Z6913 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4885 u112 112),(R (R Z7515 u88 88) u104 104),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),(R Z6076 u104 104),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2524 49),(R Z6611 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7047 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R Z7154 u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5177,(R Z7631 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6212 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2796 102),Z6739,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3854,(R (R Z7241 u82 82) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1112 86),(R (R Z5735 u32 32) u96 96),Z7737,(R u86 Z1112 86)⟩,⟨(R Z2162 u44 44),(R (R Z6374 u88 88) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3015 u90 90),(R Z6836 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4658 u112 112),Z7387,(R u65 Z441 65)⟩,⟨Z1364,Z5992,(R Z7844 u44 44),Z1364⟩,⟨Z2344,Z6534,Z2344,Z2344⟩,⟨Z3209,(R (R Z6954 u44 44) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z690,(R Z4914 u76 76),(R (R Z7534 u44 44) u88 88),Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R Z6638 u104 104),Z2541,Z2541⟩,⟨Z3323,Z7074,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,(R Z7171 u116 116),(R u1 Z92 1)⟩,⟨Z961,(R (R Z5265 u32 32) u96 96),(R Z7655 u44 44),Z961⟩,⟨(R u36 Z2035 36),Z6234,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),(R Z6758 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3980,(R (R Z7262 u82 82) u116 116),Z300⟩,⟨(R Z1176 u88 88),(R (R Z5752 u32 32) u96 96),(R Z7761 u44 44),(R Z1176 u88 88)⟩,⟨Z2178,Z6402,Z2178,Z2178⟩,⟨(R u127 Z3063 127),(R Z6863 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4757 u32 32) u96 96),(R Z7446 u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),Z6016,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2372 u38 38),(R Z6558 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3225,(R Z6985 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z715,(R (R (R Z5005 u32 32) u76 76) u96 96),(R (R Z7557 u44 44) u88 88),Z715⟩,⟨Z1808,Z6140,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6658,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z7095,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3747,(R (R Z7204 u82 82) u88 88),(R u36 Z160 36)⟩,⟨Z980,(R (R Z5432 u32 32) u96 96),(R Z7681 u44 44),Z980⟩,⟨Z2104,(R Z6282 u116 116),Z2104,Z2104⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6797 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z349,Z4160,(R (R (R Z7284 u44 44) u82 82) u116 116),Z349⟩,⟨Z1273,Z5850,(R Z7791 u116 116),Z1273⟩,⟨(R Z2214 u44 44),Z6436,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3119 u116 116),(R Z6884 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4838 u32 32) u96 96),(R (R Z7496 u44 44) u88 88),(R Z562 u76 76)⟩,⟨Z1478,(R Z6046 u88 88),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6583 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7020 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5044 u76 76),Z7578,(R u15 Z735 15)⟩,⟨(R u36 Z1834 36),Z6162,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2705 49),(R Z6684 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3493,(R Z7113 u44 44),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7137,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z5142 u32 32) u96 96),(R Z7614 u104 104),(R u15 Z759 15)⟩,⟨(R u102 Z1956 102),(R Z6196 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6720,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R Z7226 u82 82),(R u65 Z227 65)⟩,⟨(R Z1044 u22 22),(R Z5643 u112 112),(R Z7714 u104 104),(R Z1044 u22 22)⟩,⟨Z2136,(R Z6352 u88 88),Z2136,Z2136⟩,⟨(R u26 Z2984 26),Z6819,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4534 u32 32) u96 96),(R Z7338 u44 44),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1300 26),Z5968,(R Z7828 u104 104),(R u26 Z1300 26)⟩,⟨Z2300,Z6492,Z2300,Z2300⟩,⟨Z3189,(R Z6918 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z648 79),Z4891,(R Z7521 u88 88),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),(R Z6083 u44 44),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),(R Z6619 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z7051 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7158 u44 44),(R u1 Z42 1)⟩,⟨Z917,Z5186,(R Z7638 u44 44),Z917⟩,⟨Z1978,(R Z6218 u82 82),Z1978,Z1978⟩,⟨Z2806,Z6744,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z282 102),Z3863,(R Z7247 u82 82),(R u102 Z282 102)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5740 u32 32) u96 96),Z7744,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2166,(R (R Z6382 u44 44) u88 88),Z2166,Z2166⟩,⟨(R u63 Z3024 63),(R Z6841 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4694 u112 112),(R (R Z7406 u44 44) u88 88),Z455⟩,⟨Z1371,Z5998,(R Z7849 u116 116),Z1371⟩,⟨Z2349,Z6539,Z2349,Z2349⟩,⟨Z3213,(R Z6958 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z694,(R Z4920 u76 76),(R Z7538 u88 88),Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7082 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R Z7178 u82 82),(R u65 Z117 65)⟩,⟨Z967,Z5289,(R Z7664 u116 116),Z967⟩,⟨Z2039,Z6246,Z2039,Z2039⟩,⟨Z2872,(R Z6763 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z309 15),(R Z4034 u112 112),(R Z7271 u82 82),(R u15 Z309 15)⟩,⟨Z1181,(R Z5828 u112 112),Z7765,Z1181⟩,⟨Z2182,Z6410,Z2182,Z2182⟩,⟨(R Z3094 u44 44),(R Z6867 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z512,(R Z4764 u112 112),(R Z7463 u44 44),Z512⟩,⟨(R u26 Z1408 26),Z6023,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2380,Z6563,Z2380,Z2380⟩,⟨Z3229,Z6993,Z3229,Z3229⟩⟩,⟨⟨Z719,(R (R (R Z5009 u32 32) u76 76) u96 96),(R (R Z7561 u88 88) u116 116),Z719⟩,⟨(R Z1813 u100 100),Z6146,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6664 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7100 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z179,Z3759,(R (R (R Z7208 u82 82) u88 88) u104 104),Z179⟩,⟨Z984,(R (R Z5456 u32 32) u96 96),(R Z7686 u116 116),Z984⟩,⟨Z2109,Z6302,Z2109,Z2109⟩,⟨(R u49 Z2921 49),(R Z6802 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z359,Z4188,(R Z7288 u82 82),Z359⟩,⟨(R Z1282 u90 90),(R Z5863 u112 112),(R Z7797 u104 104),(R Z1282 u90 90)⟩,⟨Z2224,Z6446,Z2224,Z2224⟩,⟨(R Z3123 u116 116),Z6891,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z586,(R (R Z4853 u32 32) u96 96),(R Z7500 u88 88),Z586⟩,⟨Z1482,Z6056,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7030 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5051 u76 76) u112 112),(R Z7585 u116 116),(R u79 Z742 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6167,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2727 113),(R Z6691 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,Z7117,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36478 ok36478)
