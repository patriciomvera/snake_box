import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s13706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1044916484390387732) (lf 90117) (lf 90117)) (lf 1035941177349128326) (lf 141304224719037) (lf 1080959576134516782)) (node (node (lf 647183) (lf 1098981670956531760) (lf 647183) (lf 647183)) (lf 134704738771155) (lf 3178821) (lf 90167202013220)) (node (lf 999887088542466190) (lf 1925349) (lf 95669055676462) (lf 1098959682066612244)) (node (lf 7583703081) (lf 7449927727) (lf 11543167016) (lf 115457848393808))) (node (node (node (lf 1597579) (lf 90167201628196) (lf 1597579) (lf 1597579)) (lf 8634058124478159274122) (lf 1153058960071049438) (lf 1135020364117508174)) (node (node (lf 7748434236364146507923) (lf 846774591849726002) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076798002144061472918) (lf 3359063) (lf 1044942872669577284)) (node (lf 1368227) (lf 7315693605) (lf 1008923975214694486) (lf 1044926382142717990)) (node (lf 12684927125) (lf 62129454063665) (lf 1080966172666970152) (lf 666609716033650700))) (node (node (node (lf 13221798021) (lf 90167201890340) (lf 13221798021) (lf 13221798021)) (lf 1071978770998018190) (lf 3293453) (lf 90169081061412)) (node (node (lf 153933775577108) (lf 1098981670956695612) (lf 153933775577108) (lf 153933775577108)) (lf 68725718605853) (lf 3342701) (lf 118761349439570)) (node (lf 126455045701766) (lf 16040911015) (lf 95665565057048) (lf 9127690288)) (node (lf 12685107373) (lf 2007157) (lf 837765199745728558) (lf 1044912086343974924))) (node (node (node (lf 9597722763) (lf 91266713518118) (lf 9597722763) (lf 9597722763)) (lf 133605361377491) (lf 3260709) (lf 1044912086343999500)) (node (node (lf 88521223348365) (lf 127550328897616) (lf 88521223348365) (lf 88521223348365)) (lf 1843297) (lf 3359103) (lf 846753704886894604)) (node (lf 103365704237220) (lf 7315742795) (lf 1080949679992406044) (lf 1044938476770623548)) (node (lf 614467) (lf 1693423836756623476) (lf 1080980470345105492) (lf 81369229557780)))) (node (node (node (node (lf 155659) (lf 9003056024455457079316) (lf 155659) (lf 155659)) (lf 7047094343) (lf 139105000128700) (lf 8855392031758801862734)) (node (node (lf 11745222791) (lf 115454224498736) (lf 11745222791) (lf 11745222791)) (lf 134704738771141) (lf 3342661) (lf 14496292912)) (node (lf 6509830173) (lf 1925351) (lf 123156846370912) (lf 882795696045457444)) (node (lf 16308986035) (lf 16175194319) (lf 117659287601192) (lf 9127690320))) (node (node (node (lf 2483134469) (lf 7453331372673524531236) (lf 2483134469) (lf 2483134469)) (lf 13557596300) (lf 8658034801) (lf 1080980466855444564)) (node (node (lf 46731190542357) (lf 97862709542962) (lf 46731190542357) (lf 46731190542357)) (lf 15034163414) (lf 3318163) (lf 945864779774967878)) (node (lf 1315073083908046852) (lf 16443580645) (lf 11543052312) (lf 93467615821866)) (node (lf 1531963) (lf 17181843694) (lf 1008922871206674472) (lf 6936714439023520940044))) (node (node (node (lf 13355786375) (lf 6936741474914936373286) (lf 13355786375) (lf 13355786375)) (lf 7584096337) (lf 3375385) (lf 111059801989194)) (node (node (lf 12550643867) (lf 945863680062013508) (lf 12550643867) (lf 12550643867)) (lf 68725718556701) (lf 3228021) (lf 1098993765584724050)) (node (lf 57727649128485) (lf 8121032807) (lf 1008919572671741976) (lf 97865662332978)) (node (lf 1548445) (lf 13724918087124272316500) (lf 1008901985586118702) (lf 6936723450620822208532))) (node (node (node (lf 11476885643) (lf 909820588183650346) (lf 11476885643) (lf 11476885643)) (lf 8929206034056095482002) (lf 3244331) (lf 945837291984273428)) (node (node (lf 846764701413179532) (lf 134148204101712) (lf 846764701413179532) (lf 846764701413179532)) (lf 12987084341976450596896) (lf 3506559) (lf 76974941634572)) (node (lf 1433647) (lf 16040943787) (lf 94568469413916) (lf 107761266982980)) (node (lf 1663171) (lf 16980598971) (lf 117659287879766) (lf 7453286327881157722132)))) (node (node (node (node (lf 1138821) (lf 747687705345048612) (lf 1138821) (lf 1138821)) (lf 12175256455500754599946) (lf 974943) (lf 963883578008715342)) (node (node (lf 5436219405) (lf 14496268336) (lf 5436219405) (lf 5436219405)) (lf 1098997070630109332) (lf 3293515) (lf 1044938474622804028)) (node (lf 1319069) (lf 8929278100447367282850) (lf 138550009159804) (lf 1044925282631090212)) (node (lf 1466517) (lf 16040911023) (lf 138550008840232) (lf 127557845450856))) (node (node (node (lf 9463472261) (lf 846766897147379748) (lf 9463472261) (lf 9463472261)) (lf 44535523139655) (lf 17249050849) (lf 8855446079352376918102)) (node (node (lf 14295474325) (lf 882808888305942588) (lf 14295474325) (lf 14295474325)) (lf 138003407855819) (lf 3473761) (lf 108858899685446)) (node (lf 1315106069256880132) (lf 16443547813) (lf 95669054717976) (lf 103363220308016)) (node (lf 94905178124558541550665754) (lf 7852679251) (lf 119854821228584) (lf 8560136003903971360780))) (node (node (node (lf 9195012228) (lf 7231970444888118886438) (lf 9195012228) (lf 9195012228)) (lf 1728595) (lf 3391773) (lf 14967046280)) (node (node (lf 33537050976269) (lf 1098986069003436100) (lf 33537050976269) (lf 33537050976269)) (lf 794719) (lf 3375481) (lf 134154915053663)) (node (lf 102816082665643) (lf 7584161833) (lf 1080980466318344216) (lf 1044932979212484658)) (node (lf 16980091037) (lf 16980549861) (lf 117659287601206) (lf 6567806583544469602324))) (node (node (node (lf 1206980094170578948) (lf 8560136020396645777450) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 64327135158341) (lf 3424567) (lf 81371108990996)) (node (lf 778263) (lf 876645) (lf 11543052323) (lf 846758102933405716)) (node (lf 131403384971431) (lf 13429788193594314408036) (lf 927827293198991388) (lf 1044942874817134660)) (node (lf 15369674949) (lf 68727732084845) (lf 1135039059036438640) (lf 8560136008302017871892)))) (node (node (node (node (lf 1204359) (lf 846766893926055972) (lf 1204359) (lf 1204359)) (lf 14698537163) (lf 2105583) (lf 1008919574282502222)) (node (node (lf 5570207763) (lf 134148203970608) (lf 5570207763) (lf 5570207763)) (lf 119311441748119) (lf 3162451) (lf 909834883244310596)) (node (lf 319523) (lf 7047258181) (lf 1080977171206242382) (lf 882796795557085222)) (node (lf 2007229) (lf 62129722695761) (lf 1135002771930857512) (lf 1099005861554978920))) (node (node (node (lf 10000375941) (lf 909817290051633188) (lf 10000375941) (lf 10000375941)) (lf 131405532684431) (lf 2105569) (lf 1080983765390327898)) (node (node (lf 14429642899) (lf 118759872921660) (lf 14429642899) (lf 14429642899)) (lf 1126021967331803290) (lf 3309923) (lf 111057050501194)) (node (lf 56628540153895) (lf 16577798375) (lf 11543707672) (lf 115457848393776)) (node (lf 1126003273486450842) (lf 16846332147) (lf 131949449314344) (lf 76971988615180))) (node (node (node (lf 1138699) (lf 9002857875967457067046) (lf 1138699) (lf 1138699)) (lf 102158438020456222074355730) (lf 3440927) (lf 134149546344543)) (node (node (lf 85837127537679366701088780) (lf 1098989367538090058) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1843423) (lf 3187075) (lf 1099005860212703327)) (node (lf 8633913990596238000266) (lf 15638249700) (lf 94568469299228) (lf 891816089439748156)) (node (lf 516151) (lf 8121147447) (lf 102266125090874) (lf 765693306687799316))) (node (node (node (lf 774704907278172292) (lf 103359462211632) (lf 774704907278172292) (lf 774704907278172292)) (lf 51132995510293) (lf 3391803) (lf 945846088077295652)) (node (lf 1319055) (lf 942187) (lf 131948911853603) (lf 945837294735736852)) (node (lf 130853629116558) (lf 1639378441600868452) (lf 8855446047466539712540) (lf 118760544469062)) (node (lf 127008023109831) (lf 68726792364093) (lf 8855364992568851546158) (lf 909808493958610964))))) (node (node (node (node (node (lf 155653) (lf 81371108868116) (lf 155653) (lf 155653)) (lf 1035945575395639430) (lf 140754468946164) (lf 1135002771931463726)) (node (node (lf 5301985295) (lf 108857825738800) (lf 5301985295) (lf 5301985295)) (lf 119311307530389) (lf 3227973) (lf 1098968476817285156)) (node (lf 1318945) (lf 1990885) (lf 107214062059566) (lf 747687707224096804)) (node (lf 1466419) (lf 7449731119) (lf 102266124582952) (lf 14496628816))) (node (node (node (lf 7158066364012550996100) (lf 1098968476816900132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 13624713357) (lf 8658067577) (lf 8265105231896812109908)) (node (node (lf 1220629) (lf 8560136024794692288562) (lf 1220629) (lf 1220629)) (lf 9076798001593970114710) (lf 3244381) (lf 107759388057668)) (node (lf 1400995) (lf 7852564549) (lf 1008923977362178134) (lf 91268592795686)) (node (lf 1098981675118133396) (lf 140753663541480) (lf 102262634922024) (lf 7748299120674179547148))) (node (node (node (lf 9597689991) (lf 1098968476817162276) (lf 9597689991) (lf 9597689991)) (lf 663631) (lf 3457297) (lf 9127321648)) (node (node (lf 1269787) (lf 1044938474623041596) (lf 1269787) (lf 1269787)) (lf 68725987057749) (lf 3285391) (lf 115455097012306)) (node (lf 26940786663461) (lf 16577781927) (lf 954876376337989656) (lf 134149546344496)) (node (lf 12685107373) (lf 68727597867093) (lf 927837192293302318) (lf 738671708118220820))) (node (node (node (lf 10403029131) (lf 1098969576328790054) (lf 10403029131) (lf 10403029131)) (lf 8929206034056162730178) (lf 3309861) (lf 76973062479884)) (node (node (lf 103914654638221) (lf 7248511056) (lf 103914654638221) (lf 103914654638221)) (lf 12986944728738600452128) (lf 3383707) (lf 76974941405196)) (node (lf 95119165653132) (lf 7315742763) (lf 85769960357916) (lf 103363220701244)) (node (lf 680003) (lf 1693423836756623464) (lf 116559776251988) (lf 118757188304916)))) (node (node (node (node (lf 286739) (lf 6936723459416915230756) (lf 286739) (lf 286739)) (lf 7047094341) (lf 140754468896956) (lf 954876378753957966)) (node (node (lf 13892706439) (lf 6174670896) (lf 13892706439) (lf 13892706439)) (lf 119311307415701) (lf 3162443) (lf 134148203995184)) (node (lf 270361) (lf 1990887) (lf 11544060024) (lf 891802895300214820)) (node (lf 1089973376418857106) (lf 16175194287) (lf 123156845821992) (lf 134149546344528))) (node (node (node (lf 2483200005) (lf 846766895268331556) (lf 2483200005) (lf 2483200005)) (lf 13557596300) (lf 8658034785) (lf 9298239993616737894484)) (node (node (lf 10182981044251920580612) (lf 1044932977064902706) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 15034163412) (lf 3375457) (lf 118760544133190)) (node (lf 1315106069458231330) (lf 15638241477) (lf 95660598951960) (lf 93467615920170)) (node (lf 33539064487979) (lf 140753663541480) (lf 1080980466318344232) (lf 738667310071709708))) (node (node (node (lf 11208351879) (lf 846767993437683750) (lf 11208351879) (lf 11208351879)) (lf 794705) (lf 3424537) (lf 9127583824)) (node (node (lf 14698127515) (lf 1044942872669552708) (lf 14698127515) (lf 14698127515)) (lf 12839492374438441861204) (lf 3277173) (lf 14496292956)) (node (lf 1400875) (lf 7047274537) (lf 113257751363608) (lf 945853787410153522)) (node (lf 2072765) (lf 13724936101522781798484) (lf 1080959579624177710) (lf 747678909252026388))) (node (node (node (lf 13624369291) (lf 118758664699946) (lf 13624369291) (lf 13624369291)) (lf 1744981) (lf 3162419) (lf 118757188689940)) (node (node (lf 778273) (lf 127550597431388) (lf 778273) (lf 778273)) (lf 123709958062240) (lf 11544059928) (lf 1098955284020101132)) (node (lf 26941189349415) (lf 15772246187) (lf 1008900885000749084) (lf 945863683014803524)) (node (lf 1728707) (lf 16846315739) (lf 119858311135322) (lf 801722102901522452)))) (node (node (node (node (lf 1204357) (lf 9002758795676143108132) (lf 1204357) (lf 1204357)) (lf 12175328513094792527882) (lf 115457138689183988937637950) (lf 981897976518230094)) (node (node (lf 1225023081257484300) (lf 134154915053616) (lf 1225023081257484300) (lf 1225023081257484300)) (lf 12617996332616565440534) (lf 3342667) (lf 1044938474623066172)) (node (lf 15100813469) (lf 1876069) (lf 138550008840259) (lf 90169081167908)) (node (lf 2007219) (lf 16040714415) (lf 95661135872040) (lf 9127690332))) (node (node (node (lf 10000343173) (lf 9002857874867945439268) (lf 10000343173) (lf 10000343173)) (lf 100949364644900102929465358) (lf 2105597) (lf 9298167937122211463254)) (node (node (lf 954848892909928580) (lf 909830484191166524) (lf 954848892909928580) (lf 954848892909928580)) (lf 1126021967331868874) (lf 3514795) (lf 1098987168514957382)) (node (lf 15369281669) (lf 15369543845) (lf 11543167000) (lf 107761266884656)) (node (lf 94905178124558541550600218) (lf 7852679219) (lf 1080987063388209192) (lf 882782498147827724))) (node (node (node (lf 9195012228) (lf 7453331373773036159014) (lf 9195012228) (lf 9195012228)) (lf 102158438020456222141603906) (lf 3440925) (lf 9127583836)) (node (node (lf 51129237020685) (lf 111056849076298) (lf 51129237020685) (lf 51129237020685)) (lf 778331) (lf 3424633) (lf 127550328922204)) (node (lf 6862972516324592599178) (lf 8121032745) (lf 981902372551442456) (lf 97865662562354)) (node (lf 12684992669) (lf 16980549845) (lf 131952938975286) (lf 7231889370199221420052))) (node (node (node (lf 10537246859) (lf 909820588586516522) (lf 10537246859) (lf 10537246859)) (lf 46734814781461) (lf 3506487) (lf 1098959680724262932)) (node (lf 86441664369572614215221262) (lf 942181) (lf 11544059944) (lf 882786899952435220)) (node (lf 96218677297294) (lf 1639371844329750628) (lf 8855392004271011168284) (lf 107761267212356)) (node (lf 15369543813) (lf 68727329366109) (lf 1008901980485500974) (lf 7453367392674450538516)))) (node (node (node (node (lf 1335431) (lf 90165322580004) (lf 1335431) (lf 1335431)) (lf 15772278987) (lf 2056431) (lf 9298167932724164952142)) (node (node (lf 5570453523) (lf 127550597431344) (lf 5570453523) (lf 5570453523)) (lf 9076798002144061571270) (lf 3227987) (lf 945863680263340100)) (node (lf 352291) (lf 7047258149) (lf 113260637388878) (lf 891803994811842598)) (node (lf 1351829) (lf 62129722695729) (lf 123151745204264) (lf 134149546344556))) (node (node (node (lf 11074117765) (lf 945846087204864036) (lf 11074117765) (lf 11074117765)) (lf 1071978770998051014) (lf 3162371) (lf 9298239996915272777818)) (node (node (lf 14429642887) (lf 103360267681852) (lf 14429642887) (lf 14429642887)) (lf 9224371956382669815962) (lf 3178861) (lf 1044946171204460618)) (node (lf 95668720124038) (lf 15638257863) (lf 95661135872024) (lf 14496628784)) (node (lf 1126003273486385306) (lf 16443662547) (lf 1135039055815114792) (lf 1044912086343876620))) (node (node (node (lf 2885787659) (lf 882796793678037030) (lf 2885787659) (lf 2885787659)) (lf 120410953392339) (lf 3490079) (lf 882782499154460684)) (node (node (lf 85837127663781805736280084) (lf 1044946171204436042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1827035) (lf 3391869) (lf 134148204101727)) (node (lf 8633913991695749628042) (lf 16108036326) (lf 783712100156768284) (lf 909830487949262908)) (node (lf 516143) (lf 7986798647) (lf 1008919577772163150) (lf 8560054943508725055508))) (node (node (node (lf 122891) (lf 103360267518000) (lf 122891) (lf 122891)) (lf 64327672045589) (lf 3522875) (lf 118758262431780)) (node (lf 1269911) (lf 876611) (lf 131948912074792) (lf 81372988014612)) (node (lf 1071952929991475342) (lf 1957999) (lf 1080949680529866780) (lf 1044943974328762438)) (node (lf 118211393151111) (lf 114852675792889672658288700) (lf 8855446057362144362542) (lf 909808494763917332))))) (node (node (node (node (node (lf 286725) (lf 1044916484390486036) (lf 286725) (lf 286725)) (lf 5436399685) (lf 1153060609606975676) (lf 1080980466318344246)) (node (node (lf 11745222795) (lf 1098987168514752560) (lf 11745222795) (lf 11745222795)) (lf 134704470319301) (lf 3260741) (lf 118758665084970)) (node (lf 2214830105) (lf 1876163) (lf 11544059958) (lf 90169080676388)) (node (lf 11289920813158002606098) (lf 16175194347) (lf 113261241024552) (lf 9127559248))) (node (node (node (lf 1089541) (lf 801730898994544676) (lf 1089541) (lf 1089541)) (lf 1654980) (lf 8658067569) (lf 981901275053113428)) (node (node (lf 15944596496403) (lf 882803389674061874) (lf 15944596496403) (lf 15944596496403)) (lf 123709622509781) (lf 3277149) (lf 1098986069003329604)) (node (lf 1466531) (lf 7852564517) (lf 1080987066810892384) (lf 93467615559722)) (node (lf 11437512784544503578646) (lf 140753663541480) (lf 1008919572671741992) (lf 972858892767887372))) (node (node (node (lf 10134560903) (lf 1044925280752042020) (lf 10134560903) (lf 10134560903)) (lf 6510223439) (lf 3293461) (lf 107761267105860)) (node (node (lf 3959660571) (lf 1044938474891575356) (lf 3959660571) (lf 3959660571)) (lf 53332555767837) (lf 3482023) (lf 1044950569250971730)) (node (lf 57727112241189) (lf 15503777959) (lf 963883575726948376) (lf 846774595607822386)) (node (lf 12685107357) (lf 13724936103172250681444) (lf 954858790057574446) (lf 9002749779680795328532))) (node (node (node (lf 11476770955) (lf 1098969576329019430) (lf 11476770955) (lf 11476770955)) (lf 8929188018558074372242) (lf 3326245) (lf 1098955282677751820)) (node (node (lf 103914386137229) (lf 134148203970640) (lf 103914386137229) (lf 103914386137229)) (lf 12987084341976450695200) (lf 3408255) (lf 76974941503500)) (node (lf 103365704237196) (lf 7181262891) (lf 1134992876326158364) (lf 1098981672299167804)) (node (lf 1614019) (lf 8389615675) (lf 1135023665873649748) (lf 7231925398996240449556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7231871364596804927524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1663051) (lf 1056863) (lf 8265105228598277226574)) (node (node (lf 13892968591) (lf 127550328799280) (lf 13892968591) (lf 13892968591)) (lf 134704738771093) (lf 3244363) (lf 118759201955890)) (node (lf 6509830169) (lf 1892547) (lf 13087637624) (lf 90169080938532)) (node (lf 1548467) (lf 16040943823) (lf 131952938975272) (lf 1044950571398529106))) (node (node (node (lf 4630683653) (lf 846766896073637924) (lf 4630683653) (lf 4630683653)) (lf 1605772) (lf 8657969249) (lf 8265123247394833252438)) (node (node (lf 10182981046450943836164) (lf 1044932977333436466) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1794139) (lf 3408225) (lf 108858027245638)) (node (lf 10773348921001831055364) (lf 15638241445) (lf 131948911853592) (lf 1044928581165973546)) (node (lf 67624059232299) (lf 17181843688) (lf 116556286296104) (lf 765688905688498188))) (node (node (node (lf 13356032135) (lf 91264834207782) (lf 13356032135) (lf 13356032135)) (lf 925777) (lf 3490073) (lf 115457848500306)) (node (node (lf 14698111123) (lf 1044942872938086468) (lf 14698111123) (lf 14698111123)) (lf 12839366271999406669852) (lf 3309941) (lf 127557845188703)) (node (lf 10994736874783047434250) (lf 7584161893) (lf 1135020364117164056) (lf 118759202291762)) (node (lf 12684992669) (lf 13724936103172250566740) (lf 95669055324206) (lf 9002758786880050085908))) (node (node (node (lf 13624500363) (lf 93464662769706) (lf 13624500363) (lf 13624500363)) (lf 64327672045651) (lf 3227955) (lf 81370236551188)) (node (node (lf 778267) (lf 1099005860212703324) (lf 778267) (lf 778267)) (lf 140752589668512) (lf 113260637044760) (lf 81372987654164)) (node (lf 61026049810447) (lf 68727060930667) (lf 1080958479038808092) (lf 118760410251332)) (node (lf 1613893) (lf 16846250203) (lf 1080987067414872160) (lf 801722103706828820)))) (node (node (node (node (lf 1335429) (lf 6936741473815424745508) (lf 1335429) (lf 1335429)) (lf 12175328519691862294538) (lf 2105595) (lf 9298140911126400680014)) (node (node (lf 1225023082331373582) (lf 127550328897584) (lf 1225023082331373582) (lf 1225023082331373582)) (lf 12618104422856248573974) (lf 3359055) (lf 103361341546556)) (node (lf 1843361) (lf 7315726437) (lf 1008919577168183374) (lf 1098968478159634468)) (node (lf 1548453) (lf 8855513644349823500462) (lf 1008901980485435432) (lf 134149546344540))) (node (node (node (lf 11074084997) (lf 882795694166409252) (lf 11074084997) (lf 11074084997)) (lf 100949364644899552838074382) (lf 17248952545) (lf 8855446081551400173658)) (node (node (lf 3691192343) (lf 8560199080687033729084) (lf 3691192343) (lf 3691192343)) (lf 999919527894007962) (lf 3539297) (lf 945866978798223434)) (node (lf 1026915284114751620) (lf 1099005867796758692) (lf 123156845821976) (lf 108860778528816)) (node (lf 138001260109995) (lf 7718199347) (lf 123153356161064) (lf 945832893065330700))) (node (node (node (lf 1122438) (lf 846767994779959334) (lf 1122438) (lf 1122438)) (lf 102157552558725185994768402) (lf 3522845) (lf 127552476479583)) (node (node (lf 51131384569877) (lf 1044946171204337738) (lf 51131384569877) (lf 51131384569877)) (lf 778327) (lf 3449251) (lf 7248535644)) (node (lf 8633913991695816810658) (lf 131957033582820) (lf 1008926169741606936) (lf 1098976174741028914)) (node (lf 16980091053) (lf 1135041812513980628) (lf 11543707702) (lf 7453250299084138692628))) (node (node (node (lf 11610988677) (lf 93465736773674) (lf 11610988677) (lf 11610988677)) (lf 64327135158293) (lf 3522871) (lf 882795693293994020)) (node (lf 1319067) (lf 827459) (lf 11543273512) (lf 891794099207192596)) (node (lf 130853629149350) (lf 1639378441600868458) (lf 8265105201110486532124) (lf 1098986070345678916)) (node (lf 1026937276495052932) (lf 68727329366077) (lf 1080959575597170734) (lf 882786896194338836)))) (node (node (node (node (lf 1204363) (lf 118758262046756) (lf 1204363) (lf 1204363)) (lf 13893197963) (lf 2023663) (lf 1080977168320561230)) (node (node (lf 14161191059) (lf 1099005860212703280) (lf 14161191059) (lf 14161191059)) (lf 8191327264458147414166) (lf 3277139) (lf 118760409915460)) (node (lf 417827) (lf 7852630117) (lf 1008922875703066708) (lf 91268592566310)) (node (lf 2007205) (lf 70926084186161) (lf 131948911968296) (lf 666609713886167052))) (node (node (node (lf 13221601413) (lf 90166128148516) (lf 13221601413) (lf 13221601413)) (lf 999912930287337614) (lf 3285391) (lf 9298240000213807661152)) (node (node (lf 1261025489527685140) (lf 1044938474622943292) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68725987057755) (lf 3244397) (lf 111057922941002)) (node (lf 126455515504802) (lf 15638257831) (lf 1008901980485435416) (lf 9127559216)) (node (lf 68723570860061) (lf 16443662515) (lf 138546787581992) (lf 76973062357004))) (node (node (node (lf 5033271307) (lf 9002893904764476096550) (lf 5033271307) (lf 5033271307)) (lf 133605092925651) (lf 3178789) (lf 891789698409218060)) (node (node (lf 85837127663781805736280076) (lf 1044950569250865232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1827031) (lf 3416479) (lf 666609719791747084)) (node (lf 95119232770189) (lf 16108036324) (lf 954848888546983964) (lf 103363220471868)) (node (lf 17181409440) (lf 16577880279) (lf 1080977171810222158) (lf 801722100888240148))) (node (node (node (lf 122887) (lf 1044938474622779440) (lf 122887) (lf 122887)) (lf 64327135043605) (lf 3350935) (lf 90166329573412)) (node (lf 1269903) (lf 106994141370981130044981282) (lf 8053391395) (lf 1044916486538067988)) (node (lf 3288719401) (lf 7584211047) (lf 9298239962830412316700) (lf 1098987169857306694)) (node (lf 1035945575865442498) (lf 114852675792889672121417788) (lf 1008901982096457774) (lf 945837291111841812))))) (node (node (node (node (node (lf 548869) (lf 1044916484659019796) (lf 548869) (lf 548869)) (lf 7047012421) (lf 140754468946108) (lf 8265105217603160948794)) (node (node (lf 13892706443) (lf 1044946171204288560) (lf 13892706443) (lf 13892706443)) (lf 117112149942421) (lf 3293509) (lf 107758515421232)) (node (lf 270365) (lf 1876131) (lf 102266125443130) (lf 846766899026427940)) (node (lf 11289920815357025861650) (lf 16175194343) (lf 116559775957032) (lf 127552476479568))) (node (node (node (lf 1409392645) (lf 7231970443788607258660) (lf 1409392645) (lf 1409392645)) (lf 13557596300) (lf 8658067553) (lf 8855446078252865290324)) (node (node (lf 15944596496389) (lf 909824987438334002) (lf 15944596496389) (lf 15944596496389)) (lf 14564376788) (lf 3293533) (lf 909835982755938374)) (node (lf 1351717) (lf 6778560549) (lf 94568469200920) (lf 882798994580340778)) (node (lf 11437512784544503480342) (lf 16175186152) (lf 113257751363624) (lf 666609716838957068))) (node (node (node (lf 11208302727) (lf 1098968476817391652) (lf 11208302727) (lf 11208302727)) (lf 7583965263) (lf 3326229) (lf 108860778733638)) (node (node (lf 6107144219) (lf 9003056046445689634876) (lf 6107144219) (lf 6107144219)) (lf 68725987057693) (lf 3178869) (lf 115455969452114)) (node (lf 57727649128487) (lf 1908841) (lf 981897974504865816) (lf 882803392626851890)) (node (lf 1548461) (lf 13724936103172250681428) (lf 963865989312331822) (lf 6567788569145960087572))) (node (node (node (lf 13624254603) (lf 846770192460939306) (lf 13624254603) (lf 13624254603)) (lf 8929206032956583854226) (lf 3162411) (lf 882786897200971796)) (node (node (lf 846763051944411276) (lf 1099005860212703312) (lf 846763051944411276) (lf 846763051944411276)) (lf 106390194929471084095471648) (lf 3441023) (lf 1044912088491556876)) (node (lf 103365704188044) (lf 16040943819) (lf 783720903631814684) (lf 891820487486259268)) (node (lf 1630403) (lf 16980599003) (lf 1080981569856733270) (lf 7305712375291212873748)))) (node (node (node (node (lf 1106053) (lf 747687703466000420) (lf 1106053) (lf 1106053)) (lf 12175328519692063694914) (lf 1007711) (lf 8855401038958056620110)) (node (node (lf 3288457229) (lf 134148203872304) (lf 3288457229) (lf 3288457229)) (lf 134704470204565) (lf 3260747) (lf 882808887433527356)) (node (lf 794657) (lf 1892515) (lf 138550008840227) (lf 118758262767652)) (node (lf 1466533) (lf 16040911055) (lf 11543707688) (lf 1098993766927073362))) (node (node (node (lf 4630814725) (lf 8560136017098110894116) (lf 4630814725) (lf 4630814725)) (lf 1695823) (lf 17249050865) (lf 981902374564741206)) (node (node (lf 10537312403) (lf 8560172059089269456956) (lf 10537312403) (lf 10537312403)) (lf 51133398278219) (lf 3440993) (lf 1044943972181205062)) (node (lf 10773348921001831055364) (lf 16443547845) (lf 8053391384) (lf 93467616051242)) (node (lf 32439015923739) (lf 1990771) (lf 1135023662652096552) (lf 846753701128798220))) (node (node (node (lf 9195012228) (lf 801732000385220646) (lf 9195012228) (lf 9195012228)) (lf 7584096337) (lf 3375389) (lf 14496628831)) (node (node (lf 14698373275) (lf 9003056050843736145988) (lf 14698373275) (lf 14698373275)) (lf 1826911) (lf 3252619) (lf 14496399455)) (node (lf 10994736881380117200906) (lf 8121098345) (lf 981901273039798296) (lf 97865662431282)) (node (lf 16980091053) (lf 16443662549) (lf 1135002775152721966) (lf 765693303735009300))) (node (node (node (lf 1155085) (lf 1044928579018031146) (lf 1155085) (lf 1155085)) (lf 51132995624981) (lf 3359031) (lf 1044916484390510612)) (node (node (lf 188431) (lf 1099005860212736104) (lf 188431) (lf 188431)) (lf 1153045214564909216) (lf 94568940011548) (lf 801722106659618836)) (node (lf 96218744414351) (lf 13429788193594314408036) (lf 94568469954588) (lf 107761267081284)) (node (lf 11953940565910645915652) (lf 16846119099) (lf 131952939040880) (lf 846758099175309332)))) (node (node (node (node (lf 1138823) (lf 765702101975515172) (lf 1138823) (lf 1138823)) (lf 99740291233317385788735498) (lf 2105591) (lf 8855446074954330406990)) (node (node (lf 3422724115) (lf 7248511024) (lf 3422724115) (lf 3422724115)) (lf 119311441748167) (lf 3457359) (lf 891820484734795844)) (node (lf 303139) (lf 7852597349) (lf 1008919579315667022) (lf 91268592304166)) (node (lf 1548437) (lf 1974385) (lf 95665565057064) (lf 127552476512360))) (node (node (node (lf 13221568645) (lf 9002893903664964468772) (lf 13221568645) (lf 13221568645)) (lf 131405532717255) (lf 2105585) (lf 1008926171352268890)) (node (node (lf 5838675991) (lf 945859281344397372) (lf 5838675991) (lf 5838675991)) (lf 1126021967331868826) (lf 3162467) (lf 118760812568650)) (node (lf 30239724216359) (lf 16040927463) (lf 131952938975256) (lf 9127460912)) (node (lf 1126003273486450858) (lf 16577896691) (lf 1135030259721961512) (lf 118756651696140))) (node (node (node (lf 1122436) (lf 8560136018197622521894) (lf 1122436) (lf 1122436)) (lf 102158438020455122562727954) (lf 3359007) (lf 9127690335)) (node (node (lf 51131384569869) (lf 111057922818122) (lf 51131384569869) (lf 51131384569869)) (lf 778319) (lf 3506553) (lf 127550597431391)) (node (lf 8633859947400709554314) (lf 131957033582820) (lf 1080983764853276696) (lf 882808890184990780)) (node (lf 516155) (lf 8121147479) (lf 1080966176693944378) (lf 765693305882492948))) (node (node (node (lf 11611119757) (lf 97861903990832) (lf 11611119757) (lf 11611119757)) (lf 64327672045637) (lf 3359035) (lf 891802892548751396)) (node (lf 1319063) (lf 876647) (lf 13087637544) (lf 81372987916308)) (node (lf 130853629149326) (lf 1639378441399517284) (lf 8855419025868775440412) (lf 108860778610758)) (node (lf 5839118407) (lf 68727329235005) (lf 95665565122606) (lf 8560172037099036901396)))) (node (node (node (node (lf 1335435) (lf 1044925280483147812) (lf 1335435) (lf 1335435)) (lf 15772377291) (lf 1958111) (lf 9298239990318203011150)) (node (node (lf 14161436819) (lf 134148204101680) (lf 14161436819) (lf 14161436819)) (lf 9076798002144061571222) (lf 3342675) (lf 107758515617860)) (node (lf 1351843) (lf 7315693637) (lf 1008922877850550356) (lf 118758396985382)) (node (lf 2007189) (lf 62129722499121) (lf 8053506088) (lf 7231790286609372577804))) (node (node (node (lf 13221666949) (lf 1044925280483409956) (lf 13221666949) (lf 13221666949)) (lf 1071978770998050958) (lf 3318163) (lf 81372988039188)) (node (node (lf 153933775577110) (lf 103361341423676) (lf 153933775577110) (lf 153933775577110)) (lf 53332555816989) (lf 3260781) (lf 1098989367538212938)) (node (lf 1035923583015338118) (lf 16040911047) (lf 1080959575597105176) (lf 127552476479536)) (node (lf 1548475) (lf 16309182643) (lf 95669054783534) (lf 1098955282677628940))) (node (node (node (lf 5033517067) (lf 1044926379995037734) (lf 5033517067) (lf 5033517067)) (lf 133605361361107) (lf 3227941) (lf 118756651819020)) (node (node (lf 86322065875085) (lf 115455969345616) (lf 86322065875085) (lf 86322065875085)) (lf 1827023) (lf 3539325) (lf 76974941143052)) (node (lf 103915460059277) (lf 1925227) (lf 1008892084880736284) (lf 103363220570172)) (node (lf 565315) (lf 16577781975) (lf 113261241368654) (lf 909808493555744788))) (node (node (node (lf 385039) (lf 103361341259824) (lf 385039) (lf 385039)) (lf 119311307530437) (lf 3547567) (lf 1044925280483532836)) (node (lf 1237135) (lf 1892581) (lf 8053612584) (lf 81372988145684)) (node (lf 7583703087) (lf 7584211023) (lf 95669054717992) (lf 1044946173352017994)) (node (lf 963883583311200390) (lf 139105067245757) (lf 9298167915131978907694) (lf 81370035126292))))))
set_option maxRecDepth 524288 in
private def p13706 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11ca119c233092e12c24b9c1810b1d25c60f581e9056905e6046817889d303a449e84e892df08644b6c415083225ae15c896981fa124222ac45501b9259e2258456926f00e403c44cb81fa0ae20e0c1c1099513a604684e8808b00cc02280228dcb0f9c49b40c1821202a406086e4851f0a3c23640d9815203624acc43112b11366217892c899713640a881dd01ea03e426541b3818a06f40d944d5816a02fa060c4d5018125960888963886e07724b0c04900a1257e083895d037a036a4aec2c7084e0b9a26cc151082a10640dd80fd12b9132e4ae841b037511de06281b387ca06ca1fec43505d90fee21a89588703043c17484d5017d06c647b82e881b70f9406281d7058e109c08482d1095612b423b8451099606cc0d880db01ba0ff41fd84d900b60d8c1d9809706e612ec483846b05fa05340c283db0702116a1bec46b05fa06141ed837d08b525760a8817689bf112c05e445588aa137a4adc047027d256608982ec926f086415c492f864204c4494837691e7042447949238432247606783ef057123ce49988f301b9242e00b8158906b0ca41ac44e9872605da273c32b06760d62272c49d0909110e2218932808b010c022810089c703cc25c44e1884e1376163894889b70e2c0ba447b88f612d226cc3fb063a0ff21a1c12106850b9621582e4899f0c7448e443385b210ca262c1df126d12ce1b28834895310dc1d4447f8056242a097c117025d11f6016892e842f0c6c4914129822e04a20a7c11b029d053608d814c83c3078410b42e785a20b9a109c1e1042504ae08b812a830f04740c341ef83be07ba129c1e304a509660f1825884ab078c12a423385ae08ca23dc47f08f511d623f847481e712cc079444d89661132232c47d08c9129e25484a6888312a42204497898a125a265c4dd09b511e626e847888b7138c22d443b89c610ea250c4e309411256271849488ef138c23b44c38986132a252c4c30949128e26784a2891b133c24642fd89b20bf2006c4d90019126626c84988827139420944b989d2104a25bc4e70825116e270841285fb12dc17e445989720bf2079c45b01e5115e22c80f28877115c079400d887600320d8c1d7036106ce0eb81b285270b54149429585aa0a5211ac2d7046908460f08210842b078410a420f83c2083a12bc1e304ad252616882e485c70b4417141f583ca07d24a3c121128d24e60f589489267043c499490f86ca24e21bac1df121d04c6190813085bf044c1ba42db865623e20a9c12302a5055e091815682ab048c0aa42b385b60aca110c1e9044108f616f823c84770b7c11d424185be0902131c1eb04c505060908140827b048409e415982460562134c1eb04d104ee090813a8407079c10142a385ba0a8a150c2dd05410a7e16e829e831704940c5415b8246056a100c1e7040107f60f381fc83ff079c0ff426783d6099a14dc2dd05350a7616e829c85770b6c15d42b785b60ada15ac2db05690ae616d82b885d70b6417542ed85b20bb249ec1231279074608881d092af02f426ac4af08971354225408982e60224027447189aa11c24aac11103b9254e22284cc88ab11fc22a43e987d206da174c2d105d107d601b81f492a30cf41ac494f870e0e1418846e7895e134e26a84d28dcb0b4408482c505c91b863b086e701a21bf236ec6e10dca035406b86dc8dcb1bec06886e48dc31bc437080d30ebd04d61998134929b00d44a5c047009d252604e826686870d0c4a3c04702810d0e1a183410841061608e818484cb07ac04e8264928b07ac13249438066014a4a0c1e70676080249fc121067a04f249ec36b00da056249dc42507f524e608d805f029d24de18f81ee890f12a4243444589521112223c47d088d04d60208134847f0d1411f443388720bb2203c433080d110e25884c50886025249ac439022a07720e8c1d108660772499c2d1085a093c1734905863a241241bc43905dd20d602f814c88d7136423542ef85b2045417741d983b20c9419088d083b320d418e8836834b07640d24931865a057401d813491e712b4228c4dd08a104d608f8134827f048409f423f824223ca074c2df011a08fa073c0e701ea03a2490c2fd12420dda497c27d012e02b2097c31b025d24b61c583a892570fa42104929897a117a493c36f05f20f2a492c4a109c61122491c1490259248625d84d9096d247e1cd8372923b0fcc13d83ca8263045c014813092370e6448cc36106e5245e08b8130922b0d8c1b9491387ea0bc2488c483097b133c25e443d887a132c1e5490f864600b413e81ee921b09d404c80ac92170c940984909816e0f5c26bc0bf09a30f8c237c44d0966135a1d6c38907510de61c58178834f076405a83d9034e0f8c23784e309a1015e032807880ab015c007805486eb0b6417742f186f20bc41ba43a7874e10641d6490386c20dda205c46b09b2131a11fc393047d102620484150815240600380011201124616f823e88cf1244233448b89b2122a002c0050006240a483c4d908cd23f61b188fc920b0fd41bb449d887a1272481c1ab0766061a480c361042523fe24684cf093523f625d837691f7122c248c4d9097510fe21f849091f30a2c236c1e503e911a623684cf08d123de25888f5898a110a479c04d028123c616d8219047d04b608b812c90fb23c41cf839910f923c643f83a11189) (q (ReplayFast.packedGroup 6 0xccc457819b0fe209f40ef86930d220c04189841b031e228c0dc83b3012e0df40aa82fd079206140c384ab072604e4173837e811f066c3f886930d22063c04788a2815706042c8408f812e0ecc1b1811b073a09f401681df07e60fc41ba8481091211ac1be82fd088e06140c3844f07b611f405581af097202d406e808f01e5032601d80c906520cc442240c9807603240b8835b108905c620d8419080a016c20d8419031e07741ca818a81932314196883080e30e84420406b8452163202dc41b0832164402d88630b0501a607a81dc80b706f44aa8558808f0124100403b80760e8420d841900e201ac02d858d028e01a419784050be20fd438a8047102501a61d0834706020cd41e880690416203202dc3a105fe16340a3880b0e0e016c3d4895b102a05a41b1891f0976241c23f88290446082c413406b8742106c20c833306621014035858d019217c40a3817107ea082c42e406b83360cc419983a1060216340a381a90f92214442c802d04fa0dd41b9848310a612f40c7891f00d60d8c49e88488353106c20c8331080a17c4198894d036d01c61d081a90b1a051c038881083530e84430841b08320cc4202819b066616340648147035205c4432885b0f960dd40c78481109e11ac458c3b3012e061a0b8c30102e12186199820b116121560c981b880d31064064819300d11ea618082ff129508a61a7858e8443063c0dc407185fe251c3894009815a00240384171831e01a202dc8310f521c1c4ad816902e220541b1805b08ce247a103c097030906de3b283f30ebd03264aa89da807700ec103841b083206dc0a38861101e21541cd8331080a03220dbc301083610642c6839b10820ccc1988229080a26e40c7806b883601ac0db81b902ae033c1c98220929705c409f801702ad081e180841b0832252c4de8069040e1014197833104522104412893d0736277440b49bd8836107c20c8343031e1c32034c41b036e06e40b8806902ad081e20c89b91296062e4aa818113b500ee01d8419009a081c0c5841b083216341cd884110c7063c0ee839581ea06e2103c9b90317051c430880f10aa0e6c19880c98be20fd4431404d883610644de403b868e0c0417f803b027e0e544ad804b009a08f4111820680770bfc20d8171007606ec064814100c6003c03c403b831600ec018870c93b715b423b85f09297106c20f841906861d720c5c18b02e2252c4ed418b86060bfc0a080190315252e4a587290f121d241cd89dd8356175a4edc94b0eb926e64aa85590b1a16442c1839b037a22fa4d4c321135126ae1da89b892370c8448d42e588460b92119c2450465135608584d492bb092c1c0477b805204b23bcc02b025909be13789aa8eef0c5448d476d8856069a132c28304c912ce084895c88ff046c2594117822e11fa0a6c17d09e5016e02d83630299166e19b833908410ade088859a834b0f640d240cb81960ada089c11305d50c36186830506a9185e3bc82050ed90d9e1258243049a185a110c36704410e0e19f8200846b020c1c182348ecf09dc13e8804840f1d9c103876904121dc23b3c767040f1dec3c382070eed1dee10582050ef52766251849a93af0e3418849d58432274e4b782ed01ea03e415c841b092127460328158938f106420d8402830b0ecc0c249ab813226aa1afc353079100d601a8052823b11ac08e82fd030e0d7c4e34987930e04b20b5c11b02d612ca4e7c06502ad011e02389768c7715f431d82bf0c79085e01482168893112405f46e78092250a113c06f044d0b7637383e285530b6416e82a8939b10f424249cb80da0dac11049bf805a26fc1ba49c9802e01e24a9c953079526fe4df848883ff01240ff437386c20c7c1b942e585a20b0c1e182e50dce0f82495c42f1255271e0d48158938b0cf40a049c387e60bc42608465026127060488742937f111c05549bd87a21012035c06b00da06ea4dcc09b030e26e448b49bb830e11f40de83ca937311ac22e445389a6114a4dbc327005e245a4dac009030d26ce22580be93630d8c1bb49af898612fa4d6c09d016526ae1578256890f00bc243437383de24441b94487825a121c23149a98256269e494837288d306ac23442138916084a4d2c3f91331115e2388456934711bc05e49a180ca056a4cfc36b00da056a4cec987099d266e1b28212868b0d14026813e93330c8448b89291205265e017832703de12242328916932b0a5c4c9c0490405264602f83650429121e24381ee931f0eec1ea498d813e0efc0c542db807e0b6a1b8c4bd06e111a60008003029e11a40c3404180820ccc236491f862a247a147c03f051d262e195846c84cb0a5c1324989852e0cec101428f865e0a3a4c3c4c308c1261601f846c93070ecc1e44981865607d222dc1d707ca116a4bfc123024205d24bec0f9092125ee07d82ba8467043c040823305d116be21882ec88670454219459b839a077223cc10f04960ba223bc1bd0bad0dfe1f281d7084a157c2cd85a508ee0f6423c82d706fd12d60c183c10345104e16385ae86ff0dfc209447588ea12d24bcc10d017d174605a80b70ba124b605a892c92ef00dc029497584b60a6a496c42b0701187621b892c819303240dd44df8486093430e435d87260234120435b86b60bfc1ae41b18362025224bc25b053d11ce26f845682f30e4c0bc444d889a) (ReplayFast.packedGroup 6 0x14a0a2c81b111a0514426413d868204f2110c22106610f2613b81ee873b0d4c1a88628872b017c4cd42338246047c0b04221846608821c2c31b11dd04fe1a0813e86ff0a0c4d6437b87620ecc3a5436d86da1bcc37c82710e010db61b6827d04e61e3a1b6c77504ea1daa1b4c3990e810cc639f8705028a1c5a153c4c305270ec41e5425d8e661cdc1028734846b1cdc39f820b0e650836393872d04161ca20fbc7610eae082c3ae41e586c221a20ddc02b0de506ce190812c834f0c7c0ec40d9820a03620a8c151038605820c4c4b308f606ca073c0b101cd061621184dc82e3073c203405b821e10ac125805a82b707a40f28224812710ac125895d01de024a08dc16103ba019407a8082822b074c0b34101873e23aa063c10d0661030e45f839b117902ae05583a107361e22055c787073e1e5a041c41b02be06e41b4815a80c7185c3c1406180c60184080401d803a02ca034c2a705dd00ee211810501520f0c0b8402187a201a408a80210156173408d85ef0712177c01d850d0a16253c1c3841b083a09742f4818903ee02dc082844901060b5c0ed8495094210ec11a82930186031c1068251030906261fd856e8043045408d85ef07c6046c08a85ef0bc602ac2e683890bbe020c16b81db007615bc08280a9004217541b685d8822b01a408a81c9126904560348935039604540348935023602ac1bd81bf034e0e741ca810508460dfc0c481bb0ba20b541eb845b089106261c38389083a0a9415d825d03110dfe20f85c0834f172c2f8858d0ba6108c09b804f034d06ee2c4817d0b8d0456034804d00d206ec1c38935015606640cb8195027a04521b6c0b506d904561ce83f1072a04140548423078604542c08171816a0f640b84189815600ec0c4894e837702ac11441158f8a050c3e640db821a0454257844b09aa16fa034c0ab079202ac1ed841905ba12ac05583d1073a00ec05582290042046c20d8419031206ec06d894f072a0f3c0e58404804310640df80690041036e215810d058e2524257837f0b0606f406d437f82fa0dfc2df40db89e2160c27a80da8377140c0be84f6831305342804021870a106c0dc81bb024a06240ab8021129d0f4605583d08957106416e80ab07920e741ed842b07a203041f8c3f10b8911de1c3835887a30f442944473866e0d52227c38f13ad046e055811a84bb0a9412e4425854a20da1c8c0390165097612e80bb853e0a6c05d8200857707ac0f3829a830b0aec2f540f38062014a055c38b00760e441ab839306f6113c49a8425009e015432a842501e602ac0c085dd02160612055c58d039606fc0e480aa889f0e2c02a803b07220d5c1c983670f0e1094027c34f009d03ce0798536884b25cc2f743db87b6162a20fc17d0b050e761ce855887e305f42c34395872a164205cc2a101720a6a1f2c0b512f10e0605a85d4845702d411542338292050c390422b884e0e020a3c147107e050c42f41478292051c407417193460f8208ac42b05d1013608a85ae807700ec1c583c9009a05c41e8803b071601341ca83e3073a0e240be85c3045610cc1ed422b86f6090c0408423012608cc037820d018217140f8822a82e314a42c8843307121614121858b084e05c2026c1cb00990f8e0e4896487b705f42e443d182fa14c21e4c58f02fa17321cec17d0acd0e560be85ce86ff02d44d94185810206121bec0490479099e49280be817302e413343738f0e052438641a5816a0692066c2b9056603344a2429587ae0a521b8c0b501790db6062847286870f6405a84d6866b0ca41958774866310ac17ec0bf08de0f82173c3611351040e1b8845e8127043c17488f7012500ee01d82fd04520e4c2ee808105ae040c0a1814906f60b9c2b681070a6e17bc2e981850eda24d42f642df854a0b7a17ec18102050b9e20c82dd83922552081c2e705fa06fc0e5858d04520e4c1bd80ab85ba161405585830a52163c2c0810705ae020421281d7018a0f9408142fd83920b9e1148393126a1634173858b0a52163c496858085cf091c2c242e584fa265a16ec1810ab108a608d858d02fa172a110c703028e1c420efc3d909a213520d7c3d905c906a60d781a8836f1fdc3b38808835f0e841cf88068353200c1cd88008077015401d4185837e072c0e485d70be215b42e981d7018a0f94211810387b202d4271403b820600ec1ad8184831710ac08682e8830b17bc0c2858c830f003c4e4418586a61c4208dc181023505c62c0858b027302d41c041339222131208dc17f0afd040e01d835b00e301c4081884480e30e6c03840f3830214a2064c95705d1013e1a9858c8077065401d804f0191016e16e82e8809f106c20c804f06520cc4417805b03ba255407a856d01e6215423b40f387a217c202dc04f06620ca4081404f88361064202804f01e6016a08cc3d907c5040e1cf883e81e703cc2f883f500aa1c52079c39f01560fd4421405b809e106c20c840500b620ca047c0491281016e02d80ab0be1016e1f9882c809f106c20c8405083610640ee80f5009e016c110818a809f10640ee80f901ea0cb4180841b083e231c047858d02fa1d842e58133031e0d0c02781b9121605ca047c32d03361fc419988af0832077407a810312aa24d4189837b073e0e7405583f307e20dd424084850986023c1b6832d10e21ea442b811908d6))) (q (ReplayFast.packedGroup 6 0x182c310801d04ee09ec1f9808f0d45007612a82d703e60864134851b054a182c079821f001600b416782630d86007421a84de84d309540f9821905ae0b4430c426384e209d434f82db0cd900760f482b104c20072079c25503e60864009800b005a1b4c07982d700c2182a12ac1f30432004c005802d05ae095436980f300c2094a079c01304b603cc362425583e6095400982d104320b5c01a854884ab07cc10c821f03d2004c16b82a50062094e01a85428063002c009802d078600d4018421788620f9c201403185ae0b3c2a684ed08620f9c01889c7084107ce21981f2841f093431c41ff854a0b4c31280350a9d07f635782050d4103ce009802d01e61b5a0f9c2d305a2004c0f0c55505a20b4c01a8636836709ac15541a1849a18d2047c1f505b618fa030c6d304ee09ec35089850cdd012600982d305aa154c3178035882203ac078840d09ad00ce1c48472803b166c188401180220072018c33907ba0c42012c61307861852009c013004a01543294025801600b4012826b04f607d401a4025805a0c5c012839907e6018425284a7097e13344934013806600c4016802504160e6418b869f01e60fcc34d82630d32004c3224033806200b4012820b0016082434b86ad0c8e03cc0fe81f48063078432f86cb005a0094105869d07320c5c1f9826304461ada012c033004a082c1048697011e1912012c0330062082c32d869900ba124c232864504121a5c0128048822f082434b4031841600b401981b303e6196c10486970c8a1a7c16982d100261a6c018849f0936119425182cd01ae034c34786670342012608b86748027012414b899503fe0c2c10c801304d107ce105869f04f609b4333869b04121a5c3228265061626520d9c0330365078604886888367082c34e4035930a18fa019c02d05a60b4436781e10066198c36a8035051609fc33886c701a60fc40184035801606ca019c1e10d9e002c016803d0066123c24e80310d8e09fc23640338daa088c35e803d03c21b3c016831700160b5c169820f05f2082423686b10cae0a2c13f80490ce21b1c137849f093211942638033006a1a020f1c03d08d90786005826b036707d432b405f85ae0b4c02f836503c1004e0098050804b012401a400b805a0bfc012832b00161b5c10486b10cae1b3c4ca86c706661a0419586d706261b541d882d305a209b4018849f0936126423284a3098e0b2c01983f70ce2065c34a400b86660cac005867f062606cc11186610da60fcc098845f097a093417841b38d76095424584bb0da60fcc481400b86660c4c10481f3042e03cc35c83b103c60b4c16a836104aa124c247843f08ca127412c800b000611641a581b30cf9085e19982ff04a6085c1398255091612ec48d42738c921adc4ca86a684c70d8412a88fb06dd085e35a8255091612ec3bb41f38412088c10b81f283fb09fc35441f385fe0ccc129830303e207cc0fe42538c8219dc33d89950cf107f61cc8263008e0864129404783fa011c32782970c99098e32e89c30d59094e4b0864f0c9a0a5c1314217841207cc079865312c21ab2019c02b006507be17b836e816700640594117842e1a1a012c0250059017616b82d300b9018616982d1082900c616982d50762094a012c31305fe0b4c16a803100c2082c10286550d9a1abc0248993052e0094362406180aa1912019c35f025d00c601986a30d3a1914018845f097a093417883f30d3d00c6351832d0cea00c4098865a80631a8c1968675060e0c1418182cf0062045c333869f01e61a6c141809d135a251407080df0532018402240f385a60b541d8826d01e6276412940f385a60b441f9826d0595023e02480f280670cb418982050662101432786ab0cf6023c01782730d8200cc0f7821d84ee1b2a019c049060e0c1424084890916119412a86b7022e19ac019809d043a008a202c32d06060b4c16884050c82191c01782730c9a099431f827d06ea121425284150ca509ce16982d504e510161968405080e19da139c271076209cc2624407880e265a20ac3f30595101e13b86ac880b0cb417f8993052e101433c840704ee1b0a203c02f05fe264c14b8049098a12242328117128619a2202c04906260b4c16a802584e20ec4129849d090a07bc012805086630cb418982ff05a60b5435886810cae1b3c4c9802f052e1b1c13883b103de09ce272825284ab0b5c1698361041d017602e8210805b0cc433984050d4a00b410582050cb21b6436886b3067601244c982970d9209cc12a849d090a07bc19380350d05101632c83310ce600dc20386650da2101419586d90412258435944058db60b5c169846d044609ac13f86bf0d920d8410788ff04a90fc64ec82cc84ab0b4c16a809904a90cc620286a506620fc436c4331882a1afc16b82d30db60d84107848b09760cc4345441f886a0bba20ac4050d4a088c332840781221a2a202c659040a1b9c35943f185b61b4210ac361042905d61c5837907e205d2042c30906020d6200bc017010a05041bc43f1810a05621dbc3b9076e108214ac0b705290f6e08580be87af00f44c542b788720ada0bdc12102f50f4e2d6834f0b550f461e98408879f21f443c434183aa102219fc41b082a0ea2198c361123d079e0e38934828b079c0a241478c6a18f41608578828b0cfc1884053828e051200dc0150036) (q (ReplayFast.packedGroup 6 0xed423489aa80a708cc49a80530a22109c01a814d006a01fc087824b0361014e11985088093047c0908220806b00d40888121024625fc0b9841901f207740e384f2806b0444090812309b60444024803500a60234122851880a70c1c187811f02420d5c0294035822200d40908123002a14940c0808d01121cda046c0350222012412782470a2901260468393009100d6088897f0832048c090803502e5044628081c70466140205ec3d9016a112c23884d3017a06941f080a3096903ee1bd8755076a1e3a07bc7af1176034c3f740f588520d3c0ef40f1816a259c26a405b86a6016a064c10d019103b60a1871a81d70a9c25f40dd864e121a067c70f02861c7a066c10d030a11d40d240cb8b6605fc2ca40c382fe14aa05dc87d018502e60bf8596813712f41784099835626d40a7408f816e099c14a4083828224fc025817680d323ec10a4061816a115c0d2405f86ee119c487405d818a06f406e405986160c0c1ac402d822200b2028c31f06320c8c4774049824605ea023c43507161082018c325130e0a4a009c09904ea0ec412b400b88660b4400982d700160f0420880eb01e210342a482fd0c3100b60e68962802700b44b78012805b00b400982d305a210dc0d0402d849a004c21a802d00160f0420882d301d603c420682fd0aad00b601682d305a218da016c01305a610d4107401385a2004c02882d30091004e02c80510026002c1688219006200cc0f583bb04b607e414b851d005a25ac1f68047044900b6005838d028a011c01640598026014416882d50c460b4c316800b043200c4142822480a3014417782a50026002c1e0841105a603ac078840d13aa153c17e862480a3002c1e0841105a603ac078840d05aa27542a982fd0c5d004e009805104d601a2028c01304d6002c16982d505a218b402880590aea01741ea832f0432089202ec3b90776032a02cc2d505a218cc13582cf059201741c483b700b20f5202ec2d505a20b4c316840f01da03ac31886330782086449180310c0e0eec0de83d500ba0cbc113405d88aa24ea028c01300160b4c16882d50c5a0f9c1358219019a0eec018401d819e0fbc0dc4013803a004c028405986520e8a028c2d305a2012612683ad0c69004e009803581f20bb200ec01d002603f437289d5059e002c1db826b07aa0aac01a401d883a004c07f82390546002c1dd80fd04d61b941ea832f0039011e197846d002a0c4200ec3290039009619483d4803b07f410581168027004c13584330555004e00582d705a60b54009801d083a0e341c98025075e0ef41dd808f053e08dc07d86b70d821a3404d82590936123402f821100ba1a1402c865f0106273a012c41d05760e34135800b017207ec012832f08da00540a240258016011c016844e803b09ac00582cf092209041db81f903f60074023802d03d20092023c01500a2193a00ec1e9065e11b400a8024802723c4023800b003a0eec20e82bb071a0e3c0098310808f002c01ac32f005b0ca434e820b0d99007620e80f5011d004e1c482d113aa0934292400b803a00d4177800b003a07cc01a80bb082e01840248435005a0b5c023824d0c11002e00e81f3006a02ec20b80610092002c236800f05d603dc15080130401018603084968177007401a82d705aa01241778435049a183a024c03513aa07ca023c21d0d3900d60f9801d00160b5c16a82d1006a183428a8517008e07840d9864f03ea096c1ef82530176012418841b3803a0b4416b8035008e078416a860d03e6002c4ba81f50c9d02ee13080ba808f0b4416b803505aa183400e8013008e06cc05dc3dd0175004e00e801306761b320d9c2d105ae00d428b851503e6002c1298311008e012610f82b2808f09440234035836607cc01a826104b607ac00e800b009207842368219002a113c11d41e18d3a08143554049809200d40fc800b06b100d60f9801d043200d4024833b1326193a01ac2d505a200d20d9c1f3043200c40f940f5883608dc4bd829e811f0a7414d80ff083a0902030c0f705d5012600e80130d99009610d8310803b00940d9801c806b08ec1c4824d0c6100ce11d823d0836132a018c2b3056a106c4b4401d804a004c16982d103c2009400982d705a200742a480350c31007600e80310066124411d80fd052e0ad2019c01d0062106c019825b056500ce20d800b003a009401882d10a3a147c2278261056500c601282d505a2188c16a82d1004a007416b860d05a618b40058031092208ec0458203049a0cec318896d074500c616a82d10a420b5c30682d30c5a148c20d844f04be0aca012c025009200744e9802500260b5c16a8611006a1512012c01d0026002c01682a503fe00cc10b806104aa0094047830d06aa0c2401884de811f00b40ff800b002600741528033042e018412a802505ae0fec21a82ed01ea25c415c82b507da0a5c018854b0ae2188405482c9011e1a7c10286ac84ab124411d80f903f20bb421a8354842f00b40058013054a07fc10b8060804b0b5c1698024842f0cdc1ac40338b5e018407c821704aa00cc248425585ae0b4c30980350a8d094e1f583ed062107fe152801305ae07fc12989d50c15094e00982a503fe0b5c4ea825281e70c9413683f7052500760f98219003a0b5416b82d10866183200ec1f30432002c01682d704aa03cc13482a5042e) (ReplayFast.packedGroup 6 0xc7415883f506ee12fc261805f12620654204815d0a26143c1e58921078a04d41a481b680bf0674001819b05360ac40c7808d04d6010402f40998766026202fc3f5063a05a40b5805f03561f9413b87ec82d71fcc13b87fa82d31f6413b87d2811b0674001819b05360ac41fa818f054e023413482f10fa21fa43f584bb120e122c0b5847f072a1f1c0b48231068a1f9a134c3f5076604440d983610fa90236153839f0fae04443f5400380ce06740cd829b031e088c00187ed0fca09dc15a82b280070674111819b0536000c04680550de5023613b80550df5000e0ca819d0812088c001806703360a6c15883f50bca0444046815d0fa6082c3eb400380ce06740cd829b05620fd418e818f04d6088c15982b5076604441e584c7099212f4178826906ee0e6417b87d70ffe000c3fa42b58fca082c3f542b38336063c04680550ddd02360ce819b05360ac41fa831d076604441e584c7099212f4178826906ee0bdc15988050fb61fdc001c08d02ba000c08e42b392621f3c1cf87d6854f0a9c3ee41b3863a06cc1e542b180aa066c0ca86f085470a8c38642a9925a17d2153c1110f9d0496045836681130c8404441238802048a030c12500c1055638681550e150a9637e820b0de50a8e01586f685370154380425781620a2c49b80670449051e0cb81f680cb01940a34011802224da0f0c25703c20a6a08ac07702290a7e19183ca83c70cbc14481e281a303440ff420580521b7a076c299048e081412d80ed04b9091e1238736816f0ba405b84ae822f02d408b41ff886615ac125829e815b0ecc04b80ac816f112c05b83da83fb07f40ff42a180aa1cea07ec44d0349008e07e8022853f149c2b58569125a15ba027c04f0e7d0a76215842d0bdd08661d0821882030e8408041e187ee078444f429b912e0fd444c4295863a0c5444e426985f60bd41bb41e586c60792123c2690e3902ee05d83ce84070a542b141d9827e1cca0a9c39d07a501ae0a981d880a3014403588cf063a2332035c315062e2342027c06b009e091a07fc3231399028639d82030f2102261b18088804703fc050802285331ccc38481430e3104fe09f877084c31d7406886e283fb07f413085b684b7096c386416f809605ba14ac5b1057e16d2142c07707210a0e20c897c8467070405c40d781ae08ca04fc271052501861df809f00c103de3f1889304f62242045c0e9068a022a030c02300c2124206bc0d701ed05be0b7813a84f31d0c39e826d0e7109d61ec80b505f909ce3c5826f8eea082c3cc426982861c3206bc0d501ae1e820abc1570e2907f60fe81fe84cf16f42da82c70ac5087e10f859c847b10ac1f0423b830205f42fd413f82921c22045c23d0476022c09f408786e61cda011c0870045098e06887c083ff07fc2d442618592157a091c123106904ce09982f084bf0bc4494814484b71c24102870a803f09dc1f9801e84b3081437a4257910221fc1f9887a84ab08143be425386c6094200fc4c51222007a128c321134e245a0d8c32b12a104b619081b1025903ae13680ea848f0d442f74083867a020a11cc3cd05e60f1a11bc24f0b6907560ea83d082470ffc09142198732225a0e7c1cf02cd030e061852c836f06dc10c81b70ece09e4476423391761ee406887fe844f071c0b3421d933e00744e540b3816615ec1a985608173087405c421f82fe164a10ec18102fa180205cc0b90b71086e03082408433233c13d88ca842f06640b3406585c2019210ac3211361084608484e0841f0a044c741c38386267a067c0cf0e75080e0a4870e83ff104c2ae41fd858a0b0c2b241fb85fe0c2c1ea415584121c4200bc01702a9071613f8040834f09f44df415386460c9c0d3884680cb18ec16382bd0aed015e02b8065038a054a0fcc03f11f107d613d87b883e70d744e541eb8eba1d641028756815b254c05641e98e1a1c241058710806f00dc4b041e187e60fe4440404380860df20efc8e30736222a0eec417083a0ea203cc83d107220ec40b8843055e01e2004c027088a110400441db87f20fdc47441cd8496090c2ed41b9864a1de20d9c9af06dd06c6494805a835b0e7c02d41a191220fcc449418580420ea20bdc3f905e1017e1b1805e823f092c08f4079863a0fcc03c40eb863a0fcc075805a82ef048c1ac4173876209ba0b6c18d031e059a0adc243049616920abc74302921e620a7c28900810536215811908de0f920a2c3210255048e091859a8283048c49540458246011209bc929123102260d5808882470154154865082430f2c17c890481670d3c1a88562801f003c059411f8486186a08bc42712b9038e0af80e300ad04461d9831d07ea0d8c1e584c7120e11ac04c408d864609dc1f989cd098901fe125895e80f3264424588fc809301fc0bf808c803700540e3801b00f20124279406d80da0dac0ab40238116008a046c24f021e110a03cc30f060e0d62030c15b089d01160ad80448047056c011405b87e60bc2029c3d900b5011e16c80468017002c3254035820a061200fc31f06dd005602981d1126a08cc00a8121003e1424030884b0a0a00d409b84f280c30b442778109024a048c02983e90a0e031401a81db023e06ac0d684eb0a1610ac28283d9017a01840b684b6803f053401a4015806a007c00a823300f20534277812310ce1eb406b886c8113)))) (q (q (ReplayFast.packedGroup 6 0x10bc052807b05c201f4101852f0ac6042400682e2814b09141d685a680fb163c1f3817080f707442de852f022e167a006c4af089613542cf400b80aa07240058197038e005c376400b827a052c02a80b3000606640e381bf002e029c05280a9001616e43a18705049a0d3408c400b802e01541a784f909f616742d086430e0a0314097800b08ba01f403d800c829714b41a7852e827b01541ad873f026f071c00b40e783a6039a09ac325064223a2081c367023904060808102812b092c04a84788237106408d4125868a04f41204121802e047200cc2971312006402c8944815b20d405681fa823b015439b4119825e11842618983031a21da088c051024a021a021c04312ed03fe07f878a816f043421580b6820b26740dc410384322252038c1df020606a4038839b11d2004c46f41039112223c40d80130fc103d601589a481b7031c19b80d586560d62063c4a906b5026645f83f31175020e0d88246810301543c54021867620d200bc017030214a400b858f01ea160200bc433002e162c2948581016a163c215895c802f005c0df8021126a17b42f780530ba5008621b8184802f005c0ff83e3002e07fc01085ef05ba14dc2e9843907b202d406385ec804307442f885ef07820f0c2f080b105ba072429b85d30872009c05a85ed0306026200bc433002e14d429c80530a65005e08180a3020610cc040817d086e00841d58021039a021400b817501b6172200bc33d002e020a040c1070bb2177c04080c503ae0e0406a41038a6e041c2eb80c5045213a42ee80810bae075c08180d581aa1122081c0b50ba503fe12a877481fb238c1fa88e481f70e0c4a083a4802f005c0ac4069800201a2078c32103720fcc08140ef88c20be421e40d7893205ca018c1370ef1004e01581b908c6111422e84990062004c160890c8023095c008405d86460f22005c00b00b90356005843a817f092c12685ec8017015400540ad809a0aaa04ac10b095e12c422588f5017e03bc04a40a3886e0eb204dc34700a1013e02a804e80d301a4178409981fa25e2012c0590049025e0c183c10146009a04ac10b01290246125824d0b65019e082837080bb042c078405180aa000c11040278006068a003c3d9047900160a58164800704d402a8195033a014400187990f161d943cd83990812001437583a70f2a0fe42be80770be100160ce80551381000e02a805d01220c5c0028027032a1d5c3b48399031e000c09a80510e8e0ecc04b83f5045a08943b7806704f6133c0568111098e1324003820d097a05740f7811c804f001402a8195004e0fcc1fa875e804f0104135800501220c5c02a8195031e009c3a2875d07660e6404d4027808209ac0028091013207140134099862e01540c7819d01f60f2c26484bd026a015417880ab07321cda013c31700aa063c3a6878307660e641e584c9097a244a002c055032a00140908762800b017402a877301220c5c028813500aa000c0ca818f033a01041358409004e1d4c3b1872f076602b41e5840b0009009e020826b062e0154001818f074e1d4c3c48741015a0e8401385f102ba1ba2048c13500aa1e5c02e813500aa06540c7831d0ee21d443c3876100820ecc1fa826b0796132425e873f073e244a02ec18f0006017402883750912111c23e80550ea60244001805d06ea120c25e8485098609f404c4091826a07b40d5405d833a04d40f6805504e5014609a8055033a035413980ff033606740c781950006015409a80d5036e035c037805104fa0dd42428483098612f402e88a3013222b202ec375090a130c2448447090211ac13e80970766081c45880911306069c14f88c5084604141f9811908a6017207fc19d031e0654001805501aa06dc105875d0f161d243c483f504fa0dd41d980fe81af1b841058260812309f404840d5826a000c0ca804104d6035c0b48135000606540c7819d044607cc0d980d5118e228c46280bb046222d20d9c895115623b446d88eb02d60e7c1d98361036507ce45e80d511c1035e0208003032a066c0f980d703ee22fc06a88e283ef09ac09a8003032a063c0ce81f7116622ec45088c1017608c61b0825883ef0c5406a88e51152222c1cd826281af088c06b41f3832a01540cd81f304461b720f9c1f7046201540ca875b07320c54118804104d6000c0c780d5114e07cc131c3f50766026e1e5809b099108c60ca804104d60154001818f03e607dc1cc836104c603541fa82310e9d098e3af874504b30fcc118c3b3036507de0ca805500061e4c06a876283e706740ca805500061d9406a8794836f06dc00180d500aa1dba0dbc135035701540ca81f682d7230c47683f511d505a60b480d501a61ec20b4c263118504d61ad832d08ee12a2090c3f70f2503ae11d817d03020aa204cc3f5063a0482048c323012e0ecc4dd40038336015400186fe811b0a9437b406d84b21bda001c06d03da000c116406d80da066c00187a5033601b4001879f033a0a6c3ce87a70f420e7c07581c50f4501b602a808c803b24f4036801d03e502360cd86ed01221bda02fc3f5063a0d8c4d884bb120e11ac04c4003800606740cd829b05620fd40ca840900be0574498808d06c21f7c1d381350ff1023602f893102ba06540ce840903360a6c15883f5031e02341d987dd074e1fac09ac39f0be102360ce819b0536) (q (ReplayFast.packedGroup 6 0x87c003c18b095e134c238842b016a06940038097019100b6215810f00b200b429585990ab600d42578003017a164a040c137126901fe001821680fb0eb40ad407b922e117c25e8999136221a203cc02b00b9017e1d381df007501760578214805f00bc0018706805f1d7402f80790eae00bc3b1801b0eca1d7c02e8483097a06b4398407981b6017e00f8731029201d202cc0ad074d011644d889d07e62252014c10505f203c200fc0550ec1002602a87850012009406d83a6801300241cb807b005e007c02280550f121e2c13b8132803f006c1d340098006015438683a7003e006c02a805f005204d4023877b08c6016403f80d30f1609ec0044059803e017c0148047074e006c09a877b08be12f41cb88e31232234c00f861d000604840e1807c803f007c02a8788803f01e403d812102be01543c28729005e0e9c1cb8363003e016203dc00300aa1c3203cc083008e0094090815f00060e9c00883d7044609fc03f807b00f2210203dc397026a1de422e845f093212f403d88d711d2238c0b988de80ff000c02a81970546011c1cb87ff0f86200c096829a808b01fc022407b923201ec439406781ae12ea014c3a700ce00a402a82e50ded019e00d80808053015401483a700b3006c3c54029874e016419381ed00be00a402a8397132e245c138845f097a065c03389130f11019e45c81eb04ca22da032c31b00c9017e02f81ed0459017e3db808d00be019a046c7b3029e019e03380030f55019e3df80410f421ecc033808d0f762604371408d8f7a023402380410f4206e423084c30f720fcc082823905f20d3c078408d808207d43d04067808e1ecc13f80670f71017e0cc805e80db0c9404a401984d601541b6808d003201b407f408d84e609f404640ab8006033a04ec71300e61d0449f81430e4502261fc816a80e701cc3cb4049869e0d440024041832e0094023828f011201fc0128047032e020c14580410092017e08e8167002d0126044808305160a3c02081f906060c4c111804911d2210447188d700be21d4095845d08c2122c261899101e60ab449c88de80bf020c14588e30082210414788e9044602240fc830306020c4c0958461098603cc04e88de8093020c111828b051e022402081f906060c0418982db0092210c1118839107a240c25f84c300be205c055883b04da0a4a055c2230516027604e8939123a0a144e8405f80be06444124049828a097c22f84bd06ee0d8402488d48113020c145804105b620ac04488bf0176097a044c28f0089020e02a878280ff076c07e403f807e0a1c08a89ac80eb0e9c055803a80cb0c54420404987360472023c003004a01540418086804b01543b4402380fe2002010c049122d007619a89970e29006e1948359066e031a008c32900ca20d4008808506b6006c02c80250332064c107819f00420894116801d00ea011c10e80230435009619b8339028208b426c89a0802302241ad8025033a048c008408985020a341448055065200844a881930332000c135835b072e07ac076825b00920374094845f097a02240bd877281131cac3c988a501122322057c929122d02b621783a9070e20d44e3406d84fa01b2054c5510c521814054862b084602bc2b98107015902a62a881cb0c0a02a4314892d126a189a057c1d1015d02a6057804d015102be3158629084615440858605015b054c1a140a98496189a03fc83f11ce237400988e0809f0d6c027406780261ed2025c13b0096049201dc08f0076158403f852d0216019c2d580050b3a06bc15b85b2807701fc2968067007616aa03fc0050b7607442b080670b5610cc2d9852d08560302033c52d086616cc05485bb015a084425784d30896001421384fb09f201fc2d081bf0b3a0f640668067012e0f82056c0af015a1582057c12108660242056c07701cd00ee002803b0b3902a60ea858c814f0da439f401182c2004204cc167023612a2023c32912a20de407c89628023026400b80550e8202144b28047072e029c16d80110459029e39880030e0a1bb4068802b0dbe094c4e787248133015400b873a808f011c00b811d045a139c0d8835d06f2073407c83fc808f005c04c8179023a077419f8047039902664e28965030d02561908384811f17bc29b84330bda043404a85e7013202dc104808e813310cc2f685ef085602542f38537021a242204ac537013202542f64099813210e416f89590bc217c42f783c30846042c13a85d28133029c04c85f103fe174c2f7803b084a1782053c0990be207fc2f685ef006a12bc22583e50ba5026604a804d0bd9025614e8017012901f608e8163002d01ce3a081490e25011604c88c0802b02c4053807d00e602bc08980e5002a037c07080450f060a1405f40a781c203944b140a581b6018a03ec07704ae0aac0728934802709b4009407b86422452032c2890159012601781ba801b093403240058b1e00140f385b4800b163c03d8563001a16f417082670092168c03e85b9018a06f4479824f00de06240e3800480fb01ec2b180490b4600342de84ff09fa0e5c21b80a512bd012603d82e1001a099c0e08597009216e429784370b7a109c05281390b3d0036006807d0b1e08cc17085b9046e047203ec58f00f6158c03e85ad058a168c00685b9126612b422880c50a5e03640378003039d01f60ea858e801b) (ReplayFast.packedGroup 5 0x6000801f8342015a000c057103a088c02c822f052a007c1b1805d042a01e400084bb04261f7a00fc01f007a088c236829100b201840748027006a21aa02cc11d003a1f8c40e804d05d600ac02c81e10033002400c4059823a088c01e80e300ae079414a807b04a201bc022401f801203dc08e8223007a015c14a8301066607c43f180a900de040440f8887008a00ac07a805d003e21bc071805905d603a4081406f8732015a036c74307e61cf2031c88507e6220a020c00302c100760048102801f066c02f8063003a05540f4828b044607e403b82ff001e080401cc0e900090076036819f008207b4031819b00be0dcc01c801506fe007406e406d8012018c0368149074200ea036c19f00be01b43cb826f00de0fd40a3406f8336017c031806d0f2e0e7c17884c108ca097c4db813e80db018c02f822303c601b40378797073e0bc425d84c10916119448b824312021dfa037c05f03c61e5c02f81970112007a031c19b007e1c1202fc00906b500fe02f8055007d017e02a819f0e85004602f8743051e004411a405f823a015c18e8205122e117c25e805f0732016c39e405f80c60b6c39f403f8012047403182db00be049c1e080a70152023c01f827880c71ccc4cb82770e79017e135828b00aa265c399405780aa1d02004c437075a015c03181cd0011015e02b805e80c70e9c21a805707520e1c06a822c80bf000c113405780aa015a02cc15f139d015e1d380db01460e9c02b80630c3a000c00d893f000a002402c89350556056c08f826b0532265c02f4063838e005c21b81c9075a061c07d825c80af015c1d3861d068a029202fc82110320fd44114057883e002402b80ab02b5015e0bc80050e7500961f9827b0049014e191809e80970d1c038403582be015a012c321026203bc497401d804a09cc138878080330934121861e800f0d9c02081ed00c5001600c83a7000a05f401d80c3026e24d406580b9043e0924003401986b6005c09b80030032064404c4019801204dc0018035010a005c00d816102ce268402a893f004e06d449a843700960a640bb8059075a02ac017809d023e00641fa801c809701f4004403581b60e9c02a8137126a005c00181670446044401a8137126a024201ac00300aa00141b9817f007500b602f88e0800b00b40028137002e00d402c800302ce01bc125804b0c06150411585f68097014c049853a806b04dc49a802d000a04dc2fe805900aa14f42ff810b005e108c00185f3013a0f6405a83f505f900b60028137126a08ec09b8935017200140c0853f01d617d4122814d0bf2012c04d40058102165400b8137000a00b401d824f0186))) (q (ReplayFast.packedGroup 4 0x5b400b8010802b017c00c8127002a26340a8801e802b049c02a800b03b2063401780730326055c1fa819100d6008423084c300a600540a4878c803f005c00a4019800a005602a805f0469002e0058055002a017c03a400b801624d2007c019002e01540018197001e059a00cc0550021004e00b80188003000408e81ed0002011c111800301b6007c1358289051609fc011806500960094009883d11c60b9c469401383da011c11180130ff21f0c40187fd07e604b41578068802707b402382230026210441c883b00ce016a009c02b002604b446f402591b2210c47480310535007e06d81ed0002011c00b802d00ee078c1a0843303f9000606d80010866088c01c800c8023047402f82350e76000405380030e0a004400f807f00ae1d0c376873d0e0a009436f400183c6000200ac015023900260248028800f00240034029801200ea00fc009011d002e004800a80330024027401580120242006c00906cd000600a873f00320004111811d0006015c1cc87430e0a1cf401f86ed00520144045800c803301b402b40158446047402b8037008600340318209008900060048223023a007c0068035000202fa006c0090206013400c40018012088c01a83410006000400a811d007a00cc0068890807b00243738111012100d6175828305dd) (q (ReplayFast.packedGroup 2 0x1c44000c0130016071c000800d126a017c002800f00aa014411f835d000d0036000800f054100060e3800b0002009c00d80510022001449a823f06ba0154093800d010d004600581270002071c013801b00a201040b38935047e05bc00e835d02360902000c01500be0154093800b00220004050401180aa) (ReplayFast.packedGroup 0 0x1800100be0154002400180be00240288055000608fc0008154800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13706 : (runProg 6 (evenMask 217) (s13706,get4 s13706 0) p13706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h8 h22 h36 h44 h72 h76 h88 h90 h92 h96 h100 h102 h104 h110 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u90 Z1421 90) 92) 96)
  have u84 := (R u96 (R u92 (R u90 Z1431 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1433 90) 92) 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s13706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7155 u104 104),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1814 u100 100),Z3216,(R Z5506 u124 124)⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R Z7521 u88 88),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,Z2165,Z3632,(R Z6227 u118 118)⟩,⟨(R (R u79 Z757 79) u95 95),(R u113 Z2526 113),(R Z4254 u22 22),(R Z6747 u4 4)⟩,⟨(R u8 Z1201 8),(R u63 Z2824 63),(R (R (R Z5195 u22 22) u84 84) u91 91),(R (R Z6863 u4 4) u104 104)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z7213 u88 88) u118 118),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1923,(R u127 (R Z3263 u95 95) 127),(R Z5837 u124 124)⟩,⟨⟨Z455,(R Z7581 u104 104),Z455,Z455⟩,Z2240,Z3716,Z6559⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2548 49),Z4678,(R Z6776 u4 4)⟩,⟨(R u90 Z1331 90),Z2878,(R Z5255 u84 84),(R Z6894 u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7276 u104 104) u118 118),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z2028 u104 104),Z3378,(R Z5963 u4 4)⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R Z7717 u104 104),(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,Z2358,Z3817,(R Z6655 u44 44)⟩,⟨(R (R Z967 u84 84) u91 91),(R u113 Z2633 113),(R (R Z4964 u76 76) u124 124),(R (R (R Z6804 u4 4) u88 88) u118 118)⟩,⟨(R u96 Z1528 96),Z2965,(R Z5315 u22 22),(R Z7031 u110 110)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7381 u104 104) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,Z2121,Z3493,Z6091⟩,⟨⟨Z708,(R (R Z7827 u104 104) u110 110),Z708,Z708⟩,Z2454,Z3880,(R Z6720 u4 4)⟩,⟨(R (R Z1124 u88 88) u118 118),(R u49 Z2706 49),(R Z5070 u84 84),(R Z6836 u4 4)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z3094 u28 28) u44 44),(R Z5400 u22 22),(R (R Z7088 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z7171,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u36 Z1824 36),(R (R Z3228 u110 110) u118 118),Z5820⟩,⟨⟨(R u79 Z343 79),(R (R Z7546 u88 88) u104 104),(R u79 Z343 79),(R u79 Z343 79)⟩,Z2176,Z3641,(R (R Z6383 u44 44) u88 88)⟩,⟨(R u15 Z762 15),(R u113 Z2530 113),(R Z4298 u22 22),(R Z6754 u4 4)⟩,⟨(R u90 Z1268 90),(R u127 Z2840 127),(R (R Z5202 u22 22) u84 84),(R (R (R Z6867 u4 4) u104 104) u118 118)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7240,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),(R u63 Z3269 63),(R Z5850 u124 124)⟩,⟨⟨Z472,(R (R Z7614 u104 104) u110 110),Z472,Z472⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3756,Z6579⟩,⟨(R (R Z885 u22 22) u26 26),(R u113 Z2569 113),(R (R (R Z4921 u22 22) u76 76) u84 84),(R (R Z6786 u4 4) u104 104)⟩,⟨Z1447,(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z5294 u84 84),Z6906⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7296,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u36 Z2047 36),Z3432,(R Z5999 u4 4)⟩,⟨⟨(R u79 Z647 79),(R Z7755 u110 110),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2367,Z3845,Z6671⟩,⟨Z983,(R u36 Z2655 36),(R Z5032 u76 76),(R (R Z6811 u4 4) u104 104)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z2989 u26 26),(R Z5323 u22 22),Z7057⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7403 u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,Z2135,Z3521,Z6147⟩,⟨⟨(R Z723 u110 110),(R (R Z7832 u104 104) u118 118),(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z2479 u44 44),Z3885,(R (R Z6729 u4 4) u118 118)⟩,⟨Z1129,(R u113 Z2739 113),(R (R Z5075 u22 22) u91 91),(R (R Z6841 u4 4) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u127 Z3154 127),(R (R Z5406 u22 22) u124 124),Z7099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7186 u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1893 u38 38),(R u63 Z3242 63),(R Z5826 u124 124)⟩,⟨⟨(R u8 Z369 8),(R (R (R Z7557 u44 44) u88 88) u110 110),(R u8 Z369 8),(R u8 Z369 8)⟩,(R Z2185 u110 110),Z3668,Z6521⟩,⟨(R u96 (R u79 Z787 79) 96),(R u113 Z2540 113),(R Z4310 u22 22),(R Z6761 u4 4)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R u127 Z2850 127),(R (R Z5207 u22 22) u84 84),(R (R Z6875 u4 4) u44 44)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7246 u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1978,(R u127 Z3293 127),Z5857⟩,⟨⟨(R u90 Z504 90),(R Z7695 u118 118),(R u90 Z504 90),(R u90 Z504 90)⟩,Z2338,Z3761,(R Z6595 u118 118)⟩,⟨(R (R Z889 u22 22) u26 26),(R u113 Z2576 113),(R (R Z4937 u22 22) u76 76),(R (R Z6795 u4 4) u88 88)⟩,⟨Z1470,(R u49 Z2920 49),(R (R Z5305 u84 84) u124 124),Z6989⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z7343,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,Z2083,Z3452,(R (R Z6012 u4 4) u44 44)⟩,⟨⟨Z688,(R Z7768 u118 118),Z688,Z688⟩,(R u63 (R u15 Z2411 15) 63),Z3858,(R Z6687 u44 44)⟩,⟨Z1051,(R u36 Z2666 36),(R Z5039 u76 76),(R Z6815 u4 4)⟩,⟨(R u96 Z1542 96),(R u90 Z3009 90),(R (R Z5346 u22 22) u91 91),Z7069⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z7441,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,Z2144,Z3575,(R Z6163 u118 118)⟩,⟨(R u15 Z737 15),(R u49 Z2510 49),(R (R Z4189 u22 22) u84 84),(R Z6737 u4 4)⟩,⟨Z1168,(R Z2775 u22 22),(R Z5170 u124 124),(R Z6845 u4 4)⟩,⟨(R u102 Z1755 102),Z3182,(R Z5416 u22 22),Z7125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7204 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u102 Z1899 102),(R u127 Z3250 127),(R Z5833 u124 124)⟩,⟨⟨(R u1 Z415 1),(R (R Z7563 u88 88) u110 110),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2219,Z3697,Z6539⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2544 49),Z4638,(R Z6769 u4 4)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z2871,(R Z5221 u84 84),(R Z6882 u4 4)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7265 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z2022,(R u127 (R u96 Z3300 96) 127),(R Z5866 u124 124)⟩,⟨⟨(R u79 Z551 79),(R (R Z7713 u44 44) u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2345 u110 110),Z3773,(R Z6615 u110 110)⟩,⟨Z926,(R u113 Z2622 113),(R (R (R Z4950 u22 22) u76 76) u124 124),(R (R Z6800 u4 4) u88 88)⟩,⟨(R Z1496 u95 95),(R u113 Z2943 113),(R (R Z5310 u84 84) u124 124),(R (R Z7018 u104 104) u110 110)⟩⟩,⟨⟨⟨Z194,Z7352,Z194,Z194⟩,Z2109,Z3463,(R Z6027 u4 4)⟩,⟨⟨Z693,(R Z7802 u104 104),Z693,Z693⟩,(R u127 (R u79 Z2437 79) 127),Z3866,Z6707⟩,⟨Z1074,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R Z5057 u22 22) u84 84),(R Z6830 u4 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z3025 63),(R (R Z5361 u22 22) u124 124),(R Z7078 u110 110)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z7515 u88 88) u104 104),(R Z294 u72 72),(R Z294 u72 72)⟩,Z2154,Z3591,Z6211⟩,⟨(R u79 Z744 79),(R u49 Z2518 49),(R Z4241 u84 84),(R Z6742 u4 4)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z2779 u22 22) u38 38),Z5187,(R (R Z6851 u4 4) u44 44)⟩,⟨Z1808,Z3197,Z5485,(R Z7145 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7156 u104 104) u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1815 u100 100),(R (R Z3224 u110 110) u118 118),(R Z5508 u124 124)⟩,⟨⟨(R u15 Z320 15),(R (R Z7535 u88 88) u110 110),(R u15 Z320 15),(R u15 Z320 15)⟩,Z2166,Z3635,Z6231⟩,⟨Z758,(R u113 Z2527 113),(R Z4256 u22 22),(R Z6748 u4 4)⟩,⟨Z1235,(R u63 Z2826 63),(R (R Z5196 u22 22) u84 84),(R (R (R Z6864 u4 4) u44 44) u104 104)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7214 u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u102 Z1957 102),(R u63 Z3265 63),Z5839⟩,⟨⟨Z459,Z7585,Z459,Z459⟩,Z2241,Z3745,(R Z6563 u118 118)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2549 49),Z4680,(R (R Z6777 u4 4) u118 118)⟩,⟨(R u90 Z1339 90),(R (R Z2906 u104 104) u118 118),(R (R Z5256 u84 84) u124 124),Z6895⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7277 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u36 (R u8 Z2037 8) 36),Z3395,(R (R Z5973 u4 4) u88 88)⟩,⟨⟨Z618,(R Z7727 u110 110),Z618,Z618⟩,Z2360,Z3823,(R Z6659 u110 110)⟩,⟨Z971,(R u113 Z2635 113),(R Z5029 u76 76),(R (R Z6805 u4 4) u88 88)⟩,⟨(R u90 Z1531 90),Z2977,(R Z5319 u22 22),(R Z7046 u104 104)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7382 u104 104),(R u65 Z225 65),(R u65 Z225 65)⟩,Z2130,Z3495,(R Z6095 u118 118)⟩,⟨⟨Z711,(R (R (R Z7828 u104 104) u110 110) u118 118),Z711,Z711⟩,(R Z2476 u44 44),Z3881,(R (R Z6724 u4 4) u104 104)⟩,⟨(R (R Z1125 u88 88) u118 118),(R u49 Z2707 49),(R (R Z5071 u84 84) u124 124),(R (R Z6837 u4 4) u118 118)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z3096 u28 28) u44 44),(R (R Z5401 u22 22) u124 124),(R (R Z7090 u44 44) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7177,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u36 Z1830 36),(R (R Z3229 u110 110) u118 118),(R Z5821 u124 124)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u79 Z344 79),(R u79 Z344 79)⟩,Z2177,Z3661,(R Z6399 u88 88)⟩,⟨(R u15 (R u8 Z763 8) 15),(R u113 Z2531 113),(R (R Z4306 u22 22) u124 124),(R Z6755 u4 4)⟩,⟨(R Z1287 u91 91),(R u127 Z2841 127),(R (R Z5204 u22 22) u84 84),(R (R Z6868 u4 4) u104 104)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7241 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),(R u63 Z3270 63),Z5851⟩,⟨⟨(R Z483 u26 26),(R Z7627 u110 110),(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3758,(R Z6583 u44 44)⟩,⟨(R (R Z886 u22 22) u26 26),(R u113 Z2570 113),(R (R Z4922 u76 76) u84 84),(R (R Z6789 u4 4) u110 110)⟩,⟨Z1452,(R (R Z2910 u88 88) u104 104),(R Z5295 u84 84),(R Z6910 u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7309 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u36 (R u8 Z2048 8) 36),Z3434,(R (R Z6003 u4 4) u104 104)⟩,⟨⟨(R u79 Z648 79),(R Z7763 u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2369 u38 38),Z3847,(R (R Z6675 u44 44) u110 110)⟩,⟨Z1023,(R u36 Z2657 36),(R (R Z5034 u76 76) u124 124),(R Z6812 u4 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z2990 u26 26),(R Z5324 u22 22),(R Z7066 u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7406 u44 44) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,Z2136,Z3553,(R Z6151 u44 44)⟩,⟨⟨(R u15 Z730 15),(R (R Z7849 u110 110) u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,(R (R Z2502 u104 104) u110 110),(R (R Z4058 u22 22) u76 76),(R Z6730 u4 4)⟩,⟨Z1130,(R u113 Z2745 113),(R Z5084 u22 22),(R Z6842 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u127 Z3162 127),(R (R Z5410 u22 22) u124 124),(R Z7100 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7187,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1894 u38 38),(R u63 Z3247 63),(R Z5830 u124 124)⟩,⟨⟨(R u8 (R Z375 u4 4) 8),(R (R Z7560 u44 44) u88 88),(R u8 (R Z375 u4 4) 8),(R u8 (R Z375 u4 4) 8)⟩,(R Z2211 u44 44),Z3670,Z6523⟩,⟨(R u79 Z788 79),Z2541,(R Z4311 u22 22),(R (R Z6762 u4 4) u118 118)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R u127 Z2852 127),(R (R Z5209 u84 84) u91 91),(R (R (R Z6879 u4 4) u110 110) u118 118)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7247,(R u65 Z63 65),(R u65 Z63 65)⟩,Z2001,(R u127 (R u96 Z3294 96) 127),Z5859⟩,⟨⟨(R Z507 u76 76),(R Z7705 u104 104),(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z2342 u110 110),Z3763,Z6599⟩,⟨(R u90 Z910 90),(R u113 Z2577 113),(R (R (R Z4939 u22 22) u76 76) u91 91),(R (R Z6796 u4 4) u88 88)⟩,⟨Z1471,(R u49 Z2921 49),(R Z5307 u84 84),(R Z6994 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z7345,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z2104,Z3454,(R (R Z6015 u4 4) u110 110)⟩,⟨⟨Z689,(R (R Z7799 u104 104) u110 110),Z689,Z689⟩,(R u63 (R u15 Z2417 15) 63),Z3860,(R Z6691 u110 110)⟩,⟨Z1070,(R u36 Z2667 36),(R Z5042 u76 76),(R (R Z6816 u4 4) u118 118)⟩,⟨(R u90 Z1543 90),(R u90 Z3010 90),(R (R Z5349 u22 22) u91 91),Z7072⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z7461 u104 104),(R u102 Z282 102),(R u102 Z282 102)⟩,Z2145,Z3578,Z6167⟩,⟨(R u15 Z741 15),(R u49 Z2511 49),(R (R Z4190 u22 22) u84 84),(R Z6738 u4 4)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z2776 u22 22) u38 38),Z5175,(R (R Z6846 u4 4) u118 118)⟩,⟨(R u102 Z1757 102),Z3194,(R Z5439 u91 91),Z7129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7208 u88 88) u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u102 Z1900 102),(R u127 Z3254 127),Z5834⟩,⟨⟨(R u1 Z426 1),(R (R Z7564 u88 88) u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2236,Z3701,Z6547⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2545 49),(R Z4642 u124 124),(R Z6770 u4 4)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2872,(R (R Z5243 u84 84) u91 91),(R (R Z6883 u4 4) u118 118)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7272 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z2024 u104 104),Z3317,Z5867⟩,⟨⟨(R u79 Z556 79),(R (R Z7714 u104 104) u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2347,Z3810,Z6619⟩,⟨(R (R Z964 u84 84) u91 91),(R u113 Z2623 113),(R (R Z4953 u76 76) u91 91),(R (R (R Z6801 u4 4) u44 44) u88 88)⟩,⟨(R Z1497 u95 95),(R u113 Z2946 113),(R Z5311 u84 84),(R Z7019 u104 104)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7360 u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2110,Z3465,Z6063⟩,⟨⟨Z694,(R Z7812 u110 110),Z694,Z694⟩,(R u127 (R u79 Z2443 79) 127),Z3874,(R Z6711 u118 118)⟩,⟨Z1075,(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z5058 u84 84),(R Z6831 u4 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u63 Z3036 63),(R Z5393 u22 22),Z7079⟩⟩,⟨⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z7518 u88 88) u110 110),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,Z2155,Z3596,(R Z6215 u44 44)⟩,⟨(R u79 Z747 79),(R u49 Z2519 49),(R Z4243 u84 84),(R (R Z6744 u4 4) u110 110)⟩,⟨(R Z1181 u95 95),Z2806,(R Z5190 u124 124),(R Z6853 u4 4)⟩,⟨Z1809,Z3200,Z5503,(R Z7148 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7167 u110 110),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u36 Z1819 36),(R Z3225 u118 118),(R Z5635 u91 91)⟩,⟨⟨(R u79 Z340 79),(R Z7538 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,Z2170,Z3637,(R Z6331 u44 44)⟩,⟨(R u15 Z759 15),(R u113 Z2528 113),(R (R Z4262 u22 22) u91 91),(R (R Z6750 u4 4) u88 88)⟩,⟨(R Z1259 u26 26),(R u127 Z2834 127),(R (R Z5200 u22 22) u84 84),(R (R (R Z6865 u4 4) u104 104) u110 110)⟩⟩,⟨⟨⟨Z35,(R Z7220 u104 104),Z35,Z35⟩,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R u63 Z3266 63),(R Z5845 u124 124)⟩,⟨⟨Z460,(R Z7593 u110 110),Z460,Z460⟩,Z2269,Z3746,Z6567⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2550 49),Z4710,(R (R Z6779 u4 4) u88 88)⟩,⟨(R Z1364 u28 28),(R (R Z2907 u88 88) u118 118),(R Z5288 u84 84),(R Z6896 u44 44)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7290 u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u8 Z2039 8),Z3418,(R Z5991 u4 4)⟩,⟨⟨(R u15 Z621 15),(R Z7730 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2361,Z3830,Z6663⟩,⟨Z974,(R u113 Z2636 113),(R Z5030 u76 76),(R Z6807 u4 4)⟩,⟨(R u90 Z1532 90),(R Z2987 u26 26),(R Z5320 u22 22),Z7052⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7397 u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,Z2133,Z3496,Z6099⟩,⟨⟨Z714,(R (R Z7829 u104 104) u110 110),Z714,Z714⟩,(R Z2477 u44 44),Z3882,(R (R Z6727 u4 4) u110 110)⟩,⟨(R (R Z1126 u88 88) u118 118),(R u49 Z2719 49),(R Z5072 u84 84),(R Z6838 u4 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u63 Z3128 63),(R Z5402 u22 22),Z7097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7178,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1871,(R u63 Z3235 63),Z5824⟩,⟨⟨(R u79 Z346 79),(R (R Z7549 u88 88) u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,Z2178,Z3665,(R Z6431 u44 44)⟩,⟨(R u15 Z765 15),(R u113 Z2532 113),(R (R Z4308 u22 22) u124 124),(R (R Z6757 u4 4) u104 104)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R u127 Z2846 127),(R (R Z5205 u22 22) u84 84),(R Z6871 u4 4)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7244 u110 110),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R u63 Z3272 63),Z5853⟩,⟨⟨(R Z484 u26 26),(R Z7630 u118 118),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2295,Z3759,(R Z6587 u110 110)⟩,⟨(R Z887 u22 22),(R u113 Z2571 113),(R (R Z4934 u76 76) u84 84),(R Z6790 u4 4)⟩,⟨Z1456,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z5296 u84 84) u124 124),(R Z6932 u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7313 u88 88) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u36 (R u8 Z2049 8) 36),Z3437,(R Z6007 u4 4)⟩,⟨⟨(R u79 Z657 79),(R Z7766 u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z2370 u38 38),Z3848,(R Z6679 u44 44)⟩,⟨(R Z1046 u22 22),(R u36 Z2659 36),(R Z5035 u76 76),(R (R Z6813 u4 4) u44 44)⟩,⟨(R u96 Z1540 96),(R Z2991 u26 26),(R (R Z5325 u22 22) u124 124),Z7067⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7407 u88 88) u110 110),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2142,Z3557,(R Z6155 u110 110)⟩,⟨⟨(R u15 Z734 15),(R Z7850 u110 110),(R u15 Z734 15),(R u15 Z734 15)⟩,(R (R Z2504 u104 104) u110 110),(R Z4090 u76 76),(R (R Z6734 u4 4) u88 88)⟩,⟨Z1145,Z2755,(R Z5085 u22 22),(R (R Z6843 u4 4) u44 44)⟩,⟨Z1712,(R u127 Z3164 127),(R Z5412 u22 22),(R Z7103 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7191,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1896 u38 38),(R u127 Z3248 127),Z5831⟩,⟨⟨(R u8 (R Z378 u4 4) 8),(R (R Z7561 u88 88) u110 110),(R u8 (R Z378 u4 4) 8),(R u8 (R Z378 u4 4) 8)⟩,(R Z2214 u44 44),Z3680,(R Z6527 u118 118)⟩,⟨(R u96 (R u79 Z794 79) 96),(R u49 Z2542 49),Z4634,(R Z6763 u4 4)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2855,(R Z5218 u84 84),(R (R Z6880 u4 4) u110 110)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7255 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,Z2003,(R u127 Z3298 127),Z5863⟩,⟨⟨(R u15 Z518 15),Z7709,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z2343 u110 110),Z3764,Z6607⟩,⟨(R Z913 u84 84),(R Z2593 u118 118),(R (R Z4948 u22 22) u76 76),(R (R Z6797 u4 4) u88 88)⟩,⟨Z1491,(R u49 Z2932 49),(R (R Z5308 u84 84) u124 124),(R Z7016 u104 104)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z7346 u104 104),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,Z2105,Z3458,(R Z6019 u4 4)⟩,⟨⟨Z690,(R Z7800 u104 104),Z690,Z690⟩,(R u63 (R u15 Z2420 15) 63),Z3861,(R (R Z6695 u110 110) u118 118)⟩,⟨Z1071,(R (R Z2694 u100 100) u124 124),(R Z5047 u76 76),(R Z6817 u4 4)⟩,⟨(R u90 Z1544 90),(R Z3012 u124 124),(R (R (R Z5350 u22 22) u91 91) u124 124),Z7074⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z7472 u104 104) u118 118),(R u102 Z292 102),(R u102 Z292 102)⟩,Z2146,Z3579,Z6195⟩,⟨(R u79 Z742 79),(R u49 Z2512 49),(R (R Z4191 u22 22) u84 84),(R Z6739 u4 4)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z2777 u22 22) u38 38),Z5179,(R Z6847 u4 4)⟩,⟨(R Z1762 u100 100),Z3195,(R Z5440 u91 91),(R Z7130 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7210 u44 44) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u102 Z1901 102),(R u127 Z3257 127),(R Z5835 u124 124)⟩,⟨⟨(R u65 Z441 65),(R Z7565 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2237,Z3703,(R Z6551 u44 44)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2546 49),Z4658,(R (R Z6772 u4 4) u104 104)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z2874,(R (R Z5244 u84 84) u91 91),(R Z6887 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7274 u104 104) u110 110),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z2025 u104 104),Z3324,Z5870⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z7715 u104 104),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z2351,Z3813,(R Z6623 u118 118)⟩,⟨(R (R Z965 u84 84) u91 91),(R u113 Z2624 113),(R Z4962 u76 76),(R (R (R Z6802 u4 4) u88 88) u110 110)⟩,⟨Z1510,(R u113 Z2947 113),(R (R Z5312 u84 84) u124 124),(R (R Z7020 u104 104) u118 118)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7361,(R u1 Z201 1),(R u1 Z201 1)⟩,Z2112,Z3488,Z6067⟩,⟨⟨Z695,(R Z7820 u104 104),Z695,Z695⟩,(R u127 (R u79 Z2446 79) 127),Z3875,(R Z6713 u4 4)⟩,⟨Z1108,(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z5066 u84 84),(R (R Z6832 u4 4) u104 104)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u127 Z3056 127),(R Z5394 u22 22),(R Z7082 u88 88)⟩⟩,⟨⟨⟨(R u15 (R u8 Z305 8) 15),(R Z7519 u88 88),(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,Z2156,Z3613,(R Z6219 u110 110)⟩,⟨(R u79 Z748 79),(R u49 Z2524 49),(R (R Z4245 u84 84) u124 124),(R Z6745 u4 4)⟩,⟨(R u8 Z1188 8),(R u63 Z2811 63),Z5191,(R Z6855 u4 4)⟩,⟨(R Z1812 u100 100),Z3201,(R Z5504 u124 124),(R Z7152 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7170 u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u36 Z1821 36),(R (R Z3227 u110 110) u118 118),Z5694⟩,⟨⟨(R u79 Z341 79),(R Z7543 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,Z2171,Z3639,(R Z6363 u88 88)⟩,⟨(R u15 (R u8 Z760 8) 15),(R u113 Z2529 113),(R Z4266 u22 22),(R Z6753 u4 4)⟩,⟨(R Z1260 u26 26),(R u127 Z2837 127),(R (R Z5201 u22 22) u84 84),(R (R Z6866 u4 4) u104 104)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7238,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u102 Z1972 102) u104 104) u110 110),(R u63 Z3267 63),Z5847⟩,⟨⟨Z470,(R Z7608 u110 110),Z470,Z470⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3747,Z6571⟩,⟨Z864,(R u49 Z2551 49),(R (R Z4905 u22 22) u76 76),(R Z6783 u4 4)⟩,⟨(R Z1366 u28 28),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z5290 u84 84) u124 124),(R Z6897 u110 110)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7292 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u8 Z2040 8),Z3420,(R Z5995 u4 4)⟩,⟨⟨(R u15 Z622 15),Z7731,(R u15 Z622 15),(R u15 Z622 15)⟩,Z2364,Z3842,(R Z6667 u118 118)⟩,⟨Z977,Z2647,(R Z5031 u76 76),(R Z6808 u4 4)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R Z2988 u26 26),(R Z5321 u22 22),Z7055⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7400 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z2134,Z3517,Z6131⟩,⟨⟨(R Z722 u110 110),(R Z7831 u104 104),(R Z722 u110 110),(R Z722 u110 110)⟩,Z2478,Z3883,(R Z6728 u4 4)⟩,⟨(R (R Z1128 u88 88) u118 118),(R u113 Z2738 113),(R Z5073 u22 22),(R Z6839 u4 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u127 Z3153 127),(R Z5405 u22 22),Z7098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7181 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1892 u38 38),(R u63 Z3239 63),Z5825⟩,⟨⟨(R u8 Z356 8),(R (R Z7551 u88 88) u104 104),(R u8 Z356 8),(R u8 Z356 8)⟩,Z2182,Z3666,Z6495⟩,⟨(R u15 (R u8 Z767 8) 15),(R u113 Z2533 113),(R Z4309 u22 22),(R (R Z6759 u4 4) u44 44)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R u127 Z2849 127),(R (R (R Z5206 u22 22) u84 84) u124 124),(R Z6873 u4 4)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7245,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1977,(R u127 Z3292 127),(R Z5855 u124 124)⟩,⟨⟨(R u90 Z491 90),Z7694,(R u90 Z491 90),(R u90 Z491 90)⟩,Z2300,Z3760,Z6591⟩,⟨(R Z888 u26 26),(R u113 Z2575 113),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R Z6791 u4 4) u118 118)⟩,⟨Z1464,Z2912,(R Z5297 u84 84),(R Z6985 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z7330 u118 118),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R u8 Z2050 8),Z3451,(R (R Z6011 u4 4) u44 44)⟩,⟨⟨(R u79 Z660 79),Z7767,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2401,Z3854,(R (R Z6683 u44 44) u118 118)⟩,⟨(R Z1048 u22 22),(R u36 Z2664 36),(R Z5037 u76 76),(R (R Z6814 u4 4) u110 110)⟩,⟨(R u96 Z1541 96),(R u90 Z3001 90),(R Z5326 u22 22),(R Z7068 u88 88)⟩⟩,⟨⟨⟨Z247,(R Z7408 u88 88),Z247,Z247⟩,Z2143,Z3572,Z6159⟩,⟨⟨(R u15 Z735 15),(R Z7852 u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2505 u104 104),(R Z4126 u22 22),(R Z6735 u4 4)⟩,⟨Z1167,(R Z2774 u38 38),(R (R Z5086 u22 22) u124 124),(R (R Z6844 u4 4) u110 110)⟩,⟨(R Z1737 u38 38),(R u127 Z3166 127),(R (R Z5415 u22 22) u124 124),(R Z7121 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7195 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1897,(R u127 Z3249 127),Z5832⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7562 u88 88) u110 110) u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2217,Z3684,Z6535⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2543 49),Z4636,(R (R Z6765 u4 4) u88 88)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2859,(R (R Z5220 u84 84) u124 124),(R (R Z6881 u4 4) u118 118)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7256,(R u65 Z65 65),(R u65 Z65 65)⟩,Z2015,(R u127 (R u96 Z3299 96) 127),(R Z5864 u124 124)⟩,⟨⟨(R u15 Z519 15),(R Z7712 u104 104),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z2344 u110 110),Z3765,(R Z6611 u44 44)⟩,⟨Z922,(R u113 Z2621 113),(R (R Z4949 u22 22) u76 76),(R (R (R Z6799 u4 4) u88 88) u104 104)⟩,⟨(R Z1495 u95 95),(R u113 Z2940 113),(R Z5309 u84 84),(R (R Z7017 u44 44) u104 104)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z7350,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,Z2108,Z3460,(R (R Z6023 u4 4) u118 118)⟩,⟨⟨Z691,(R (R Z7801 u104 104) u118 118),Z691,Z691⟩,(R u63 (R u15 Z2421 15) 63),Z3863,(R Z6703 u118 118)⟩,⟨Z1072,(R (R Z2696 u84 84) u100 100),(R Z5048 u76 76),(R Z6829 u4 4)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u63 Z3024 63),(R Z5360 u22 22),(R Z7075 u104 104)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z7494 u88 88) u104 104),(R u102 Z293 102),(R u102 Z293 102)⟩,Z2153,Z3589,Z6199⟩,⟨(R u79 Z743 79),(R u49 Z2514 49),(R (R Z4192 u22 22) u84 84),(R (R Z6741 u4 4) u104 104)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z2778 u22 22) u38 38),Z5184,(R (R Z6849 u4 4) u104 104)⟩,⟨(R u36 Z1770 36),Z3196,(R (R Z5441 u91 91) u124 124),Z7134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7212 u88 88),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u102 Z1905 102),(R u127 Z3260 127),Z5836⟩,⟨⟨(R u65 Z452 65),(R (R Z7566 u88 88) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2238,Z3706,(R Z6555 u110 110)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u49 Z2547 49),Z4660,(R (R Z6774 u4 4) u44 44)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z2875,(R (R (R Z5245 u84 84) u91 91) u124 124),Z6891⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7275 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z2027 u104 104),Z3326,(R Z5959 u4 4)⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R (R Z7716 u104 104) u118 118),(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,Z2352,Z3814,Z6627⟩,⟨(R Z966 u84 84),(R u113 Z2632 113),(R Z4963 u76 76),(R (R Z6803 u4 4) u88 88)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R u113 Z2958 113),(R (R Z5314 u22 22) u91 91),(R Z7021 u104 104)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7380 u104 104),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2115,Z3491,(R Z6083 u44 44)⟩,⟨⟨Z702,(R (R Z7821 u104 104) u118 118),Z702,Z702⟩,(R u127 (R u79 Z2447 79) 127),Z3879,(R (R Z6717 u4 4) u88 88)⟩,⟨Z1110,Z2700,(R Z5069 u84 84),(R (R Z6835 u4 4) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u127 Z3061 127),(R (R Z5395 u22 22) u124 124),(R Z7087 u88 88)⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z7520 u88 88) u118 118),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,Z2164,Z3620,Z6223⟩,⟨(R u79 Z751 79),(R u113 Z2525 113),(R (R Z4247 u84 84) u124 124),(R (R Z6746 u4 4) u118 118)⟩,⟨(R u8 Z1192 8),(R u63 Z2814 63),(R (R Z5193 u22 22) u84 84),(R Z6860 u4 4)⟩,⟨(R Z1813 u100 100),Z3210,Z5505,(R (R Z7154 u104 104) u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13706 ok13706)
