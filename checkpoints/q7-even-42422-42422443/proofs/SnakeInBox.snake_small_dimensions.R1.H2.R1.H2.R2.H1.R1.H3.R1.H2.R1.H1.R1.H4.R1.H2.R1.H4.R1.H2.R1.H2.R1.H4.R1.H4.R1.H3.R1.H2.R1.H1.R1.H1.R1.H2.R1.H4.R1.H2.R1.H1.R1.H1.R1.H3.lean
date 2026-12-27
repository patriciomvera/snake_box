import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s19280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080959575597105176) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 14966128676) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1098969576328986662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535)) (node (node (lf 10537279629) (lf 116559910174766) (lf 10537279629) (lf 10537279629)) (node (lf 32439015923739) (lf 107759119622212) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 101162049732664) (lf 942183) (lf 942183)) (lf 3506497)) (node (node (lf 3825410069) (lf 7896161332227578953792) (lf 3825410069) (lf 3825410069)) (node (lf 127008023109831) (lf 990866690986868744) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 3506557)) (node (node (lf 4362346513) (lf 122604942131212) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 1098969576328445988) (lf 1728595) (lf 1728595)) (lf 16712130791) (lf 927847087293972544))) (node (node (node (lf 7158066364012550996100) (lf 954868679756480536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622097) (lf 1004418176765280294) (lf 35737416622097) (lf 35737416622097)) (node (lf 104576584825608357357895706) (lf 882806686598234160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050873)) (node (node (lf 1187857) (lf 1135002771931267118) (lf 1187857) (lf 1187857)) (node (lf 139101174472891) (lf 1099000917913403462) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 107759119499332) (lf 1876069) (lf 1876069)) (lf 3539279)) (node (node (lf 1286173) (lf 1080977167783559246) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212802) (lf 846753701128798220) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129722695761) (lf 1080953530431176720)) (node (node (lf 100617059360903) (lf 1099000914021089292) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056162730178) (lf 990889780730806308) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140754200477940) (lf 1080981569252753494))) (node (node (node (lf 4765048839) (lf 1080981565829988376) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 14965932080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 107759119401008) (lf 53332555816989) (lf 53332555816989)) (lf 3178773)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (node (lf 96716463925156082222497824) (lf 115455701016658) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 7047274535) (lf 3375457)) (node (node (lf 121506572181645) (lf 1117010363385905238) (lf 121506572181645) (lf 121506572181645)) (node (lf 7315529797) (lf 81369229459476) (lf 7315529797) (lf 7315529797)) (lf 7852679251) (lf 981874339434151964)) (node (node (lf 3825606693) (lf 81370840555540) (lf 3825606693) (lf 3825606693)) (node (lf 6241820693) (lf 111057654333476) (lf 6241820693) (lf 6241820693)) (lf 16846119099) (lf 783705506442493968))) (node (node (node (lf 10403029131) (lf 131951865233436) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 1004411580903374904) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510666338460) (lf 115455700910128) (lf 121510666338460) (lf 121510666338460)) (lf 3424553)) (node (node (lf 117108525670547) (lf 136353804124246) (lf 117108525670547) (lf 117108525670547)) (node (lf 1630403) (lf 828737101985251336) (lf 1630403) (lf 1630403)) (lf 15906726091) (lf 3457393)) (node (node (lf 1269911) (lf 1004393985495842824) (lf 1269911) (lf 1269911)) (node (lf 131405532684431) (lf 7748515297854340235284) (lf 131405532684431) (lf 131405532684431)) (lf 13724918087124272316500) (lf 1597536)) (node (node (lf 11745452171) (lf 107758515421220) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206549) (lf 91264834207782) (lf 134705007206549) (lf 134705007206549)) (lf 139104127525053) (lf 8855391997673941401616)))) (node (node (node (node (lf 286739) (lf 14227767320) (lf 286739) (lf 286739)) (node (lf 91277957943850287122137102) (lf 134153237332004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120967255) (lf 6936777505910978658346) (lf 8120967255) (lf 8120967255)) (lf 2023663)) (node (node (lf 3154255887) (lf 837765194645454894) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393259) (lf 1099000917779185732) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 1062950674377801784) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 6107144219) (lf 963875879816708160) (lf 6107144219) (lf 6107144219)) (node (lf 13289160840) (lf 828739301008506892) (lf 13289160840) (lf 13289160840)) (lf 7584210991) (lf 3473791)) (node (node (lf 12953329821) (lf 891789698409218060) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020455122562727954) (lf 103358119936036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247) (lf 1080969474624847936))) (node (node (node (lf 2483134469) (lf 1116998268757737496) (lf 2483134469) (lf 2483134469)) (node (lf 7583834161) (lf 1062972118746890278) (lf 7583834161) (lf 7583834161)) (node (lf 138003542139035) (lf 945857082320945200) (lf 138003542139035) (lf 138003542139035)) (lf 17249018049)) (node (node (lf 82209907429036952849055752) (lf 131953610063926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980123837) (lf 111057654505546) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 990902974870585418) (lf 7852630117) (lf 7852630117)) (lf 3162451)) (node (node (lf 85837127537679366701088780) (lf 963886874932985940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478159274122) (lf 8707745985290935238668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 111225898279995991999184976) (lf 105564055535640)) (node (node (lf 1035923583015338118) (lf 1004393986301149204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 101160438923300) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056315) (lf 1080983768276009050))) (node (node (node (lf 13355786375) (lf 1117012562409111576) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258007) (lf 6980100144) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 108857020432432) (lf 6510321749) (lf 6510321749)) (lf 3408153)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (node (lf 106115557171361) (lf 120953259155548) (lf 106115557171361) (lf 106115557171361)) (lf 16040911015) (lf 3490145)) (node (node (lf 8117288054694580748428) (lf 1080983764853325914) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315529741) (lf 1098959680723779604) (lf 7315529741) (lf 7315529741)) (lf 16846332147) (lf 11678277678)) (node (node (lf 7046897701) (lf 105014500835364) (lf 7046897701) (lf 7046897701)) (node (lf 64327672045637) (lf 134148203872292) (lf 64327672045637) (lf 64327672045637)) (lf 68727329366077) (lf 116557896908816))) (node (node (node (lf 13624369291) (lf 8855301932278463594524) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136281) (lf 1004411581171810364) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 134148204068912) (lf 794719) (lf 794719)) (lf 3359023)) (node (node (lf 116558232961156) (lf 16643981408) (lf 116558232961156) (lf 116558232961156)) (node (lf 11953940565910645915652) (lf 990866690986508296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846250187) (lf 3178869)) (node (node (lf 1237135) (lf 122604673957896) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 765703198936973348) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104664576213) (lf 16643981379)) (node (node (lf 12684976269) (lf 111063492804644) (lf 12684976269) (lf 12684976269)) (node (lf 1098999269653364884) (lf 1098969576328527910) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513899808129212) (lf 1080943082923098128)))) (node (node (node (node (lf 1204357) (lf 16107044888) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 122606686961702) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510256153) (lf 9002857878166480322602) (lf 6510256153) (lf 6510256153)) (lf 9445859000902036996286)) (node (node (lf 9731956871) (lf 927837187193028654) (lf 9731956871) (lf 9731956871)) (node (lf 9224227823600260169882) (lf 945864779774967878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 9002893916859104002108) (lf 1990887) (lf 1990887)) (lf 3162439)) (node (node (lf 12550643867) (lf 9298239982621621616704) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 828739301008605196) (lf 1663051) (lf 1663051)) (lf 16175194319) (lf 10939924496)) (node (node (lf 352291) (lf 122604942393356) (lf 352291) (lf 352291)) (node (lf 118211795902611) (lf 5369102372) (lf 118211795902611) (lf 118211795902611)) (lf 9150697582724241866934) (lf 113262784675918))) (node (node (node (lf 4630814725) (lf 1080977167783411736) (lf 4630814725) (lf 4630814725)) (node (lf 11289920815357025861650) (lf 122606955855914) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675210) (lf 1098979471933243440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847)) (node (node (lf 79724123619464) (lf 119859250413626) (lf 79724123619464) (lf 79724123619464)) (node (lf 532543) (lf 1099000918181838922) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1062970465587003472) (lf 7852564517) (lf 7852564517)) (lf 3178841)) (node (node (lf 103914386186389) (lf 1080980466318442580) (lf 103914386186389) (lf 103914386186389)) (node (lf 5436432397) (lf 76972793921548) (lf 5436432397) (lf 5436432397)) (lf 111225898279994892218925104) (lf 10939531288)) (node (node (lf 3825524773) (lf 891794096455729172) (lf 3825524773) (lf 3825524773)) (node (lf 7852433491) (lf 1098979471933243428) (lf 7852433491) (lf 7852433491)) (lf 8255135803) (lf 783705503086870544))) (node (node (node (lf 13356032135) (lf 1117024657037197336) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 134148203995184) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 990902974870536240) (lf 68725987057693) (lf 68725987057693)) (lf 3522845)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (node (lf 9445602264933595545760) (lf 129749620686943) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1108016365720617126) (lf 3195235)) (node (node (lf 778273) (lf 1135039055815114848) (lf 778273) (lf 778273)) (node (lf 7315628045) (lf 81369229557780) (lf 7315628045) (lf 7315628045)) (lf 16846315731) (lf 12886237248)) (node (node (lf 7046832137) (lf 12818186276) (lf 7046832137) (lf 7046832137)) (node (lf 121510330785989) (lf 129749620686884) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672121417788) (lf 138548129792016))) (node (node (node (lf 1140957189) (lf 8043744272225569259548) (lf 1140957189) (lf 1140957189)) (node (lf 8120639513) (lf 891820484734795844) (lf 8120639513) (lf 8120639513)) (node (lf 1827035) (lf 8117414170323392626744) (lf 1827035) (lf 1827035)) (lf 3227955)) (node (node (lf 5838675991) (lf 138555109113976) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 747672310303211528) (lf 1630279) (lf 1630279)) (lf 68727060930667) (lf 3252619)) (node (node (lf 8191210140627507527822) (lf 74773770788872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192783) (lf 846767993437601828) (lf 62128917192783) (lf 62128917192783)) (lf 139104664461525) (lf 954863187500105782)) (node (node (lf 12617859212) (lf 14965932068) (lf 12617859212) (lf 12617859212)) (node (lf 5839151175) (lf 828753596270444582) (lf 5839151175) (lf 5839151175)) (lf 1007711) (lf 837755296490422296)))) (node (node (node (node (lf 1335431) (lf 864793387331960856) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 1004410480183771174) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549291054145634328) (lf 97861903990832) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8658067521)) (node (node (lf 13892706443) (lf 9150548926545760272430) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 108858631249990) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1098981670956892220) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 12550627467) (lf 8855401038958056620110) (lf 12550627467) (lf 12550627467)) (node (lf 129207314800843) (lf 76971183046668) (lf 129207314800843) (lf 129207314800843)) (lf 16040911055) (lf 954852740864573456)) (node (node (lf 1466531) (lf 76972794044428) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 129749620228132) (lf 133605361377491) (lf 133605361377491)) (lf 8121032761) (lf 116559172075604))) (node (node (node (lf 10000375941) (lf 116554675683352) (lf 10000375941) (lf 10000375941)) (node (lf 837769598262853778) (lf 122608834625584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 1098981670956531760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408145)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 129757338239056) (lf 1564859) (lf 1564859)) (lf 16443547845) (lf 3391835)) (node (node (lf 88521223348365) (lf 981902372954128470) (lf 88521223348365) (lf 88521223348365)) (node (lf 7315628107) (lf 81367081975828) (lf 7315628107) (lf 7315628107)) (lf 17181843694) (lf 819744752848519196)) (node (node (lf 3288653833) (lf 122605479264276) (lf 3288653833) (lf 3288653833)) (node (lf 46734814781461) (lf 107757508788260) (lf 46734814781461) (lf 46734814781461)) (lf 16980598971) (lf 79171279847440))) (node (node (node (lf 79174032212100) (lf 8855220867485170778140) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651826838) (lf 1004411580500721714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 120952453726256) (lf 121510733455517) (lf 121510733455517)) (lf 3227941)) (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 666607514057605128) (lf 581699) (lf 581699)) (lf 7315742763) (lf 3211625)) (node (node (lf 1319063) (lf 630578720997998600) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929432590) (lf 1098959680723877908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157) (lf 14362632278)) (node (node (lf 32438747488267) (lf 105015708942372) (lf 32438747488267) (lf 32438747488267)) (node (lf 117112149942421) (lf 828753594659766310) (lf 117112149942421) (lf 117112149942421)) (lf 141304224653501) (lf 7896134284241535614992))) (node (node (node (lf 9731940491) (lf 1080949679992864796) (lf 9731940491) (lf 9731940491)) (node (lf 136352328261814) (lf 122608700489796) (lf 136352328261814) (lf 136352328261814)) (node (lf 106390194929471084095471648) (lf 882806687403638840) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522875)) (node (node (lf 14429642887) (lf 8855401027962940342330) (lf 14429642887) (lf 14429642887)) (node (lf 15503843527) (lf 74772159791112) (lf 15503843527) (lf 15503843527)) (lf 16175177957) (lf 3219847)) (node (node (lf 4362346525) (lf 105012755988492) (lf 4362346525) (lf 4362346525)) (node (lf 6510223377) (lf 945847186716147748) (lf 6510223377) (lf 6510223377)) (lf 1135041812513980628) (lf 954865386523361338)) (node (node (lf 15839232140) (lf 120952655151140) (lf 15839232140) (lf 15839232140)) (node (lf 1108007568553951430) (lf 91266445082662) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105595) (lf 864786790262095896))))) (node (node (node (node (node (lf 155653) (lf 1116988373152940056) (lf 155653) (lf 155653)) (node (lf 61026049810471) (lf 129755190755364) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510272597) (lf 846770192460939306) (lf 6510272597) (lf 6510272597)) (lf 2056439)) (node (node (lf 10537246853) (lf 131953073193006) (lf 10537246853) (lf 10537246853)) (node (lf 67623924949035) (lf 122608700686404) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 1062950674377605176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881)) (node (node (lf 84626873552489231146975240) (lf 954868680561950784) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466157489704943750) (lf 74773770665992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584211051) (lf 3539325)) (node (node (lf 6509830161) (lf 801717705861644300) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222141603906) (lf 93465468026916) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16712130775) (lf 963875884313002048))) (node (node (node (lf 1089541) (lf 963875879145439256) (lf 1089541) (lf 1089541)) (node (lf 62126769446959) (lf 1004423674323501094) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510733439179) (lf 891813885987192880) (lf 121510733439179) (lf 121510733439179)) (lf 17249050865)) (node (node (lf 44531361882121) (lf 9150666020136072118318) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 122609103142986) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 1062957271447371844) (lf 7852597349) (lf 7852597349)) (lf 3178833)) (node (node (lf 33537050976269) (lf 1117005965339394126) (lf 33537050976269) (lf 33537050976269)) (node (lf 981897982089117834) (lf 7453367388276404027404) (lf 981897982089117834) (lf 981897982089117834)) (lf 62129722695729) (lf 1134996725959720976)) (node (node (lf 127005875364007) (lf 105013292859412) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043744303020015894674) (lf 97863514603556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 136905708437688) (lf 1117010366271782998))) (node (node (node (lf 9597689991) (lf 1117010363385823256) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 122609640030256) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1062957271447273520) (lf 8389369947) (lf 8389369947)) (lf 3277077)) (node (node (lf 10403094675) (lf 12885688384) (lf 10403094675) (lf 10403094675)) (node (lf 96718788228421268288241696) (lf 122609640210514) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7986798663) (lf 3408225)) (node (node (lf 121508719730837) (lf 1135024762163822678) (lf 121508719730837) (lf 121508719730837)) (node (lf 5436383245) (lf 945837291111481364) (lf 5436383245) (lf 5436383245)) (lf 7852679219) (lf 89620667432988)) (node (node (lf 3288637449) (lf 122605479460884) (lf 3288637449) (lf 3288637449)) (node (lf 7852433477) (lf 120952453726244) (lf 7852433477) (lf 7852433477)) (lf 9298289549712696230074) (lf 9150368766067990708240))) (node (node (node (lf 11476770955) (lf 136349911810076) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 945860937456959544) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 120953259130928) (lf 138553297944732) (lf 138553297944732)) (lf 3162411)) (node (node (lf 85771907383428) (lf 14630518874) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663171) (lf 846751500763168776) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3482023)) (node (node (lf 1269903) (lf 860288693024784392) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 9002893894868871446548) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 13724936101522781798484) (lf 16107462768)) (node (node (lf 15772016811) (lf 122608700391460) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 990883183661023270) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131228) (lf 963849491537641488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218744414351) (lf 134148203995172) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510272537) (lf 828755795293700138) (lf 6510272537) (lf 6510272537)) (lf 2023647)) (node (node (lf 5301739535) (lf 7600923345159537033262) (lf 5301739535) (lf 5301739535)) (node (lf 7010609527555859234970) (lf 909835982755938374) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 7453367414664683094076) (lf 1876163) (lf 1876163)) (lf 3260741)) (node (node (lf 6107389979) (lf 1080969471202164800) (lf 6107389979) (lf 6107389979)) (node (lf 13289160840) (lf 76972793561100) (lf 13289160840) (lf 13289160840)) (lf 7449731119) (lf 3506559)) (node (node (lf 12953329809) (lf 1004411577950584844) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020456222074355730) (lf 107756703318052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577781975) (lf 1135012670153392192))) (node (node (node (lf 4630618117) (lf 1135012667535654936) (lf 4630618117) (lf 4630618117)) (node (lf 7583703057) (lf 1099000915765919782) (lf 7583703057) (lf 7583703057)) (node (lf 138003407855819) (lf 990893079265738800) (lf 138003407855819) (lf 138003407855819)) (lf 17248952513)) (node (node (lf 79724190736521) (lf 136351656640566) (lf 79724190736521) (lf 79724190736521)) (node (lf 139101174472861) (lf 122609103339594) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 111057654382666) (lf 7315693637) (lf 7315693637)) (lf 3195219)) (node (node (lf 85837127663781805736280084) (lf 8855401042256591503444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5436432453) (lf 909804095912099852) (lf 5436432453) (lf 5436432453)) (lf 111225898279995991999184944) (lf 116559171977240)) (node (node (lf 1035927981061849222) (lf 122605479002132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1744981) (lf 990893079265738788) (lf 1744981) (lf 1744981)) (lf 8389615731) (lf 131952334995552))) (node (node (node (lf 13355835527) (lf 1135026961187029016) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 14966128688) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 108858631045168) (lf 68725987057749) (lf 68725987057749)) (lf 3375389)) (node (node (lf 14161207443) (lf 116562057658446) (lf 14161207443) (lf 14161207443)) (node (lf 141300197728441) (lf 122610311299164) (lf 141300197728441) (lf 141300197728441)) (lf 16577781959) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 1117012562409160794) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7315628101) (lf 747678905225494548) (lf 7315628101) (lf 7315628101)) (lf 16443662547) (lf 837765199141748782)) (node (node (lf 7046733833) (lf 91265840758820) (lf 7046733833) (lf 7046733833)) (node (lf 51132995510293) (lf 115455700910116) (lf 51132995510293) (lf 51132995510293)) (lf 68727329235005) (lf 9664462864))) (node (node (node (lf 13624500363) (lf 7896161312436369653788) (lf 13624500363) (lf 13624500363)) (node (lf 4362543129) (lf 990896933999181884) (lf 4362543129) (lf 4362543129)) (node (lf 778331) (lf 1099008059235991600) (lf 778331) (lf 778331)) (lf 3457327)) (node (node (lf 954848892909928580) (lf 16912449632) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369674949) (lf 74773770305544) (lf 15369674949) (lf 15369674949)) (lf 16846250155) (lf 3195253)) (node (node (lf 1564823) (lf 945830694914506760) (lf 1564823) (lf 1564823)) (node (lf 6510223439) (lf 91262686642212) (lf 6510223439) (lf 6510223439)) (lf 139104933028069) (lf 16644595832)) (node (node (lf 15906349227) (lf 111057050353700) (lf 15906349227) (lf 15906349227)) (node (lf 1098995421161226388) (lf 6936777503711955402790) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1056879) (lf 1116971880478933008)))) (node (node (node (node (lf 1335429) (lf 16643981336) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260774) (lf 860288695038050342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120868889) (lf 828760191729549360) (lf 8120868889) (lf 8120868889)) (lf 2105473)) (node (node (lf 11745239183) (lf 8855364992568851546158) (lf 11745239183) (lf 11745239183)) (node (lf 1548349) (lf 1004418178912763974) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 8117477222917199183932) (lf 1892547) (lf 1892547)) (lf 3211591)) (node (node (lf 14698127515) (lf 8043735292514105196622) (lf 14698127515) (lf 14698127515)) (node (lf 6107553867) (lf 846753699786522636) (lf 6107553867) (lf 6107553867)) (lf 16175194287) (lf 837759150552727568)) (node (node (lf 417827) (lf 945832893937762316) (lf 417827) (lf 417827)) (node (lf 133605361361107) (lf 115454224236580) (lf 133605361361107) (lf 133605361361107)) (lf 2039929) (lf 1080977171206242382))) (node (node (node (lf 9463472261) (lf 1117005965339246616) (lf 9463472261) (lf 9463472261)) (node (lf 102816619585683) (lf 105015708942384) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 103359462211632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3285391)) (node (node (lf 87970662170764) (lf 12483035194) (lf 87970662170764) (lf 87970662170764)) (node (lf 516155) (lf 122609640030288) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 129749620686928) (lf 6778560549) (lf 6778560549)) (lf 3211609)) (node (node (lf 103914386186381) (lf 1117009263874277460) (lf 103914386186381) (lf 103914386186381)) (node (lf 6241738821) (lf 1062926485121794060) (lf 6241738821) (lf 6241738821)) (lf 140753663541484) (lf 131952334995480)) (node (node (lf 2617548809) (lf 1004411578487455764) (lf 2617548809) (lf 2617548809)) (node (lf 5704933397) (lf 882808885621522468) (lf 5704933397) (lf 5704933397)) (lf 16980599027) (lf 9663873040))) (node (node (node (lf 1677860873) (lf 1135039055815114776) (lf 1677860873) (lf 1677860873)) (node (lf 7010591510958326464662) (lf 860288695843356722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 111057654333488) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 136353267253326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231151776) (lf 129757338239080) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8121098345) (lf 3309923)) (node (node (lf 221199) (lf 12818571300) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 990873288056373268) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 13087801408)) (node (node (lf 7046897673) (lf 6375735332) (lf 7046897673) (lf 7046897673)) (node (lf 134705007206611) (lf 134148204068900) (lf 134705007206611) (lf 134705007206611)) (lf 139105067245805) (lf 7822284257551779889168))) (node (node (node (lf 1946296333) (lf 963856088607408156) (lf 1946296333) (lf 1946296333)) (node (lf 136902151184567) (lf 1004411581708681284) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 846777891995222072) (lf 1827031) (lf 1827031)) (lf 3309875)) (node (node (lf 12282159251) (lf 9298023804341949300790) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504854511682) (lf 747672311913824264) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8389533805) (lf 3424633)) (node (node (lf 1318945) (lf 122604674154504) (lf 1318945) (lf 1318945)) (node (lf 53331750412305) (lf 882796790993436708) (lf 53331750412305) (lf 53331750412305)) (lf 1135043461982863588) (lf 100066497658934)) (node (node (lf 15839232170) (lf 115461539381284) (lf 15839232170) (lf 15839232170)) (node (lf 7986667591) (lf 828753597881057318) (lf 7986667591) (lf 7986667591)) (lf 974943) (lf 864776894657298456)))) (node (node (node (node (lf 1204363) (lf 963872580610506776) (lf 1204363) (lf 1204363)) (node (lf 4362477615) (lf 1004411579695415334) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 97863514603568) (lf 1794139) (lf 1794139)) (lf 8657969249)) (node (node (lf 11745222791) (lf 981880382721572910) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311901) (lf 122608834904134) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 909834882237677636) (lf 1990851) (lf 1990851)) (lf 3359055)) (node (node (lf 14698111115) (lf 9150548944137946316878) (lf 14698111115) (lf 14698111115)) (node (lf 120410416439435) (lf 76972793659404) (lf 120410416439435) (lf 120410416439435)) (lf 16040911023) (lf 963859940119330832)) (node (node (lf 1315106069256880132) (lf 122604942589964) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953375891) (lf 134148203610148) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955258445950943288) (lf 1080980469741125716))) (node (node (node (lf 13221601413) (lf 1080980466318344216) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376620322978) (lf 111057050353712) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810525) (lf 909834881834975280) (lf 1810525) (lf 1810525)) (lf 3457297)) (node (node (lf 3422724115) (lf 113262583201856) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 134155384815696) (lf 1564855) (lf 1564855)) (lf 134156258156740) (lf 3473755)) (node (node (lf 103914654638221) (lf 9150566962934502342742) (lf 103914654638221) (lf 103914654638221)) (node (lf 6241738765) (lf 801722100888141844) (lf 6241738765) (lf 6241738765)) (lf 17181843692) (lf 837759151358033948)) (node (node (lf 7046832167) (lf 945837291984273428) (lf 7046832167) (lf 7046832167)) (node (lf 64327135158293) (lf 990899676335603748) (lf 64327135158293) (lf 64327135158293)) (lf 16846315739) (lf 1080943082922508304))) (node (node (node (lf 2885787659) (lf 102265050841116) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 122607492530226) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 6979977264) (lf 139103053766813) (lf 139103053766813)) (lf 3260709)) (node (node (lf 83418980732527781374738436) (lf 136353669906516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 614467) (lf 747672307484622856) (lf 614467) (lf 614467)) (lf 7181262891) (lf 3260777)) (node (node (lf 1319055) (lf 666607518017028104) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 828743700665794580) (lf 131405532717255) (lf 131405532717255)) (lf 68727329415253) (lf 14362894422)) (node (node (lf 10994736874783047434250) (lf 105015977410596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134704470319253) (lf 846767993437683750) (lf 134704470319253) (lf 134704470319253)) (lf 139104664527069) (lf 927820694518611984))) (node (node (node (lf 10537246859) (lf 100067235512366) (lf 10537246859) (lf 10537246859)) (node (lf 16644571321) (lf 945863680263340100) (lf 16644571321) (lf 16644571321)) (node (lf 843877) (lf 882806689014251576) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 14429905047) (lf 1080966172667281466) (lf 14429905047) (lf 14429905047)) (node (lf 13893165191) (lf 74773770403848) (lf 13893165191) (lf 13893165191)) (lf 16980517101) (lf 3391869)) (node (node (lf 6509830173) (lf 76972189581324) (lf 6509830173) (lf 6509830173)) (node (lf 7583965201) (lf 990883183660941348) (lf 7583965201) (lf 7583965201)) (lf 1135043461982748884) (lf 102265520914490)) (node (node (lf 1433647) (lf 122610311200804) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 945847188192903206) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105591) (lf 927837185984806936))))) (node (node (node (node (node (lf 286725) (lf 12214255640) (lf 286725) (lf 286725)) (node (lf 91276186993368266130636814) (lf 129749620613156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8120885333) (lf 93463857463338) (lf 8120885333) (lf 8120885333)) (lf 2056431)) (node (node (lf 702640716170477700) (lf 136351119769646) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 94905178124558541550600218) (lf 1062957271447494724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1098979471933440056) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 1269787) (lf 8855392024062220468288) (lf 1269787) (lf 1269787)) (node (lf 13356277897) (lf 747674506507878412) (lf 13356277897) (lf 13356277897)) (lf 7584211047) (lf 3359103)) (node (node (lf 6510092321) (lf 882782499154460684) (lf 6510092321) (lf 6510092321)) (node (lf 102157552558725185994768402) (lf 97859890708516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712130743) (lf 981890282822516800))) (node (node (node (lf 1409359877) (lf 105559559241752) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688721) (lf 91266445205542) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139083) (lf 909828284765110320) (lf 138003542139083) (lf 138003542139083)) (lf 17249050817)) (node (node (lf 82209907429036952849072140) (lf 9298239972726016966702) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091067) (lf 1004418179181199434) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 9002956971651933814852) (lf 7047258181) (lf 7047258181)) (lf 3211601)) (node (node (lf 51129237020685) (lf 9150666037728258162766) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053955576127045770) (lf 882782498147827724) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 62129722499121) (lf 1335320)) (node (node (lf 819750800901554310) (lf 81370236092436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8929188018558074372242) (lf 846777889042399268) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140754200477880) (lf 119857706958938))) (node (node (node (lf 10134560903) (lf 119853210615832) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 120952655151152) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 1098986069003108400) (lf 6241869853) (lf 6241869853)) (lf 3293461)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (node (lf 96718788228421268288176160) (lf 1062964968028889170) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 6912794663) (lf 3440993)) (node (node (lf 121508719730829) (lf 9150666042126304673878) (lf 121508719730829) (lf 121508719730829)) (node (lf 7315628113) (lf 990873288056274964) (lf 7315628113) (lf 7315628113)) (lf 7718199347) (lf 1080953531236483100)) (node (node (lf 7046832165) (lf 1062930883168428052) (lf 7046832165) (lf 7046832165)) (node (lf 5704818709) (lf 6979977252) (lf 5704818709) (lf 5704818709)) (lf 2072701) (lf 9297942718657935556624))) (node (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (node (lf 3825655833) (lf 105015709335608) (lf 3825655833) (lf 3825655833)) (node (lf 138553297895580) (lf 1098999263142838320) (lf 138553297895580) (lf 138553297895580)) (lf 3244331)) (node (node (lf 954848892909928580) (lf 136354072559706) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1728707) (lf 882780298319003656) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 3506545)) (node (node (lf 1564827) (lf 1004411577682149384) (lf 1564827) (lf 1564827)) (node (lf 999912930287337614) (lf 81370840432660) (lf 999912930287337614) (lf 999912930287337614)) (lf 139104933028083) (lf 16643981347)) (node (node (lf 12550758539) (lf 108858027065380) (lf 12550758539) (lf 12550758539)) (node (lf 1098999269653364932) (lf 91266444820518) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345131196) (lf 8855401004873196158992)))) (node (node (node (node (lf 1106053) (lf 14630469656) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 134155384815652) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120885273) (lf 7231970447087142141994) (lf 8120885273) (lf 8120885273)) (lf 2023615)) (node (node (lf 5301985295) (lf 864786792409727022) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 1004413780866187334) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 882808886426894396) (lf 1876131) (lf 1876131)) (lf 3293509)) (node (node (lf 10537361555) (lf 1116998268757999680) (lf 10537361555) (lf 10537361555)) (node (lf 1622152) (lf 747674507178983436) (lf 1622152) (lf 1622152)) (lf 16175194347) (lf 3539327)) (node (node (lf 303139) (lf 909804096918732812) (lf 303139) (lf 303139)) (node (lf 120410953392339) (lf 108856349163556) (lf 120410953392339) (lf 120410953392339)) (lf 16577781943) (lf 981897979403911246))) (node (node (node (lf 2483200005) (lf 963883575726948376) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446929) (lf 860288695306485802) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410684874907) (lf 101162049536048) (lf 120410684874907) (lf 120410684874907)) (lf 1157563659344281792)) (node (node (lf 88520417976457) (lf 105565599039546) (lf 88520417976457) (lf 88520417976457)) (node (lf 16980091037) (lf 1062960569982378058) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 1062960569982255178) (lf 7315693605) (lf 7315693605)) (lf 3277139)) (node (node (lf 85837127663781805736280076) (lf 9150548947436481200212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6241787979) (lf 8707773006888699510796) (lf 6241787979) (lf 6241787979)) (lf 111225344864161882050265136) (lf 117658683621400)) (node (node (lf 8486322024707295297670) (lf 860288693830090772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241820755) (lf 101162049536036) (lf 6241820755) (lf 6241820755)) (lf 8389615707) (lf 136350381572192))) (node (node (node (lf 11208417415) (lf 131948912312344) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 129749620613168) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 111056043720752) (lf 8389402717) (lf 8389402717)) (lf 3391773)) (node (node (lf 12013756563) (lf 119860592590926) (lf 12013756563) (lf 12013756563)) (node (lf 869299194305118368) (lf 1062970465587028060) (lf 869299194305118368) (lf 869299194305118368)) (lf 16577781927) (lf 3539297)) (node (node (lf 8117414157133615939724) (lf 9150666044325327929434) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6241689613) (lf 828743699055116308) (lf 6241689613) (lf 6241689613)) (lf 16443662515) (lf 12215148598)) (node (node (lf 3825606665) (lf 122606686879780) (lf 3825606665) (lf 3825606665)) (node (lf 64327672045589) (lf 120953259130916) (lf 64327672045589) (lf 64327672045589)) (lf 114852675792889672658419804) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 954848889352650780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120705081) (lf 103361073111100) (lf 8120705081) (lf 8120705081)) (node (lf 778327) (lf 7453331383668640809016) (lf 778327) (lf 778327)) (lf 3506479)) (node (node (lf 116558702747780) (lf 136355548954736) (lf 116558702747780) (lf 116558702747780)) (node (lf 14295801989) (lf 1098953083654012936) (lf 14295801989) (lf 14295801989)) (lf 15772246187) (lf 3277173)) (node (node (lf 1564815) (lf 990866691188293640) (lf 1564815) (lf 1564815)) (node (lf 7583965263) (lf 801731996492808228) (lf 7583965263) (lf 7583965263)) (lf 139104933028053) (lf 16912769148)) (node (node (lf 15906201741) (lf 122609103093796) (lf 15906201741) (lf 15906201741)) (node (lf 9003002017000365523092) (lf 801732000116785190) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1056863) (lf 9150666003643397701648)))) (node (node (node (node (lf 1138823) (lf 16912449560) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 1004403883113906214) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967193) (lf 846774590507466800) (lf 8120967193) (lf 8120967193)) (lf 8658067569)) (node (node (lf 13892722831) (lf 954858784957300782) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 990900776048754758) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 990895278289190972) (lf 1892515) (lf 1892515)) (lf 3260743)) (node (node (lf 12550627475) (lf 954876377143345230) (lf 12550627475) (lf 12550627475)) (node (lf 7181295691) (lf 882782497342357516) (lf 7181295691) (lf 7181295691)) (lf 16040943823) (lf 864780748316999696)) (node (node (lf 1368227) (lf 1004418175020449804) (lf 1368227) (lf 1368227)) (node (lf 120410819158163) (lf 120952453464100) (lf 120410819158163) (lf 120410819158163)) (lf 8121131113) (lf 1135020366734786638))) (node (node (node (lf 10000343173) (lf 1135020364117164056) (lf 10000343173) (lf 10000343173)) (node (lf 133603213631667) (lf 107758515421232) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 945859281344233520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 87970662170760) (lf 131953878499386) (lf 87970662170760) (lf 87970662170760)) (node (lf 516143) (lf 122610311200848) (lf 516143) (lf 516143)) (lf 16443613413) (lf 3277145)) (node (node (lf 121506572230797) (lf 1135023662652194900) (lf 121506572230797) (lf 121506572230797)) (node (lf 7315480645) (lf 1062926485121990668) (lf 7315480645) (lf 7315480645)) (lf 16175186156) (lf 136350381572120)) (node (node (lf 7046750245) (lf 909808494965243924) (lf 7046750245) (lf 7046750245)) (node (lf 51132995624981) (lf 103361072824356) (lf 51132995624981) (lf 51132995624981)) (lf 16980599019) (lf 864770297587499024))) (node (node (node (lf 9731907719) (lf 95667980976156) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651925158) (lf 882803389875388466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 1062960569982206000) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119008) (lf 134148204068959) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13282196226605860044900) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 107764958093380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 81370840170516) (lf 44535523139655) (lf 44535523139655)) (lf 16309182643) (lf 13825761358)) (node (node (lf 10920724719606016802824) (lf 14965669924) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 121510330785941) (lf 765703199339659302) (lf 121510330785941) (lf 121510330785941)) (lf 139105067245757) (lf 864770299735310352))) (node (node (node (lf 9887580933094851559428) (lf 8855401011470265925660) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12886417590) (lf 909834883244310596) (lf 12886417590) (lf 12886417590)) (node (lf 1827023) (lf 8707709980683172020280) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 14429642899) (lf 8043645209526441345082) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504384708614) (lf 828737101985349640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177963) (lf 3449251)) (node (node (lf 2214830105) (lf 1062924286098661384) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434513) (lf 909818389160312868) (lf 62127843434513) (lf 62127843434513)) (lf 1135043461982863572) (lf 1080963977066709046)) (node (node (lf 15839084684) (lf 115455096930340) (lf 15839084684) (lf 15839084684)) (node (lf 135804116164807) (lf 882796793409601574) (lf 135804116164807) (lf 135804116164807)) (lf 909407) (lf 85768349646872)))) (node (node (node (node (lf 1335435) (lf 1080966172666970136) (lf 1335435) (lf 1335435)) (node (lf 3288719377) (lf 1004413778718703654) (lf 3288719377) (lf 3288719377)) (node (lf 51133398278219) (lf 1062947375842476080) (lf 51133398278219) (lf 51133398278219)) (lf 8657969217)) (node (node (lf 13892706439) (lf 1080959575597514798) (lf 13892706439) (lf 13892706439)) (node (lf 12953559227) (lf 1062958370959122502) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 8707773037675025088580) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 14698373275) (lf 981897974907617358) (lf 14698373275) (lf 14698373275)) (node (lf 129206509461643) (lf 1062926485121531916) (lf 129206509461643) (lf 129206509461643)) (lf 16040714415) (lf 981874338628845584)) (node (node (lf 1368103) (lf 1062926485121916940) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 846774590507466788) (lf 133605092909203) (lf 133605092909203)) (lf 136905775554745) (lf 117658683703382))) (node (node (node (lf 13221666949) (lf 1117009263874179096) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177395601554) (lf 122609103093808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321755) (lf 107757508788272) (lf 6510321755) (lf 6510321755)) (lf 3490065)) (node (node (lf 5570207763) (lf 116561118134336) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 990907373118521426) (lf 1564847) (lf 1564847)) (lf 1892455) (lf 3490139)) (node (node (lf 121506840682637) (lf 9298140915524447191126) (lf 121506840682637) (lf 121506840682637)) (node (lf 7315480589) (lf 846758097832935444) (lf 7315480589) (lf 7315480589)) (lf 1990771) (lf 864780749122306076)) (node (node (lf 7046897703) (lf 990873288258060308) (lf 7046897703) (lf 7046897703)) (node (lf 6241820741) (lf 107759119400996) (lf 6241820741) (lf 6241820741)) (lf 16846250203) (lf 1116971880478343184))) (node (node (node (lf 5033517067) (lf 105563585773596) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 882806688410271800) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 129749620490288) (lf 139103053717661) (lf 139103053717661)) (lf 3326245)) (node (node (lf 10182981044251920580612) (lf 14362083414) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 680003) (lf 74770012209160) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3285391)) (node (node (lf 1564833) (lf 74773166325768) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 7231970434992514236436) (lf 113813078204559) (lf 113813078204559)) (lf 68727329300565) (lf 14631067738)) (node (node (lf 10994736881380117200906) (lf 122608163455012) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206597) (lf 882796790993518630) (lf 134705007206597) (lf 134705007206597)) (lf 139104664527037) (lf 8855364976076177129488))) (node (node (node (lf 86321394720901) (lf 102266258800686) (lf 86321394720901) (lf 86321394720901)) (node (lf 1531963) (lf 990899676537126980) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 909828285167910968) (lf 942181) (lf 942181)) (lf 3375425)) (node (node (lf 1677910037) (lf 927847082797678656) (lf 1677910037) (lf 1677910037)) (node (lf 15503909063) (lf 828737105206640648) (lf 15503909063) (lf 15503909063)) (lf 16980484325) (lf 3416479)) (node (node (lf 4362346521) (lf 122604942032908) (lf 4362346521) (lf 4362346521)) (node (lf 62128917192721) (lf 91266444738596) (lf 62128917192721) (lf 62128917192721)) (lf 8121147479) (lf 1080966176089964602)) (node (node (lf 26941189349415) (lf 12818645028) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553951382) (lf 990883184466690086) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105583) (lf 963865983540641816))))) (node (node (node (node (node (lf 155655) (lf 12885426200) (lf 155655) (lf 155655)) (node (lf 91277957943850287122169870) (lf 129757338239012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167513) (lf 93465468076074) (lf 5839167513) (lf 5839167513)) (lf 2056415)) (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (node (lf 94905178124557991190806554) (lf 1062972120760156228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925349) (lf 990893080071340088) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 3959660571) (lf 9150539929242110165056) (lf 3959660571) (lf 3959660571)) (node (lf 1622212) (lf 76969035464716) (lf 1622212) (lf 1622212)) (lf 7584211023) (lf 3383707)) (node (node (lf 10805813393) (lf 1004410478438940684) (lf 10805813393) (lf 10805813393)) (node (lf 102158438002440724053245970) (lf 101158828245028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880279) (lf 105564055797824))) (node (node (node (lf 4630585349) (lf 1080969471201902616) (lf 4630585349) (lf 4630585349)) (node (lf 4362477585) (lf 122606687420454) (lf 4362477585) (lf 4362477585)) (node (lf 121510733373595) (lf 101160438923312) (lf 121510733373595) (lf 121510733373595)) (lf 17249018097)) (node (node (lf 82209907429036952849072136) (lf 105565330604086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12953559197) (lf 1004423676739420234) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 1062957271447568452) (lf 7047258149) (lf 7047258149)) (lf 3342673)) (node (node (lf 51131384569869) (lf 8043744303011894837332) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173196812426) (lf 882782499758440460) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 62129454063665) (lf 1597464)) (node (node (lf 1035927981531652258) (lf 122605478903828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8929206032956583854226) (lf 882806686598234148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 140754200461496) (lf 119859854442586))) (node (node (node (lf 11208302727) (lf 1080983764853276696) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 122610311200816) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 909835981346619440) (lf 68725718605853) (lf 68725718605853)) (lf 3326229)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268019740704) (lf 1062972121699680338) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040911047) (lf 3473761)) (node (node (lf 6936696433977169445004) (lf 9298239994716249522262) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6241787917) (lf 81370840072212) (lf 6241787917) (lf 6241787917)) (lf 16577896691) (lf 1134996726765027356)) (node (node (lf 3825508361) (lf 1062972117538930708) (lf 3825508361) (lf 3825508361)) (node (lf 7852433429) (lf 129749620490276) (lf 7852433429) (lf 7852433429)) (lf 68727329366109) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 864776896805077020) (lf 11476885643) (lf 11476885643)) (node (lf 8120639543) (lf 1098983324787834936) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 129749620686896) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 116558702747794) (lf 16107044960) (lf 116558702747794) (lf 116558702747794)) (node (lf 1613893) (lf 74772159692808) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 3539313)) (node (node (lf 1826971) (lf 1004413776705437704) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 9002956945263654748180) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 136905641320661) (lf 16644333688)) (node (node (lf 8633913991695749628042) (lf 122608834625572) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990909030104334484) (lf 1062940778772693030) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513900345000124) (lf 9150548910053085855760)))) (node (node (node (node (lf 1138821) (lf 786456) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 105014500917286) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967253) (lf 8117414162626811232298) (lf 8120967253) (lf 8120967253)) (lf 1958111)) (node (node (lf 9731956875) (lf 9298023799943902789678) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150619963546) (lf 122608834707526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 8117450201319434911804) (lf 1925351) (lf 1925351)) (lf 3342661)) (node (node (lf 10537361547) (lf 1135012667535917120) (lf 10537361547) (lf 10537361547)) (node (lf 1605768) (lf 747674510937079820) (lf 1605768) (lf 1605768)) (lf 16175194343) (lf 734172510832263184)) (node (node (lf 319523) (lf 1004413776973873164) (lf 319523) (lf 319523)) (node (lf 133605092925651) (lf 111055640854564) (lf 133605092925651) (lf 133605092925651)) (lf 16577650871) (lf 113260637192270))) (node (node (node (lf 4630683653) (lf 113256140750872) (lf 4630683653) (lf 4630683653)) (node (lf 11289920813158002606098) (lf 1004411579963850794) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855771) (lf 1062950674377408560) (lf 138003407855771) (lf 138003407855771)) (lf 3187075)) (node (node (lf 720655664502898824) (lf 113262180548666) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1135012671898730652) (lf 1062972121162809418) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 120953259130960) (lf 7852564549) (lf 7852564549)) (lf 3293523)) (node (node (lf 86322065875085) (lf 981901273442500692) (lf 86322065875085) (lf 86322065875085)) (node (lf 7315529803) (lf 990868890010124300) (lf 7315529803) (lf 7315529803)) (lf 111225898279995991998988336) (lf 117660831105048)) (node (node (lf 3288653861) (lf 882786897200971796) (lf 3288653861) (lf 3288653861)) (node (lf 5704933445) (lf 1062950674377408548) (lf 5704933445) (lf 5704933445)) (lf 8389615675) (lf 138549404860512))) (node (node (node (lf 13355901063) (lf 136347495694360) (lf 13355901063) (lf 13355901063)) (node (lf 101717107859607) (lf 129757338239024) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 945866977925742640) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 14161240211) (lf 13825212494) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231151800) (lf 1099000919389798492) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15503777959) (lf 3162467)) (node (node (lf 270351) (lf 1117024657037197408) (lf 270351) (lf 270351)) (node (lf 7315431437) (lf 882786895388868628) (lf 7315431437) (lf 7315431437)) (lf 16577880243) (lf 12483584058)) (node (node (lf 7046897713) (lf 105014769303588) (lf 7046897713) (lf 7046897713)) (node (lf 64327135043605) (lf 1098999263142838308) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672658288700) (lf 136349106503696))) (node (node (node (lf 1155085) (lf 9298113862040845713436) (lf 1155085) (lf 1155085)) (node (lf 66524816023577) (lf 122608163815484) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 846777890384609336) (lf 778319) (lf 778319)) (lf 3162419)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 747672308155727880) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941613) (lf 3309941)) (node (node (lf 1826959) (lf 1004423672310235144) (lf 1826959) (lf 1826959)) (node (lf 5436465169) (lf 828753594659684388) (lf 5436465169) (lf 5436465169)) (lf 136905641205973) (lf 864791194952532022)) (node (node (lf 15906349197) (lf 12818448420) (lf 15906349197) (lf 15906349197)) (node (lf 1098999269653250196) (lf 6936804525309719674918) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1007727) (lf 9298239956233342550032)))) (node (node (node (node (lf 1204359) (lf 1135007169977434136) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 882796792805621798) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956272724) (lf 909824986230177840) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8658067553)) (node (node (lf 11745222795) (lf 963865984212058158) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 1004423676470984774) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1062952873400860732) (lf 1990891) (lf 1990891)) (lf 3293511)) (node (node (lf 14698111123) (lf 963883576398102606) (lf 14698111123) (lf 14698111123)) (node (lf 7181393995) (lf 909804095509233676) (lf 7181393995) (lf 7181393995)) (lf 16040943791) (lf 927831143100301328)) (node (node (lf 1400995) (lf 990868890211549196) (lf 1400995) (lf 1400995)) (node (lf 133604958691475) (lf 6979715108) (lf 133604958691475) (lf 133604958691475)) (lf 8121131065) (lf 963886879429279828))) (node (node (node (lf 13221568645) (lf 963886874261880856) (lf 13221568645) (lf 13221568645)) (node (lf 133602945163411) (lf 122608700391472) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 103361072824368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244301)) (node (node (lf 87970662154376) (lf 136351925076026) (lf 87970662154376) (lf 87970662154376)) (node (lf 1581247) (lf 14966128720) (lf 1581247) (lf 1581247)) (lf 15906676933) (lf 3359067)) (node (node (lf 121508719730843) (lf 9150666041026793046100) (lf 121508719730843) (lf 121508719730843)) (node (lf 5033730061) (lf 747678904554389524) (lf 5033730061) (lf 5033730061)) (lf 140753663541484) (lf 10940022812)) (node (node (lf 3825606695) (lf 1004413777510744084) (lf 3825606695) (lf 3825606695)) (node (lf 64327135158341) (lf 1098981670956531748) (lf 64327135158341) (lf 64327135158341)) (lf 16980599003) (lf 963849490866044944))) (node (node (node (lf 9731907717) (lf 7084333436405832597532) (lf 9731907717) (lf 9731907717)) (node (lf 9076653869361651925142) (lf 891810589130145842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 115454224498736) (lf 139103053766869) (lf 139103053766869)) (lf 3178789)) (node (node (lf 15944596496403) (lf 14227865684) (lf 15944596496403) (lf 15944596496403)) (node (lf 565315) (lf 1099008066416705644) (lf 565315) (lf 565315)) (lf 7315742795) (lf 3178857)) (node (node (lf 1319067) (lf 129755190755423) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 1062930883168043028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9224480056519836713138) (lf 14228414548)) (node (node (lf 1400875) (lf 105015306240036) (lf 1400875) (lf 1400875)) (node (lf 134704470319301) (lf 801731996492890150) (lf 134704470319301) (lf 134704470319301)) (lf 141304224719085) (lf 9298023783451228373008))) (node (node (node (lf 86321394720907) (lf 9298140883638609985564) (lf 86321394720907) (lf 86321394720907)) (node (lf 16644513974) (lf 1004413780731969604) (lf 16644513974) (lf 16644513974)) (node (lf 6510321745) (lf 9002857885863061717048) (lf 6510321745) (lf 6510321745)) (lf 3506491)) (node (node (lf 12282159239) (lf 864793389479493690) (lf 12282159239) (lf 12282159239)) (node (lf 14430101703) (lf 846751500763267080) (lf 14430101703) (lf 14430101703)) (lf 16980484331) (lf 3187075)) (node (node (lf 2214830097) (lf 666609717040283660) (lf 2214830097) (lf 2214830097)) (node (lf 7584096337) (lf 91264834125860) (lf 7584096337) (lf 7584096337)) (lf 1117027414004498644) (lf 864793393975787578)) (node (node (lf 129754989936780) (lf 122609640030244) (lf 129754989936780) (lf 129754989936780)) (node (lf 118211661586583) (lf 909818391173873702) (lf 118211661586583) (lf 118211661586583)) (lf 115457138689183988937637950) (lf 1080949679992307736)))) (node (node (node (node (lf 1335443) (lf 927847081589604376) (lf 1335443) (lf 1335443)) (node (lf 7583703087) (lf 122606687223846) (lf 7583703087) (lf 7583703087)) (node (lf 104576584825608357357961242) (lf 846777889042399280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657838145)) (node (node (lf 13892968591) (lf 1116988373153349678) (lf 13892968591) (lf 13892968591)) (node (lf 106115557187741) (lf 1062972120894373958) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 990899676335702084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127)) (node (node (lf 8043618171440365453450) (lf 9150566958536455831630) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314768011) (lf 1098955282677366796) (lf 129207314768011) (lf 129207314768011)) (lf 1974385) (lf 89619862126608)) (node (node (lf 3691372583) (lf 1062972117002059788) (lf 3691372583) (lf 3691372583)) (node (lf 133605361344659) (lf 97861903990820) (lf 133605361344659) (lf 133605361344659)) (lf 141303956283577) (lf 117660831187030))) (node (node (node (lf 1105927) (lf 117654187327512) (lf 1105927) (lf 1105927)) (node (lf 1089973376418857106) (lf 12818448432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 990899676335603760) (lf 68725987057755) (lf 68725987057755)) (lf 3522833)) (node (node (lf 5570453523) (lf 117660629778496) (lf 5570453523) (lf 5570453523)) (node (lf 1581121) (lf 1004423677276291154) (lf 1581121) (lf 1581121)) (lf 7047274567) (lf 3318163)) (node (node (lf 103914386137229) (lf 1080981565830070358) (lf 103914386137229) (lf 103914386137229)) (node (lf 6241787973) (lf 882786895388770324) (lf 6241787973) (lf 6241787973)) (lf 7986913395) (lf 927831143905607708)) (node (node (lf 7046750217) (lf 1004423673115541524) (lf 7046750217) (lf 7046750217)) (node (lf 7852499029) (lf 111056043720740) (lf 7852499029) (lf 7852499029)) (lf 16846250171) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 10469769244) (lf 9597722763) (lf 9597722763)) (node (lf 4362543159) (lf 891817741928415288) (lf 4362543159) (lf 4362543159)) (node (lf 138553297944788) (lf 134148203872304) (lf 138553297944788) (lf 138553297944788)) (lf 3375401)) (node (node (lf 10182981046450943836164) (lf 131955757547606) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1614019) (lf 801715503818375176) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 3375473)) (node (node (lf 1826977) (lf 122604673597448) (lf 1826977) (lf 1826977)) (node (lf 131405532717199) (lf 9002857866071852417044) (lf 131405532717199) (lf 131405532717199)) (lf 112434676557187077582389332) (lf 1335392)) (node (node (lf 12550791339) (lf 107764957872164) (lf 12550791339) (lf 12550791339)) (node (lf 121510330671253) (lf 909818389160394790) (lf 121510330671253) (lf 121510330671253)) (lf 139104664395965) (lf 9150512881256066826256))) (node (node (node (lf 9731940485) (lf 105564793733166) (lf 9731940485) (lf 9731940485)) (node (lf 33539064487979) (lf 1004423676336767044) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 990893079265935416) (lf 876647) (lf 876647)) (lf 3408193)) (node (node (lf 1677893641) (lf 8855365002464456196160) (lf 1677893641) (lf 1677893641)) (node (lf 14430036103) (lf 846751503716155400) (lf 14430036103) (lf 14430036103)) (lf 1135039063399416036) (lf 3441021)) (node (node (lf 6509830169) (lf 1004393985764278284) (lf 6509830169) (lf 6509830169)) (node (lf 12396716473473078771728) (lf 1062940778772611108) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130803) (lf 1135009371618508858)) (node (node (lf 26941189349391) (lf 6980100132) (lf 26941189349391) (lf 26941189349391)) (node (lf 1108007568553853078) (lf 1062940778773151782) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105567) (lf 95663954444312))))))
set_option maxRecDepth 524288 in
private def p19280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34d4506c23f04b52766409864d13b12776409864d006a09dc15380e313b3031c6a3464d88e63362324c86313b2039a081c81305260a7415388b710c6039c08389dd12be03c46a78ae881e305d406a843b07aa04ac668864d11c21bf40788649020527764ee8a0d08e227ec22388e4941b27746a383db07b223a42288bcf1a922eea4eec3df07aa0f846a38a0d1a92278a4eccadd13b2353c5ca4215834a06ac264821493b30f841ef8b9b1a922e2a4e4c8c7000a09ec37ac9d9170e08a4113821b0cde23b43e7888503d6144c049821481d7031c075468d843a08ac44288ed0a260852337c229043623b429b88848cbf084404d809300b10b4e46d881305a31044474420588162382002c65f056e0b3c00282d10cbe204c2ba88f104ee19bc6a982b7040a092c68487cf05a62dac0ad80ec8cdf090c1d58b71167a092c5ce80bb045e19cc35f868d0cde2ecc377c02f05d119be1eb866e85a315d447883e107b6197c15b86ef05a22eac0c488e908a2218a377c81304ee19bc37789cd1a8d1bbe13b824b0ddd19be4ee8d468cbf1bd4478400591e2272400286f5056e0b3c37a881304ee090c125866f1aa6081615b8299116e34243e782d300a6055c6a5828b110a075c15a821d0112081432f81d48cdf2edc59e8b9d017608bc33786f70dd2158406c8d528deb231c13d8ba505360a5c43188b717623542330c6f50cc12ec604087cf044e2e1a002c81317620adc00282d10316355669b87cf00a62b82002cbb104ee092c00286ef8dde354e6a288628ddf0adc4098299116e342469b87cf05a6014c0ab8add1a960874442400584ee092c1218bb1176e2e746a280e70756158437486ef0dee1afc337868d045e001417480b9176600f40714bb1918e09ec5d88ba50b960a6c14b8bab10c622dc0a08d51970e07c410d81df1109353e22888e89a9b332c1174d49878635226a5c1df05153526013856105d2345c37740ed8456087447680ed110927265b78b8104ee27244788b710b962dec4e68b6f102609ec6a280e707aa351e6688cd991c2102c474465f8cd2197a4e4c8f116e2172c5bd85c916fe272459b827b1a8a218c0918299160a22dc16981ed02ae33642314d458312330a6a1c6450ddd350625b82ee9a6b34dc0238d34841f184410781709a7f01442678302812f026c04b802085d30b5c1744cb9823232e25b0c3b1078e0f0c5b04d3d811e05c2328c6850ca134ee2dc828c880b104c2078405107d34e6287850d093d1bce37a86f29a6f011c01a805881af0b5c01780d705d208bc652c0b70d0d2d8e5b183b31949345616b802f01ba34541744d358042061c047810f02e134ce239858b05fa0ffa698c4730af634a42c583fe9a5f0b8c276849e8ccf19ec3334d2d818e0e9a695c01700b134a602381aa874311c423983a09a4f133426486109a4b077c146422f832608ba1d2c2e50749348e0448208851f0ae41474d21857216e41474d1f830e02040594217857a085a68ec2b703120b32137c21304d3146c28b849e84c7098c13488a704de22aa134c26104d2231a131c813100a098c4034d1b8c0617e42d24d19832201740ee4d178d7e1a32322c6bf0c89345634786478cf6191a2bdc4cf0af5344e28482b5044a02241034d11812602ca687c2ab1a1b18946614d0b88d2186c1be84789a13062c6614d078cc6195a682c543078e02ec06e822f016e1902681c2e108ea11cc1814d0181fe0f1c06e41db80ba076a67fc1e103c60c9a05bc6f70cdd02c605b815b016102be04a80ae99fb127c2b284fe99f703441d44cf985c2012c04f830299c70b8423a8ce3143d33de125857a99eb008407b823704ad33ce032832299e3044c08783228cd31c1c3344cef81fe2ce40d98b4a825311a423c812919db1b0c2dac6fd0c9916ce2da85b3093d32b65c88be103662be2651c1950351326e03283248af706542bd4b3398ba0cd46264b2b856e18a413982d4964b2cac6518b2519352cae5958337066a2cca595ccad069e2caa675c2b705a933a60a980a499cf062c05b4b25867a0cd4592436788ea027c1b34ce580ca0c9a671c051060533862dd83930869337e66f8ca3069a2cca66fc34b06a22c9264fcb2f19620d3c64f4cdd8d021b2636586c88b4f062c05a44c58ada179a11ec55501a208f2249c0bb01bd0106262804105e9019e03384950926123c0f38115004114de28985368b47169c2fd85a283370634014819a99b706340cd4cd98b820a3a66bc58f01f6095a66ac3bb017a037a669c4b1033533462c780fb07f9333e06f865b0c871b7432140ed8a26085a073c0ed0022039a356c2e30d5914ee66680e28a6b14d42fe853a8d5b13b40358324800b001400186ac999b030c0608170999719bc37b86e886cf14741b34cc9857a147410b46d9857a0852356c543045d1a5e23a83668d231afc34b462f8c5e1a42338c2df0ce1198e37b86628c6718cc35646318c621b62349c6310d2519c625c83e305dd084615e82108ccb19c43788664998f05fc234837900a611e40548cc58d8e18ee371863a81f303d407c802081ef03dc079802099870adc1694cc18b6e044c21a4cbf81120884053457b80a206aa162c2b1058915d62bd84890ae9210e208840f0806210a65ec5270a4a322265dc10f02260c9a65cc6010bf207941474cb780760bba65ac1850585) (ReplayFast.packedGroup 6 0x40c33c80e711b6036459c467982ea23c410287cf11d2185c228840b11c203ec2c7867113b20e342d688e48207204c002819d11e206ec4ee810311b603645a34103902605d413b82c9056e0a4c14e88b7020e16bc08187cf0456087407688ed110a027c28988d3042623a41b9864983ae185c2288479050a19e436641038c9a081206bc81310c6067406b8add0c9233ba06bc8130372040c14e8ad901b2236c3268d4701ae06a60688555047d001612e81a900091576478857511b615745cd41a9854e06a2385c70b095705ec47441a990c623c440981a90aea039c107c8db0aba03645a441a99026193413b886305920adc478870d03522dac10287cf0456087407688ed110a010c289821300b207ac01b8b7f09562dca102cd47041e23a41c78204835323c4431881304ee1c3432682c904a2093c0238aed00b2003c008803311d20adc3b3829d03520812386c17505260a7445b870b0f9e014c56d8251049e1c3256fc64d15ba03fc59c8d4711d20f542288b948e1b19340ba8293053a22dc2d78adf0e1716bc08388e90c2e114438587010c9e04b403780b08e17173c25485d08e130aec67a4707896a33f210ac195042909be15e826e8e0b064c682412982f604a237ec1951a611bee5b08b628df3009468046f799be327a177c2e305dd1bc615a8d228dc70af469246cb88e6338a0edc4db03b51afe1718cfe8d7b00b466944c58962336a163c62109890ac615882c6840f0ad410341dd83220772342c181197d11e6234847885e70b6417942f585b20bd2104c2b5041108c60c98230870f0ac465a42c385620b0a160c2b105810b7616e838687070b741c1438b85ba0e2a1c2c2dd07091086235842086af11bc1ab46838d0a1a0a33cc6850cf118fe342863e82ab1b2c0aa464f8d96193a34fc6cb0d3d19ee36586bc8c7b1b2c31e400b8cf6002a32ec67b0cb91abe35f86ae8dc31b8c370469d8dc61a72335c6e30cd51bb637e86fa8d731bf435c46d18e0e1b4235bc7070d6d1a6e383869a8ceb1c1c33a46dd8dba1bb235ac6dd0d6918de37886368d671be435946a58df21a92367c6f70d9d1aa637b86a88bef1c242fb46d58e1a17da369c70b0bed1b4638285f689071b4424146cf8d9e120a32ac6d5090518d6369848282ab19540aa400b8c6a002a66cc03d07be2cea143c2b3050d0a161598284883f11ac20f435988de0d621c4c2dd0711335e16f8d4099a30ae469d4cc1832a34a265bc2df196d32ee0cb8d2e99370b946964bcf899e33da5ddc1831a152ede26d8d189767062c6884bb185c633c25d2c2e319e52e862aa8cfa973b0b8c6724b4585c6326a020c2d900812d0e2388ce0967f116c6604213857a084a10cc2bd043110c6238843096770b7c177432985c60ca2191c2e306450c86171832086cb11d41b2436388ea0d8a1b4c47506d1095615d825484b30aec12c425b8576096a148c2b905210a3615c828c85170ae414541ab832a06aa0d3c195034d06b60ca81ac8473066411c43a985ca0ea21d1c2e5074506960ca81a4880311cc20043ff88e60ffa1fec47307f9094e15d825284af0aec12b42418332090211dc199047508fe0cc823e83cf065c0f3430385c20c0a192c2e306490c9e1718326874f0b941d343f988e60fe21fdc47307f50b3e15b82ce859b0adc166443988e210e221ac471086910ce2388432886f11c421b4ae585c632ea506c2e11a7d0e8617283a093970624687467188e6334211ec199047916ae15d8cd68ab700f433840fd854e204c07e82d590c623c42ba88db01ce03642ad8b4881fb193413b886305920adc29e876701fa0b542d58b6b041e1f3c07681690086016414e801111d208fc205825b0b1e2382107c76700aa351c10788e9081623842c780fb072228322d5c64d04ee218c0ba82c911e216ac128824f13962b7e3e788e90c2e114410289d988d233441c683ff0702239417b8109083e234c35b83730e0e2e724e5c64d15d90b5606a88f105aa092c4e4c8e908a2193407f8d4715be2ba42a189d881fb09dc43188f101fa2cdc1258b3b0a8615145a48b4307a6353c5a240fd84ee218c32688e908a2351c1ed83d516f62f3c12585431741001600289c901fa0adc675815b03162e1c346c7cf043a08ac346888511da07ac29b420f80ae083a168c5130a710a7e06c88da81fb272400288f1053e0a9c40980fd05a2236a329c03300b1083e474876b0ece351c20588e1072203ec01081191a7903f6478881304ee0b244318ae502ea0adc14e88b70566041c59f87cf041e2cdc4e58b6b01da03f410e8087110a055404f865311a623a438383730c2e11445cec6c108f1083e409864d04ee1d9c128824f008e01640078011006633640d4ccd11a660e341c781a9023e083c0b885c30416137c0fa4b3f8c9a0adc3b388e9167e351c20588e10722163c07d838f14192cfe326824f15d92cf61a485d095db23a402a80570ed61d9c6a3840b11c20e446998021035201e46884ae585aa092c06b49d987a62bb216acb3701fe2b6a06bc3ab0c9a090c16a8ad915be035c6a38ae507a2115457442d585aa23a422880ff16890b5632680ff1a8e0f4c1e88b491a922cfa14fc2b7053e2dbc4ec818b05a927666aa8812853f09dc40982b70ed61d9c08180350c9a2764071829f11d2081401a80e901c633442c780fb071e)) (q (ReplayFast.packedGroup 6 0x1b840c580050a9e330c47885fd09e614bc2f785070a1217444698885053202545b146618532342a2a7c18b1a1914b630c829701511416043809f193e1c2a281c5870c210a1e2858356840f153c30841d5831203c63158cc2814f142c1034053813e147410b819d0db2075c30d8d2f000a1da43b2844d09e616bc5dd80f10d8a1b0436186c7052e198433a86ed0c761b8446385cd0a5e14b468e85030a0a128c12e881300a6029c0ea815319b60a1c32b85430d9d34be0c188e89157186c4e588f1115601bc689c4f31a5922ae4e588f10312186c002814d03ee2eea0a6c005087610fc455814c83ef142436086c70cd21b84689852f03ae13bc0fb4d2d811214243854d298a8e15da692c29b0c320b12671c1771a320a6467146238c4613ec29b4d238d8616d40bb80050536338c09688b7020a04240ef88e50b820a3a5b1c6cd116d2bb60448221014914062278bbb0d8e1b8431d86c30b6a1b0433a86690c3601cc2798501044a221404f851d0d9a22dc14c8aec8a0305dc5b180a50a5e0a6404380890a0222dc36688849a33114430b84789a23077c2fc85fd051e058c36645e9800a10ec22085e90b6e2392687c6cd0c0a0a3a576c451020e16bc57680f100de13bc00281f703ae344c44281df116e041c685c5af0509341630c8cfe9a0318ac29c4cff858a1744376867e99fb025468f40f18c3603c45dd4cfb8cba1a3a67bc4fb0a6933d62d88313084133ce046835899e3170421c4cef8a6a07bc0584ce989f2127a672c07f00f20082671c10708a205ec36185b500e604b2670c37d045a2b7a160c507058132d6110808901530b1405480a493b334e429c46518a12088c328470381261b360ef86d88ca3236c373852e85571744080c6510e0500160808cb513b20aac0808623000a23a4149817b089e3384463861f15be11e40e086cd0d060e1a670c2a9020327644748101118e06144788293089a2b7c33c82af19bf086c11388850f9e331e0498d1e93b323a44ec88e9055623861b588d30a2202541b482f711c1040615388e911e2331c0804cdd808e328a669cca304b5331e15588e90c560dac06b88d2997f03c423c4b6399d204b2080c44d0c2e218c0bd810095b32d8c46346f5822610da316c109088e16b421042ab855623b447483770c5a2b6437a8cb5855a218a316c8ed11d20ddc30988f10c5a13cc2268cb508f205ec1538862996b0a4c36186ed0ba216bc14e88b68e0319ec3804aed82f62bb264fc50711a52d8e409827b04d6309a59fc11d0b8210da2f5c2f706d214c630483fe8203040423c452d8a6217ac29648db82f22d22155c8ed000a0a4c474837716c623c456c86f510c60aac463818515be10f422488e511b611c459f838d11c3238420588128deb0a4c0bd844f15be1bd25b1c3770c360a4c279844d16c611e40bf881296c71b0c36386ed0dc217442f7852f038a14a25a4c61d058902a631e8680800b001415680a8968f11cc1c68b3e967b024c36c4b098c3e0b12576cbbb19da04b2574c09305a92b7e30f82c50cdf337423c42c181160d5a054c86311d2113c002886311d2204c16080a90f9d1786021805881532b7c029817b05260de40398cc70152187c31c88c70b6a0a840968107116d0b064748863089e0b045ca800515b219bc27d88ec8583204c00285e10cde0b040c588c704f609ac5c349dd86822c52160c00510c623a440985e10cde05ec21d89dd05260aa415288c704f622dc1608c2f184e041c34083490c9e04b2337c66f0de91b9e34186e695bf089c37a4ad984521bd24eec25d04d633ac46349c98786308237ac2a9118d1a3623c86c90dc919e61148227043623b43e788850c9b024c0ef82d58a261b62107c51d0db10826285820882031b0c37685b50d8219d4149829d116e041c2d78285025a17440eb806f09de07d207ec6330d15001640980fd118e04043468004820309ec07ec2a7000b001437a881311e20014431820f020103c62e886ed0d850016002881281db06fc5cb400581da09ec16482b704ee218c00280fd05aa0674478867915bd03b613d886311d223c400280fd05aa09ec0dc82c904ee1144078829d037203b4326853d15b2102c6a389c911c20e4411f40f18c9a09ec14e88b7020e09dc12e829301e2277457446f58dea231a346c8e911e21134149861902fa09ac161867f0dda1a0436484790822236c1498bab028a116458488e50b5a2cf2002c68d118e001437a46678cce195237ac6f5102527661bc87ce8deb09ac37a48ab82262392346c0050d1a0624675470d808601140b846d382aa1b4a385c0a50a5e18fc373468d91e20014431820f102604064748b8708a209945ca810111551576288836882031044205810111b623842ae8b388c93005402c455d87aa19c2107c2b719d6056c0c5868c800b001413d420585ee0ffa06bc5110a710016153800501ae218c0ce82c9056e204c13b8649040a19e42ae42058592067440982770c9223c44ee80ed0aea083a076c19d0c9a0adc0768885043a0812076c64d056e03b4102c2050f9d1926478864915be1572324c293053a22dc38587cf043a2214076c177056e0a4c11580ed11da027c14e851311a622dc10988e906e6041c2d786488cf323a433c840b08e62382081c5130425035e13b881310c600140ce82c9056e0974478864d01ae) (ReplayFast.packedGroup 6 0xe2420d8335173a27a21f6c2b9092e0af40f389cf13e6277c4d183b90016276c1f6845d83fa27421f6c2b9057a0adc440887d10fe0fb414b8295110e117442a44af8c021a6425789de8d33180415c82bb11722822333c01100360212319c3b705d1180600581b1001606bc15d82b704ea28ca0b5c2b9057a138c0b544db844a08b43fc41d989b6199c5db400b8016076443d430b891e13fa120c4e1168907666898b33061505ae03181e6807f0ae415e802589da01ac0f3400b90f60aec15e800b090a069a005c87b1a2605ac15c86010576183415e82b71a322ccc1ff81a5034e325c01f8015002e123c24884bd0b4a079c1208263145a294c52f8a6512c600945318d210a8a002a012c3d907ae26b453380bb19f6350c37c400b85b20eac17a86990d2a18cc00589ad07b2283c531400b83220ae415e8025017603fc005881b03b21ff2698c415127133ee2518cfa9a5f18cc34a4d238816252a690ca5f07e2298a3f5c40d082a1f8a3f3c7e70f7a102c3f54cfb8a8633ea68cc2bb057a2cec00681a49a270aec15e81ad899e01440d64d1189c22e72687c015010901c60388cda9a1b12fc1794d0b88462e7267dc595078e158265bc4b907ba32da332c2b9057603442aa82408007138427f40018002000c0ee86650461337e4628221110522e62a6823a8cb30a5445c46378c6e1962432c54b0bb615e242dc85d10b60a5c4324cc58b4232fe2ca800494271514507c0bf05b9196e66d85610dba196a43dc2bb14260adc45382bd141e21ea509c2bb056e09d45094c9f806e2cea509c2b71426097c1328806992f0aec15b827496c7180430685a0941f086c5074b3385760af4386c0470349154e284870c85670acc2d786d0815318740c0822d0151084e0cb81950425081e2a98206961316bc2e845178042025c28b4afd80e605dc0964af58ad215c41344287811a0a1a578c11d0b8210d2048c08f01220082576c617087e11e2570c43d06260dac6544adf854e330a32ac65d0ca9071e0e38b9695b312cc17442ab85320aaa492c925039e07045e849259732072463348f191e224945d681c3185924960e881cb170d23c657a8afd038a2b82476c0f907fd0a160bd828491d31034209892891cb03ec20040cf8b5a19e2065c0cf019605c243bc44d089e10f443b48e1871a0fe2437c44d089e112443747df91c21fac1b587de91c30de41b7892291a70ae40888170918f044414748b78bf214e2431c863129d22ae28e809f06d122160c28b0890c70dac49245378a6e1fac1bb87ec8a6f0de41bd894e888315342bb4285820e16c422082850a6e04b230ac1770c2a01cc689481380e605dc1bc8d190f9f331405241a18136068410b476b871a0ff23b4c4b50ae51d9e30284348cef147433b47658b5a1742386c2250a5d04ae29b812a8d871a7436346bf818a08e235cc0fb07fd19e630b8cbe8cef027c10b464f802e038a31dc11702e117be21b85e982c61a5a080c101025914de32786768557041c2d782ab0259145e0f086d88a0b058c21b4501871a19c2094c29d0251083e04f820e895700ec66b42d3806a03863868058810f058c05a400581c223b4474808711c20012070c00506ee23a2043c7cf000a0de44744053830a2b7a002c005010e014c04081871a3e058c0a3876b0ece024404780b1006a008407082d2810f021c2558501000a014c043854f0a2d14060298087000a153c56c44ab99ee23b2082cb331879021e43188f10a6e014c002808705360a6446388b70e1604a4280408791d2218c478810511da021c463861908aa14dc25584790d861bb446386190a0a17442d78679116d08ce0f282328a0b13bc29a4105810e145c29b40878a6e12ac22a8053000a3424385850511d2184c2fc88ed00de11e427986c3192e16d40f6812d020a041c04345378956014c0028c330536231c38588e90bde23b228bc229118d1416029800517661c2c280c885043e23b214fc2f7060d07de5818ae7036a2bc20a6c6b90d85022e162812d0c9e1a02038ccfb05d1014e02988c700e2337c56c4087851e22da038c053118e1f3c697886300e208b411088ed110a188c478808700de23a468c84511a45021e31188f1000a0a6c0398b2080e3218c02988c7000a30cc14d829511e222dc038888503be34840b1811d02321b6447285170a3a0ca44698313189901c63e7886300a6231c2f4806f1a5e2bb431d86c711d2187c227847880a71f3c043800503aa23b411580050312330c2fe861303aa23b44e588f111d234bc4558885025222dc029806f09e6317428281ed0db1014e4788b19029a2eec36386e109e601c4297850700a6234a043c7cf10c6021c00288ed0c5623a4045821d110a14dc09484fb116e338c478408b9a5e23a414f86c70c7607dc03780a50116234c2888d00853f346467b88f0810f1f3c1158086825334440ef8cc302ae056c68741278c0a1b32043c863024e2214474861b1a5e17a4037844f17763164363863b014a021c0a9808b0252234c1b385010a3a23c436c86bf1026115c14f45e990c607de0398b18824f0014474861b1a5e0224112812700de0294696863b09de1b1c5dd8d1911e218942f44127844a30cc30d8b1903ee049c5dd423384660082385c62b1a111b160eb8661820e1982087c10d021e00822f7c61b089e11e436186c70dda))) (q (q (ReplayFast.packedGroup 6 0x66c4748cb71101077626084bf03ba072443544c588e611d45108a0d152511fe239847512ca28344b0433588e211d419a8ba512e50776239847514c2283450a405d8c8617fc3058cc480031afc466819b01b612f426084bf10d6190c44088b901b611cc23a8a0d03da12fc52c84711a2225cc240847f145e01740f78a6904fe077400086630cae1312440c47308ea220245cca1b1a0601244d346bf92fa203412586bf0c0e059c45c828f03de26aa45cc19b03da22e24d3c1b5039625824bec0db134e20340cd80db135a25f2435c47308ea21aa4d6c60702ce07bc0f689d5051e1afc12581bb13992336406819b08e223344be8d110ab6276c4f689e3066627ea4d5c19b1171269e0e281b514212336406819b01b622e40e281b513b6291c2388d11074611c44668a21143a287c23b841d11c5233623a8473141a233451c8a4106aa28f24bcc80b12f2203a405c409082a202a1edc3f112750e8e1ed83a2919b11c423a88cd087a233a4d1c55b10192256125823a901b036c4d381c513551be636b84d48c671ba437c44f189e213522f2c47308ea130425f89a28337066c43e819b101a01bc0fa419b81b626b40e285e5112a26b40cd8a3d067a293a0cdc02901b6129c4c089b7146e18cc347865d033526de0e280da8c67266c4ed8337154a18cc55849b3818a038a4d6c9ad140e179444a89b3066e27b24d9c98113c526b619e89ec935300d469580e893472a7c5068a2893370f541d1486b898212fc4e68a0d13cd117e23883dd08be21aa44ac9b7066226e22f2c5e5112925fe2398475098212fc4d48a0d136517962f2833b068e2a8a4b9c47308ea130425f8a1d141a2a324b7c47308ea130425f8a19141a29ca321c47308ea28ac5068aa08bcb1794553864301b62b3c2ff860b10962afc2d0859508e611d44b983f1152e28341828a23037e25ba4b9c47308e211d449d83131235258e01e8cd691d311cc23a84c1097e288c5068a968bcb22542ad85e50c860cec2f2c5e5154d22564df833b136d066e253819a8c870cdc53f45e5869a29da06dc0db13450ed623884751749036e1da864307ae2b0c06d83e3138603fc4b9830515360fc41ee8acb156e11dc4bf834713350ed632185e5150612e42ad8b3b00760ed2422c41511d10ed64cd83b514de190c1d08ac301b611cc0af81671386051c09183b3108921ae65b815f02ce11c42ad8962876b21ac56586430bca2a0c1da855b13850ed632185e515060e8456180db08e60ed407f8973060a2a6c1f88ab708ee24a2435c64308e2117e2ef845e8bcb190c1d08ac3075e1792422c86b081621b22f2c9e908e6190c1d08ac308e224bc49483f1108a225456585db0bc9225620e89ac908b190c23a8473153628345138471125e0e84561860f02de2114565841d15562034518821913a222524f4c0db081611cc46a45638a82158c66a46438c86268e54189a315560cac55b4643956e27a44cd83310692190a4f4c0db0bfe11cc305847108ea2e94555832f065a2b4c56584ab07a227bc2d089e9158625cc189830515360fc44bf89f3882a246a4f7c0db07be03fc4e146438c862aaa4f4c0db0bfe11cc30584710b4227a4691893a93d311cc238840d1a61277e1eb83a093b7176c23883e108bd260625b8cd890970f641d1484988e611c423a83230642006c24b83a8908b11c422f480d88e211d403584ed06511a2e2a6823e8c8721f456940db88e2203442485c508c6048422f83ab109621f4555884507ba0f841e98a8313862b0c01780bd01b6190c3458ad914012126424884b90962ada2f2c47108be118456986070bfe260454189d715560cf44cd8145196e17924ebc47108ea0c8c190800f090e2cea4c0c9a3066a2aaa425c60f0bfe14cc425836b06da2132425c475105e20c61bb8830909311c423a887d1556212442583131069212643e8aab101a176c422c9810bfe182c23a85a1108a0c4c4178409106521162388845130217fc30585a1109127460fe8a4a939f11cc23888e49093102442445639a86158a406cacb08e2203c21e880c935b268c55540a7811a029a4bfc47308e224e423a897f122d1a263598688934711c423a8ba510fa266c1a78ad28fb311cc23a89a30fc60dac3ec49a386f211cc23a836f122d2606239880a92ff2e941898aaa917322e44cd4979881a23721d1c47308e20e8a1d0c54b0741258e0a384608747031c1d148e585ca2e8245cc97d038a2602443c243045d22064c58a0d12fd21f6238847510f7138419048658b820474147481985360a6440c47eb8c3216b467f47e78c4e1692357c7eb0fcd190606f83890d521902118c23105ae1abc33948558b2a105a40dc123199e336a3fcc4e106491be62af84f309a91a660c686bc8ccb123c651463589da0c9a300c45f02261192296c24b035513666978384895f163c472411983ca046414543ed87da336a22ec03115b10fb605b8656811705e404542d7817e15141c4418f896601c6018807082d712d4432403f85720b5c4ed818f13ae277c4bc803f139e09fc00582bd08ba21f201fc03f02d627a419a8a0285af277c4bc81ef14060d044f74239830214b20c7c601095e25e433289f313be0ae415d82bd04721afc11d80b90036268c29e84970a9a079c4e783ed03de280c26c869905ae002c0c78635098227f234cc3b90d5e) (ReplayFast.packedGroup 6 0x5f40bc87f4942b03441f5470188861c024f7c06f03e1229608b89ee90c70ddc43147d5914a08b43ea47018c320a5c3bf870116111b160cb81f0895f06a425746758cea1b12508c36f124122963ea82211149283e26e84fe8faf07bc29a430989560c223dac7b50fad24462278afc911f13f424f47b3882a1eca400c2f70d711fbe15781f28fab2444112888e8f831f043df47c599be08b4112887e8f831f3411187c68f6b1f1411187ee8f631ed43d8822d10011ed63e087e88f63242c110889c89b71f5426d87b504461ec2400c22511191f5641387bb044220023e0c7c104461f5244cc897113e102c44c4897882a103444b4a09802600740424a0399d6056412c49e7801a343a4bec01513cd243e302860912f923de25a84fe90cf219c47b8299121d274607380d290a3214450189d11099280e20a840d127d28064bc800493fb131c18149ef93de10e24fbc09506c9218643088c493df10dc1ca846493d306140bd817f0fe5279e27381e691ff006c11f48ed936e23b205ac159016914b629688b282eb20940ba886691fb065c0fa48b591fe0ddc1b688fc90c3218414a88b493b71394192406180c2017c0b84837881220da321c4090c85021e0ab808692c310544ed4785832e06643c289610eed26e60ac89b891170dc444549db8826240a4e8c409108127362ee857893870e642ab49bf86760a1a05ac169016926e60b480b2871f0e3c1fe4255832a066412a447f8a3211fa4dbc2e505c20fe24d6c0fb04b619c44d5c19905ca155424f49a3832e0654363499b871e0fe24bfc49f0d7f0e3c33841cd8d7e0734478494187fe25041fc497d887205842004973838a06bc579496f92de2f140d78bf892df07140dd8b76837307440dc81c316f9116e22d86f492cb03ec12d494580920d924a0c0f5074d19be33781d1038a2b9a337cbc503862c0a1c3c61f0cde0e1a495c40b12551d960668170821303ec12c4101821204043b24211941a33e41084851929e21442058944926f23443e6837311cd06de0e781b716f9148e65e8c830a463202483c94110a224dc208894e91ff242c1b588fe905320a44868411120d258608e829080a30144651486b95b606ec575404d809a21aa3eec7dd06d61fa24a0c941109a103c41d4941882a104c498493d91ce105440848e99002105444e48d58fd21fb445cc4150f7522de3d884150f81221e2fe86090b492206023804504b521c62ba84ba90d7093c0d5484f90d61494427486b97a2149c5e3484f8a462f120a1c14301cd210e0c58cea903717f430485a08dc3168413d46c781260842294c6c70dc214a21aac187028d02ee05d835487770a4c1dd41d985b6076228bc2130a2d1f6630288b68e130894696449b89361c223e7c0291035033e21f80ce8c2b0dec30a46518c3a19423d1c1811969131620284c487db060c1f646ef894a1bba3bfc10b19e91cbe0c18ce082d70f4c0b5472d82f234921c3c61f070d157604a855c87771c2c04083ba8d87055c0b180b287770eec361877f052a1d1a361c29705361cea1ddc7770f160a6439e43a387760e8a35fc8f10382073c57546bd88460c9a35cc58f0d71198e0c48ade8caf0a8c0ef886480c7018c02f86d886b311e4361835883a7044c21a41c7839a074c0e3464588ea02540b846438e5a1cbc24f463b8f46102c3d645e588d211b44a0456390ba22f406c88068a5b0a5442f44c59086213c421840712811306154854e88ff145424f447b8c0a1a5a1f6c22501120df43e78bba87c318842d043ad88e218ea1d1c02d0ac50d562a1822e83b7076c4ef83a306aa117c55f4355874601741aa81db07e2117c0b7815f156a02cc3ec43a380ba0d540ed847302be059c238843b07460fc42ad81490752113c2228938875311cc2388871087a21ca1d1c35503b6277c4ca834715650d560ed89df00ba0ed465b835507462a941968ab28747277c65b855b06aa0ed4239815f02ce11c41f883a31546107449c844f067211344388ab9127a17740a543a38c1e17fc239847508ee245c1b68539127d0d561da8abf154e0fc430785ff08e611d455a8355122e0ddc29c89188743152c1d443358a9a15ca0eec9f7038a290a0edc05d01bf0bc418340dd8176150c6a68cfa816f063435e8d0703b5017602e847508e628344e6847508e628340e28a1080bb279c0e28a388003130425f805d075a12fc260847b090212f42398471000213141728ba107460e841eb854b12fe25bc1d4802f0172005c1748d151a061a1c07f8a1b12ca296405b80de80030eb40ee84bf098211ec24084bd08e6000406e886b066a20341f188d70816235219ac0bd005a03fc23f830514363304121824b14b20fb411740dd80020eb406e886b098212fc0e5847e81bb077425f84c1090212f41828a1b1982011c296824314b221ac05f822f0ce619144d1802d01b9037e4438cc080030eb423d848112de0cd400083e112fe02f40178d1505d21a1c34786a90c8e0b7406f840d024211c4002856d08c5000619a896f0702077425f84c107ce0354000433592de0eb40ee84bf0982190c000c19b0002220419a85e48c8711ec24080bd005e345417486870d520b7420588d6875b12fc26083ab0cae190c1d083ad098a0ebc4b74657897e13041d883bf078e1314474899b10190eb61d584bf09820e8426283b3075a)) (q (ReplayFast.packedGroup 6 0x1c45668023141611b42348595077e00e2038c023004e282c236846919b227142ca83c70073105c358862f149e2a741828a05039625d2011c3b306860ecc0118a0b133a01c41db83830d561acc01c407180e20cac5564071867e0c4456284a3159a2954211849714c2271401786888047282c1a1833f07aa128c195848b00ca008c1e180e500e227e2072c4e11a1601c44fa4023894611bc23483b701fa0e0c0118031005e1aac4fc89d3134a1a940a0852701ca02121eac32b0916265c1ea8993076e19761c186ab0d6612821eac4a308460f0c3448913005e0f544bb448b8946254c4f543b3946a27821bfc46f08d611b4234893905ee24720a2c3c709421ac4359862f0dd6293c0e48cfb14e229740da83b281cb02841bf4027804e12dc29a80e5004e1974290846f08da11a40a2893f145e24820a2ca0b090e009c07281450cba12dc3518521091a122c1a2832f14762914032803b1a1611b4234893f060a297a351c535038a148401d846f08d207444ae86a306fe0d1419780a113f227ac0328b9d1a16021422c89f5076224c2351c6a30c5e293c18289e48cbb12dc50281c5149900e625083bf07620f1c5668ac500722712250c46d08d221521d1c3a312f5051625b8145140a0d244bd4145896e12840a2865c8d3311b423486b110a919764ce852107470e8c2e4c1cb12b10e8e1828989071712fc52785950c5e1be20a2c4b7038a0d2452640e5804e03944cc84b706922b42072c02713fe12dc5688487141603940908345065e2b245548d0b0282051456089c114da17241d140e5804e00ec4ff84b715a2121c505846f08d611b42348a490a4a298c04280a106fe1a8c35386a90cba1a644e08345065e2b2455483df1a162b042a0838b01720392531c065065e2aa2013c02713c22a0451ac1c51469297e07c83fa804f282c52f802714c5299e354838294cb0d045664a6389420cfc4fc895380621a2623684690786165434482e8804f0d0c5318a5f141612844bd8a65076e03f41c18023004e00bc3558693149e0cac246848b090e119c4a9895d134a27944f58049028201945a2802101821062532ca6312f6121c4fa8d0b065627aa344c689082d298e50584a1078601c252fca5f1415249e0248306922711bc235846d12260a7c4934a6187aa326a52fc4a113fe00c407e833f14bd03f61db80fc94bf0d0c1958a5e81fb0ba407e838294bf121c4cc8ac91552342c5604a55959a26745568d0b15890e0e235846d0a820e0a50bc0ad0c8910660198b9d06ba01942138171015a02121d9ca55179e285a1c2c065004103fe236846901fe0ecc20c838514b31aa43584a538d6a1a52528c05f00ca1a5a527c46f08da34321c2c46b08da02f41c24a4b818e0082505ca0b15aa0714528422f8a8a08ba521c625059d290630d8478870f06141c34a3985761614308466189ea33a232dc5130c0118d603586348b7f162c1ff4207840e08ea2c3c4b10cb504ae083812b0cc1026e04d81aa8aa3161c3088551080115262a485470c2108265ce85bf09da0a3a046c08d04111bc6285819f0de116062c0857f093d223e27b888e946f160c2d04a3185ee08140b48368945f0bdc1864a2d8c52210a0a1cb9502862ce2515c56d07c124ce2b283e0837b160c1ff41b1926606c40e481bd16d50ca627083288f8b132c30847c18f8a1f02109c2130042025c0238216879f06bc0e08bf28433065410c4181830220e21d0c3ef07420f9a162c18105890f261e48c3f18ca0f3c5a94933985a24cc5c34a2998c231041dc8b54944f17e430185a09447076c06d46018c4e14e21aac60106aa1192510c4b709fd219e2968866943f0834446488b843e222a50ec94912a2111c43c49e9879e063a1d1c4b10745185611286148073050401c438f8b0e0e3a4cdc587133525ce2858cf288b716dc22d41098b1e0422028c4cf00a106c65f281b1172d24ce0da8bd8921b2c9441bc90d06820d241978b228e6b32045f881b517511cc62cb859918d1190e41b89328c77190c31d87348c87190c398840d0f39190e20a8642925706d45f340eb81d60f0c1e28b58921b2434198834319392436594832b165922764b7886a8df71bec5b083c5075e2d9a41dc83b12612236023888c91271814304840102c210d21e6cb1b036a2c321e5c347069a30f21e4c3cb16b20f245a743cb879a0f2c622486b9722316c0da8be0908b086c449452b8992069a158c52b056120ee422883b08062102422c411125520f6422821b04522272346c83d121914be30d868d0a5d06ce43581b28a53186c294847892c30db449146e784fe2e8a295c6e70a5520e65a486e7107124660cb81f290d706e44b9886a8f43102c48c47338e661e8420587aa911b132465140eb988a0f1c5a7403980720f5407541b381da2bec4468adc81db06cc0768b6a8367072c0d98be4925b2bec0e48adc911b072c0da8aee908b242c10f888c81170a5404548298a2a2e744fb41f783ee20a40df81cb16ed20a65e281b317f11fd61978341187505d63fa81748117041c045482190522584410417593d205d20bec18502fa1cc2158c61d056120f6484840d104920864108824907318742974821881e2082295c61d0a5520de496840b107910164228405106e20e250dca1b067e0cb46454a1b99260cac6474a1983c201e40fa47f593d2) (q (ReplayFast.packedGroup 6 0x266236846901ae24fc2e2809d01fe24a4235893900460dec3f1809503a60dfc1eb809883a703fc234846d1252027406b81d3127e13cc20085c50f3a1e7c23589390046119c18c835b11ee0bec4ab84b90a92127a0e9c46908da24fc1bd87e3012a13cc2e2846b1272008c4fb83690632181447b82fb159a0f5c22a81d310e51006234846d0a320dec3f182f90145054607e849f063210da04ec0d708da11a407f892908d624e422b894300460f7421d879d0f3e15642f885ed127e13cc1bd85cd0fc61bfc04a86f301320c6404e85e50ace15bc2c0847f0006054204ec5f30bda11b423484d30b36027412e884312110fd61e982f2876f108c17940ff81fe0c6e236846911b903fe07f816906360edc2358469129608162c18204876f03fc0b483ab0046164c17b83df1a5208121ccc307193e0c3218dc0ff06360d841cc838306c6108c2c5858302da119c0118549076d0f7e25c8306876f0eac01183a3091a15da1d1c2e300460c0423d4399863603fc1b083b30707180c1fa83b686c305b40b484670c220bdc200842b06c50c6e07f81690c120d841ff430180e212e417dc2fb0601054623382fb02a21844212830194ca29f20a8c9550682255a04cc69701320ac42888a0f02a10bee19f834515090b7e28c830106d103fe01180ff028a0b7c2a582f385ee0eca16fc60907560bdc4a0407185c612d403840ff81fe051617b836881ff008c07f84b905620d6c18340ff804605142a58609136e145428c80ff093d0ac601184b5097202640a8caad06562a120a2c60907660ff41ad841681ff0eac0098b3b053d02762fa815104da0ac204cc32f068229d2034c5fd0bf628c2013c491092a0c0423d402380d211b4234802305ee2372011c30700d20e8c013846d08d20b7c0a28023013a0bdc17d879d12520e541c982ed004211fc18d80990d2d027616f846d08d203fc3ce8929072a0e4c17683d108fe0e2c1b4831b013903fe1cc838d0f3211ea011c069004e008c1d1814514160bcc16f846d08d20c344b88ac101fe0bdc17d82f913821e7449480fd07be00f41bf843506360c7a179c46f08da0c144558a9915820e0c355869305e6010425e8cdd14490516505802700461282072c03d167501a62378469004e008c1d1846d122e1e3c3c88145091601a40728915141612861df83c7159233644e040e5871a0bb424082fd01fa25c4560843101fe0f7c4e040698916051423784690f221e3c23689170746008c01380e5122a0e34176848105fe0bf407e8971158203fc4e08cd9086a01a418fc11700410396245814508de11a43c8878f08da245c1d18023004e282c18683b105fe0bf4560839b0732108c24f831f004200f41df80e48917051418742b184520ac20a2c3a30046009c2458a81028a0d041a18ad104822662245c46f08d21e443c7846d122e0c1401b8b3b09030e344cd88e107f6180c2c5816101f2127c18f843888f711fc1b18369063205a42df849e882f05840b4847b08710ede0b1835d08710ece1fd83f902d218241b443a388d611a4471436586c60d94304816908010e2e1b183650c0a14121bfc431086618142f442ef823a33c20a2caa906562a020a0c90f06c503f62dd85bd093d02be2888696814702541b440398c120d6c20040239416008c1a085210946009c01c832f01460d14057838b14e22a2c1e882ef006e0c32057c4a307162a52051c0391416008c1a0814101fa02bc05140fd877e1a2201cca0b00460d0401c814101fa0d14051414188da11a453d859507620ecc20b40fd807202be0138a0b015e0f1c1d88cd9137502be50585950046148425184a10d6a1acc36d86eb09aa12042b040a3957a0ec41db403980460cbc5058341068a0d2401c8a7514fa26142118d0b092e29844d7814513c100e601183490a42282c25183a300460d14505802700762cec18283d1028202ba011c027004600e405180fd167612ac01b85c912f503f650583ab06fe10ec1e8868909420c1407e80ae86ff282c1d5837f004e0c14245803705be128435886b30c5e19743758a4f07b226244d88cfb14ae066406885550d321a941c68d11065a2a2a34cc47f06c60da4032809d813a00821bfc3ab05be009c50584a10d621aa41c186a307d2264c32e803d06fe0f5435382fb05ee0be434c849f0b762d0c21880c300d20082353c6a5168a10c4219860302c20ff2351ca0b07561284358862f149e1acc37582df004e0f64351899712ee262467d8983065a06642aa898d09c2127c17e82f90d491a8e16f803b061a1a8c1bf839507260e3435282fb08fe294401046a588de11b423489168d4711bc235869905ee0e343c6469988da11a43ce40a38046028c0138a0b006e2cec18283ab068e122c1e886898d32197631786a9149e0e0c548448b952a293c52984a08147008c01c80271416028c66c896307560f641a383b687ab137c2708430876f197455e43b394b20e0a051c02314160d1c05183ab015e128407ec3ab0d621aa41c180fd07a205060e589f881fb072c4fa40af875625b425083d10d62299c4b540a3804600e4186802714162cec051846d08d202bc17b8928815f11bc234891481470cc400780fd014602bc3fc83c7136902be07e806f08da11a417b87e3015e20fc0c3887301b2072c4d240fd878e256a072c3c7137901c6270849e8073) (ReplayFast.packedGroup 6 0xc1401884f1075e0ef41e182d7037606bc5e58bcd02d62f4a16bc2d7038a2fec5fe816b18010b5e5c08b7902d62dea118c46508c602e621183ea807f22942314031860a13c44b7804905c20d0c19f832b09d21354270803f096600c40e281af05d22ff40058b0f0d0e342c0198065173a1aa45fd841b084e0b5c5f681990042032450b8058807f25bc18284f10656135427084e906ba0be423a833f0686012417084bf007e00cc0328b9d03da106c1188b7d16f612942938d0b16f202e401081ef03322db45b4803310ca2dc413f87790efa140422b83bb010902e605c801f08322cdc01782e90d0e1aa41c4829f0a7a01c45c04419806633340568058846325bc18284f10656135427084bf173a106c274835d199207b40328033068600fc23a833f00920b840dd8b83179a07f46858bcb03de21945da85010832140c11880208a070664373874a846302e40648ba304fe15141184501806633f402c44f189e22dcc0dd8bbc89e307140d78bf489d325bc1a1832b09aa090425f81c5035e2c3a26ac4d5038a06bc5fb44d5978206ec5ba4425892e109225fc96f06862c14257c1bb1615128617082fd12fd122e0ad8216890722e43f44481812a023c192447d85c20bf407a83fd073a127a23dc3cf16de06ec5d643cf838a0f3a235c54b00e1119e2fd86090a71116e27d81f2887b01442bd820f0b56283207dc5db11ed018621e87b30092133c681857b00a2065415b82e100ae062c5d9809301f6283403082e481f70bdc405406181f6032c0308020887b08ac49e443798b6165462f4435871e107e28889fc8703317c1e18c3c86b31f9c304860086a7024c10b42f18b060ff20a9c377089e14ba085c435118a201c08584d3000a230c178826502a6229a178c435118a042c26980051186201c178815304e90bc621a88c50216134c00282051186201c20584110b4622fc45e856f0b0611ec17b873506e222ea085c2050126042c66488ba8217201c1788435118a141c1b6835911920d4c102880700aa015c04987530ea21884461861b070213bc36382170d5a07840ef8605115a107c08588c108b603fc21b843908ae0f7c2b18b64883f18143a98751087611242f18af511790e060bf836d0a0e14a421e844f0892102c460885d117a2d1c45f4359900e231427988c302fe11342944205900e0814178c4670009081621a88c5100e11ac461815382fe186c2c2840b082222fc45e80fb07fa1ae4280820507020bc446088bb14560dc428388c915da10fc2d686c106b21adc0a9841e88d7201c4538cc10af609d41328485099a11ac002847b9186201c02b87530ea2102c20885a30b4a22fc45e862107f2120446483d3118210fc6438c2b038a2eaa235c80708cf105446144359186196c0028415100d10b62c78964884b078c13742e585ca28321d8c6ad03e90bd6007805885bb0c9c004866485b313a42128326801318d41078322800f0fc425f82d90b2a0ec42a082dd0012001c17a86950c5e1a4c36e86d7090613c42af42dd8a8212fc25483f10b2a0b7435586a90c6218ca155c455055610b4277864b0cea07ca217c29511b510b60838299025904062238100885712bc2d54069890e01a20a3c14b196e051a1abca230a91053e2398502829b122427f410b862616c4085877f029a1aec0a7869d06ad02660c4809888530fbc35e83ea884309ec2d5441787ba100625c8b3a87eb02f43e7847d0c810f7e01a8a4a876f0f041df8b5887670ecc426836d105d0ece1b58830874716241c5c27b04b1053623c814d08410e1631582ce87070aa4521437f808e08521b2c62b10850d86295853886bf144c680431f84e616142d2422f988a2c7c1a18c5e817f02fc117431b86360d0c1a78cb28637329c1a48ca08633182444682588603138419342fb85e623f203ac02919b618dc03a42f38932123427f4219832e0862172c6710af5042635c805102110b8e15d80f30eca161412b42df806a03a2166c9fb01b6071452342b186ee290214fc5410711058625b8002822f045c0694151885e10a41f341458ade159c24f4141857a146c308411b861e00cc41b40ff82360c7a011c46908de008c467409d80660e1204cc2a701e101a624b8578807334e4300402783160b32011c02300d20c6a011c0230132009c2a5803905ee0d92013c0990046009c25c829e8073027401c83b70131009e04c809d028203fc2338469004e1e641c682f282830b9417182e10281009e23f802708f603f424f83190d2e05b41c18610813b00e404c80ff004611ac23483f5125d00e604c82f70132008c01c854b076500e6235846900721e9c3d2809901fe24bc0a2847f06d205a404e8023076616fc1eb807105f505161ef8022813b11a423580390f4a1e9c04c8023056202741b283630a9611fa04ec2f7013100e604c803905ee0e2a01cc09901fe008c23384690072058c0b6835f06ba15241b086030b1610d41c68799074500e604c80390c0a051201cc09905be0b8c07f802308ce11a401c82f706d2224c1c6842d0f320c040a840398a9610d40b081650072152204cc0ff004611ac236846912721e7c3ce8929013a02644a185690b6e15c423f85ef0632127c1bf82f906d10dfe234846d0f3e1e7407f8929004602644a185710ad211ac49c809d0b6e11fc2f7816306ba10d40e9c3d7060d))))) (q (q (q (ReplayFast.packedGroup 6 0x12be27d8a0911f90a960cc8197054a3342105c199032e0a8c10544ad86ee122e227805288f70204362446b855210f60cb845a884f065c1798a0903e110860ca8bda85e7065c260870b05230bcc0f9411d823a0a4220cc5a30b0a09d21fbc3dd19ad0fd6289831887bf235c1be87c8879f0edc5a9429985322322148c199032e170414843bd94121b12091c12307e9042e20c822b02150e7e0c1839d86fa1c221cdc6270b410d9e27f81f286bf18142f343578c06179a194c62510850c6e138800485eb0ca417a831b00090d560fc81f5053a079a177c2ef08c50ca63ad876108161c9a18fc50904460ddc297431b8ec21054393430b99961582105c111051506360c684ad09ae195466d41cf8416073a0d8c1af03610bf612881aa85eb160c4db42cf84e60b3a168c37709e614ba113c57b0ced082e14d885a839f196442d41b7812a02ca0d7c3cf036e11ea018c031035e12ba018cb0f038a2c12004c009006107060f780b28253137426f8610822f122c6614071890a0c2a036c2fd00c3163c4d6400980a20024311857b00da0544312831f000a073c03040098012045c02885130a72189c002835f00e225e208bc06d0012045c028857b03820b94506858f07ee089c3b5832902a204a40d485ab04e60b44105800485a323541688847129a10544a442d191a20dbc1898cab038a2efa113c06d05a205460a8822685c312d416bc54b0af1089e46282270f990b460e08a0d05ca15ec0288129035216ac13980050416241a030c06111cd082e03681cf80c208ac3e541c1809201b402c80111a6e002408b8051060a0bdc1b384e109fe23dc2448429074a1bec46c822b0f910546114822b0f8d01c62bd867100a2144c29c8627099e01c208bc04900da0bd2085c2290fa5031e134849f09c61b62038c4f909ea26ac210406d8092133c0ca800905c2015c0288093018e2ecc36189b900e2008428b81e10c1217f4289851d00da0b94506846b0b42042c08b890682171dac43d407180a2024c06380b302e626e45d982e10092065468984cf1a06015c2bd810f00120274182801b02a22cf436681d702160b94338836700e207040e783e5085210ec06a82dd08ae04ac114820480e301c42c4854d0a92095c2cf827a839f042c2bd800900a2015c04980c713721b0c5d982e10092065468984cf1a06043c18281c1039e045c2d18bcf13a1073e338883b01ce1bea0e0c2d10cc217ec2fc82370aad045e114882082170c140048051013a045c1b380490036065417083df099e11ac2148151167a07ac02b82f701261b340638bb31a26340c2bd810f05ba0e7c33081c1084e042c43041c19076042e114810a822f012400d819505c20f7c004805102a22cf40f5805701261b340638d13099e340c2bd810f013a0c14506858f07220e741cd847d0cc20ca427e83551766042c08b822910c1054602880c717660654004809d0c1217f4106851d05ca2834068847d087a12d437040c78af601440ca804905c2339407980c6821f043c0c38171016601dc07b411794363254646834d1641027626e84e31679002602482e10a0a073c04e80570012146a063c049099e340c00d8093057a02b41d680cb05ba01361b382e48013006c06381cf038200c42678bcf009a054408b82e500120d9a0a8c0310382133c66082510092340c0e7809d01260af428282e10196062c056818704f6082c59e86cd03f2078c0a882ae841708340fa40c7839e027404982bd03821414024820b018e031406080c30636085c26382d686370af418282e1099e3304172825106ce083c50b864509da2ecc0c3827b01ce05142d084bb0bf2155c65d420b839e02740498057057a0704282804905c200c407184cf009a043c0c38d0302e1054628083e0813b012402c8151013a149c18280330635046e1bb837b06da1f6a04ec04902a20c1404e811b00b10276018850500920b841058a0d05ca1ab40fa809d07362e92105c031099e070466081510a6a0bdc10583790fca0d5c205850686af09cc3dd840d0a6d082e49f87e9044e242c139884d081a253a0a8c049077a14a40e781c10a0a0c1402482e1006206742678bcf19821b2c12180591a6e003c0fc81f502a2078c164820b063614d40e2884f16822e7c5dc83c501ba10640a28bc8841707e4164827a82a334dc6608251009a067415e81f903ea078c0ef820b143e05c41ab8273054e0aa4165811f0c2203f40a8887086af07e413d835707c20abc09b86f686af167c2808a3906ae0abc08985c28a530124329451b943200820e7c0510061070618281c1039e2ebc5d383411751073e0e28c7b19020d0464441c1860a24940e781c1177a0d045e242619152204413088c4896712cc4208411127d141e3dd8227104d14160ca803085e303d4178450380d607d2280c5650ad6127a274c2a71a39132e47383790f9912fe314831e8967239c2058810883310643f04427884e2d741e18b5e884f0f141e38c908833089c482412b90c204ac43c87f7081621d2095c12b128e25442058852825704ac47c88fb081620721dec01100b10eee02480588607132c2c1830286370c6c59a831b16620c6c1a08b2680630c14018896f09e20d041aec35d037607145bf435d97a206bc5ff42d785ae09dc13d842d0316191418142d785e20c0c322818b04ea05ae2c2825a8063) (ReplayFast.packedGroup 6 0x16b422387eb0cf61a7c33486d10dda173c254862d12e6029c261853f02f10afe03987a2856312d44e642ab880a1314321429b889a0b4214ac54b07ae0e92148c4c70f8900e617a8038818f0bd4063410f85ea043a142c2f50a010a0e17a888e84df0bd4212414585ea051207ec2f501f903fe17a80fe84d30bd44ec421385ea084a129c2f50b01092617a866084670bd4119424785ea11fa108c2f515e9080e17a851681230bd404841ff85ea09a20a1c2f519c9040617a8d3881f30bd413740f785ea1c1a074c2f50b65037617a80f681770bd407c402185ea0082050c2f5093d01d600c83ab01d2008c5cd83c7077e050a00cc1950366007c00c80130176016c59c80590202038a02dc0e9032a06cc011801f0032004c101807503fe06d4634805901c612c40508121027e016c58d4075840606540d98023003e00640098be51696129c02c80e30142048409f8b0d00b7016c03a40bb81d206540d9809f033208440cf80dd005a06d41238c1b18d202ec25886730d22345c02082e918960c1462040dd83322e5c5c280dd1735091e01681b5183631a42a18705017612c4206830a842306640ca8b6b17ca2f5c5f4802d0b2a0762074c19501d206c2101c195032e301c0da8bd481d306540cc80e904ee10b40e9c49d091a126424a863a81d3004c0ca802301de177c04f8199003e15b40748203033e07fc0e98b9507821dc43cc872b085a102c3cb41d3836a074c6314203832a2f8c5a581d387821d5a077c49d091a15cc2bc859d01de074c0ca8b6b091a12740d9857907561db4392875f08161d641018305031e2f72101c19507f223841e9875d087e2f8a0e9c1950366004c00c80590046027c00e8009043e080c0e987330aba0c1c29a83dd03de2dec3fc8031067613520e9c1d307f1080e0ca81b300120eac392875f031e102c278875907ae0fe2100c2a7004503be04f819f004603bc1648b2b0e9907fe59c81b516a903be0ca81b30026006402c802304ea05ac4dc81ef113a14d407741fd80460a94156873a83e700b40ecc5430b0d05ae0cc819502d5073e15f81ce837308743784153893a054a0c8c629059d05f62bf8932812f0bd40fd809f012d05ee41480a282f306440ec41538b12126a076c1b901d904b61078210820304040ca889c820301bc011849902020a9c04082a31a3e23f424084ef00460a4c3d7877b0f0e16bc0be8d05068e0cb458b410199fa0dac3aa406f855a008e037847b004503be3b183770ebd01be14d80230202272c037809f032e1d7c388876301de04b2037c197013e1c543c486c503e601bc27787870c360e7a096c1850d8a07cc037839c8207027c10d821f0f11022e0ac825a8047109c3a887370332065c0808cd100460a543a74023832e0404045802302061ce4213845b0ede027c09687748207008c0cc819702023344081873b02a6109c3bb41538332065c0808cd1013e0a6c3be812d844612b2081c199032a040c5f582470502008c0cb817b03e605e408084fb077a1b14179806f0e7a054c3c4812d19da0ac20aac66d0cd6055412485f682f7040c210809f04460a6c3b14103848e008c0bc81fd013e0804101846902020ad40cb82810206116c0774179830a060c0bd873d05e61c3a077c61b0ec5008e04582470332065c0808cd1013e0ad40ca877b0e861dcc08381fd077a07cc179829b09de1e1c3d5865102f21874284822300462f6c10081028117091c0cc81970202334404f828501de1e1c3bd874305361eac28482230c3a10bc34189ef03320654216879d08da065c0808cd10ef6027c15a808b0876114c22287990f4a16dc16387ad0afa1b5414181fc81df0a14077824703fe0a040fe41ff8332065c0808cd104a503be123809f032a03bc0ff820117b5094e148873a82a7113c39e40ef88d20a140cc8195013e0ad414d891909de054c10d8185110a1a040aa80ef04a6096c2c2827a82a7027c39e878902f6142410f8152853710f408042858032004c179805906e5091e08082470a9e0ef2123c29b0202027c0cb82470f0e1d0c14a81f3180613ec11187aa848f0a6c08081970d8a07cc27d875100de027c14282950e8a088c1bb8246850b040404f848d032e004c60182230e8a0a1422787a9181e176c22b8c110f362cec1e18c0c853706640cb810119a21cec3bd8199032e040466882918eee05ec0cc81970202334404f81f309de13ec3be844f063d08e6148845104710a463a0843f0e8508e622387a4841716a42d685af0f090406148876d0d8a0404040820b00de027c3a787110112088411c83790ebd040630c86c500de0a6c39b817902021d7408e82ab0e9d0a6e14d873683fb027c0cc8195032e302460a81fd17d50a46148875082fb05f43c3817f0e510a46179819707e60a421cec4ef07390fce315866307790dd603784ba86e706540d9427f87e61c6a123c199032e091660c827f1809040e1418245048e1b4a04fc749032a065c0818749013e268c26b850506ea1c841b987928a0b1d240cb81951346004c32f8cad0ec608ac38844d78e92268c0ca819700261eac38f822b06ea197c656437d8f0e1ca4205878286eb1d2404f837509ae1c7a1bac749013e0df41ba878e89bb1cbc02984d786e21c5a10cc49d091a15e42d0409f813e147410c4101832e07cc0f884ef00de040225dc4ef11f9)) (q (ReplayFast.packedGroup 6 0x77662c8c4d0672317208fc11f01bd076e05d83fa839b2d5c0f98c1c838f06a459f88e4837f2c5461e83311875041608287f518aa0cac62140f381e6034a0dcc16317622b9428a836882e300d40b840e18b720a842f340018002038206bc00101ad067e0008290833700041034129800204a2087c001021d05060008140832f00041714193800215420c2c0011471060e00088d281970004065418180020b4a0bbc0011a4d05c6000853a824b000466641138002184206fc00102e1036e12e81c7039a24b202ec8250806208a000c00101b60174195811301be071451e4113800201741a1834110fa0ed44cf40df80ba0004195834108e211d4503887b13d9017606f80db00ba06d44f840df80020b9c06f40018bfe05dc305818100020b3408981850b42036c01b8cd707a211d4238887b0c1e11cc29c812503ba01741f8885109a6060a003c4a3000d06162ff81770c16168406d8185197e2aea0c2c5ff02ee182c2d0860f0a66036c23a81850a422b5c2ca886312c106162ff81770c161684307853308e621420c1c47308e211d448d893b06da0c4c551418182ee17fc30585a102ee2a2465f80da82ef05dc06d8a23036a278a089c1810bfe182c06d85a10226076a0c0c473140105e6153827a82ef000422f82cc82df124466941678f721edc20487bc82bf0034327415587e201046978a12829300d4071404187e20102014c0290b0d04960dd81b513a9044e0ce89a7037e257a083c5c7126900060838125065a0ccc53c8107024a0cb406d800100ba2a3c18280db037e25a2000c113020e049419d832d05b6036c00085ff0c1611c423a899109560eac0aa8abb0b42128c2ca81491566212c4e7880d14b6064c2a18cfb0dd21b3c18a8317123d052623984710291055651188cd13be2acc20e80bd07e213640204149883a0f6a089c113020f11c423a887d020e0c82092c12514ee0cfc5514125824a05bc2ff815f0292123c24384970932044c5518347131e11dc0f78cc3147a031c41e414981b60524551852714790526092843b0c0e17fc239814912ce0c1401b811315462a3425b834708ee2cec27f898f127e07bc1f885e707ae2a920a4c0db039627b2092c60f0bfe14e2029c87700a623aa089c113068a0ce45514113955e0cb455c4107891e11c423a8849174a0c8c083801513ae340c089812506a2262c4d089950952001c06d41258876267c0cd80d507d1044e083843b02be059c1f181490226271c563899f153e0fc409283a882270d141a88990820f041c5438351130d041e1a5834d133d03b640c87f1052e1fca007c00f0c91035e01980e080c30184054c0510d7102960448833081220b2044c40b13e501ce1ec896280df113422188e280a7217c22388e280271c44009876d00de1d8c01182a90ea20ab4029873680df008c15684ae802701bc04f8711044208943b180130ea101be388809f0112008c149875f00de204c3a882a70e6d01be1bc819680a718740118293013e0dec15f40138c56035c029801306de0de43c740538e2e004c1b5871e8027008c149809f002614240298073044a0224052806f030202a41a884dc814b060c04482250c361a8434d863f0d821b7c052847906a2154a037c073002601bc08382c100a6027c30d80ed0dca154c19c833d07d9041e083802281db027c01180ed020f1e54154878081db060c04482250c7a029430d86c908f20cec160407380de008c391807305521c52053c38d07f501ce38b8053013e004c28480230526088c26e8885030a20e4340869f06720a1a037c7110026014c04f82250a12060c14d4053813e004c284802305261c44112808900de014c3c3406f80de004c01182a70a3e282417d406f80460aa4039802300de0ab439f406f813e1c440448013044a01cc2848023052601bc39e861d030202a416286810d3e0cf416040738e3e008c03982a900261d4404f8089044a1424011829300a501ce00987af0c2a027a029c18106ea02a2009c0ed00261c443af802300a601cc053829d0e9d029e3c08777054a029a039c0230526027c110848a80a7008c149809f0e7607f408e829d0e8e1cf411c822100a5004e388811301da1d8c00e80130ebe0554235817700460a4c27780730c7216d437681070e8e16bc30b844d0ba1041e0118293020e2442039c183013e022405280730e6d055613e80ed00460abc07684af0ec5044e07687370ebe1c443b1811308d6338c3b64113813e1c4411080ed0ec612bc671878a81db008c153817900460a4c04f80ed0e2e1c7c38a846f0a16187c44280530d0219f421d869f050e25cc188806f0e46112c21f87190e3a044c08e84330e260e3413f82b281db008c0768155033e0ab43d7419f8046067c1568794833f027c01182930c3e1e8c44286810d3e26fc029415580460ab43c540ed82aa03b40cf876f032a0664216837c833f008c149819681db008c149809f032a1e1c30c82c50d0218f4076868482ab008c149809f02aa1e1c3c78619058a19f433481b882ab008c1498155032f1134029415580461e040aa82a30eed055604f850b0416185c0c1846901120ad40cc8195032e067c0dc8bd517ae0a040aa4179813e080438882210ea105de04288fc814f027c285846f0e6e05dc3b6802305260ad4157875104fa047411086190e5a1d74340867d0cfe) (q (ReplayFast.packedGroup 6 0x1fb212ac255043e08ac45b425589060874474424d848e0da210bc1ff042d06860d082028493086c42c4237843e215a119c20f00a108865ee81b51715085659980470e1a024c10a4205834602820f0c4e303e1053624b814c80230044695418189c62882098c59d02520512061c0c30262060209ac2731405031e09a80c6837f143c167413d890e09ba07cc13501f10386270848080eb1894070405b80b601d209ac9a30025048e21183d1090e0c9c00d8489074d044e2708428816b08a4445406d80da1ae2030c02d024500e603f8535002613e4030803300b2012405a8627007214e424882bc81af04f406b40b580fe01840198059008e0124022800f0a6a021404c84f909ea004c0898279054a0e8c05a411380fe0184080c0330375035e09a80d6816b13e403f80130492040426840618a6a13e403f800f0026018431380390a72124428889db059e0e64182811280c314d427a807f09f202d40df82771a021444289850f062e01840e0c167113a0dbc1bc87df105e103448b41bf84f602d2061c14901860602044c46501120f24437831510d902d603f80b5006e06ee02c8047036106de1468c26816b14d405a862b070a33ac0f5815b05aa0c1c02881b082eb0c1c089c009020f0bcc0df8c4d066e2c6205ac35904da0c4a044c22f16a630fc4f48b94810f30fc6228c43187a11dc083407f810e01fc2c28627011214d432d85390a1e044c67780b1016a008c12d82cf00a20c22089c07f0c4e14e429a80870b0a0224440805702260c5c03c81ef015a02ac011831e8227021c03f85850c4e022429c89b9062e096a084c25704aa037203fc11300f201fc044808702ea008c38580dd021105d63eb81138162022404389b908ce095c12d83171a0209ea084c27b05cd03360668b1d13ba2c62066c0cd187a0d3c62e40cd86920d0c621408d8376309a044c535040a021c15d808900f2066403f80dd09f213d415281ef0e1609ec12c80db033202b40558047019a037a044c0890a22180404481b70aba02c4024818b137213e4043819909ea0a9413d825900a2133c10781e10492015c0a94089833213d40e082210112070427c8087033213d415289b9016209641fa804703e2015c119808d0406024c0d18237018d023666e81e7092223fa044c0b103d62ba40e0836509f2021c0cc84f5054a13ec15d89b90fb2096418c8113033a0144309829309de02241368109011a02941b5824c811b05d416b868d058619f4334821b011a233a044c6c30546347c21581a9090210e41368089049b2ea461381c5838a3202044c28d049a0dac160808904361fea126c8c304360932146cc2506622c42126c8891122226c38088a08383021c0e084f9033213d415280390a9a0e6a102c62709f2066401c85390a9a206a0e0c087049a092c27c819909ea0a941c5862b19ce088c134805705c503360668142837730bc1a08c20810f33dc04340ed819a037a043c535040a03b40dd81c103da1f6404342058fae06ea0e0c53503de07b43ec8023051a0a3c0668055028506ee05880ed038219340dd40ed8382036c07681c10a6a07b457481bb8e1a06c2076c0ed0161069604781e681db07041b2834d04c614d40e08365034a0abc27c834d01da1c3466084910ae6001410281cf052106960e08055198e06940d840ed86ca1cd40dd88671372119c1b28313060a15741ff836b011203b441a41bb97de307c0dd8c7286270c1c004831286c330841a18b1084cb0994415434d83820d621a5c52d11850c5622984551269021e043828e85330a6445640bb81760ff20e0c1c1098209d216dc3e701960e820e0c2770c4e196c1b081c103650af616783988383119c1cd834b01de119c1cd80570a6a13e427a86270a720af416d8d0903160c540e0434b88ce0e6c02a86270a7214444fe80ef05b5053e0a7811284a7094c515434584a60f8203ec25305a6174c089407780ee01f4010423184620fba19cc6ad051d0af631382bd0a710c2e2db811285b7143c02b830b060d05de0ce81a7001605da0c6c2db031902a6054842c86670e3c4fe432b80ee01f418f4321916222cc57088ae863f0aec06e802101be033412d426584ca23ca06dc0db11e10b8e11b80908327064c2df80a084db09b400240f581ea0b8a136c27104da201a18bc51311190c5623e809086272c44613834318410c461e68b0686170b3c20042fd8ada2cea05fcca5017d0bd65c48c3703962bda179c1bf06860cac58b42e788ce095a171c39107f50b5e3ff8897113d0b4e12985a085a3094c1cd42cf8a1a0a12166c87714390b1e152811284ff005413f42bd84ea221a04fc51303f6027c15e862704a6044a162c009060d06ae0bb81aa84ff003413f414f829e162c05042c18112207a15fc9011206102c404405d80ba10442038908856b11241c342b381fa270a156c0cb07490a962c685890141059e3578166850b051440d41418c4207ec04f859d02820a12150c0051012105446b429b8b3a167c08940d386ee1f2a04bc0d3012d0a4614885990b2e3262148cc770b2a31ca143c6ad12190a0626682fc84ff005c109427d82c6056c0a5423987be23620e1c1c503862bfa111c18b016506b612581ac84431f9c2d184b504a5082e0218944840f12e41eb82d68403313c6238bdf02aa305a0b6c15d02da02ca0fec0fd0861) (ReplayFast.packedGroup 6 0x6bc1148093167a0dfc30485fd0d721694428417380b2011c0d7412d822600a401c812d02e604ac516821b06360eca095c30502560b520b9c03716220d1c1a48c2b185e0fdc2d18257000904b60898037005206ea095c0a3110e09b2012cbb3004e0ca4012816103e9044e162802906c20b8c0e48b0706862e2a087c4b50bba1594011824700f9039e27681f481ab30841e28b4c818b1fe401840b98c4a0c2a014c031051200a415b80b904aa00dc18280310026003c02c81f90086031205cc289005209cc15b803101721b0c4dc8bb30316088c3868645011e1fe412480cc81730a2401482730062003c0fc82270e1a0c1c004831106860882014c289006200e413a8585022626e402b816b00520c1405c81c1012a03161b482850802206a05cc16103b20f82014c2c503ca00c4014806b022609d414489b902d60aec02b8055012a043c00d8149063a161401c81a480530b1413a8289022626e40b5805700aa008415d81e5012a043c0188039019a1384180802901ce0c1c044c0cd05f203dc0be80888053033427082bb13721b0c3228173100216142c983ab072a0b0c05c83e5018a035421d845704b601c4183805106b61c0c09682af03ae04ac1bb886700522e220f2c2750512044c4dc816b00ae015415d80310072079400d808f021e052416286ad0b0a033427081a5819a07c40d283e1011102e627082c301720fba0f2c6ad13b61fe459e80b50199044e0078289006200e40fc81131352099411c8305006e2cec02c84b900860792132c00911561f0211cc0cd09c20c1c066801305f203dc11c4113802600c401a8305006e0a141434035806200e401a80cd0012099201ac00f09c20b0c0898035057d0b0e2b688f6851300c413d82b704aa09ec13b80310072003c0fc80c305860a2440082aa85870c1435c82e6851300e4018800f03f2004c10280cd05ce002435c4205840a044a061c0350776030a012c29d004908e60758238850f17841b4428589ca1464142425593721b0c0c586450446023c0fc421b812a088a061c011056e00d40a480590312010c06183690bfa3512102c4e111ee12d431285690ba6091c13541f98d5a1fe40fa41e590360da20ecc4b905fa058204ec26f013907061d880308237046c49b41a58bba23da0bac8c50436220a052c8e706d6234204ec8cb11ae0dc446c406980d223da048cc3d1722317c4f48b50806302940e080910586027404881c1014a05b40ba862103ea07e412a8287006105d60488039038205d404e81f503f2076441e8103060a27dc01b80b50062011c66e848f034a0814157844f03ca0a24010803f062632c20d2cd1f0546069204ec0910382029404e82c3976612fc3868030813b05d425b8091006e029401c8103013a188427b82fd05a50276048809d0061024604882f2850f011c50f81aa84ab175451341ab830a06aa0ecccc703be0aba048c1c1014a05d401b803903b22ecc25f870d098218a433184b709fe0bec26f8091007e0c4444e8331068e31420ecc175096e00dc05281d9167628ac2b6841883b30274188889d06620a1c5c781b517bd02760ba84b7038200e404e84fe838b076460c40a5838a0294018c96f09aa0cc401841c5814a00240e089f7038908ae26084fe838b26e400481c5007206dc5d9822309823374047848f00e20d520e2c6b90df906de13d885104da08a445a8107838a2ea2052c22b0382041c18289f7137200e405286b907fe09dc2fd81b71086098a115c107038200e417984b7013a13fc260827b04da06da062c0c51429070618b803700b2082c1618037002600e402c80470382010c11584b91676159c10b821c8457004400780391036084c10e41c1807208ac01b8059008e0702115c03700b2011400483ff0c12095210ec323043a08ac44143238f9a087c3df4317858a0b0a09ac6290b0a04d20aac15517250b0e01c8107060a00dc02c80470416004c18b82c3063309fc4354317814a1ae413b81b0853713ac273829a84cf099c4024315992e0a6a098c59f02610c4e654833d165d064e298819286131b0c3b3836885e70c2418982f316390c4e1a4832f162d0c2658c8c4d067a3172179c33118a909fe1d9811b0fba09fc50842e782ce0dec428409d891e027466e427f86d61e8212ac03700b209fc12a40a590a2029444e42c79632313419d8c58814b0a1c052836d09a6248a143cb1b0662314a135c2bb058d09963e0828703e9097e49284f304ca09ac12f8816850f22ac143428d98422e1c146818e85c7310458d834318b509261ae84f1069e00c20bec17d050508de27e807c8463276c19283230b7a0a6a113c227115508161248229046d02d641e88b5016a0dac4224089820e08c404441e383c6081212ccc6d065e31d202ec05d04b10b561d9826b11690afe493805880bb017411484b284b320ec11482be83e709640da81f2839b2e640e68c6a83e72d5463481f318350b3e5a88b9118be30641e381f28587160c0de88ed1372003a160c521057b24ac5cc4249849221a2048c09104450a461c981fc851f30845a683b918510a364e48c3084f3003c00882130f8101f6310807c805330e461a8541187200a4589426f876e0f3c1e38c6484b32d2c5f481f317ad08861108c40814b0dc405242578e6230b42ca8c3084ab095412b821f04561f0a12bc8a3043a)))) (q (q (ReplayFast.packedGroup 6 0x6c400f80270002001c05580ad00aa00b401982750b0a01e418f8039891a018459d400f83e6003a014c0ab015a01da00fc01f005a06c200fc007000202ac0568055005a009c13a82bb0b0a007c0b8832b027e008a00fc02704ea161415d8001000e02ac056805500fe00b4019808100f20c7c0cc8023085a07bc00f849d00320ab40208a28803f008c00f8a2b005204741574001800e00cc02c8001004e18a433189e68003009c0008887000e00cc02c8049008a06f4021802d00720da413c8318801f2e345b5815517090006003803300b201240138307007e003c01980850ab62d8c000403f84ea001c0198059004e011401682bb0b0a00fc12d40418146022201fc007006601640218045001e021406b803f004e001c019803900b201241838043005a01041cc84b910360da40174041804e001c0078033010a00e402c8049060e01140de8043002200b4020868b052a04445788209041609fc44e404187d2206c51381c703520da40dc8338807f04ec09980de805f046c44e402d804e001c019804700b202b40168629165600bc661402d800e00cc0238059015a02ac599819502860204013807f0082221c68d819703561c3410a857b0c4222ac0ef81ed03d21ab418388a5007e00b4026825f04c101362918861059a31c2016c02d03b9010613a80470502001c0198059032a050c0138b33015a02ac06582f1014e049403c808100fe093c07983ad022a0b74018817b00b6010402e804c80b7011c66e848500ce0e6451580710fdd01361838593008211841cc84b9013a0b3a020c09314560fa4513803e80630134028402d80fe04ac615832d1849009e01681b104ee009c182806a805f07a410a402d805e001c0ca8055028600b403c80ab015a009c1828033032a0adc06581db140100b60168041005e01fc016800700aa009c182808104f600c4131870d042a089c0ef81ed03d21ab4291886104b231ba018c007015a02ac599807f0206050c03c80330d7203741d6817b036d00b613d81b104f600c4003802f015602b402a81950286049406580a700b6098c386821519822d346148c13044e07b435684bd0a8a2e1c6178c25005a063202dc007005e02b4055819500aa050c0538079004e0c1401986b902a60424304858d19ba2cf40f182eb0555015e633832f18a500be003803300b2279c01380b30072001c0198059008e003c00983050cc617ec476802e808309ec0d7402f85ce2272013c00700ae09dc0178041004e016c0f48215035d016e0038277004e0234047800480830b141368007005e02ac056805500ae09dc5198c21010205c404680230286032c147818f170d00be02b8277000e00cc007802f09d20212017c02f00720542017c26d000e00cc02c805704ee30b44f38c21000e00cc02c804717b201246118a33024200045a680d5005e1bbc343868f0c5e191c0208c29047a124c6094057858a026400382430576015405680ab010205c405a84c100f200cc02d814301ba032c1d6867100ae0b6c155405b8e4a1cdc02d80d9003102d613d826d185a30845a684a5005e023401181430196029c1478c29182602fc174408d83de023204cc0b3000e00cc02c8013001e037400880b513ce010c01981891396026433181830bf617f44408213047e125c24481e706cd02d605980070066016415389e6816709ec080800680ef04940b8813f004601da053c0c901d9028e160889c800300cc09781390001024e2b3856f0576085c0ff81a30db20a6c0a2408f84e2099a044c4b3107501f647388110816237a035c6b9140101861d5801880af0aec06e83ad01be0434231403587560fac2d18c9701960064010403184da28ca014c4630741009615b82c9053a047a00ec4c900f9001e018801d0a0600c40148007003a00d40738305004a0c9405188ab111a25ba003c01d004a3174014830518b6312458c803700620d4462c841718be001c62b83d102462cea00ec029006e0c140128031007213840b084b71676007401a80e104560154081805700d607c42ec85dd05a609ec136810680af0c043fc802108ae0e541844035805200dc0128034803b00e4014803102c200dc25b8b3b09c20c140128a3f006a26e402b801d00d607c42ec85dd03260b4c500405781c226e436184b706021fe422b80a706122d0c05183d7048e206c0e9403580b2011c44e4029858a033401a80290446023c10d80c4806b00945c88035184e072462d4035819a00945c8803109c2003c009802900720c9406184e1064a316c18382f7006a09cc0da857b17c100d6270832504ee0814155402b82ea08a410f887e80530b14012802904da097458c8031007203341e584e118b203ec2d14029804a309c0148031019a138424080b3030e009413d82750b0a26e40b58039006a03345c88593163230f40158057060e0be404480f71366317c1c081c4806b033427087f90d5a006c0a481a4805300940188039001e00a413680cd0ff2138412e8a3f0b46043c47b40298022003c0128c3d163200c4613827b019a0f2c18084e118b2106c5c886bd18ae00d41d782df08ba2d4434380bd00c21aa41c48c33053e14f4158822e804b00c401c8029022600dc0968173004a00a40898305006e04b40b980931156028c44681ae812700e4018802902260c1401b812d02e605b435688b5016a) (ReplayFast.packedGroup 6 0x3c468081590a22012412d40058002001400f80f102b6056431581d5002213e4009830f05da00244f3808500ca34041868269015e0cca004c0110026002400284f909ea007c315838504ee008c18782ed054a03c40ac815703e2340418682690a22144c199801b007e25f2011c005003e07540af80f102b218ac00884f900263404186843504d1006e0248051179e14440d0801b03c5007e000800904f6036a00dc39701e5006668083990a2600a420f4011801200aa002c0050013004c00c8011001213dc27e82528013004c2d18a2700d6000c25b81910c5201f400081770011006600c84fd01110066009801100d612ac0c081f0802313e427a82d08013009c0fb4005804600b4002806b096e13fc27184df118e283c0018189003605840f8808309560024013801102961bd40b1869706420064031821c8033091461940118106004c1e8801e80130014035802d096e13fc271802309be231c0a68010800b008c68e8005005e00b4013803b007a195c01880190012321463785cb18fd006660f8c31185600642e580328063008c0178d1d006226040a8828c807b008c68e8005005e00c40168151008500ee01780231a3a001401680310f82307c618803b1856172c01e4043807630ac037803d806623aa01dc981051900ce20a8814806300b40118005005e347401382570f8200f42718a21006100be0118d1d04d900b601180411396000a011c02300d612dc0b084ff141e138c0f8866713ce00ec042820300be00b434b802e804700cc01183828083000406d4033800600ca01ec1fb03e2083c1208c7d16b62ea460580b7190900ce002815104ad00c65ad8c85175227a463c402980da1ae40d680a8804701ac25b84f7002609dc15280030c4a330c0ac815b140217ac03686b91a66092c02480a10082008a00dc003002601ac25b803d00e6006c4e584ff09c6007e1538a010cc607c42fd807b0175006e001801b05960adc03584b7055213fc094898100e60f540a6807101ca00f4071801f04a2008600081b2803f164407a830505ee046c0298076803701ac01e801b0cce038a00dc06b096e00f44d980e300360304043806b0006260403982b7002612dc27b8043008a189405c807500b60c9c0198cc30922056c00f80210db20172010c1e7022e078c13b40098fa223bc11688c8800701ac00481eb011a05840f78003004205441634003896e000c1828060804301ac0468071005200240f58161004230145a88c5f189a2e4405b807903f621ac12581a6804310ec046814d00d612dc507802900120a4c0f5816109de097401082ed07a200c41518459026e019c07c86d9112a0162018c2ef055d0086149810b0042015415a8411100d00863e582b50f8d002603584b7006213fc27184df141e0584004827b0b2600a400981f1095600ec1f480630f82023c11e81c7035203440c286b905fe0082031c0630db209f40424031801209ec3108a270bcd002603584b7011a13fc27184df029a01c40b0815104f6164c0148009095600ec1e88031118e023c008c895047e00440d9408f804e0b3a018c01313ce00c4231408d80d612dc13d8089802613dc1a2400980d609ec00984b710362d8c004808783c213fa03ec4ff00e2053409e809b018d008665c802080f310dc1674077995e2c040e58bc2805301ac03b827b04ea1614515816100020f6401481b280ef258c035401f8d2e046c163400380260534001801f0235019e03387b109b60e1c0bf80cf0cf216bc47a403181fe00c2035c001061d017602e8167044a2142015c02b054100d62eb803480cf1f543da405d85ae226402e8802807f08d401f4061823608cc0d9405d881210543fe402d80e200b202ac8c3045a239a00ec14d00e20154034400b833a002c27b84fd003a05f202dc28301d2155a01fc119007d01660b4809680af19bc5c88c5b03962be202ac1310ed101360e7829910b501262bd84a11419011e1bb8860808b17f41af40438bf60d5a019c03307f9010615984608047008c27e80e90bcd00fe06e825a803300644614039896a13dc1088006806b15a42e9819f050500ce30186090c1a053a013c027099500c607e8438805b279c651402b800a103c209880e805300c4186402786f6034a00fc24706c50066459829711d5003e1bb836d119d002627b8236800f175c2e9826a8003001c013802d000201fc05680ab003e0adc3148a2d1986003c0048019098207bc0148399097200aa014c2eb0066159c03c80ef049a08c4014403380fe00ae51b889d06ba149403e4029913a0d7419784d480330b14007c001004e007c5168007015a18a46618055056e00a40168135015600cc0158305010201e426081ef053a00641cc8465097209bc007401987560bac007856707ae08ec00c824d0462227401a8056801f164c40d819b00720084065800e806b080419782bc80570004013801f145a001c05686291986015415b8029005a04d4055807f00660c1c0408079098207bc14e802b08ca00d42ce82190042032c17880410442227419f8c62806b164c40d80eb0122066c0438341039900ae03c83ab005600d400c8142806b032c1f3810504620b641ad83148057206c2d0803514a20c0a00fc0270002001c05580ad00aa01fc0168033003e040c03c803f04ea221c1a9802a807f161418f401f805a)) (q (ReplayFast.packedGroup 4 0x11c1a54009824e1b8a001c07f0005001e00080b0800b003c05240038a6a000406d8007000a0024003806b096e283c27f84df00160c5403584b7000e01c40008013000609cc03e81a70365002e03584b7000e13fc002800104ee09ec15d82cb025209440d94009855217740014007800e189c03580130a7206fc00084b709ea1f6404f86270a72143c59d800d194606ca003c27b04ee13d403584b7000e2cec0068018800f09ec315800502f2001c13b84f500d612dc00080131a0209a4288850f0d7e0c3420f8015002e013c025832505220092003c4fb08ca01ac13b83d1003900160208009000a002c00985d309ee050403585d7096a006c00382a500721104008827b041a022c661401b8ba613dc0a08276801701040028009096a004c035801b0ada002c59d8037036500763388a00803709ec0098005096a002427b8277054a0aec000806b0bae330c0ac801b167615dc220800d02dd006e0048005002600d4186400980120102008c4ab03e100260048005002601ac034820702c212d41ee83e300e200740fe82b702ca057415c8147002100260048040802301340298a6a8013000400480050aea189c25a82e10a720e6428882e50365002600080090c4e004c00284b50ace09a2004c4f5000a12d40098769066a151c186827b04ee) (q (ReplayFast.packedGroup 2 0x10400c82750022000403f80210496001c004800b002e00540094007801e0082002c001001a001c0f4801100fe083c00240198022000403f85a7012a0012007c051001d005e57181c315ed00560e882f480272ed400081c305e900460008056801f0004186400d861a0144010400983be0a2c0b180088017) (ReplayFast.packedGroup 0 0x88003004e00040588081000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19280 : (runProg 6 (evenMask 217) (s19280,get4 s19280 0) p19280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h20 h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4963 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,(R (R Z6224 u82 82) u116 116),Z1141,Z1141⟩,⟨Z2241,(R Z7396 u116 116),Z2241,Z2241⟩,(R u127 Z3252 127)⟩,⟨⟨(R u86 Z287 86),(R (R Z5424 u26 26) u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1464,(R Z6559 u116 116),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R (R Z7670 u104 104) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3618⟩,⟨⟨(R u44 Z581 44),Z5732,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1808,(R Z6865 u104 104),Z1808,Z1808⟩,Z2806,Z3878⟩,⟨⟨(R u15 Z766 15),(R Z6048 u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R Z7187 u82 82),Z2083,Z2083⟩,(R u127 Z3049 127),Z4522⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5005 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1190,Z6272,Z1190,Z1190⟩,⟨Z2319,(R Z7502 u88 88),Z2319,Z2319⟩,(R u127 Z3291 127)⟩,⟨⟨Z353,(R Z5505 u112 112),Z353,Z353⟩,⟨Z1530,Z6600,Z1530,Z1530⟩,⟨Z2541,(R (R Z7751 u104 104) u116 116),Z2541,Z2541⟩,Z3688⟩,⟨⟨Z671,(R Z5832 u112 112),Z671,Z671⟩,⟨(R Z1918 u102 102),(R Z6985 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2871,Z4038⟩,⟨⟨Z960,Z6100,Z960,Z960⟩,⟨Z2130,(R Z7223 u82 82),Z2130,Z2130⟩,(R (R Z3118 u108 108) u116 116),Z4682⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5044 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,(R (R Z6376 u88 88) u104 104),Z1287,Z1287⟩,⟨Z2352,(R (R Z7528 u88 88) u116 116),Z2352,Z2352⟩,Z3412⟩,⟨⟨(R u65 Z434 65),(R (R Z5537 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1627,(R Z6663 u116 116),Z1627,Z1627⟩,(R u49 Z2598 49),Z3758⟩,⟨⟨Z715,(R Z5858 u112 112),Z715,Z715⟩,⟨(R u38 Z1936 38),(R (R Z7046 u82 82) u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u49 Z2920 49),Z4170⟩,⟨⟨(R u20 Z981 20),(R Z6159 u116 116),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u44 Z2149 44),(R (R Z7269 u82 82) u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3166 127),(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5112 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1400,Z6460,Z1400,Z1400⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7554 u88 88) u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3510⟩,⟨⟨Z492,(R (R Z5575 u26 26) u90 90),Z492,Z492⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6752 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2732 113),Z3829⟩,⟨⟨(R u79 Z747 79),Z5968,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2022,Z7131,Z2022,Z2022⟩,(R Z2989 u26 26),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨(R u86 Z1052 86),(R Z6195 u82 82),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2181,(R (R Z7313 u88 88) u104 104),Z2181,Z2181⟩,Z3223,Z4886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1154,(R Z6230 u82 82),Z1154,Z1154⟩,⟨(R u44 Z2248 44),Z7412,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z308 15),(R Z5450 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1482,Z6568,Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R Z7685 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3633⟩,⟨⟨(R u15 Z622 15),(R Z5739 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6905 u82 82),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u63 Z2815 63),Z3884⟩,⟨⟨(R u79 Z787 79),Z6067,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2108,(R (R Z7204 u82 82) u88 88),Z2108,Z2108⟩,(R u127 Z3057 127),Z4542⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5010 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1200 20),Z6288,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2331,(R Z7506 u88 88),Z2331,Z2331⟩,(R u127 Z3297 127)⟩,⟨⟨Z379,(R (R Z5518 u26 26) u90 90),Z379,Z379⟩,⟨(R u86 Z1541 86),(R Z6619 u116 116),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2546 49),(R Z7799 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3697⟩,⟨⟨Z693,(R Z5839 u112 112),Z693,Z693⟩,⟨Z1923,Z6999,Z1923,Z1923⟩,Z2880,(R Z4078 u76 76)⟩,⟨⟨(R Z966 u84 84),Z6108,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,(R (R Z7231 u82 82) u104 104),Z2135,Z2135⟩,Z3124,Z4698⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5049 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R (R Z6391 u88 88) u116 116),Z1357,Z1357⟩,⟨(R u38 Z2359 38),(R (R Z7532 u88 88) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3433⟩,⟨⟨(R u65 Z446 65),(R (R Z5541 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1644,(R Z6691 u116 116),Z1644,Z1644⟩,(R u113 Z2633 113),Z3762⟩,⟨⟨Z719,(R Z5863 u112 112),Z719,Z719⟩,⟨(R u38 Z1940 38),(R Z7052 u82 82),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u113 Z2943 113),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u20 Z985 20),(R Z6170 u82 82),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2153,(R (R Z7277 u82 82) u104 104),Z2153,Z2153⟩,Z3195,(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5145,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1404,Z6500,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7565 u88 88) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3536⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5582 u26 26) u90 90) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1736 u36 36),(R Z6760 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2743 113),Z3842⟩,⟨⟨(R u79 Z751 79),(R Z6004 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),(R Z7173 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2997,(R (R Z4415 u26 26) u90 90)⟩,⟨⟨(R u86 Z1110 86),(R Z6202 u82 82),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2185 u108 108),(R Z7319 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3227,(R Z4898 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1176 u88 88),(R Z6240 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2255 44),Z7443,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z331 79),(R Z5484 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1499,Z6579,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z7696,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3642⟩,⟨⟨(R u79 Z647 79),Z5751,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R Z6947 u88 88),Z1871,Z1871⟩,(R u127 Z2840 127),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6076 u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2113,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2113,Z2113⟩,Z3068,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5033 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1260 u26 26),(R Z6340 u116 116),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2342,(R Z7511 u88 88),Z2342,Z2342⟩,Z3320⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5527 u26 26) u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6628,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z7828 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3725⟩,⟨⟨Z703,(R Z5847 u112 112),Z703,Z703⟩,⟨(R u38 Z1928 38),(R (R Z7019 u104 104) u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2885,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u20 Z972 20),Z6135,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u44 Z2139 44),(R Z7237 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u63 Z3140 63),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5054 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,(R Z6399 u88 88),Z1376,Z1376⟩,⟨Z2364,(R Z7542 u88 88),Z2364,Z2364⟩,Z3458⟩,⟨⟨(R u65 Z452 65),(R (R Z5563 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1655,(R Z6703 u116 116),Z1655,Z1655⟩,(R Z2645 u116 116),Z3767⟩,⟨⟨(R u15 Z730 15),(R Z5870 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1944 38),(R (R Z7088 u88 88) u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u113 Z2955 113),(R (R Z4378 u26 26) u90 90)⟩,⟨⟨(R u20 Z989 20),(R (R Z6178 u82 82) u88 88),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2167,(R (R Z7290 u82 82) u116 116),Z2167,Z2167⟩,Z3201,(R (R Z4825 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 Z260 38),Z5178,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u20 Z1414 20),Z6535,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7639,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3557⟩,⟨⟨(R u15 Z519 15),(R (R Z5586 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1765,(R Z6772 u104 104),Z1765,Z1765⟩,Z2755,Z3854⟩,⟨⟨(R u79 Z757 79),(R Z6019 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2038,(R Z7177 u82 82),Z2038,Z2038⟩,Z3008,Z4442⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z6208 u82 82) u104 104),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2191 44),(R Z7336 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3239 63),(R Z4909 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4991 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z6256,Z1181,Z1181⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7494 u88 88) u104 104),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z341 79),Z5497,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R Z6591 u116 116),Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R Z7731 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3651⟩,⟨⟨(R u79 Z658 79),Z5825,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1911,(R (R Z6952 u88 88) u104 104),Z1911,Z1911⟩,(R u127 Z2849 127),Z4022⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6091 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,(R (R Z7213 u82 82) u88 88),Z2121,Z2121⟩,(R u44 Z3091 44),(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5038 u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1282 u90 90),(R Z6368 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,(R Z7521 u88 88),Z2347,Z2347⟩,Z3393⟩,⟨⟨Z406,(R (R Z5531 u26 26) u90 90),Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6648 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2575 113),Z3735⟩,⟨⟨Z708,(R Z5853 u112 112),Z708,Z708⟩,⟨(R u38 Z1932 38),(R (R Z7039 u82 82) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z4138⟩,⟨⟨(R u20 Z976 20),(R Z6144 u104 104),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2145,(R (R Z7250 u82 82) u104 104),Z2145,Z2145⟩,(R u127 Z3154 127),(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5099,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1392,Z6416,Z1392,Z1392⟩,⟨Z2381,(R (R Z7548 u88 88) u104 104),Z2381,Z2381⟩,Z3491⟩,⟨⟨Z472,(R (R Z5569 u26 26) u90 90),Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6731 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2707 49),Z3794⟩,⟨⟨(R u79 Z743 79),Z5955,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2002,(R Z7094 u88 88),Z2002,Z2002⟩,Z2965,(R (R Z4398 u26 26) u90 90)⟩,⟨⟨Z1037,(R Z6186 u82 82),Z1037,Z1037⟩,⟨Z2171,(R Z7308 u88 88),Z2171,Z2171⟩,Z3218,Z4877⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z5187 u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6544 u104 104),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2478,(R Z7645 u104 104),Z2478,Z2478⟩,Z3596⟩,⟨⟨(R u79 Z556 79),Z5695,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1797 100),(R (R Z6799 u88 88) u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u86 Z2792 86),Z3868⟩,⟨⟨(R u15 Z761 15),(R Z6034 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2045 38),(R Z7182 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R Z3016 u90 90),Z4486⟩,⟨⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z6219 u82 82),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R Z2236 u108 108),(R (R Z7380 u104 104) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3248 127),(R Z4955 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4964 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1142,(R Z6226 u82 82),Z1142,Z1142⟩,⟨(R u44 Z2243 44),(R Z7400 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u86 Z290 86),(R (R Z5428 u26 26) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1465,(R Z6560 u116 116),Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R Z7671 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩,⟨⟨Z586,(R Z5734 u112 112),Z586,Z586⟩,⟨Z1817,(R (R Z6866 u104 104) u116 116),Z1817,Z1817⟩,(R u63 Z2808 63),Z3879⟩,⟨⟨(R u15 Z767 15),Z6051,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2104,(R (R Z7199 u82 82) u116 116),Z2104,Z2104⟩,(R u127 Z3050 127),Z4530⟩⟩,⟨⟨⟨Z35,(R Z5006 u76 76),Z35,Z35⟩,⟨Z1191,Z6280,Z1191,Z1191⟩,⟨Z2326,(R Z7503 u88 88),Z2326,Z2326⟩,(R u127 Z3292 127)⟩,⟨⟨Z366,Z5506,Z366,Z366⟩,⟨(R u86 Z1534 86),(R Z6604 u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),(R Z7752 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3689⟩,⟨⟨Z688,(R Z5833 u112 112),Z688,Z688⟩,⟨(R Z1919 u102 102),Z6993,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2872,Z4046⟩,⟨⟨Z961,(R Z6102 u82 82),Z961,Z961⟩,⟨Z2131,(R (R Z7224 u82 82) u116 116),Z2131,Z2131⟩,(R (R Z3121 u108 108) u116 116),Z4686⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5045 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,(R Z6380 u88 88),Z1341,Z1341⟩,⟨(R u38 Z2356 38),(R Z7529 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3417⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1629,(R Z6664 u116 116),Z1629,Z1629⟩,(R u49 Z2608 49),Z3759⟩,⟨⟨Z716,(R Z5859 u112 112),Z716,Z716⟩,⟨(R u38 Z1937 38),(R Z7047 u82 82),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u49 Z2921 49),(R Z4174 u112 112)⟩,⟨⟨(R u20 Z982 20),(R Z6160 u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u44 Z2150 44),(R (R Z7274 u82 82) u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3175,Z4811⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5113 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,Z6470,Z1401,Z1401⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7561 u88 88) u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3517⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5577 u26 26) u90 90) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6753 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2733 113),Z3830⟩,⟨⟨(R u79 Z748 79),Z5982,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),Z7136,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z2990 u26 26),(R (R Z4410 u26 26) u90 90)⟩,⟨⟨(R u86 Z1053 86),(R Z6196 u82 82),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2182,(R Z7316 u88 88),Z2182,Z2182⟩,Z3224,(R Z4890 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R Z6231 u82 82),Z1167,Z1167⟩,⟨(R u44 Z2249 44),(R Z7427 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z309 15),Z5456,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1494,Z6571,Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z7689,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3637⟩,⟨⟨(R u15 Z634 15),(R Z5747 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z6914 u82 82) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R u63 Z2826 63),Z3885⟩,⟨⟨(R u79 Z792 79),Z6068,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2109,(R (R Z7205 u82 82) u88 88),Z2109,Z2109⟩,(R u127 Z3061 127),Z4550⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5011 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1201 20),Z6292,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2338,(R Z7508 u88 88),Z2338,Z2338⟩,(R u127 Z3299 127)⟩,⟨⟨Z380,(R (R Z5519 u26 26) u90 90),Z380,Z380⟩,⟨Z1542,(R Z6620 u116 116),Z1542,Z1542⟩,⟨(R u49 Z2547 49),(R (R Z7800 u104 104) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3699⟩,⟨⟨Z694,Z5840,Z694,Z694⟩,⟨(R u38 Z1925 38),(R Z7009 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2881,(R Z4094 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z6116 u88 88),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2136,(R Z7234 u82 82),Z2136,Z2136⟩,(R u63 Z3125 63),(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5050 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z6392 u88 88) u116 116),Z1369,Z1369⟩,⟨Z2360,(R (R Z7536 u88 88) u116 116),Z2360,Z2360⟩,Z3451⟩,⟨⟨(R u65 Z447 65),(R (R Z5559 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1645,(R Z6692 u116 116),Z1645,Z1645⟩,(R u113 Z2634 113),Z3763⟩,⟨⟨Z720,(R Z5864 u112 112),Z720,Z720⟩,⟨(R u38 Z1941 38),(R Z7054 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u113 Z2946 113),Z4322⟩,⟨⟨(R u20 Z986 20),(R Z6171 u82 82),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2154,(R (R Z7280 u82 82) u116 116),Z2154,Z2154⟩,Z3196,(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5172,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1411 20),Z6518,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7566 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3540⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5583 u26 26) u90 90) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u100 Z1752 100),(R (R Z6761 u82 82) u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u113 Z2744 113),Z3843⟩,⟨⟨(R u79 Z752 79),Z6007,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z2032 38),(R (R Z7174 u82 82) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3002,(R (R Z4416 u26 26) u90 90)⟩,⟨⟨(R u86 Z1111 86),(R Z6203 u82 82),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2186 u108 108),Z7321,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3234 63),(R Z4899 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1177 u88 88),Z6246,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2258 44),(R Z7489 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3264⟩,⟨⟨(R u79 Z334 79),Z5485,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1500,Z6580,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z7708,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3644⟩,⟨⟨(R u79 Z648 79),Z5818,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1873 38),(R Z6948 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z2841 127),Z4002⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6079,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2115,(R (R Z7209 u82 82) u88 88),Z2115,Z2115⟩,Z3071,Z4638⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5034 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1273,(R Z6354 u88 88),Z1273,Z1273⟩,⟨Z2343,(R (R Z7515 u88 88) u104 104),Z2343,Z2343⟩,Z3324⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z5528 u26 26) u90 90) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6632 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z7830 u104 104) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3726⟩,⟨⟨Z705,(R Z5848 u112 112),Z705,Z705⟩,⟨(R u38 Z1929 38),(R Z7020 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R (R Z2906 u104 104) u116 116),(R Z4110 u76 76)⟩,⟨⟨(R u20 Z973 20),Z6136,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u44 Z2140 44),(R Z7238 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3151 127),(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5055 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1388,Z6402,Z1388,Z1388⟩,⟨(R u38 Z2366 38),(R (R Z7543 u88 88) u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3460⟩,⟨⟨Z455,(R (R Z5564 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1656 u88 88),(R Z6704 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u20 Z2665 20),Z3773⟩,⟨⟨(R u15 Z732 15),(R Z5887 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R Z7091 u88 88),Z1977,Z1977⟩,(R u113 Z2956 113),(R (R Z4380 u26 26) u90 90)⟩,⟨⟨(R u20 Z990 20),(R (R Z6179 u82 82) u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2168,(R (R Z7291 u82 82) u116 116),Z2168,Z2168⟩,Z3208,Z4852⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5179 u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1427,Z6536,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7640 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3560⟩,⟨⟨(R u79 Z550 79),Z5607,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1786 u36 36),(R Z6776 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u38 Z2767 38),Z3860⟩,⟨⟨Z758,(R Z6020 u116 116),Z758,Z758⟩,⟨Z2039,(R Z7178 u82 82),Z2039,Z2039⟩,(R Z3013 u90 90),(R Z4454 u112 112)⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z6210 u82 82),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 Z2197 44),(R Z7340 u116 116),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u63 Z3242 63),(R Z4910 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4996 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1187 20),Z6260,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2295,(R (R Z7498 u88 88) u116 116),Z2295,Z2295⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z343 79),(R Z5499 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1516,(R Z6592 u116 116),Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z7741 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3680⟩,⟨⟨(R u79 Z659 79),Z5826,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1912,(R (R Z6956 u88 88) u116 116),Z1912,Z1912⟩,(R u127 Z2850 127),Z4026⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6092 u116 116),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2122,(R (R Z7214 u82 82) u88 88),Z2122,Z2122⟩,Z3093,Z4662⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5039 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1283 u90 90),(R Z6371 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2348,(R Z7523 u88 88),Z2348,Z2348⟩,Z3395⟩,⟨⟨(R u1 Z414 1),(R (R Z5534 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6652 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2593 u82 82) u116 116),Z3738⟩,⟨⟨Z711,Z5855,Z711,Z711⟩,⟨(R u38 Z1933 38),(R Z7040 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z4142⟩,⟨⟨(R u20 Z977 20),Z6147,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2146,(R Z7253 u82 82),Z2146,Z2146⟩,(R u127 Z3162 127),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5103 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,(R Z6424 u104 104),Z1393,Z1393⟩,⟨Z2384,(R (R (R Z7549 u88 88) u104 104) u116 116),Z2384,Z2384⟩,Z3493⟩,⟨⟨Z481,(R (R Z5570 u26 26) u90 90),Z481,Z481⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6748 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2719 49),Z3797⟩,⟨⟨(R u79 Z744 79),Z5959,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R Z7111 u104 104),Z2015,Z2015⟩,Z2971,(R (R Z4400 u26 26) u90 90)⟩,⟨⟨(R Z1046 u22 22),(R Z6190 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2172,(R Z7309 u88 88),Z2172,Z2172⟩,Z3220,(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z5418 u26 26) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6547,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2509 49),(R Z7649 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3613⟩,⟨⟨(R u79 Z557 79),(R Z5702 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1798 100),(R (R Z6803 u88 88) u116 116),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u86 Z2794 86),Z3874⟩,⟨⟨(R u15 Z762 15),(R Z6035 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2046 38),(R Z7184 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R Z3017 u90 90),(R Z4498 u112 112)⟩,⟨⟨Z1129,(R Z6220 u82 82),Z1129,Z1129⟩,⟨(R Z2237 u108 108),(R Z7385 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3249 127),(R Z4958 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1150,(R Z6227 u82 82),Z1150,Z1150⟩,⟨(R u44 Z2245 44),(R (R Z7404 u88 88) u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z5429 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1471,Z6563,Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z7672 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3620⟩,⟨⟨Z618,Z5735,Z618,Z618⟩,⟨(R u100 Z1848 100),(R Z6901 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 Z2811 63),Z3880⟩,⟨⟨(R u15 Z768 15),Z6063,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2105,(R (R Z7202 u82 82) u88 88),Z2105,Z2105⟩,(R u127 Z3051 127),Z4534⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5008 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,(R Z6283 u116 116),Z1192,Z1192⟩,⟨Z2329,(R Z7504 u88 88),Z2329,Z2329⟩,(R u127 Z3294 127)⟩,⟨⟨Z377,Z5507,Z377,Z377⟩,⟨(R u86 Z1535 86),Z6608,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),Z7758,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3690⟩,⟨⟨Z689,Z5835,Z689,Z689⟩,⟨(R Z1920 u102 102),(R Z6994 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2875,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z6103 u82 82),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2133,(R Z7227 u82 82),Z2133,Z2133⟩,(R (R Z3122 u108 108) u116 116),(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5047 u76 76) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R Z6387 u88 88),Z1355,Z1355⟩,⟨(R u38 Z2357 38),(R Z7530 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3418⟩,⟨⟨(R u65 Z440 65),(R (R Z5539 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1630,Z6667,Z1630,Z1630⟩,(R u49 Z2610 49),Z3760⟩,⟨⟨Z717,Z5860,Z717,Z717⟩,⟨(R u38 Z1938 38),(R Z7049 u82 82),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u49 Z2932 49),Z4178⟩,⟨⟨(R u20 Z983 20),Z6163,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u44 Z2151 44),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3177,Z4812⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5114 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1402 20),(R Z6482 u116 116),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7563 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3521⟩,⟨⟨(R Z507 u76 76),(R (R Z5579 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6754 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2738 113),Z3831⟩,⟨⟨(R u79 Z749 79),Z5996,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2025 u104 104),(R (R Z7155 u104 104) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2992,(R (R Z4413 u26 26) u90 90)⟩,⟨⟨(R u86 Z1057 86),(R Z6199 u82 82),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2183 u108 108),(R (R Z7317 u88 88) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3225,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R Z6232 u82 82),Z1168,Z1168⟩,⟨(R u44 Z2252 44),Z7434,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z320 15),(R Z5460 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,Z6572,Z1495,Z1495⟩,⟨(R u113 Z2529 113),(R Z7690 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3639⟩,⟨⟨(R u79 Z645 79),(R Z5748 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6918 u88 88),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,(R u127 Z2834 127),Z3886⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6071,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2110,(R (R Z7206 u82 82) u88 88),Z2110,Z2110⟩,(R u127 Z3062 127),Z4630⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5030 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1202,Z6302,Z1202,Z1202⟩,⟨Z2339,(R (R Z7509 u88 88) u116 116),Z2339,Z2339⟩,(R Z3316 u112 112)⟩,⟨⟨Z390,(R (R Z5521 u26 26) u90 90),Z390,Z390⟩,⟨(R u86 Z1546 86),Z6623,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2548 49),(R Z7801 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3703⟩,⟨⟨Z695,Z5841,Z695,Z695⟩,⟨(R u38 Z1926 38),Z7014,(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z2882,(R Z4098 u76 76)⟩,⟨⟨Z969,Z6122,Z969,Z969⟩,⟨(R u44 Z2137 44),(R (R Z7235 u82 82) u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u63 Z3127 63),(R Z4714 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5051 u76 76) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R Z6395 u88 88),Z1370,Z1370⟩,⟨(R u38 Z2362 38),(R (R Z7539 u88 88) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3452⟩,⟨⟨(R u65 Z449 65),(R (R Z5561 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1653 u88 88),Z6695,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2635 113),Z3764⟩,⟨⟨Z721,Z5866,Z721,Z721⟩,⟨(R u38 Z1942 38),(R Z7083 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u113 Z2947 113),(R (R Z4370 u26 26) u90 90)⟩,⟨⟨(R u20 Z987 20),(R Z6172 u82 82),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2155,(R (R Z7287 u82 82) u116 116),Z2155,Z2155⟩,Z3198,(R (R Z4823 u26 26) u90 90)⟩⟩,⟨⟨⟨Z244,(R Z5174 u112 112),Z244,Z244⟩,⟨(R u20 Z1412 20),(R Z6523 u116 116),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7635,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3542⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5584 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u100 Z1753 100),(R Z6763 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2745 113),Z3847⟩,⟨⟨(R u79 Z754 79),Z6015,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z2033 38),(R Z7175 u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3003,(R (R Z4418 u26 26) u90 90)⟩,⟨⟨(R u86 Z1112 86),(R Z6204 u82 82),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2187,(R Z7329 u116 116),Z2187,Z2187⟩,(R u63 Z3235 63),Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),Z6248,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2261 44),(R Z7490 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z335 79),(R Z5490 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,Z6587,Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R Z7714 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3647⟩,⟨⟨(R u79 Z656 79),(R Z5819 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1874 38),(R Z6949 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z2846 127),Z4006⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6080,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2116,(R (R Z7211 u82 82) u88 88),Z2116,Z2116⟩,(R u44 Z3085 44),Z4646⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5035 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1274,(R Z6363 u88 88),Z1274,Z1274⟩,⟨Z2344,(R Z7516 u88 88),Z2344,Z2344⟩,Z3327⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5529 u26 26) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6640 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2572 113),Z3729⟩,⟨⟨Z706,(R Z5849 u112 112),Z706,Z706⟩,⟨(R u38 Z1930 38),(R Z7034 u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z4114 u76 76)⟩,⟨⟨(R u20 Z974 20),Z6139,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2143,(R (R Z7245 u82 82) u116 116),Z2143,Z2143⟩,(R u127 Z3152 127),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5088 u26 26) u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1389,Z6411,Z1389,Z1389⟩,⟨(R u38 Z2368 38),(R Z7544 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3465⟩,⟨⟨Z459,(R (R Z5566 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1657 u88 88),(R Z6707 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z2668 u36 36),Z3774⟩,⟨⟨(R u15 Z741 15),Z5915,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,(R (R Z7092 u88 88) u116 116),Z1978,Z1978⟩,(R u113 Z2958 113),(R (R Z4390 u26 26) u90 90)⟩,⟨⟨(R u20 Z991 20),(R (R Z6180 u82 82) u88 88),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2169,(R Z7293 u88 88),Z2169,Z2169⟩,Z3210,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5180,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6539,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7641,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3589⟩,⟨⟨(R u79 Z551 79),Z5658,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1789 u36 36),(R Z6794 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u86 Z2783 86),Z3861⟩,⟨⟨(R u15 Z759 15),Z6023,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2040,(R Z7180 u82 82),Z2040,Z2040⟩,(R Z3014 u90 90),Z4458⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z6211 u82 82),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2229,(R Z7359 u116 116),Z2229,Z2229⟩,(R u63 Z3244 63),(R (R Z4917 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4999 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1188 20),Z6264,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2300,(R Z7499 u88 88),Z2300,Z2300⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z344 79),(R Z5503 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1528 86),Z6595,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2538 113),Z7746,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3684⟩,⟨⟨(R u79 Z660 79),(R Z5828 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1913,(R Z6957 u88 88),Z1913,Z1913⟩,(R u127 Z2852 127),Z4030⟩,⟨⟨Z917,Z6095,Z917,Z917⟩,⟨Z2125,(R Z7216 u82 82),Z2125,Z2125⟩,Z3101,(R Z4678 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5040 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1285 u90 90),(R Z6372 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2350 38),(R (R Z7524 u88 88) u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3397⟩,⟨⟨(R u1 Z415 1),(R (R Z5535 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6659,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2594,Z3739⟩,⟨⟨Z712,Z5856,Z712,Z712⟩,⟨(R u38 Z1934 38),(R Z7042 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2912,Z4146⟩,⟨⟨(R u20 Z979 20),Z6155,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u44 Z2147 44),(R (R Z7254 u82 82) u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3164 127),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5104 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,Z6455,Z1394,Z1394⟩,⟨Z2393,(R (R Z7550 u88 88) u104 104),Z2393,Z2393⟩,Z3496⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6750 u82 82) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2727 113),Z3823⟩,⟨⟨(R u79 Z745 79),(R Z5963 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,Z7118,Z2016,Z2016⟩,Z2982,(R (R Z4402 u26 26) u90 90)⟩,⟨⟨(R Z1048 u22 22),(R Z6192 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2179,(R Z7310 u88 88),Z2179,Z2179⟩,Z3221,Z4880⟩⟩,⟨⟨⟨Z284,(R (R Z5419 u26 26) u90 90),Z284,Z284⟩,⟨Z1447,Z6555,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z7660 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3614⟩,⟨⟨(R u44 Z569 44),(R Z5728 u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u100 Z1799 100),(R Z6826 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u86 Z2797 86),Z3875⟩,⟨⟨(R u15 Z764 15),(R Z6036 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2050,(R (R Z7185 u82 82) u116 116),Z2050,Z2050⟩,(R u63 Z3024 63),Z4502⟩,⟨⟨Z1130,(R (R Z6222 u82 82) u116 116),Z1130,Z1130⟩,⟨(R Z2238 u108 108),(R Z7392 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3250 127),(R Z4960 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1153,(R Z6228 u82 82),Z1153,Z1153⟩,⟨(R u44 Z2246 44),(R (R Z7408 u88 88) u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3255 127)⟩,⟨⟨Z300,(R (R Z5430 u26 26) u90 90),Z300,Z300⟩,⟨Z1473,Z6564,Z1473,Z1473⟩,⟨(R u113 Z2526 113),(R Z7682 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3632⟩,⟨⟨(R u15 Z621 15),Z5736,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R Z6903 u82 82) u88 88),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,(R u63 Z2814 63),Z3881⟩,⟨⟨(R u79 Z786 79),Z6064,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2107,(R (R Z7203 u82 82) u88 88),Z2107,Z2107⟩,(R u127 Z3056 127),(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5009 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1199 20),(R Z6284 u116 116),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2330,(R (R Z7505 u88 88) u104 104),Z2330,Z2330⟩,(R u127 Z3295 127)⟩,⟨⟨Z378,(R (R Z5510 u26 26) u90 90),Z378,Z378⟩,⟨(R u86 Z1540 86),Z6616,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2545 49),(R Z7766 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3696⟩,⟨⟨Z691,Z5838,Z691,Z691⟩,⟨(R Z1922 u102 102),(R Z6998 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2878,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z965 u84 84),(R Z6104 u82 82),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2134,(R Z7228 u82 82),Z2134,Z2134⟩,(R (R Z3123 u108 108) u116 116),(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5048 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R Z6388 u88 88),Z1356,Z1356⟩,⟨Z2358,(R Z7531 u88 88),Z2358,Z2358⟩,Z3420⟩,⟨⟨(R u65 Z441 65),(R (R Z5540 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1631,Z6668,Z1631,Z1631⟩,(R u113 Z2632 113),Z3761⟩,⟨⟨Z718,Z5861,Z718,Z718⟩,⟨(R u38 Z1939 38),(R (R Z7050 u82 82) u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u113 Z2940 113),Z4186⟩,⟨⟨(R u20 Z984 20),Z6164,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u44 Z2152 44),(R (R Z7276 u82 82) u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3194,(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5144 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1403 20),Z6490,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2401,(R (R Z7564 u88 88) u116 116),Z2401,Z2401⟩,Z3525⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5581 u26 26) u90 90) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1712,(R (R Z6757 u82 82) u104 104),Z1712,Z1712⟩,(R u113 Z2739 113),Z3832⟩,⟨⟨(R u79 Z750 79),Z6000,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),Z7162,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2994,(R (R Z4414 u26 26) u90 90)⟩,⟨⟨Z1075,(R Z6200 u82 82),Z1075,Z1075⟩,⟨(R Z2184 u108 108),(R Z7318 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3226,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,(R Z6238 u88 88),Z1174,Z1174⟩,⟨(R u44 Z2254 44),Z7440,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z328 79),Z5463,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1497,(R Z6576 u104 104),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z7693,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3641⟩,⟨⟨(R u79 Z646 79),(R Z5749 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6929 u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,(R u127 Z2837 127),Z3978⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6072,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2112,(R (R Z7207 u82 82) u88 88),Z2112,Z2112⟩,(R u127 Z3063 127),(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5032 u76 76) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1259 u26 26),Z6316,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2340,(R Z7510 u88 88),Z2340,Z2340⟩,Z3318⟩,⟨⟨(R Z401 u104 104),(R (R Z5524 u26 26) u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1549 u90 90),Z6624,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z7827 u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3704⟩,⟨⟨Z702,(R Z5843 u112 112),Z702,Z702⟩,⟨(R u38 Z1927 38),(R Z7018 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2883,(R Z4100 u76 76)⟩,⟨⟨(R u20 Z971 20),Z6131,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u44 Z2138 44),(R Z7236 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u63 Z3128 63),(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5052 u76 76) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1375,(R Z6396 u88 88),Z1375,Z1375⟩,⟨(R u38 Z2363 38),(R Z7540 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3456⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1654 u88 88),Z6700,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2636 113),Z3765⟩,⟨⟨(R u15 Z728 15),(R Z5869 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1943 38),(R Z7085 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u113 Z2953 113),(R (R Z4374 u26 26) u90 90)⟩,⟨⟨(R u20 Z988 20),(R Z6174 u82 82),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2156,(R Z7289 u82 82),Z2156,Z2156⟩,Z3200,(R (R Z4824 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z5177,Z247,Z247⟩,⟨Z1413,(R Z6524 u116 116),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7636 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3553⟩,⟨⟨Z512,(R (R Z5585 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1763 u102 102),(R Z6765 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2753,Z3848⟩,⟨⟨(R u79 Z755 79),Z6016,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z2034 38),(R Z7176 u82 82),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3005,Z4426⟩,⟨⟨(R u86 Z1122 86),(R (R Z6206 u82 82) u104 104),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2188 u108 108),Z7332,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3238 63),Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4990 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),Z6255,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z7493 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z340 79),(R Z5495 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,Z6588,Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z7716 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3649⟩,⟨⟨(R u79 Z657 79),(R Z5824 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1879 38),(R Z6951 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u127 Z2847 127),Z4018⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6087,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2119,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2119,Z2119⟩,(R u44 Z3087 44),Z4650⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5036 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1277,(R Z6364 u88 88),Z1277,Z1277⟩,⟨Z2345,(R (R Z7519 u88 88) u116 116),Z2345,Z2345⟩,Z3375⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5530 u26 26) u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6644 u104 104) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2573 113),Z3733⟩,⟨⟨Z707,Z5850,Z707,Z707⟩,⟨(R u38 Z1931 38),(R Z7037 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R Z2909 u88 88) u104 104),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u20 Z975 20),Z6140,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2144,(R Z7247 u82 82),Z2144,Z2144⟩,(R u127 Z3153 127),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5091,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1390,Z6415,Z1390,Z1390⟩,⟨Z2380,(R (R Z7546 u88 88) u104 104),Z2380,Z2380⟩,Z3488⟩,⟨⟨Z460,(R (R (R Z5568 u26 26) u90 90) u112 112),Z460,Z460⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6712,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2706 49),Z3793⟩,⟨⟨(R u79 Z742 79),Z5947,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,(R Z7093 u88 88),Z2001,Z2001⟩,Z2961,(R (R Z4394 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z6182 u82 82),Z1023,Z1023⟩,⟨Z2170,(R Z7307 u88 88),Z2170,Z2170⟩,Z3214,Z4858⟩⟩,⟨⟨⟨Z275,Z5186,Z275,Z275⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6540,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u44 Z2465 44),Z7642,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3595⟩,⟨⟨(R u79 Z555 79),(R Z5659 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1796 100),(R Z6795 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u86 Z2788 86),Z3866⟩,⟨⟨(R u15 Z760 15),Z6031,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2044 38),(R (R Z7181 u82 82) u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R Z3015 u90 90),Z4470⟩,⟨⟨(R (R u86 Z1126 86) u88 88),(R Z6212 u82 82),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2230,(R Z7374 u116 116),Z2230,Z2230⟩,(R u63 Z3247 63),(R Z4918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5004 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1189 20),(R Z6268 u104 104),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2318,(R Z7501 u88 88),Z2318,Z2318⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z346 79),(R Z5504 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1529,Z6596,Z1529,Z1529⟩,⟨(R u113 Z2540 113),(R Z7750 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3686⟩,⟨⟨Z669,Z5830,Z669,Z669⟩,⟨Z1917,(R Z6958 u88 88),Z1917,Z1917⟩,Z2859,(R Z4034 u112 112)⟩,⟨⟨(R u20 Z922 20),Z6096,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2128,(R (R Z7220 u82 82) u104 104),Z2128,Z2128⟩,Z3110,(R Z4680 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5043 u76 76) u112 112),Z88,Z88⟩,⟨(R Z1286 u90 90),(R (R Z6374 u88 88) u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,(R Z7527 u88 88),Z2351,Z2351⟩,Z3399⟩,⟨⟨(R u1 Z426 1),(R (R Z5536 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1606,Z6660,Z1606,Z1606⟩,(R u49 Z2597 49),Z3756⟩,⟨⟨Z714,(R Z5857 u112 112),Z714,Z714⟩,⟨(R u38 Z1935 38),(R Z7043 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u49 Z2914 49),Z4158⟩,⟨⟨(R u20 Z980 20),Z6156,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u44 Z2148 44),(R (R Z7265 u82 82) u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3165 127),(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1399 20),Z6458,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7551 u88 88) u104 104),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3508⟩,⟨⟨(R Z484 u26 26),(R (R Z5574 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6751 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2731 113),Z3826⟩,⟨⟨(R u79 Z746 79),(R Z5964 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2019,Z7127,Z2019,Z2019⟩,Z2986,(R (R (R Z4406 u26 26) u90 90) u112 112)⟩,⟨⟨(R u86 Z1051 86),(R Z6194 u82 82),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2180,(R Z7312 u88 88),Z2180,Z2180⟩,Z3222,Z4881⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R Z5420 u26 26) u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1452,Z6556,Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z7669 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3615⟩,⟨⟨(R u44 Z580 44),Z5729,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u100 Z1800 100),(R Z6836 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R Z2800 u102 102),Z3876⟩,⟨⟨(R u15 Z765 15),Z6040,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2055 u36 36),(R Z7186 u82 82),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3045 127),Z4510⟩,⟨⟨Z1132,(R (R Z6223 u82 82) u116 116),Z1132,Z1132⟩,⟨(R Z2240 u108 108),(R Z7395 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3251 127),(R (R Z4962 u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19280 ok19280)
