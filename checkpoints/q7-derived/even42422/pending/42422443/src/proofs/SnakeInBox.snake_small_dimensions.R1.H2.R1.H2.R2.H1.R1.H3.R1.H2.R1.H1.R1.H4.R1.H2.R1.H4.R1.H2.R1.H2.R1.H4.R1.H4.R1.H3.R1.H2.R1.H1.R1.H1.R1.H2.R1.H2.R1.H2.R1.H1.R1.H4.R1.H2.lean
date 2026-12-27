import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 8560172049193664806954) (lf 57349)) (node (lf 10847144912192706764806) (lf 105562780467216) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058124478159274122) (lf 8265096203806836424750) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445551800420) (lf 936853737799548978) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 92368641532036) (lf 3178857) (lf 8560172059089269456956) (lf 92368641532036)) (node (lf 96218744414351) (lf 963875879145439256) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 8265006138411358617658) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584161873) (lf 1044943972181205062) (lf 7584161873) (lf 7584161873))) (node (node (lf 46731190542357) (lf 837759151358033948) (lf 1044956067614490716) (lf 46731190542357)) (node (lf 100617327796375) (lf 7822257242551085383708) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 138553498501216) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 7674647250169005228040) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 131952334995532) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 864783492532666408) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474257) (lf 860280997248581652) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105569) (lf 7748515297854340235284) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1204363) (lf 3227975) (lf 7674728338052042227762) (lf 1204363)) (node (lf 3825541159) (lf 1080943082922934288) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644899552838074382) (lf 1008908577555300404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 1062950674377728056) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279621) (lf 3309941) (lf 8707908141265799938108) (lf 10537279621)) (node (lf 7583637521) (lf 138546787221528) (lf 7583637521) (lf 7583637521)) (node (lf 51132995624981) (lf 12885524544) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 111058459811914) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 11275624488) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 131951865233436) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555817045) (lf 8043735292514105196622) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 8560199052099731406856) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778263) (lf 783705503086870544) (lf 778263) (lf 778263)) (node (lf 141300197728441) (lf 1134999473396219944) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 1004413777510744084) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 8560235087493820203028) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1220741) (lf 3260753) (lf 1062947376379822130) (lf 1220741)) (node (lf 128105521160359) (lf 1080949679992307736) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523155985) (lf 16107044916) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749317144652) (lf 1062952873400983612) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892968591) (lf 89619861536784) (lf 945863681672626244) (lf 13892968591)) (node (lf 1089973376620322978) (lf 756690504405811228) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101521842143284) (lf 115456506323026) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 84626873552489231146975240) (lf 864791194952532022) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 8855446047466539712540) (lf 103916399648923) (lf 103916399648923)) (node (lf 51132995575837) (lf 122606687084582) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007711) (lf 6936741465019331723284) (lf 1007711) (lf 1007711))) (node (node (lf 8191210140627507527822) (lf 92368640737296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 95662612316206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 1004406082137194534) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 7453331373773036159014) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7674755362948341383224) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 102258474123288) (lf 15772115115) (lf 15772115115)) (node (lf 123159329751184) (lf 837769591349788726) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175194347) (lf 990899676537126980) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 8560280153176907939914) (lf 3422724115)) (node (lf 7852236853) (lf 864776894657495068) (lf 7852236853) (lf 7852236853)) (node (lf 1108007568553853078) (lf 117661569302606) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999036600) (lf 6124985639985762959368) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 8043618171440365453450) (lf 14228414548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 954855485616848936) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 1004410478170505224) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 15100813457) (lf 837748699420852240) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442498) (lf 7896071250339426730030) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927751) (lf 936842187357421610) (lf 7449927751) (lf 7449927751)) (node (lf 3326257) (lf 936839989743452198) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 8560235099588448108586) (lf 155655)) (node (lf 100616656707719) (lf 8855301925681393827856) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688581) (lf 8855401021365870575662) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621357445551800360) (lf 1062954527366152242) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 5033517067) (lf 3309929) (lf 7674755365147364638780) (lf 5033517067)) (node (lf 1071961176664260774) (lf 13825064984) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 123157785346106) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192074449) (lf 936859779543466058) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980840616371656237074) (lf 89620667269148) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 105563585773596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 1008922871206674508) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 6936804508817045258248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719763613) (lf 981901277938794580) (lf 121508719763613) (lf 121508719763613)) (node (lf 532543) (lf 9298023796645367906344) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 828743701672427540) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248821441) (lf 882786898610257940) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3162443) (lf 891810590539431986) (lf 1597587)) (node (lf 57728185999399) (lf 9298113855443775946768) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967751) (lf 105558217064500) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 882810542942093372) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571773572) (lf 3187075) (lf 7674737355146901635140) (lf 85771571773572)) (node (lf 1369155862459121680) (lf 1080977167783411736) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 6241820741) (lf 119859653066816) (lf 6241820741) (lf 6241820741)) (node (lf 16577880243) (lf 990906273606893648) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 1134999476013858856) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 1008892084881031196) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294605) (lf 8855401038958056620110) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104127525053) (lf 8560226073697495678984) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319063) (lf 79169937670160) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 8265096200508301541416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 990873289667346452) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 7674692312553558081592) (lf 2617319431)) (node (lf 127555698237606) (lf 864783491727163416) (lf 127555698237606) (lf 127555698237606)) (node (lf 62128917192781) (lf 119852807847988) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 891820484734795844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2214731785) (lf 819744752043212816) (lf 1044942873474957380) (lf 2214731785)) (node (lf 3825639475) (lf 8264898035527627112476) (lf 3825639475) (lf 3825639475)) (node (lf 120960574963860) (lf 8265123235300205346880) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023667) (lf 1044956066809110620) (lf 2023667) (lf 2023667))) (node (node (lf 6107144219) (lf 1080966176089964602) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 6715398561528040243240) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715726983196) (lf 860268901815189512) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 115457138689183988937637950) (lf 6936777493816350752788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 8855193839290336739344) (lf 4362346525) (lf 4362346525)) (node (lf 116561454579844) (lf 1135002771930906670) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693637) (lf 1004411579695415334) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 8707709970787567370278) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3293533) (lf 8117504242315940200504) (lf 79790579942186610048679940)) (node (lf 15906349227) (lf 116553870114840) (lf 15906349227) (lf 15906349227)) (node (lf 131956429430928) (lf 8855301946572114755638) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040943823) (lf 1044942872669577284) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 105564055535640) (lf 8117513262709334491216) (lf 10134659219)) (node (lf 1499191) (lf 954848888547082268) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 117661971955796) (lf 6510272537) (lf 6510272537)) (node (lf 17181769912) (lf 7674512142180183867400) (lf 17181769912) (lf 17181769912))) (node (node (lf 10478164982626875818004) (lf 14631329882) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 68723839311925) (lf 100066832859176) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 936823495659749384) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 828743703081713684) (lf 2105473) (lf 2105473))) (node (node (lf 1466531) (lf 954842291477315600) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 11677564974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 105014769909802) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 1044926380800540710) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8117396152626348228658) (lf 1138821)) (node (lf 8486285992611741450374) (lf 116557896908816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 9298239972726016966702) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 1004406083345154104) (lf 15638257833) (lf 15638257833))) (node (node (lf 1663115) (lf 3244397) (lf 7748569363040101335100) (lf 1663115)) (node (lf 4362461225) (lf 16107044888) (lf 4362461225) (lf 4362461225)) (node (lf 8929206032956583854226) (lf 1008908577555447866) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419314385) (lf 990902975072010314) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117108525670547) (lf 1008895937198424092) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 8855301932278463594524) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855771) (lf 1008923970718318668) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 7674692286165279014920) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832607389) (lf 1080981569252753494) (lf 14832607389) (lf 14832607389)) (node (lf 1581247) (lf 117659019165736) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 882810540257738772) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 8117477200926966628372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73733) (lf 3342667) (lf 8560226096787239862322) (lf 73733)) (node (lf 860201) (lf 8855446040869469945872) (lf 860201) (lf 860201)) (node (lf 8781650092566125297862) (lf 1080969471201902644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250187) (lf 909832140706365500) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3416479) (lf 8707773037675025088580) (lf 9731956875)) (node (lf 63225878470707) (lf 1080981565829988376) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704818709) (lf 954868679756578880) (lf 5704818709) (lf 5704818709)) (node (lf 1126035163082014898) (lf 1062972121565462608) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 963870385950048390) (lf 102265520603188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 8043735265026314502172) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 8855401042256591503444) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 8560280116893024223240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269911) (lf 702640710196887568) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 8265123222106065813544) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1044916484390510612) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 8707628905994274553894) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 7453367412465659838520) (lf 10134560903)) (node (lf 1400875) (lf 963862685005709336) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771788) (lf 981901273039798324) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175177957) (lf 1004413780731969604) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 13087408144) (lf 7748569368537659473990) (lf 14026940559)) (node (lf 7852171315) (lf 95667980976156) (lf 7852171315) (lf 7852171315)) (node (lf 1761367) (lf 13825065036) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 120959097798748) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 927847087293972544) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 783718699239850024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766869) (lf 1004393985495842824) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105567) (lf 7748434233061047418900) (lf 2105567) (lf 2105567))) (node (node (lf 6509830169) (lf 7084333429808762830864) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 8855256906177794457646) (lf 1630279) (lf 1630279)) (node (lf 827461) (lf 105014501474342) (lf 827461) (lf 827461)) (node (lf 3162411) (lf 8707745999584586399782) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061028098951421956) (lf 3408225) (lf 945857084602859576) (lf 9740061028098951421956)) (node (lf 1433647) (lf 12214255640) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 131953610063926) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 107764958265412) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 13086851096) (lf 8707854109065387671632) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1134992876326256668) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 189121772027928) (lf 138552693194836) (lf 189121772027928) (lf 189121772027928)) (node (lf 8255135803) (lf 6789149491433807593480) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164998020239958036) (lf 16107724912) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11658900734477227950108) (lf 7084387486198430908456) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 778319) (lf 1004423672310235144) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 7674692292762348781588) (lf 8657969249) (lf 8657969249))) (node (node (lf 1315106070263562244) (lf 7084369458605781860368) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 99740291233316286277107722) (lf 131953073193006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257831) (lf 1004403883919212594) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 7231952432688632627242) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 7674692309255023198258) (lf 1138823)) (node (lf 335911) (lf 131951059927056) (lf 335911) (lf 335911)) (node (lf 44535523139655) (lf 954863182198259764) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175145129) (lf 936849883938816056) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624500363) (lf 3506545) (lf 936852084371357756) (lf 13624500363)) (node (lf 7583834159) (lf 117653516156952) (lf 7583834159) (lf 7583834159)) (node (lf 5704933445) (lf 9298113878533520130106) (lf 5704933445) (lf 5704933445)) (node (lf 1153054011731837136) (lf 1062960575552520266) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 116558702747794) (lf 92369915904040) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953558553) (lf 116558702215196) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 1135026961187029068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 8117450172732132589576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 1080987066810892384) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 138549740404776) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 891794096455729172) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 8560226080294565445652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3490127) (lf 945853786067976242) (lf 565253)) (node (lf 3825541129) (lf 864776894657298456) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092016033906830) (lf 14227767348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 990896933999181884) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3383707) (lf 8707800059272789360708) (lf 11745222795)) (node (lf 133603213631667) (lf 6420223628153316507676) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 1135012667535753280) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798452) (lf 1044950575089516626) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1677893641) (lf 116559171977268) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665770) (lf 8265105201110486532124) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057741) (lf 8855446079352376918102) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 8560036929110215540756) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 8264843985735028801552) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 819750793317351470) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 81371645861908) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 6936804525309719674918) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3342681) (lf 8560172056890246201400) (lf 13355835527)) (node (lf 1342130966965346314) (lf 864786790262095896) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 123709085573265) (lf 1080981565829988404) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 945863686705791044) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155233928) (lf 954870333050617872) (lf 8560226109981379395658) (lf 936836693155233928)) (node (lf 64325524332597) (lf 8855220867485170778140) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116066455) (lf 15033172044) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 127556167565416) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1135012670153392192) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 819747494782468136) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 860290892048072712) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056415) (lf 7231952420594004721684) (lf 2056415) (lf 2056415))) (node (node (lf 10805813393) (lf 7895990169053459496976) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504384708614) (lf 8855274920576303972398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 129757943210180) (lf 860290894329774122) (lf 129757943210180) (lf 129757943210180)) (node (lf 3309867) (lf 7748569350945473429542) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79174032212100) (lf 3539297) (lf 1044936276405190712) (lf 79174032212100)) (node (lf 7449468967) (lf 1080966172666970136) (lf 7449468967) (lf 7449468967)) (node (lf 120410953392339) (lf 1080963973643862070) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 936857580520210502) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 138549404860440) (lf 1062963869054238800) (lf 14161436819)) (node (lf 101717107957927) (lf 8855256896282189807644) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978123) (lf 138552827412566) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 7674593206973476683784) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861595) (lf 116559171977292) (lf 12684861595) (lf 12684861595)) (node (lf 12685107357) (lf 7822257249148155150376) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 74774576095240) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 8707709960891962720276) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199943) (lf 8855256889685120040976) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 1008901980485681198) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 7674692304856976687146) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8560199070791429079082) (lf 90117)) (node (lf 100617059377319) (lf 864770298393133072) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 8855392014166615818286) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960349040680) (lf 936846585403932722) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 3211625) (lf 8707746011679214305340) (lf 1138699)) (node (lf 131403384971431) (lf 1008911876090232856) (lf 131403384971431) (lf 131403384971431)) (node (lf 133604958691475) (lf 8855301948771138011194) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279995991999184976) (lf 1062958370959122502) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46732801155093) (lf 864780749122306076) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 8264979100320919928860) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 138554572243056) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 8560090965708674318344) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 1008919577168183374) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980091037) (lf 7822284270745919422504) (lf 16980091037) (lf 16980091037)) (node (lf 123709890896033) (lf 860285395295158292) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105537) (lf 8117450179329202356244) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335435) (lf 3260743) (lf 8560172053591711318066) (lf 1335435)) (node (lf 2751782921) (lf 1134986279256686608) (lf 2751782921) (lf 2751782921)) (node (lf 114912858300615) (lf 1080966172666970164) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 105015709433912) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187973) (lf 3342709) (lf 1044938475428446268) (lf 1187973)) (node (lf 7583834129) (lf 954876376337989656) (lf 7583834129) (lf 7583834129)) (node (lf 64327135158341) (lf 113262583201856) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 122609103437898) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838675991) (lf 981877088682983464) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 138548935098396) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817037) (lf 8265096221399022469198) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653533) (lf 8707773004689676255240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778255) (lf 79168327057424) (lf 778255) (lf 778255)) (node (lf 869299194305118368) (lf 8043708250025619996712) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876163) (lf 936853735786283028) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 945837293393559572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3293521) (lf 7231970454783723536440) (lf 1613957)) (node (lf 128104447402121) (lf 1134992876326060056) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 16912449588) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408012) (lf 105015977869372) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 8560280149878373056580) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 7600815248872875294748) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330671253) (lf 9298113881832055013440) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 122609640308818) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1080963977066709046) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9298167905236374257692) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 122607492390962) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 8560054943508725055508) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 756683907336044560) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 954858784151732270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 882810541465698342) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 7674692302657953431590) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3178845) (lf 8117477220718175928376) (lf 1122313)) (node (lf 102816082649227) (lf 105557411659800) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955422773392) (lf 7822257256844736544822) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194343) (lf 1004423676336767044) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 1134996725959720976) (lf 8707908148962381332554) (lf 5570207763)) (node (lf 64325524299797) (lf 10469408796) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 119860592590926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181884600) (lf 6567707497755597504520) (lf 17181884600) (lf 17181884600))) (node (node (lf 1286173) (lf 14228676692) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 981877083783725096) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 891787499385962504) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 8117396136133673811988) (lf 1958111) (lf 1958111))) (node (node (lf 15101075617) (lf 864770297587728400) (lf 15101075617) (lf 15101075617)) (node (lf 963883583311200390) (lf 8265006131814288850990) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927719) (lf 945860936517435434) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 8560235097389424853030) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 8560280135584721895466) (lf 155659)) (node (lf 100617059360903) (lf 9298023783451228373008) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 8265123225404600696878) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621357445551783976) (lf 105015306780722) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 1171595) (lf 3342697) (lf 8117477222917199183932) (lf 1171595)) (node (lf 1071961176664260750) (lf 14227767320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 131953878499386) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419347177) (lf 1004417079669555274) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 954852741669879836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 864776895462899740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 1080980466318344268) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558125) (lf 7674674271766769500168) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12684861589) (lf 1008922875703066708) (lf 12684861589) (lf 12684861589)) (node (lf 516155) (lf 11274911784) (lf 516155) (lf 516155)) (node (lf 9445746397716005126304) (lf 1004403881905946644) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 8560199075189475590194) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 8265105194513416765456) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 954868679756480564) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726059) (lf 882808887433527356) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3219847) (lf 7674755369545411149892) (lf 1171471)) (node (lf 1369155863667081232) (lf 1008922871206674456) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 7852499029) (lf 123158187999296) (lf 7852499029) (lf 7852499029)) (node (lf 16846315731) (lf 1004423677142073424) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 864786790463569966) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 1080949679992700956) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 9298122896727891165262) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910172) (lf 8707800026287440527368) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319055) (lf 954842291477086224) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 8855392010868080934952) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1004418175557320724) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 8707908119275567382548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 8560136028093227171896) (lf 4764803079)) (node (lf 127554691580040) (lf 11274616856) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750395921) (lf 123151745384500) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177963) (lf 1004411581708681284) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957257) (lf 837759150552727568) (lf 1062957271984472132) (lf 5435957257)) (node (lf 4094074931) (lf 8855193845887406506012) (lf 4094074931) (lf 4094074931)) (node (lf 117112082825364) (lf 8855446067257749012544) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023655) (lf 1062970471157170268) (lf 2023655) (lf 2023655))) (node (node (lf 3959644179) (lf 1135009371618508858) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 6862972514117985091624) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890978005) (lf 666607518017028104) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 7231925398996240449556) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 9297915697060171284496) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 7084369475098456277038) (lf 125357547602052) (lf 125357547602052)) (node (lf 893029) (lf 945860936248999974) (lf 893029) (lf 893029)) (node (lf 3162407) (lf 846767997195878438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3342685) (lf 8560226100085774745656) (lf 9740061023700435124228)) (node (lf 1941675) (lf 123151745187864) (lf 1941675) (lf 1941675)) (node (lf 1728595) (lf 12214435894) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1062957277017636932) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 1335320) (lf 8560235120479169036368) (lf 10403094675)) (node (lf 31339772796967) (lf 981870486713958428) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256153) (lf 119860995244116) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 8559955857719852957704) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 819747496258879528) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 945830694914506760) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 7231970434992514236436) (lf 8658067569) (lf 8658067569))) (node (node (lf 160532187643908) (lf 1008885487811067920) (lf 160532187643908) (lf 160532187643908)) (node (lf 1663051) (lf 116559910174766) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 93466273767466) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 6936777505910978658346) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 8707691962986127622194) (lf 1204357)) (node (lf 8486322021408760414342) (lf 117657408552976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625501773) (lf 864791188308672564) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175145189) (lf 882810542673657912) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624270987) (lf 3342701) (lf 8117504244514963456060) (lf 13624270987)) (node (lf 3154452497) (lf 16912449560) (lf 3154452497) (lf 3154452497)) (node (lf 8929206034056095482002) (lf 1080966172667117626) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445818464107210014928) (lf 1004423676739420234) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117108525670533) (lf 1080953531236483100) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 9298023790048298139676) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 1135024762163740748) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 8560136001704948105224) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 1135024764781297750) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 119858042454056) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 882786897200971796) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 8560199058696801173524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 8707800049377184710706) (lf 4630585349)) (node (lf 3825541129) (lf 9298239956233342550032) (lf 3825541129) (lf 3825541129)) (node (lf 8191291231262545068174) (lf 1135012667535654964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 1004413780195098684) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3506557) (lf 7748569367438147846212) (lf 9731956871)) (node (lf 11289920813158069854226) (lf 1008926169741606936) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7852433429) (lf 981890277923455040) (lf 7852433429) (lf 7852433429)) (node (lf 68727329169461) (lf 114362028032080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 105564055535668) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 8265096193911231774748) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767885) (lf 8265123246295321624660) (lf 53332555767885) (lf 53332555767885)) (node (lf 1139548160517701820) (lf 8707908112678497615880) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269903) (lf 85771570872336) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 8855446054063609479208) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1062954525352886292) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 6936777503711955402790) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 7674728341350577111096) (lf 11208302727)) (node (lf 58827831894059) (lf 1008898681950502936) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 1008922871206674484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980517101) (lf 936856487451033668) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715081) (lf 89619861962768) (lf 8117504250012521594950) (lf 10805715081)) (node (lf 64324987412501) (lf 783712102170083356) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839151175) (lf 14227767372) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 120954064461916) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 981890282822516800) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 7822203205952626606120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455517) (lf 860285394489851912) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105535) (lf 8560090972305744085012) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 95667175669776) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 102266258800686) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906709733) (lf 91267250511910) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 7674755353052736733222) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 8707854095871248138296) (lf 92918464454791)) (node (lf 3154468903) (lf 100060658843672) (lf 3154468903) (lf 3154468903)) (node (lf 102158438002440724053245970) (lf 138550679928886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 107759924928580) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 117658683621400) (lf 990906275016179792) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 100066027552796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 189122443132952) (lf 119861129461846) (lf 189122443132952) (lf 189122443132952)) (node (lf 16980599027) (lf 6936723444023752441864) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361557) (lf 16912769148) (lf 10537361557) (lf 10537361557)) (node (lf 11658900736126696718364) (lf 102265856147496) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1843423) (lf 1044909887320743944) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 7748479269057321205780) (lf 8657969217) (lf 8657969217))) (node (node (lf 160535408967684) (lf 100065222246416) (lf 160535408967684) (lf 160535408967684)) (node (lf 99740291233317385788735498) (lf 138550143057966) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 860290894866645042) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 7453313361573549899818) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 8117414167024857743410) (lf 1204359)) (node (lf 3825541159) (lf 138548129792016) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465414) (lf 12482723892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461608) (lf 945860937456959544) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537279627) (lf 3178869) (lf 8560280145480326545468) (lf 10537279627)) (node (lf 7583686673) (lf 119852807847960) (lf 7583686673) (lf 7583686673)) (node (lf 7852433491) (lf 8265105217603160948794) (lf 7852433491) (lf 7852433491)) (node (lf 1153054011731804368) (lf 1062960569982378058) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 116558232961156) (lf 819747502097350696) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772715033) (lf 117658213859356) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 1080987063388209228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 8560172030501967134728) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 1135030262339436640) (lf 221207) (lf 221207)) (node (lf 4362575929) (lf 954855485617045544) (lf 4362575929) (lf 4362575929)) (node (lf 13060808272824844976194) (lf 1004411578487455764) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3211529) (lf 8707800032884510294036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122437) (lf 3178833) (lf 8560280139982768406578) (lf 1122437)) (node (lf 7046897705) (lf 10469212184) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 14362001460) (lf 1712209) (lf 1712209)) (node (lf 68727060930667) (lf 990895278490615868) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3408255) (lf 936856482417868868) (lf 13892706443)) (node (lf 133602945163411) (lf 756690502795198492) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 8043708263219759530048) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781667380) (lf 1044950569250971730) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3825410069) (lf 119857706909748) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 8265123215508996046876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 9298167937122211463254) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 8707610881700160389140) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 6420223621556246741008) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 837765192095268910) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 122605479559188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 7231952430489609371686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 8707746009480191049784) (lf 11208417415)) (node (lf 12550791339) (lf 11677319192) (lf 12550791339) (lf 12550791339)) (node (lf 132505178595473) (lf 1080987063388209204) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211047) (lf 945863680263340100) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 963859940119330832) (lf 8707800062571324244042) (lf 1204243)) (node (lf 3825639445) (lf 9297942725255005323292) (lf 3825639445) (lf 3825639445)) (node (lf 1108007568553951430) (lf 16107044940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577798329) (lf 127551134302303) (lf 16577798329) (lf 16577798329))) (node (node (lf 12550627467) (lf 1335372) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 864783491727261736) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 1004406080123928584) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 7305739396888977145876) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 8264925050528321617936) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 105564793733166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 882810541734133802) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 8117504232420335550502) (lf 3359023) (lf 3359023)))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 7453367414664683094076) (lf 756683911430455428)) (node (lf 25841409253391) (lf 12885426200) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092925651) (lf 1135007169977614390) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194665) (lf 945864779774967878) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 756694358065217564) (lf 8560280157574954451026) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 7084387479601361141788) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 123159932829786) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 8117315064743311228936) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345243) (lf 116561319460940) (lf 14832345243) (lf 14832345243)) (node (lf 16980091067) (lf 8264979106917989695528) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 122604674252808) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 846758101591228436) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628540203047) (lf 102264245534736) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1080959575597350958) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15503777959) (lf 882803389875388466) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 8117414162626811232298) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 8707773023381373927466) (lf 155653)) (node (lf 96218610196615) (lf 7896071233846752313360) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140427) (lf 9298113871936450363438) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282160193960349040680) (lf 1004418177570586674) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885804043) (lf 3228009) (lf 882808888842813500) (lf 2885804043)) (node (lf 131403384938639) (lf 1080969471201902616) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 12482871354) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 108859436556358) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 10940022812) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8855274910680699322396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 1008919572671742028) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 8707664918298619166728) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684894365) (lf 1080977171206242382) (lf 12684894365) (lf 12684894365)) (node (lf 1135012671898730652) (lf 8265006128515753967656) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564942032) (lf 1004400583371014164) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17248952545) (lf 8560172037099036901396) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3293511) (lf 8707746006181656166450) (lf 1597579)) (node (lf 7046766631) (lf 7896161305839299887120) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967755) (lf 1135009369000722484) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 101162855161912) (lf 16040960235) (lf 16040960235))) (node (node (lf 1286289) (lf 3252619) (lf 1062952873937961020) (lf 1286289)) (node (lf 1369129474180055056) (lf 981897974504865816) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 46734814781461) (lf 116561118134336) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 945870283775557712) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838921751) (lf 1008898686447255592) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 954848888547278876) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057755) (lf 9298113889528636407886) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 7748569334452799012872) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614215221262) (lf 864770297587499024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 9298086847040151207976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 936830092729516052) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 8560280123490093989908) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 7305757431078695960632) (lf 13221666949)) (node (lf 128105521160329) (lf 783718697226534936) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 116553870311476) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788191944845590604) (lf 103361878417468) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187857) (lf 756694357259911184) (lf 990899677946413124) (lf 1187857)) (node (lf 1089973376418857106) (lf 7822176177757792567324) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120960574963908) (lf 8265105220901695832128) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986798647) (lf 1044956066809086015) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378251) (lf 864793393975787578) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393243) (lf 9298239962830412316700) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718491165) (lf 107764958093380) (lf 68725718491165) (lf 68725718491165)) (node (lf 974943) (lf 765693308298412052) (lf 974943) (lf 974943))) (node (node (lf 2214830105) (lf 7822176171160722800656) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 1008901980485484590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 860261) (lf 882796792805621798) (lf 860261) (lf 860261)) (node (lf 3260709) (lf 8117414160427787976742) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 8560199078488010473528) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 426008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670224) (lf 105565330604086) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194319) (lf 1044942872669356095) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 89620666875928) (lf 1044946172009840714) (lf 5570256915)) (node (lf 7852171285) (lf 85767007666204) (lf 7852171285) (lf 7852171285)) (node (lf 6510272597) (lf 123159127523406) (lf 6510272597) (lf 6510272597)) (node (lf 16510681272) (lf 6789068426640514777096) (lf 16510681272) (lf 16510681272))) (node (node (lf 51131384569877) (lf 14362632278) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 1008898681950601256) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 1004411577682149384) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958079) (lf 8560117993903508357140) (lf 1958079) (lf 1958079))) (node (node (lf 1368227) (lf 9664102416) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 8855301942174068244526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798663) (lf 1062954526829281322) (lf 7986798663) (lf 7986798663)) (node (lf 3227955) (lf 8707854085975643488294) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522881) (lf 6936804531906789441586) (lf 9518817189505810874372)) (node (lf 6715398561535624495238) (lf 9664299024) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625469003) (lf 8855446057362144362542) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175145191) (lf 97864320278578) (lf 16175145191) (lf 16175145191))) (node (node (lf 1269899) (lf 3178861) (lf 8560199080687033729084) (lf 1269899)) (node (lf 1071961176664227982) (lf 14362001432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 138550948364346) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 945866978798223434) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 7822284264148849655836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1135023662652096588) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 8560117987306438590472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345237) (lf 1080980469741125716) (lf 14832345237) (lf 14832345237)) (node (lf 516151) (lf 113260972589096) (lf 516151) (lf 516151)) (node (lf 1153045214564843680) (lf 860290892853379092) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3187075) (lf 891794097865015316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3244363) (lf 909824989048946738) (lf 1089541)) (node (lf 466985) (lf 8855401004873196158992) (lf 466985) (lf 466985)) (node (lf 131405666967695) (lf 981890277923356724) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 1004410481660166204) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3375485) (lf 7748542345840383574084) (lf 5301739535)) (node (lf 1466419) (lf 1080980466318344216) (lf 1466419) (lf 1466419)) (node (lf 6241820693) (lf 131954281152576) (lf 6241820693) (lf 6241820693)) (node (lf 16846315699) (lf 1044949469739343952) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 11678277678) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897448) (lf 1134992876326453276) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718605901) (lf 8855419053356566134862) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910140) (lf 936823497069035528) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1564833) (lf 1008885487810838544) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 990873288258060308) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1044916485195890708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 8707709980683172020280) (lf 4765048839)) (node (lf 1044936279962468488) (lf 92364077334552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843418129) (lf 131948912148532) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484331) (lf 909834889686761540) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035389081661512728584) (lf 864780748316999696) (lf 7674755370644922777670) (lf 10035389081661512728584)) (node (lf 33538661834773) (lf 783712100559470620) (lf 33538661834773) (lf 33538661834773)) (node (lf 990909030104334484) (lf 9298167925027583557696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023639) (lf 1062970465587028060) (lf 2023639) (lf 2023639))) (node (node (lf 6107389979) (lf 12886237248) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 7084333443002902364200) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 1004384089891045384) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 7305712375291212873748) (lf 2105591) (lf 2105591))) (node (node (lf 2214797329) (lf 783705503489703952) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276495052932) (lf 819750794793762862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 1004418176765280294) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 8707800052675719594040) (lf 9740061028098481635332)) (node (lf 1941693) (lf 131948911951896) (lf 1941693) (lf 1941693)) (node (lf 50033618231379) (lf 116560447045686) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 1062957271447494724) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 1597464) (lf 945870278742392912) (lf 12013707411)) (node (lf 30239992635415) (lf 1008892084880834588) (lf 30239992635415) (lf 30239992635415)) (node (lf 189122443133012) (lf 123159530176596) (lf 189122443133012) (lf 189122443133012)) (node (lf 8389615707) (lf 666607519426314248) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020239958042) (lf 15033983072) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810909) (lf 7822239234749645635624) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 1004418174752014344) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 7305757411287486660628) (lf 8658067553) (lf 8658067553))) (node (node (lf 160535408967720) (lf 1080943082922737680) (lf 160535408967720) (lf 160535408967720)) (node (lf 50033081294923) (lf 119858445107246) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 860288695843356722) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 7674647268860702900266) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 828760195756130354) (lf 1335429)) (node (lf 8486322024707295297670) (lf 119856431841296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 12214255668) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789388457) (lf 882806688410271800) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3285391) (lf 8560226102284798001212) (lf 11476885643)) (node (lf 7583686697) (lf 113254932774936) (lf 7583686697) (lf 7583686697)) (node (lf 1744981) (lf 1135009369000869946) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 1044946177043005514) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85771907383428) (lf 1134996726765027356) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 10469605404) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 1008926169741606988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 7453367386077380771848) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270363) (lf 1008926174237950042) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 123156577386536) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 1004410478975811604) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 8707773011286746021908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 172037) (lf 3408207) (lf 936846586813218866) (lf 172037)) (node (lf 7046897705) (lf 756690501989793816) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 622644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 936852082962071612) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3539325) (lf 8117504248913009967172) (lf 11745239183)) (node (lf 11289920815357093109778) (lf 1080987063388209176) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327672045637) (lf 1008911876090331200) (lf 64327672045637) (lf 64327672045637)) (node (lf 64328208916533) (lf 114356994695248) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677910037) (lf 1335348) (lf 1677910037) (lf 1677910037)) (node (lf 67623924949035) (lf 8855392004271011168284) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 8855446078252865290324) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060608667254972) (lf 1044909888126124040) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1564827) (lf 702640711807500304) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 9298167911833444024360) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1062930883168428052) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 8707664934791293583398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 7748515317645549535288) (lf 13355786375)) (node (lf 1342130966965370923) (lf 1080956277062172696) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12396716473473078771728) (lf 1080980466318344244) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980484325) (lf 936856481008582724) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940553) (lf 927831143100301328) (lf 8707800060372300988486) (lf 14026940553)) (node (lf 4094107701) (lf 7822203199355556839452) (lf 4094107701) (lf 4094107701)) (node (lf 135804116164807) (lf 14362001484) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 122610311397468) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 1008911880586788928) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 8264925063722461151272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 1004400582565707784) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 801722105317441556) (lf 2056439) (lf 2056439))) (node (node (lf 6509830161) (lf 783705505100316688) (lf 6509830161) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 837765193303277614) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 122606687518758) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 8117477210822571278374) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 990893080876646456) (lf 92918464454789)) (node (lf 3154468879) (lf 12482723864) (lf 3154468879) (lf 3154468879)) (node (lf 102158438020455122562727954) (lf 963870381587398710) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 122608700784708) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 117660831105048) (lf 8707908152260916215888) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 819740899189112860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 123159664394326) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 7231871349203642138632) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 837761894768394280) (lf 12953559227) (lf 12953559227)) (node (lf 1827035) (lf 1062924286098661384) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 8117414150532183326740) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368103) (lf 819734302119346192) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 954858784151928878) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 846774592856358962) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 7674674290458467172394) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 8560136024794692288562) (lf 1335431)) (node (lf 2751782921) (lf 954842291477512208) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929465358) (lf 102259682132020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 990896933730746424) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 3195253) (lf 8707854098070271393852) (lf 1187979)) (node (lf 4362412049) (lf 123151745384472) (lf 4362412049) (lf 4362412049)) (node (lf 5704933397) (lf 8855446063959214129210) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011597586640) (lf 1062972121162809418) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 954848892909928580) (lf 837761900606865448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953542185) (lf 119857237147676) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956382669815962) (lf 1135030259721961548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 8707745983091911983112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 1135039058432458864) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 1008898681950797864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 909832138022010900) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 936830094138802196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 990889782341763122) (lf 10000343173)) (node (lf 7046766601) (lf 85767007469592) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412365) (lf 14630469684) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1044938474623066172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3506559) (lf 8117513256112264724548) (lf 11745222791)) (node (lf 133603213598867) (lf 7084306414808068325404) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785989) (lf 8265069192104676802624) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724904574675183108148) (lf 1062964968028889170) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2214797321) (lf 131952334995508) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550600218) (lf 8855419025868775440412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 8855446081551400173658) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 747678909788897300) (lf 1056863) (lf 1056863))) (node (node (lf 1564815) (lf 756683905725431824) (lf 1564815) (lf 1564815)) (node (lf 11953940565911115702338) (lf 864786790262145070) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1876069) (lf 860285396503117862) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 7674674288259443916838) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 882806689819557944) (lf 13355901063)) (node (lf 11745452171) (lf 95662612267032) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353681) (lf 1135039055815114804) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 1004418178778546244) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 981874338628845584) (lf 8560235117180634153034) (lf 1543675923)) (node (lf 7852204085) (lf 819740897712701468) (lf 7852204085) (lf 7852204085)) (node (lf 999917328870719638) (lf 16912449612) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248886969) (lf 129755190820972) (lf 17248886969) (lf 17248886969))) (node (node (lf 14698111115) (lf 1597516) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 11274715176) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 882810539452432392) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 7453313349478921994260) (lf 2023663) (lf 2023663))) (node (node (lf 15100813469) (lf 8855220860888101011472) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 864786791067549742) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 882798991828877354) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 8560226090190170095654) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92368171745412) (lf 3195235) (lf 7674728343549600366652) (lf 92368171745412)) (node (lf 61026049810471) (lf 105558217064472) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 105565599039546) (lf 118211795902611) (lf 118211795902611)) (node (lf 8657969261) (lf 990900776048754758) (lf 8657969261) (lf 8657969261))) (node (node (lf 1220629) (lf 89620667072540) (lf 990907374527807570) (lf 1220629)) (node (lf 101717107859607) (lf 102265050841116) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 131956025983066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 8560036922513145774088) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 117658683621452) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559197) (lf 8855274917277769089064) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 860278798225293332) (lf 6510321745) (lf 6510321745)) (node (lf 17249050817) (lf 7453367392674450538516) (lf 17249050817) (lf 17249050817))) (node (node (lf 10846928735012546469894) (lf 837748700628860944) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1053955576127045770) (lf 1135002771931103278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9076870068535266164902) (lf 1004410480989077554) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522875) (lf 846770196219133994) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 8560226092389193351210) (lf 90119)) (node (lf 127005338443943) (lf 8265006115321614434320) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162635) (lf 8265105211006091182126) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621353597059760168) (lf 1004423675128807474) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2885902347) (lf 3260777) (lf 7674737350748855124028) (lf 2885902347)) (node (lf 855780147877691534) (lf 622616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 116560715481146) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107217) (lf 122608835002438) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83417800140907063963435012) (lf 13087506460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 981901273039798348) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 801715508247674888) (lf 2072701) (lf 2072701))) (node (node (lf 14832378013) (lf 963886881576763476) (lf 14832378013) (lf 14832378013)) (node (lf 1564735) (lf 8855301938875533361192) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 860288693830090772) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17248952513) (lf 8707745989688981749780) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335443) (lf 3342663) (lf 882803391284674610) (lf 1335443)) (node (lf 31338833174537) (lf 8265096187314162008080) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300559) (lf 12885426228) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 122607895478328) (lf 16846266603) (lf 16846266603))) (node (node (lf 1286277) (lf 3449251) (lf 7453376426261984362564) (lf 1286277)) (node (lf 1369155863667130408) (lf 1008919572671741976) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 64327135158293) (lf 117660629778496) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 945870277333106768) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 1080956280485314600) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 981870486714155036) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 8043744299713359953998) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 8117504215927661133832) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319067) (lf 9663873040) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 7896161319033439420456) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925351) (lf 945860935041040404) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 8707854076080038838292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3162451) (lf 7453331383668640809016) (lf 1105927)) (node (lf 101166412513416) (lf 92362466721816) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434513) (lf 117653516156980) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314358860) (lf 122608163913788) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1140973577) (lf 89619861766160) (lf 8707908145663846449220) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 8043537106642709839900) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 8855401031261475225664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1044956072647655516) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 102265520750650) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 783718697629237288) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726983244) (lf 12818743391) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 909407) (lf 6789203541226405904404) (lf 909407) (lf 909407))) (node (node (lf 2214830097) (lf 8264898028930557345808) (lf 2214830097) (lf 2214830097)) (node (lf 125358554259650) (lf 1080959575597154350) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 8560136018197622521894) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 8707773031077955321912) (lf 22541666230281)) (node (lf 1548459) (lf 5100699672) (lf 1548459) (lf 1548459)) (node (lf 1080987069898670224) (lf 864791189114060854) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194287) (lf 1044942878508122180) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 10939170840) (lf 1062960570519355466) (lf 5570453523)) (node (lf 93091568025198314593337364) (lf 927827290380206108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167513) (lf 131955220676686) (lf 5839167513) (lf 5839167513)) (node (lf 140753999036600) (lf 6936642379230459625480) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10478020867438799962132) (lf 14362894422) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738221977629) (lf 1080956277062271016) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232471708) (lf 909801897895477256) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445859000902036996286) (lf 8707691946493453205524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1400995) (lf 79169937899536) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 9298023799943902789678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1062942977796333610) (lf 7986798631) (lf 7986798631)) (node (lf 3277107) (lf 8707908129171172032550) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7674674294856513683506) (lf 1106053)) (node (lf 8486322024707362447522) (lf 113259361976336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140421) (lf 9298167915131978907694) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404841) (lf 122607492825138) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1400971) (lf 3195245) (lf 8707773033276978577468) (lf 1400971)) (node (lf 8781505959233624260750) (lf 15033171992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 954865381221695546) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 990902981514461258) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83418980840616371656237060) (lf 981874339434151964) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 981902372551442508) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 828737106011947016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730837) (lf 1008923977362178134) (lf 121508719730837) (lf 121508719730837)) (node (lf 516143) (lf 116559507521576) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1004406080929234964) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 7748542319452104507412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 7748569357542543196210) (lf 1409359877)) (node (lf 335881) (lf 8265123208911926280208) (lf 335881) (lf 335881)) (node (lf 131405532717255) (lf 1008911876090232884) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 1004411581171810364) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3391869) (lf 8560199085085080240196) (lf 5301985295)) (node (lf 32439284441139) (lf 1008923970718318616) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433477) (lf 138551351017536) (lf 7852433477) (lf 7852433477)) (node (lf 16309182643) (lf 1062963868517261392) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 13087653934) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 7896134290838605381660) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 8855446074954330406990) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606779068) (lf 8560235080896750436360) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826977) (lf 1080943082922508304) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 8265105207707556298792) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1044940126843371540) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1062930883705405460) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 846777892800528440) (lf 9597689991)) (node (lf 127555698237576) (lf 954855485616750616) (lf 127555698237576) (lf 127555698237576)) (node (lf 62128917192721) (lf 138546787221556) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 909834883244310596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956873) (lf 10939924496) (lf 8707773038774536716358) (lf 9731956873)) (node (lf 3557187605) (lf 7084333436405832597532) (lf 3557187605) (lf 3557187605)) (node (lf 120960574849172) (lf 9298239982621621616704) (lf 120960574849172) (lf 120960574849172)) (node (lf 2023607) (lf 1062972122370768988) (lf 2023607) (lf 2023607))) (node (node (lf 10537361555) (lf 105564055633984) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 95668786282536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 860278797419986952) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 7674647256766074994708) (lf 2105583) (lf 2105583))) (node (node (lf 4362346521) (lf 6715398548333900709904) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 7822239238048180518958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 958565) (lf 1004423674323501094) (lf 958565) (lf 958565)) (node (lf 3309863) (lf 8560172046994641551398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098951421958) (lf 3375457) (lf 936849885348102200) (lf 9740061028098951421958)) (node (lf 15839232170) (lf 138546787024920) (lf 15839232170) (lf 15839232170)) (node (lf 102158438020456222141603906) (lf 123157516910646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 1062972120760156228) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 10939367448) (lf 8560280156475442823248) (lf 14161191059)) (node (lf 65424633258023) (lf 1080949679992504348) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054145634328) (lf 131955623329876) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615675) (lf 6567788562548890320904) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020038606868) (lf 16107462768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11658900736126696767540) (lf 8264961092519480180776) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 778327) (lf 990866691188293640) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 7453331363877431509012) (lf 8658067521) (lf 8658067521))) (node (node (lf 160535408869380) (lf 1134986279256490000) (lf 160535408869380) (lf 160535408869380)) (node (lf 99740291233317385855918146) (lf 123156980039726) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257863) (lf 828760194346844210) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 801734199945347114) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 7231970451485188653106) (lf 1597573)) (node (lf 1384489) (lf 123154966773776) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 100060658843700) (lf 1695823) (lf 1695823)) (node (lf 15638241449) (lf 936853738202202168) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624369291) (lf 3482023) (lf 8707800054874742849596) (lf 13624369291)) (node (lf 4362461201) (lf 116553870311448) (lf 4362461201) (lf 4362461201)) (node (lf 6241820755) (lf 7896134307331279798330) (lf 6241820755) (lf 6241820755)) (node (lf 1085498367919587536) (lf 1044946171204460618) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954848892909928580) (lf 783718705078321192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558569) (lf 113260167282716) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 1080983764853276748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 7674728314962298044424) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 1080983768276009050) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 131952670539816) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 891817739512496148) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 909808496374530068) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 8560235103986494619698) (lf 4630683653)) (node (lf 7046766601) (lf 85765396856856) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125265038) (lf 13825065012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 1004418178241675324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 3359103) (lf 8560226106682844512324) (lf 13892722831)) (node (lf 102816619585683) (lf 1135039055815114776) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1080969471202000960) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 990907373118521426) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31337759285257) (lf 10939367476) (lf 31337759285257) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 9298113862040845713436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767837) (lf 9298167936022699835476) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 6936723450620822208532) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 7822122127965194256400) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 9298239969427482083368) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 105013293514772) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 801732000922091558) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 8117450199120411656248) (lf 11208351879)) (node (lf 1342130966160039946) (lf 95661001654296) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 132506252353743) (lf 1135023662652096564) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399416036) (lf 1004417079266902084) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14027071633) (lf 954852740864573456) (lf 8117504252211544850506) (lf 14027071633)) (node (lf 33538930286613) (lf 8264925057125391384604) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 14630469708) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1062977062656868447) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 1080969474624847936) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 8855220874082240544808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218709) (lf 860288693024784392) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056431) (lf 6936804515414115024916) (lf 2056431) (lf 2056431))) (node (node (lf 6510092321) (lf 7822203192758487072784) (lf 6510092321) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 7822257252446690033710) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 860285396771553322) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 8707773021182350671910) (lf 3260715) (lf 3260715)))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 8707908139066776682552) (lf 756683911430455428)) (node (lf 3154436111) (lf 102259682131992) (lf 3154436111) (lf 3154436111)) (node (lf 102158438020456222074355730) (lf 1008906378532192310) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211053) (lf 909835982755938374) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161240211) (lf 131952334995480) (lf 1044949470544724048) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 7822239228152575868956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 131955757547606) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7453232278088559411208) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 113260637044812) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 7600896320263237877800) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827031) (lf 105012488208392) (lf 1827031) (lf 1827031)) (node (lf 2105597) (lf 8560136008302017871892) (lf 2105597) (lf 2105597))) (node (node (lf 30239724216359) (lf 7822239221555506102288) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 981880382318805038) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 1004406082942500914) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 7231970447087142141994) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 846774594265645106) (lf 1597575)) (node (lf 7046766631) (lf 1008885487811264528) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929432590) (lf 954865381221548084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 1004423675531460664) (lf 7315742795) (lf 7315742795))) (node (node (lf 1286283) (lf 3277173) (lf 990895279899902012) (lf 1286283)) (node (lf 7583834153) (lf 131948912148504) (lf 7583834153) (lf 7583834153)) (node (lf 64327672045651) (lf 9298167921729048674362) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 111063493148746) (lf 1990771) (lf 1990771))) (node (node (lf 116558702747780) (lf 864783498371137576) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953542169) (lf 123155772080156) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 1135039055815114828) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 7674755336560062316552) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 702640708586242064) (lf 778267) (lf 778267)) (node (lf 106115557171361) (lf 1080956277062467624) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8117513229723985657876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 1044932977870307378) (lf 13221568645)) (node (lf 101716168335497) (lf 1008892084880637976) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434573) (lf 15033172020) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314408036) (lf 1062954528037240892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3539327) (lf 8560235113882099269700) (lf 13892706439)) (node (lf 837769598262853778) (lf 92369446043676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785941) (lf 7896161332227578953792) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676543674628493180980) (lf 115461539659858) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3825410057) (lf 138549404860468) (lf 3825410057) (lf 3825410057)) (node (lf 103916399648939) (lf 9298140883638609985564) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556749) (lf 9298240000213807661152) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007735) (lf 6789167512429386874900) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 7084306408210998558736) (lf 1826959) (lf 1826959)) (node (lf 11953868503918561476612) (lf 11677368366) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315726437) (lf 860288695038050342) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 8707691956389057855526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 7453376419664914595896) (lf 13356032135)) (node (lf 15772016811) (lf 1080959575597105176) (lf 15772016811) (lf 15772016811)) (node (lf 131956429430990) (lf 102266795671606) (lf 131956429430990) (lf 131956429430990)) (node (lf 7449731119) (lf 990899682979577924) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 1008895936393117712) (lf 8707809069770579001418) (lf 1812111379)) (node (lf 4094074901) (lf 837755296490618908) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568553951382) (lf 116562057658446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181884648) (lf 129750157590623) (lf 17181884648) (lf 17181884648))) (node (node (lf 14698373275) (lf 13826023502) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 92364077432872) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520916) (lf 882780300131205128) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023647) (lf 7674674278363839266836) (lf 2023647) (lf 2023647))) (node (node (lf 12953329809) (lf 9297942718657935556624) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151111) (lf 7822284274044454305838) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 909832139498405930) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 8707800042780114944038) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92368641532038) (lf 3342691) (lf 8117450201319434911804) (lf 92368641532038)) (node (lf 91277957943849737030778894) (lf 954868679756480536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361361107) (lf 864793388137316410) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194641) (lf 1004423676470984774) (lf 7584194641) (lf 7584194641))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 1044950570056351826) (lf 29139004497941)) (node (lf 135802102669479) (lf 837755297698627612) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 131956428636256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 6936777487219280986120) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805813397) (lf 119857706909772) (lf 10805813397) (lf 10805813397)) (node (lf 16980123837) (lf 105564391079976) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 1004393986301149204) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105585) (lf 7674728321559367811092) (lf 2105585) (lf 2105585))) (node (node (lf 10847144907794660253702) (lf 7822257235954015617040) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1053962173196812426) (lf 7896161322331974303790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1908841) (lf 1004411580500721714) (lf 1908841) (lf 1908841)) (node (lf 3178813) (lf 7674728333653995716650) (lf 3178813) (lf 3178813)))))))
set_option maxRecDepth 524288 in
private def p31637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122e1dc848a86af0e4c1ab435187260d421a7c393069d084e0f28212841f0794107421583ca085215fc1e9057d0b0e0f482c289270ee4249448d87721232106c1e504190f9e1da83e689c715dc27144e18aee138226fc57709bd0c161ca830486130e5418442c783d20b1a160c1e905810b160f482c484cb079c13243e9876a0fa21f2c3b507c90f861da83e087c70ed41f143fd876e0ff21ffc3b707fd12461dc849089b715dc26d44dd8aee13721d2c39107490e8e1c883a28b1315cc2c4451d8aea147228cc5750a31145e2ba85168a3715d428d5119876e44622c3c5730b0d16162b985848b1715cc2c545b9876a489200fc5b9003d0e060ed8380a28b15dc8a2518983d246228aac39522a948ee021882e8c8f079432352398cce1a6a91bc0d900ae08423d5c8a70f5548d6077811ca4670a1c05e80b500ed1ee63dc81a48fdf229c3f7523180ae0702917c6670d2948b60ed83a6a4571e94450522980ae488c10852278bf217c437046498c92193c2dd522580be17ec1f45223817a02e401543c387560f0a910c5570b11487e24d84b3095e3e02900d21f2402292c18c8b68a4030c8c900521f94f6319418d8b7e891f0ee4247521d872e02d408c521b83920d740a3816aa433072c43c816b0f6b203c3da52178df20d421e6c03f0799198e33186610b7548567c4849d2181484e3a687550e55123e357848ea4231de4329872c891f03e4247520f876e18d42dd401f8b56007c109435387260d4a906c0ef0921482e0298212a41317e42fa8766a40f096c1a852058df20d4a8c6c7792319480e1dc848ea40329c418b8a7aa3ff22243cec86d0f3947f60f285f1041d0d561c98354a3f70e4c37c8354851b0e5c14651f98722076c1d151f7851247d6337866b0b7513c626984f087531e241d451f38b860f0a8f8c08904b147be2e483c4903321b440c51ed81c600d417284a7228e1e8c08547a590da1e923d3c8030f4d47ae2d385a90e0947a62cf85a10e09448e2fd9122a3cf04140b551e58ba617c48d651e38f12078c1d34381870247863be83a6a3bf1dbc1ce51dd8ad61dc4227857ea3b7077c1d34735814a027c39a8057005547661d584110b920f028ebc5c70062458a8eac5c70e1e19128e9c7d10f7d47468d687770ecd473e0f091a88b1b1e242c651cd8db61b743b351cb827212cc08551c98112095a3f1c8a90fc5274614a829f13a116362b981e30b19471e2e785cb219547168e290b90b9a43e28e2c5c70b9242ea8e1c0f909250bd61c682f4a3831e6c40951bf80660f028dec3b500b203041f451bb85f2448a8dcc02b224e0aec18451b781220fea0a8c15502a20fea8dac577225200ac0a781c08fb722e43ed51b38ad615fc0b491b190e246be45887aea35b1bd437985baa357077c8d4c0b501b108460f28210a34f02441fe512383ca448a8d2c3910f060c9c1d451a38c620ff41fc80230df616ea78fcf171e56102c78f51a187220ea28cfc6f70aaa1cc28cec14909fd10d62bc80c10869466e04883fea333202c43ac87710e9465e0ef80d8a32b0dfc3965193808244bc01551918de2053419d518f87261c048c6c6610ecd462e2b985590b110f2e02283caa3131abc07c82c2a30f17140f851858bd201341ec5183843a46060f7917f80d645f63e0879b91561e6a8bdc0d500f545e63338698a2ef010408a517581aa02a28b9c0ed22e30104374c18b02291b96374874d0dc945be44887c2a2db08dc0f7516b846207ba8b4c70d09721afa8b3c61f0c8145960b1810ca2c70b840f951618c4219028afd12d1119457640a8891914a22428adc24900fd456617091578e1e1afa8a8c03b22a1455636c812f061120a641488a91021454e00c801100f1454606a8078a29f16d42d083cea29b1a2c3428766a2971ab438182c4a293129c071810ca28f173c17281f2a28b1b6409784dea2870ec435080e308e91e8e3e288950f45450602183caa27f199434c411f835606a4146875d06150466333828c8103047c009811880ff0204007807ea27b15cc2c65139876e44e2323c5f104820bf402d82128c87191c2c886428d3b44bc08a46978d2e1d3c34e513b8c3e103432251398c6a02641fe512f81d603a40e047cb8bbe44cc303912f0f9544de1d985d7079510d6338843485170e5c14551078af219c421c473582e605fc04f81c101d2441a399c7330e961cd2883c1e5015200ac0b9817f220d44d62bc8434904b21b4412481d915220a23c6c78d103944ce00091318bbe07fa897c8a911011f4645487d08007000c425c62104ad1e4e3c9884a910717741eb47918f22220a40fc6070b2e1ada3f3c7930fcd1f663c8881e8f2b1e543ec482f876617541e54287872e0a1a3e9c3b307951e563ca882e8f9b1f3445587d2a25b22a43e547d5914a1f52895c5df0c0d44a6094812d0055449e095812700550e9e1c883a6a24b1a642e9869aa247017c109512181da0b0a88fc07300ea00aa88ec6810cfe41da88dc4151e4d44660a8815507fd445e0f285a905720852889d11522260b74164901ea22b0b5488a5113a226445617082cb2029444e80682d1209d428633f86812141443e887910b222333642278a0ca21f336c886ccff08962862885c449087e3392884c057220f016c0e05105808204727cfc49909523e7a1dfc3ab09620efa881c1d70739) (ReplayFast.packedGroup 6 0x4b9e33892e6a6130a1c983c1b906194bde8c492f705814c163c48588a6070df48f153018336050297fc0ff038a05aa97ec6ed0e314bee96b816aa5f30dd48f152f78d5a146297ac03d00f14bce0938304a3230abc8c852f1855e0cea975c12525d54bbe07682bea5db04bc27052eb8ade0e2c36382af05ea1fce3f98748a3df1db48f752e9a4460a3228bc3b9076e145a973c0c105194b9636382f4a5c721bc2bf52e18036045296fc6b3020a3ea296ec15903814b6e19291a125a71d343a792d2a5b31ed40b652d78f661fea930c1470dde49840b647af8a7a1eba818c67b20614b5612e828aa5a3080c14482870eba4b42969c203051a4b460dc830aa5670dd495952cf84b648560609214a59b1e4440952cb8cce0a2c1359178a53f0e4c94f52c9807a477c01552c783660362962c03f07914b0e2fb83e6a583194c34c52bf83c21dec89e52bd9e52087c77c52bb90ba21c295cc7b310154ade93a83c2a56b1e1489e52b3a506096c1d381a703564a02958c75724c54abe10582b700554ab63c391da8ab71dec2ad52ab84b647ea954c0a123694a9e128927f828e0d9493f51e183be4782952c301058520d642e8834829f053c0888192a5471b443b352a187da197c20e529f8dfa0d4c94ec6a90ecd4a6e0ed92998f0e0e9a94bc7910f814a5602a8078a52718cc13252918e020d52947c6f70a9a1cc2946c25b24c64a2e0d991faa513071c943d2850d8b0d9436252858a7a1db42bf528384b61d2c3a783550366498a940d2630eae0d5293fc6ef067949f63c3869aa4f7227c403527984060c2c0dc8118a49702ac0ce924aa4ef010c1e452758f92206a939c54d0b1149c637883ed09fd49be893830aa4db1c0c28e526b8ca216ea934c0a3013a00aa362c1470a7a072c43891af02d9196e3f187bd05661b1432d887aa48b19749225267808202a215ec6fd02ae0af41ab5265816a498e12d828aa49f18f43b5854502921bb41f68719249e13fa3dcd1af0f71498638c87b58f6a22d292fc14d0de20cf292ec053042147be8f7857ea4b717c410852598bae0f1a92bc1dd227949560aa851aa4a717ec1f352518dda13fa927c803116549360af87030a35492e19e82510515492605a828a8ab7156c9145247816a48828ccd1990afd4916056841ca48705b48d8857ea48307842c4523f83c244f2914c1dd0b114886333828aa42b19c414552078baa0f1a8fbc793102d47ce37684fca3df1c6444f887087530e441d451e583b646828efc04f00a2070243ec1a510f9472e3328436a393006403b46938cca1a4a454c6ed115146fe33382888ffb1ff443c51b981f21abc16251b3801e006c08e51a3913e1c6a39ac0410e6946761ca91b8903f170440f518d872e47da8c1c1cb236545ee0189182a2d707949145169a43e48528b1c02f239545662e39168a28f173c8ac51038ae648824e8c03323e51bd637a918c917f0e5c90348bd8542274245dc1e523c922e61c491de916f0eac8f748b1875646fa457c623239122ae3c38698915315b48ce411f835a047a441c3ad1105229e01a9146914b173c8b14897876e468a43bc03b22f521b63bb872e90c317148b543f3875e0fca2bfc56b0afd0f4e1d683d287b30eb41ec42f7871a0bda179c38d05e50bc61c682f086730e2c19c427f871e09fa407c38922050e761c4839c87830eac1e043bf806e0efa1dec3ab07790f161d583c488e70ec423943d5875a0f521ebc3ad07ad0f6e1d683da88df0ec42374477876211da238c3b108e113fe2b684fe883b15c420e47b7901e1eda406c80f10191ff640787fc8fe7203c3f941a590ee06923d9c8770f6520e643b8838900721dc43047a190ee1e82006c80300191f8640187e08f93200c3e4479f90061e7a434c86d10d1215e4368856908721b4421484d90da213241bc897106d1fa645387e8913f22c4457485d916221723fbc8b10fed21ee45c887a8f2f22e43cb485b9172216a419c8b910651fd645c87f48fd722e43f54895912a227a433c89510cd215644a8854900322544004865914a219241fc8a5107d20b6452882c8fbf22943ef48539156214a41ec8ab10791f7645587dc8f7b22a43de478b91521e2a423c8a9108d1d2645f874890ff22ec3a4487d917a1d2243dc8b70e91166e43e859a8f7b21ec2cd47bb90fe166a0d2c7bb03491ede3de81a48f2f1edc0d2400d8f2e00323c7c78f00191e2e3c5800c8f5f072c2b5857f10e222c43d7814702d622bc377871710de22e43fa82d3067548f62e39162a44b011426183ce866f0e2c19b433b87160cea19ec38b067913f62b684fc884315c4210441b8ae2106a20fc571083d0fc61d783f087df0ebc1f74475876211d27cfc4b11f3d485e1c99216879b0ecc1e643a983c60ea2905c1e52415483e0f3920ea40b0e4c902520d877248328ddc5fb237547760ea91dca3e3188c8f84151876e05428dbc3b7236d470e35791c2a3370edc8cd518b83ba462a8a5c1e9229546461c59190a34f0edc8d35185875a46128a7c043229d0f2e1d983caa2830ecc8a04119872e0462144c39705110a3e1cb828e887315e421c45158aea14521e4c3b307910f3e1d983ce878f0ecc1e34401876e10021fdc3b707f50fe61db83f8a24307a489044338af210ca218c579086110de2bc8436860f0e54183430b872a0c2a186c3950619)) (q (ReplayFast.packedGroup 6 0x38c08546e985ba0b946c34317a78e07c2083c317275e4dcc6ab879b020e00e41ca83970be2085400d800f1bda0b5416493d10dd237ca6f6c5d1072a0e5c8fe821703e21f1c40c8395072e17c410a801b001e4f5c08d4107820e39c26a9c5af04c91e6e0838d57072a0e5c2f88215008e47f410b82431aa635746c88031026e0b6c036879b0f8207aa6a9c395072e47f412185f1042a011c10b93ab0ba200e46a98d491b2e37b40f893eb8f8e1e749edc13f27b537b616493d11b05354e01c85d105b607c43e387a50f3a12c409d810b01c2038c6f6806d1aa537b69c78ebe820f355c1ca83970be2085400c8047001e47f410b82431bda041c9f5813f027635229f5c5cd00720b740f887c710321e740368d4927d312ec1e141079aba36442e782dd006204dc0f887c70f4a1e7403480c50152058c8f681071cb203849c78df89bdb355c1ca83970be2085400c8047001e47f410b82431bda35742e782dd006207c43e3879d27d24fac06293ed831a02a29f4c5cf1aba00c416e81f10f8a20043e3879d0032011c0078e5f027e01a406280a902c6062c9f48e28a7d704fc03453e987361c441b94ded872a0e5c2f882150036003c8fe82171bda4ec29f3c039256e07ba9f2c0330786470403553b18b9a0b7470ec03927a537b624a811a9aaf0e541cb85f1042a0064023800f23fa085c12082431c26355c2e8803903de1f1c3ce806b018a02a41ca839723fa090401c82170ba207bc3e38819078637b40c684a91c3937b61ca839723fa09041218d57007217442f88215008e085c6c393b10f8e07c416793d11bd94f8e76e84b51d954f862e285d11ccd4f7e2d38656a7bb18a48d353db809601b26e5cdcb184d4f661c9833118354f5e24a83c2a7ab003c00d811aa7a74adc0f853d187260e541cb93cf85820afc2d493cd803608529e5c08f04c94f260c8826ea78f1f1c40c83c0a78b102c8b35275a4ea0f029e1c393072e4f0631a809904c94efe33d8604a77b00c41689186a75f4ebc2ea9372a7774a5c30253b99406275414c8a20a76f169c1fe53af862e4ebc3e953ad8b820b4c9d653b58c3a469a8bed17d03dd4ece2b880af03491e3e3ec878ea7631e7409c806ca75f0e541cb800f042a17c49b953ad8d464e42426c84d0f8d4c3e9878ce50882285a9d5c395072e4ea62fd805f04294e9e314919aa74b17541e553a380f24e8600c80a8a73f04fc036539d8baa48929cdc42322714e6695b81f2a72f17741e953958a02466a9c9c05507cd0fc6044862307e14e4625986bc8d731f1444a86b8a71f0e4c1ca938d81f21abc163538b8c52195a9c4c5d526f13746448863e9b87116c06c4dbf8b7e19ec3204dbd98620a5c5e34c2586ba30926a7c18d01012d66010811a862f2d646de831705a2374218bcdbf062e4dcc1228d4f00622d646de82171b8637442e786a3270f4df40f84dc3a70e370c9b99207892a481a9c3cdbf062e4dcc1228d4f0062085c2e881f10f8e20641e184af1ba14e160c69104a7072b8456f835f15e14e062ee804b07b14dc601a810b0f4607c29b7c5ef07cd4db635280e708e5372e5df8299188136fe6e58dbea6d703bc08d4dcb872a0e446becc1514ca0c646134c138ea61d843714b59862e085c1c9839523124bbc6e58d7d1ba2129c17280350b9e07c43e2889526e10c5e1c9839507220c5c9b78dbd23124bbc9b58dcb1afa304c5ac8dd123da0c8c9b6537f83e64df635e937b912a1f129b7c39507224dbc1ca83170722304c5ac839705222ee29bcc03f0fa50c5e1ca8391065a0c5a9bbc6a30d794dc61c9839505821a7c35e8dd0879b17541e64317a6e20e446df9377062e0c6c5315377948e0c645ad5375872a0e4419653738ea61d8436f5371a6d636f41ca839126df0b249b6c32d1b7d4dae1c9839525de35f41728dd0a397116c8e5536986d222e29b3d367184e0d7c60d536786c60da463e536586be049436382af06220bd445c87eb10094d8e5718c4306ca306a9b0c039077a49d693a81ee891316a41f28488a6bf079c0f2828889131224271535d8efe186434a529d8d5a4a729adc6ef0e314d667af82e520dd4b56015922325a94d5e01a81eaa6ab071c0b652b585160a3412f82070b7511760f0845d25694d4e0d8851ca6a31d343ae8694a69f45f40f8534d82be1c0c28c534b8eee1b8a9a4c7810dc54d1e05880b300554d162ac93438f0248a20a2c14502d94d060a386ef06754cfe1bd91faa67b1e0499dc46322794ce61be83a6a66f1b1c09282f6a66b077c992c32b26494cce29e816ca6631fbc3fc532f838a1514930532d8a8a2e72995c7c90f753cce1178f32a65314f493053278ba20f0a992c783234149861b292609e1b08bc1188f0ca64744a42705193811e079c8c952d783964b5a990c0f701e6070259fc5390a76148c59f4a43948614e429e8a3c94872a8429d8a42a63f10e422f531d8a7214ec2998b36a633073c98c531b83ba15642c3531986d21dbc18f839ca54b0e4c0a981c0a22f445c95253178ce2030421b52e5824a4b9298ac181225d4c4e9779112a6231fdc403530f887a112c507530d829214ac8f352d7828e1bc4293833d25ae05b2955c15325554c2e09286c7034a1fc417a4797817a082c146438b88f2137a063c1470716071c0b387b10f5a1eac3cb80c702814bde97b8159057d) (ReplayFast.packedGroup 6 0x3b826f9c61b0cca47326ebc5f1109936ce16882e51dc5369e2748c3e9b4717bc1f24d9d8d6e18f43004d978b4e08426c8c63507fd36362df93af1b074a5c0f745998b320fca6c0c7bf03dd35de3e488a69a93177402583d692571a849c8484d85f2084a3f3c6f90e591f9617c82c28faf18f467747d5909e1e9c08547bd909a229a3ddc59f0b3a108c1f2878b80320ff2385c03903e5196e07382cb056a378c0f942b1806a0cc407082590fae1f443f387bf056a164c0f942798ba200e40f74253807217449cc414580724c9a099c21b04a609e409982b1028a0b2c1678d8c8563174401c84951b06388c6f941458ba200e424a9398826709e4129821b04da099c2e880390756125408381bb0ec20ac40998d831b0236cc6db86210d4607cc3df87c70f7a20642ed85e9078a365c208840b1b463674048842307f60e2c1f041338562099c1ac85d100720eac24a8107070e196c070870b1bd2351c76e81f30f7e1f1c3d28819021a042c1e28163038a10542088d77009204cc3c58085010e1ee40a2470b8ba200e46a481f28cb7174401c84951c164adc45342b18f76360c1728e0a84f3094c24a821b020e37e46c882b105da0bbc3ea87e504da39ac7388035043637e407082cf04ce376c0f987c70f4a043408581c50f861f7c3e288950f7e1f8c31083591a8a041c1c3839707221a8c15a86bf22b20ccc19a870b1b4e05b413c892b0f5a086432d82a68fcb172c1368e6a8fab37e40838d9105620bac70980e1059e00d47148dd703e616442c985cb1cd64fc46ed833126ae0ad40fb87e50faa09526ebcdf91b2203841678035092a1f1c3e087a50f22042c9ba8217020e04e46ae824527c244ac73342b1820e086407082cf006a38c473842538562094c6eb4e318b9e1a8c0f882b31bc71f8c3df4dd7843637e46c882cf072e375c5e182671bb3376c13981069baf36442598e7084a70ac410d8253096212bc6db425384ce094c6c082671bae0b3c2e8803903e61f1444a93771bd1094e1298d831c160b94083839704e62f0a6bbcd7727f2300a6d3c2b3056a0bac199816d257222e26a4c6a326f9094e12987bb85a20b3c6db461d81aa300a129c5d100720eac0f982530f7d0ac610d8da71be638a46c680390ba20b3c30e87c710320ac471f87bb116e102c6a48e308f7712c46c642b1807217446f98d8d059e18743df83ab27e2376412984bb1c85094e0838393072a0e5c60c8c1f17860ac4129461da7ee041a0fcc10707260e5c0fc41fb820e0e4c1cb839105620d745de81f983f607e43dd878b0c3a020c1324da78436369c6c8821b1bf20b2c0838393072e378c6ed833104e62eea6f1c0e1006a0b2c3ad875327864fc48c38e4d1cd618741d785cb03e61efc3e487e30e5a041c1cb8e710d461c3c3dd82b303f62f226d3c3931b4e3b446c182cb183e0cc46f14ed18ba200e4711c2df2731369e6d384b11b05369e1658da70962378e2e880391b024f0c9f891871b3a36cc30e840b03e61f0c44891d51b6d369e16593d88fff1f8c3ff4279820e0e1c13b827910f92f7631c826e8dd30e4c1cb839117ba0d7c5ea469fa25a07fa10dc21b0ba2173c738421b9bc64fa49f9821b0dd2041c6d3869f1da208647114ed187260e5416f82bf17be390c13681911da23b72711c4b11c391a7e01c8393072a12ec17293fb03e21f1c3e287a5112a1af434f82c701b645945ef4da78072041c25883c510361f246c3c21903dd35269e1826e980700ec9d14bdf8026008405446e987260e546d786e90581275e1e191f708e51ba69c78da71b6e128c0838397072216bc8c38d81099608641398b5317be275c30c82a31805086e9f9803927d24e3c0838d49061e086c6c38da71b6e1ba425186a1270d386e1c98391014a0e126c3cd4927e612c4083803904360b6c9e94d49a7e64fa46f193fb007235246c38e1b09760b949e94e1b818a4e3c0838ebf1aee12949fe4d879a9200e49c780d51b0e386c9ff8e229b0f00e49c78d871d724ffc76c4d8783761d4c0d68761048a137c265913d1b0d4ffe17293f503e1361e2588ba7175213a45274d49a71e36bc6d38d871b6e128c9ff8d49048a132c5c753ffa71e369c6db84a3018a041c9fec04927c94fee10c8106a7e74fa49c781071cb2364401a93f31ce24fd49fbc21903e14fd635084a726f94fce1728e70a2af129c3509156a7d30e4c1ca92ee84a707ec12987bca30f0e4c1cb93ca9da310547684de387260e5497793f3271e378c6d3849900720f0c40d88618f9221826f1d3f30072041c10f93f7230e1f1c40c93e90072041c10f91870f8e20649fa8de307260e541cb808f04ca16bc1604de3a71e378c25283c2a7eb00e4083821f230e4e3c75f81070bbe0e4c1ca80e3094a4fd416053f99aee035475953f58d3e4fd29fbd3f30072041c2ef938f07260e541cb82e5057e0b0406d80210d3e16bc1328de91d7e129443093f587561efc42387bd08ea188431184f51dba4e9c74f53f387260e549f992ef1ce20b946c853f3a71e39641d881070bbe087c1c98395072e0afc97782c11ce2036c0108d910d3e16bc01a84a704ca461c6ed87bf108e1ef423a86210c4613d473593a71c994fc61c983970c564f2a9f7c7c903d94f5e0f693c7a2de19029d7c5dd0cf218129d5c6810c0937b62ee86049aaf0a6c1518a588f37))) (q (q (ReplayFast.packedGroup 6 0x53e623d94f789be136c09683e4a9eb0ee41da84daa9e707a41dc86af0b754b6e19292db29e3080c08f54ef807601f2a76c05d061953ae378814d09f953a623584cca9cf079c0f29474a333075c3ba853923320c749b454cb83ae0d9ca6554d589c2535426d54e5a4e220d641a80ae8f6b040c562416b8f6a05aaa71c3ed2111538621e8ca2a9bf1bbc19c471b8a7e1acc38d54dd8fde0bd277ec23104323bf292ec23124b9536e3ef8884a4bb08647ee5237a4ba48da92ac775039e14e48cc93188aab155492a54d781fe535aa6cc12f0619535e1b694ae966b535c59a8aeea9af03fc0808c54966b040c59a5219a43215fa60cc51f02dd2b7656e810118311f3e3e78e708fe70e3436387f3266d53560948490a9a708bc78d54cf8462533aa68c1b10619145628d851502b2480aa67c22f1e51532e29d94caa99b1dd4a65d199101d4d3e9a780689a6313a469854c9a97637b2a63cc35249e30f2a62c459247d4e3e018938ea98703d40e051a3a346201aa60c5e907b522de20588b6a97f038c23954bd806245b4025917ea97722048968e708d3f1a7c3df5275803601e26e8c03924e9224e6e887c28007223444987d10f92000c0f74e718bd239c2a5cc7dd0f8207baa5bc1c906d622e2a5ac85d100d52ce9908490a5b3052496c92fc9b6703fc0a041959b663bb41678f0682df05bc0ca8170a96300d40f754af8a7a4a148d881708f5f1db43d754ad87ca02f414354aba932017c3389444a23b4474836867b20d552a602d8212a94f46e418654a5807e01e2a51c05109c552865ae8a4b01fe2afaa4fccf719fe13a4548549d89d233daa4dc15f06ad526602f8210a90702e4a41549799962a142748cc6a9031d5c3a79480a92b1bbc9754fab8cf642e27cdcf9b0d0219fc7d54f9b9f3619ec7cc54938e9e1d7437354918022006403e482580a6014418647cd881622c20ffc7cd03fd1f3e3e788252309523e186832ca91b10a402f83e4a917012c9f2548990221e341ec548781964f92a42c18f0101520e0478286a903155c395547f83be4682a3ed321092551ee3a7875d0dbd51de0199476a8f301546d1547780d647068e088b0a8eb02d41435473850619caa38c425234d51be3c8860aa8db01541f242b58d46038415a4ee39dc60f02a0fc0e1283d51ae14d8604a86f16842ce82f9109a006c163473583ca1cd29ebc031286d196e2e593d6859b1a9432d42b1859a0ac296ad35f25a94ad68fa92b4a61715bc98552af83d24aba8cec5b52339500e2e39402a2af0b8c8ab4e3185a238c2770c5bf1dc1445e02d9116a667072c99952df8a864b7a3d7c3630f5d50662579460a81f1714a0753b3806a5062950c38f276502be05792a0a4e3053493854698ba251a2a1fc12b287d45b6018916ca6830d949a052ab86f64aaa942c1cb250927463bd910287570eac4e8480f8eea203a8e5c0b7239551a601c83c0a8cf401c1398fdc9297519ca34894b06ba2452a34c35f06d62402a33c94512b20d9448154658b8622c2689c4a71a253c361168f0ca8c712c41e154618b9a0f0aa2fc50107fd4bb636c92eca8bb17ac2f68766a673076c99c545b86f2516612d9252a8af023ca2ac08b0515514e010801301ae061c054545182aa1462a27c1dd0b0d51363ae87570d62198aa25c05d07c5122600d8129091151263168400a88f091403f54458be60f92a21c7650eba15dc09684e1288301640e0543f84120c2aa1ec44b089e336aa1dccf109d62a4a7a7cf4f059e0b9481a4f4f9f3a0b447a74f4d9e9a0b441678f8c9e9b3d341729028a87350e481f82e51ea550e616882cf1f5950de10e917d00d150d694e82c491eb15e405b81c091e723cc47a85baa86750cc20a840b211550ce83f840d20f529fea199435185603fc53f5435820a0404531543394722b840818b0ca8630d6c1ae8aeca85f0abc173542d86fe4782a15c6690b7550a605684470cba107a982c1e32609509e04b850907fd50963a787570e55508e3bb86dea5bb15d496e5421839605b2689c03505ca344aa0fc6a30565275e01c89d6a83b134c9b6541b80a601e2a0cc2db03e133ce67983ed19a9474e45391d3115d505e12d933ea82b0cfc1455413904a1f1a3d1c7a32815504601d808f22e9503e11b81f0a81b4dec0f8540b806a042a9dec2372779502613988aea80f181c9f7d3ef1115501617c82c0a757175c8a0463b8b8a08c49d546018c761802a01c70d0d6d50060108114a2f701248bd53ff81da04529fec45f1cad4fe622f8e8aa7ef10649e953f38bbe012411581fea2db17148b644fb8b8a07ba246c4bf091913e627d84f910f94fc601e823f1cff014c03e45b99b9e16e473f53e981da0b12385c5d10e154f862ba8579236d4f663a881af074e0cb29e9c04d0bd20f5a8a4cce909d233b2689c6a11a2645229dfc0d508c14ebe2d78492a74715d42bc80990c6a1002554c43d08862a7a54aca9508922aa29ccc7510ebe1b7a93dd27b0e2948ae2bb85752385344e91586be9a1f15dc2ba8d0f0a4a344a9c8c85310254e3e8be8070a70f09cc0ff537d912a221a246c5770aea03bc24651c38772470a966c2e503e14ade31483f8a52f01541f152538e06057c1aa51d583ca09228c3c05f24a545963bf86e69dc74b3430242298452181a770c23d277d3b462e093909ce301340ff4e238432) (ReplayFast.packedGroup 6 0x582af0cb97172a11245c5521f802a007403e516980aa51127d1d169243e12c424c8fa297c72f8c69a55dfab8e577c5f882911959577e14a829f17b557760f6937b0d81576e2eb9378abb317cc217946c90cb219440a4d338a5e14ec69955c9812e143c0b043178ba200e418b4d31907a223c3214c0d8bea083a5f1cbe3155a2ac62728ab097c713ac6984b8597c60a4414f8c0c949357245c24a4594aa292414c8a44975f139c5d74b7d96fa2e1aa39c5f528e5575e7ef821d1e5519ce2f984290ce5569ead38cdaabab0cc41664efd845e3bf2694c4e91a51574e117917e9ec33d647b484a31ec13c8e78f840308223c8aae8c5c50b961744863507188063f5a82ad055097612948385055a0ba129c82a46bf8d461afaae7c041097e48d27e3c6a10d7d3bce7e38f13043e3bca7e3c21d046e3f1aae6c5eb2b97174c30d4a59852a29625f1cccb052a2f8a5becb7d06ba2b2aae4cbb305322d529ebc04927ad571e5a78b7f05322e5aae2cb8b172e10fc5c655c394f613ac65255c199ea139c54755adab5a3362adfc95b12d611244b755bd99420c8c54355b98cd2466caa952bdab724af2addc43d19cd56de2ab858aa8870f84a2295af2b6e1414a2155b9846e08747ee554983d25522adbd4452b5e006c24851958d5e4652adac67919b528fe3178672947328fc51c55b3995a3284ad8c449195554fe2938d06815f10fc0574a39947254faad7c75d0be653dcaa255ada21633faa59c7650ec652caad5c1cf039228eaad4c5d11ba1569e2218cd0ab4b04e47ab508b8e7e0cf283fd07f081e101483d507fa116100c83f4a3f9472073c0e48a3eab4703e426555a184b6054c1bc8354ab3f1bbc0a3816aab3b096c1bd826eab371bb40a4853109f956663ab81572aca0d5a0b5c16b0e31565e06a923eab2b0ee400b83b30052131e08a84c68ffb4a143fe927eab270e2c2b1448182b21202a17c47f0acd468e1b491a32a19467e3f4942e98230e0c8cf44258c5a10941fc419b83360cea5f3cc1105462f9aac8c5510e55490e0ea9242ab1f153c914558d86c631fa921c53b2485468e2a291a2aa0b0484a82558b809a0802641c36919054a9e3fa92a6a6b718f49ad4bcb8aae1cba4e7cbcb139d56261b083631625411e821904d0816411a5e2cc2f052e2f12ac3c03b0151327e1b68c9e82e303fc0b855858a8a3282ac1c08f04dd560616f8f9caaff0a6c5f74c1197ce0a5c608557d838a03fcab6557b8c4a195aabbd577049d55e67ab82cf201955de124805313e1277e4ef8a0a99070d8c6414c098caa16ea5e5cbcb05463022aa4d565005548c63b287632a9248c410a54cb8eea532aab7c0ed22ed53065ef9176a32b03e4248517d8a9a1caa634c38504dd2f2e5e58c689b7b4c3c5064be7999e0a6c5f349f9809a53024f8c03b00f1273e4f889cf13f12f2e14d8bca9aaf4e841f24cc791c20a644664c09852e2f424e7c299139d28c651889cc97c336f4151829b177928c64f6829913c528b63ab874f2329277e4ef829914652816abb956e935f28044d78a1893b328b450289d893b728c44ed4a2d945a0a6c14b8cc69463355c1519578945b2f841518c0893b7276c5184a05940a0a645164d5799960a5c60649af8532274a4d2d17d00d926864d78d57134a0a644d0557985362f8a4d7ca85135e0a5c52f4a07934e2a4414d8a5a93b7276c14c8a06aaef0a8c14d8bdaaaeb03bc2625573802a008c0544af786c62bf256ecaf715b955c68d081a906154e8600793a0aadf2fc414b8cacaadb0abc97d556b86c231f2ab4d42d0cad559e157853d2a8155963b2876301e2530aab1c773073955862d685b30ce532ce2938cb2aabf0b2c81a555da0320b4484c555b82420bc2a9ad5351941556614c8c00aaaf425c33d9094981f0a64607448189021472aaac63d23dd554e05b8432960b2c146188c8306c22c42aa8cb0b0c7a2c4a240c51b0902159a059c0b300c1551e3ab826706a6551aaa7c5dd1dc15536025954b806246028bfc03122fe07aaaa4c05b2a392cf629d8523167928e60eb81cb03a228e2aa3c62f04c92b5e56b8b0eaa8b17cc1f05543816604ac03055338b3a54ca8ced43f23394c8ea7a9322960f0d6c1b38369160d541e0d49506aa8303fc97d553f95060714587553d8a763282a9dccab2a4f549c67f553996420a64568553799de0a645f5553599b60a645f4417186ce543495c8170a95f072ca574ad795ae2d02a99c59f0ce52b5e14c8ad6aa631fd419b552f8a8a14c468a552d83920d9ca8692b902cd120e3ab875d0b6a1ac4241802a960b2c14577835d18452c161b3835b160954763b287570ec61d3ca8e552b86ae0e12a94c62d07f9549e14c8beeaa4b023404581c0aa4703d41a082beaa4301641f2551f855e4b92a8ed2090429546e51f810514d54b1e0d392c6aa3318b48d35517a9e6132aa70ccab29c23282a8ac1b306ad48de91b830c95ef03fc0818af6aa2704045b051838a76460a984c1e703ca07a4984530d86ce4c3277cc22f1df152362f9948caa2317ac30d550f803a0f92a86c1c906ce0e72a85c1e5048d1ffe2d485af0ce50dc63ff8370aa130c24183812b0421541e0dc80d8aa0b0d840635503828e0d848f3550183ca07a418354ffa372451297dd34106ca051c97d54fd806245fc8b6542b8cda50aaa7dc1e32649)) (q (ReplayFast.packedGroup 6 0x12fc90643bf8ada15ac1df4e25a3ee0f0a6dcc56d0ade1a8423748f581a623d2458c18d0322364c8ab8e2a8f3700b40208d93094e0b943cd44ef8d4215b42b784ee908337ec8dd8dc48d27024401544ef893611ba1e9d52501a627c21dfc70d0a8d08e611c86931b7215b42b783bf1ce600dc207841108063b4c76f8ea10c524e5476080e3094a11c43c98817264d0efe91d86931b720efc6bc84ef1d8245041e9823889df15bc2b58139093a13bcb20884710a10f4e2cf85d71dbe104c2038ed3272a3a821dfd379007e3b6c11c856b0b3e175c76f8413080e19e47698ea10122466c96285530a9602a4af48cfe84730f4c71282391db608ec4204239877e39cc11c93891af1223e42a882290830efc73982391af200fc1e98e250d2636e42b8856b226e3b7c33c85bf08a221143e493b2847315c42b5884107a638943498db9026e21143cf80cb047201ba229c08b012244d21e9c45307a5210e2b8856d0c3e0fba41fc13909dd0f4e1e988b11db5114e1e98edb108635e4b1a884487a71a4c6dc88431af200bc2b8856b07a6085c1208dd301960124229806b0f3e21121e9c8431af215c42b583d3104220fc420c0cb08a50f4e1df8e730baa210c6bc86931b7215c42b583d30cea114442088550ade15ac09c84f287a70f4c30d85ef1d09210e1df8e73007e210c4178eda9087591c41d878d2c4e210c444883d111e0efc739803f226e3b7c33c85bf2c92181410b807cac9300fc89b8edf0b7e165432053978ae215bc9cb56478ae215ac22980c51162511c76d564590aa13ba409c23527650efe3498db90ae215bc2b584b1077e204440b88130f1a215441e84ef08a604e40628d792c4e27c21e9c5710ade0f4c1ea91850bb6012c6e9861b048635e2b21c495079159062b6856f01c611c2aeac81d10c522c62b8856b0d02114240ac0ef00551a4eaea88151ce63b7c45880450ae215ac21d87d30baa3b6c33c8cdb19a233643c28692ac77012c1ea55d5902a39cc706c5d7079522c640a8e73116220547398d4789865802458ced308264eac76f48158ae215bc2e88d471af22054742804b07aa1e3440888b1081e100c7698ea100820634048822f2c6d20566a38d791c1a032c40a4e0d9a8e35e4b1d8dd300be0ed40f280390ba2103c20884031da63b7c750804101224e9c015850104da09ac0768ec11c8a37acaea8e0c902b15c42b58814ac4f15c42b7804700aa0f547424815a8d220542294d478ba215c42b58d4728d2589c409883d08a60a846e84d47807a351c2b4840f0822100c7698edf1d4206343148091234e02a405b80d3225e45dab1fc4552c7b20fc3e156278ae215acb13563b8ba2032c8bd42b38d4a0acab1cc77d0749361e2e88d86ac6f00c405480c5230158d63e4916cac671dc42bf54cd8e1e171c31f530f83ae53326decdbd261e33642228cd0ac630e5436787668d871b0c3ae82f703ea0a32935c64b24d5043e333810e9b2302646c8562f89ae23d2b16c05f2c595876309860d0b75442688482149e970b941688f4a803f0ea419587870cce0ea48f1961d245e09a414486510c964d7c00f562d8bf60f9200fc327003e585c36f562b8daa1382b0ec6670b1a1a349ae961cac3f4a74160561da4761e1c99c91e306fe199c1d481e3260a15cc1c8962b0c8e17c4b0f85652c5a070405e961cac5b142c8e6561f8752191c99c92b3260a078c2b983910a96587c12e8281038205840759321099558ae8f1866704ce0a229bfc5cf26fd3e9e7d38f8708123e52a2ad13928aa0ff2b14c6ab0d4e1d9ab13d469102a1142b12cda30bde548402f8118a97352e415356238be2084ab10c1c5038e26a2b0fc2890516015c12085f12c3b0c9c109561b941a2e2c0338a86902b20fc40a561986fe478a988d311067145e63bf9178ac2f1b2c36485baac2b199cb09c65326b930263268c08a94f1b64a53561183c21e248d0560b8d9a1b7a5f0c78328fd2d5e3bb872a969b008c1ff49c989ae01741f340718d9a1382037c071000201ba4ddc9bb16ae272414b8b86946317dc3b34a05a6ce582a4d7ca05135d26fe5f08a30937726fc1518299137526fe5a6829b137d55168c3828d0ce25512b07c7810b1158369af802b2446014c146428f83ca0a3a03dc015003a01eab05ccaf06b63232a87c5ad2a1d58262d49520ac0f01ec0278055086d581602a807aac070df48ed5601808a0f220cdc809100a1fbc3fa819b05e957fe2ae8732abfb1d5c3a58694a9ff53fc8aa54a7825e4bb48a29499294d57ee3a587550dbd57e63ab874b0d3157de309860d235936fe3c0913c821f1864084c77f0d350016087800502112af62f7861a9133189c8e648038c3e36fa341c3ed0cba1dac31e852d0dda1a0c44c8803107213fc0ce841c95732ae45658299157957d65b98abf06ba2dfaaf9cabd17120d945b84b858ee21db46674a49970a2922af8c4bb04a557be6808cab06d62c7aa31c02f28c5344e2e78d12a2af171c8ab511781e2445aa39c62f28e5573e0c695ceab6f1decadb44898da21222a0cc0332831503e018940e8aab1bdc2aa54998bf65262a38c62d28e107ee1b081fa89f315b427c4df38af237caa51c055294552ae2fa94aaabdb10a4a2255cd8d0a5732af5c40720a1162e0f0858aabd3035434b55e78026006c03e55e58bd6175430d55e38a0a) (q (ReplayFast.packedGroup 6 0x16447aa84a31ea1164625d84a52071007e230801f08c507fe38c85910b1e07fc12b471983de1a7c3df85950fa2095a34fc69f03dd1bfe1579341020a467c3fc469382aa07742a781928b0f06a48d045858d9a136a26ac5ef07c105660ae8158890b00ec349445586fa4a62219c1df07450fde0f0858687eb03fc6294239963e30fc07f8a8e846b057c381835282e30c7c0b841a18bde4e4a0cfc43b0472068445882350fd620f42c2913d0a9a152c0d481ab0dfe067c22a83c7226a10cc3ae866d0cd21994abd83b509be1354242895b0b75067e37f8235087620f489e81ad035606a445885850a9648fc3f581a10ad20fdc0cf897b12f20fd21fbc8d911ae0fd61fb83f50eba50ac24284de87eb1bec3b391350da20fd42dd419f8dfe08d421d883d116216142a5854d0a3e495c2c6844d163232946788741033e1cf41b593550f6622cc38c8639227e33ba37fc235116210ec41e85850a9615c466f8235087620f489e81a90fd601c437f81a1116208d421d883d0fd60ed43ed8235087620f489e81ad116216142a587eb034215a43668d3104fe140c1e3914d09a91f6e89e81ad0b0a15c42b489770d9a34c428184850cc61d9a37fc235087620f489e81ad116216142a5854d0fd606842b885690d9a34c428187672af60f1c66884d5847206844588235087620f42c286ff0a021f6c26a483d8f0208d21fbc5a90b5a0f741fb47d799e21f5c66947eb846a1e042b8856f19c208d4458843b0b0a152c2b78ce9046a10ec89e81ab116216142a5923f0b1a068411c856f078e135421a91350cca276237fc6ff108a393a22ac4d5092a0f3c02284ab08aa1404259849b1b5105660ac802a89ab12bc255849b1cc2140472d442f8022500211ac5710ad6339445881a10ad215ac21d8235077220f4242896b28560fdc26a83dd0df616ec1fa9135037a02dc3b38a170efe33fc2268cd887ef50ac218843707ea06e4b1585ba846b15bc2b58cf5116210ec71082350eba1d5c217935309bd08d621d8e2107ba0ed445881a10ad608d44b586fa846b22c421d8ce3037244d41fb81291c420f7c1da8235034208e466b8ebb0fd636e43c98817228208d411c856b1cd225ac2e683c3005a00aa66bc43b1c42338c26c856903761d9c0dc913507ba0ed48a281a10ad638f45478c6f19b21dfc67f91d10dba1e0cad88d0127160c6466b4e3d8ad625aa710c4dd09b606e43ae84369a631b3426f81a91b7d33ee95c839c969b2d342dd4ce38d9a137a66bc63d1c4122c64588781116233ec21d858d0ada48fc66b85710ada338c6548a150cca44d46c88297242a2fb266bccfd1a62335a70ac781247d33ee21d81ab227a1e142b8856d19f6338c66b80b71a63113450a4cfb8ada33f2458c56d0ad633ea3f5c4950fd522260af926c908b101c73646ff881e128c20184bb1d22367cae78e8c8df71bec37f85ba893f173c24f871105c23f1a420c0b7086d20f62b7856b19e920ee04b83fe902717b436885ba8fd73aec1e384a31cd11f86021809101511f6e259849b244a36a23d3c4ab1cc108d611a81a122811d1e3c085848e8b04040b54455896636b211ac23508aa08e2279cdb91092214c3cd44558b824e42228c5710ada022431183f2846b08e411a8d5f08a2503c9de82e105ca37ec71591731b2511463e08791046e08e42e086810c1508d611c84511b2608d422a87c6846b08e42e084f31c2a08d416e81ec89e711446c985c127e237142ef821f0c0e222422ac8570f3612ac24d8e612b9e396a228c5c1096600d4172879b10a22164429878d0f9222749cb881303e24eb47248e15042e087c42042a7908657541df427f8efe582a0d1c7812c15068611c85bd08a211543d38679107608c43a38745033206840d1873d0ade15ac30588811112222c442912d10ae1f243f088910f3613cc45381ef03da000416e82e105a21acc0a0863f0f521eac2ca86210fb61fac40482f5073a080413f82a6907715c42b580cb2c7e45b23d3c5d70b7a1a0411887a70c16215444347a78f3612ac24d84b31d9a3af4ae78db48f3715bc2b584ec88ab11442ea85d71dae167c11c84550f363b5c2b6856b08761a5c33f8d171a36153ca27479b82c6104c2038ec91d2e4e540c681911d7636c471e84ef8e1e344a22ac451008617542eb8ed70b3e08e42b8856d0ade15ac21d86970cfe13bc05480c508aa20ec42288470f92229c6d8879b0826101c7648e9709864e5475d86a108ee036c08b479b8cfe336a277c0911d2e101c66d44518b3e08e42b8856b276634c422888b11cda101c72793951cb613bc4278849108e1e9c3e4883d11361e6c33f8454a8df475c71548b1916209b471548b18ba639a42de82e1116215c42b586810462589c22a48b185c2174c73485bd089a08c40f6946f0f8111469d98239116209b471582e10ba616f473485710ad61a0411884512c4f58f40f648b19a624ecc11c85710ad639b4b13883b0cfe11423cdc0c50b3e16f404893951cb622c4054802d00761e6c0f780671abd589e2cf881d108e210c727939509de396a698d3b30472589c73485d31cda3984209870d0ae215ac33f8d3108a1589e9d98e61047216f42b7856b095613b442a88870d0208c430553b3847216f49c8c0390ade15ac257920da3760f0a8fbc2e5281d46ee9c884eca2af205c42a883ea26f) (ReplayFast.packedGroup 6 0x4862299c5230a7614cc59851ef8a7a072c8f754d9976a2dec56494c3855e07142a29540a97b17dc3669392a81f14e42998baca2d314342664b5b8cca45a25aacb5516b5249e02a94ee922f249c48b8299123d2d565b38299168d271e4e3829b16a9503631286270ecd4f9e48f88c5052e245a5f2cbe5074d4f7e2ce93dea5b317449f34ccf8cea280c15189c293c7278c61892d913d9278e66789e305422d6a667c29f054626f2519ca33053a333a315d1f50b7618ac145540b966a29040828a6ca8031b3c9a553f18eee1b9a9dfc18d289d4eb697395292759419614f829d1441280e501906517014ef607c9144a76f06ac3a7828aa767102c83053ada2720a229cfc25f04dd34e62758d38a72311f49c1c12919c54d6e1be91f8a6a7316c22589ec9f574d4c3408faaa6a742dc33f90c6a663113c3d749cf8f06273a96cc29d16cd4aee95d8f6b095e3dea95dc4b109664212953d2e7227142868509556a54704a426f526d8eae0a223f3c77d0fcd49867c484ab1f05495e25884af1f5d490e3c88978a33f17dc36683e8a30309cc3109131000e095a4d0c41123011fae3f589a09fcf08c410c8fe6a303101c8574fcf8d9e0c32749c4810ac5282611882191f9d27762d78e92917b22f450489dca0cb0a8465b4be583560a32504c293052228224eec9dd053a2f92058c0b701620ff2806d06b080641927b0c74d0eba1a6a09ac65304dd037609a80dd281538762e88e1c9ea31ddc396875528453d2605a828c9dab02dc332845b22692e260a48b888d0710fc3414ecf8f025312755c6d929b13a4e12f918c9cd70d8c157919126624b92114c5df0451089e0248227273d365e1ff8e531b2d399e2ee93ba9cc718c428383fe9cbf108cb164e598c26585a729cd91242a0fea726d6451045367600c83fa8127024c21383fa90931d543964601842647f402b828a8b37134c2ee83ad09361a84424800907b2208c3c687d9112a22042cd86010d6d1eee3dd84230fa6003c00893b707c9212635085dd0b8e134c2398849108e1e4444d8d9c8763108c1f2400d8762012c269800d109e11ca71ec501092138a616882e105ca3d22710ce21059e0b7c80f4e219ef60b2c7aa4e1f84060a32709c54524c2384c31c87ad254e09ba709c14706ca05b2703c53125b12e260e585272c664aec27e4a0b846e52f24e5ca0b13960a8c5c44a0b853e0a845054afba7062c1cac48afa9bf3174c34686569bb70dfc1d34dd9855e40326e8c5772545217e2a09502906f168432b419787da1bc40a6927109fe217c0cb883708390ce612883389553051c19b445583b61152553c4cf28be132a40ac03d10291ede1c681210f6d2a5654a8ab5153a10fc5534a9595522a5227fc57f257613fa6e7c73f067535c63c383a49abb112c9214d4584a20cda698c37f2c713436b1692ec99eb1dac9ad4cdf8f0e51fa66bc1df23492f463c183a6977730348fe869a97731e0c99c4b49816a51d414581c10cde52a24e7c32712f71b3c3734977a0aa3d82478c5a70b5e0b14a8448ef91e223bc01548d98b8a07b23f1d41327a51d2631483fe8dd3186434b467d8c22185c2dd465b8736309a322cf4b204e0b3c7c445e78b66169432b45e38b62168c32b43878b3a0f9a147c1e7051d0b3630c877f06521b9a159c395024e530c12ac6cf061107e633186948007041c32282cd1aba088c024821b1bf20acc73581f91bb618846ec8d4507260e1c1cb8391026609bc2e580030062062c46c81ef0d3e0e1404380850f7e179c2f187070fa244b431f825503fa19f419a82ed055e1d245668bbd03921eda322c21b1bf207e46ec82b31cd60e4c3b28753072a0e5c73386950cf62f645e882af178d0b369fd81f91bb20e4c1cb8645048a0b345a5464583f2086c6fc8dd9020e0e541cb8e1305d60b245dc42cd83f2086c6fc8dd9072a0e5c5a482af168d07ee211947883f30acc735839707264f04726861f075e041c133821b1c5204cc6fc82190b960b2c0f687bf0f921f8c0fd82cd081a101c72f8e53031a50446ae80312b9e396435281f8859b041c10c821b1bf20b2c1598e6b0b9607b43e1889107260e4432d864505321c1c3898e5f031a55441b28c7e83f7041c10c82671c52086c6fc82cb056639ac2e581ed0f8622441cb83932782393430f81fb0dd219120fdc1070432099c714821b1bf20b2c1598e6b0b9607b43df912d0f9204cc1cb8393278239341d7840d080e397c729818d28223574024803103fa573c72c80e7059a07ec56642b392ee09ac6ec41f981ce07e415949798bbe18124bbc97712f209ac6ed497987260e5c10d8df906620b2c5dd497784da38a246ccddb020e376410c81fe916357a44f84845807a046a41ecc090e59206e5928d0d0a7a34223f5c315139d16e62dc93988fb715dc2bc84d48b7316e491d8e628b7317443ed8d710b724e6440d85750af21fac8db8eab1d261a342058ece8b731f6c6b885b90ba200e42b98579107a1fac7558465018a08bc8c0483d8fb635c42e8881b845e37423f5c5750af2100c3f547dba73215cc2bc93bf0ba200e475593e11d26100c1e08dd11036085c11682190f92387c6e7870b00a617c442687da8fd746dc74947db9daa0b447034741a7124e622dcc5770af2012402585b88e33173ca068fc6894f1124b19447581c6129c35084748b23))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc0e4901a871b07a40f3834f02a623f400b81e503ce07a41a7815303660d443ab88f3024a02ac2db85a50b6616b41c58fc9071a3f141488953129e195c2b18b4d1f820fb44a8845722690e3647985450a6225fa1c5c1e717b904966ed8124866b07a40f281e706a20d3c3aa94d0824b079c09285e685df079c2f3428f865659420cbc8cf00ce23aa092c787267255ca055c92d03ca079ca3a80ab125a0a3c832898b08c902ae49683350156539c488887d088a262c47040ab866a260c4968125051e07a40f281e729ce4d7c8df8287118a1d7432c875711c202ac0d981ab03724c241ab93250ee223340eb88cb119215ac0cb82ef071a238c46388ed06224c3c292853507150e360eb838d0706231c4618311055e051c987930b0a6e149c46d838b91ae0e2c46e42ef871a07a40f281e720323fe41778fc2832f233446588d503ce0d644c4835f04de238c9ee88d30aaa065c46e4125824a0cd44c1892d03d207940f3935f050e1d3c3ab81b303560d5c270891d123e0e9c48c933906fe23ec3d7892889c324b409284e11299146e30387cb1b0513e600e801500f113860f381e52c8a0a1a092c335125a26141518775051e079c43e898b024a0d641af835d133a244c137935f27ba260432c8555032e265a092c0ad03aa07940f3935f050e1d7432c8757036606e49848943024a0c6447b41258eea0e24407930f1016147c41c841f083a0f441f584e10a3626444cb86c7024a13e24c2c92d054607a40f281e726be46fc14387572a2a252243ec28f03ca079c8df8984866b41944968983124a262c4cc81e503ce539c14388df03560a8c992895485df0ccc176c33505da0bbc43e498b83ca079c8df4983925a07940f391bf125a0a3ca73898b1306244447084451309260e0f4892d26be1d5c0f381e5050e06cc1ab875d2612539c10b80152466260c15088cb1192231c1578eee930707a44708949128623dc4c1893c931724b4a73906513320a8446f4983855e019c7804911a0ca24b414789831222237a4c1d065125a0a3c22784471305262646688cb06ba230a488c44311a9242e4858995122214ac4c5490b9312243c290890a9313149c29b8988a13f24cc49f835f12610a3e0608671051d419649694e726be079497381e7237e0a1c0d5874f2675406e0f38e0784de18e47034f9f88924c3a7c7d09f05a2406a7c0c1e903ce0dec90b4e6b8dee1cba70fc1e903ce0de4b2a458783ce04d2183cddb2ae50c1619381e903ca0c1c182874d0b0d376e0f3942d255a179e2f3826e9b9f073403381409b871e0cb014ceb9b9e0bd2479c15f11e5333e0f089d0990f1b3c1964a03865601fa4ddd2a728e9263e3389528930f17c4121920a92eb02dc6e14971831a25b6048926692d33404a978b1e92cf177c2e2821f0c0d258e6758c8719e233a47358c6c92b7233c490893512d6256c4a68973089646624afc3691659257600b86fd0e025872497c2d126fd2436257849b2179241e25584a9092e4302479c1e903ce1c0c1ab48ed9192233446388e311964d9446d48bd917a26ea3fcc7f906d20d9c59b47f998ae0dac57445e39406419466745b58ba6195a2d8c77f245d16ae3ab872e8b471a84251937e8ab31b3c185451780664702263d1f9086602a2218d433211e420c204909c8773199434a43b7908e226c7e343b383c6376a0aac0b51c3d005e28b8016805353743fc40259f3e3e0c24e90bc802f0094b2f8155131e4d0c01280290766005c1dc84c72cbe055448685b10b56168c2da88f3004a00a41d980170772261c08b8101076b3e7c7c184971f01055601281552b2a23b20aac025268625b2012c51712ce59744b683b708ba10c428b8967004a005c9f680a902c605544b4895d120e0ed44af446d8ab202a21dbc5170bc6259a1dac3b7077211b41f683b509623e3a468c4cb0ac90ed61d983b5076e0ee485345e38f0223b42ab854b0bc625744b4897512e218f485683ed12be58fca62892f05362342483c90712c5437e1b592ff25724c62476d0df11d942b61da83b7077242b286fc4e712c5241e2ac8906a15b437c26990cea14f42b426990a6acbf259cb2ec4e911d922a61f688a8acb71b3c3714eef845e08647775659836e1d9ab2bc6cf060d59560a9834ea2eb06448ba532b8b96187c99581f2a6c317449b04b078f06476a57dcafb160d594e33a841708cd4fb6012801727d94f1e01885cb278e07bab28c7830749593e36782cc8f9b17243e651c1a38201b23a5c7550e961b8aac5c5e92b15593642486e088630ed41db866508ae10c2714c267249138867148e20ac970bfc1094bd183b62f42b24c121071a1ee497f564783b64c9286bc40b21ad59160d593248d8b1b14942454f865634c20cbc523032d05562a78154ac7f19c41da83b7018210e2b1ec6cf22c953d60d881a90325145e36694f482ab055428b51078182441ab13c327074957a619386cf061206a48d255d58b3a16a430681f8a44f1b3c18392272a11309689192e695f70dac57d4b0795f62c1c61251e9a0de0b5484c45118a2205841c191e8a6231bbc9884ccf999e2e7a852cf7905ca4292a22d2e7288a0a32286c7670a1a555aad8c7230e3a1d9aac9d5930acd562614a89d2aaaf58a4248555196fe0a5c5a749c7938e2ecaaa0cb9705362d3aa81cabf0f5e2dca598c1cb0a4e) (ReplayFast.packedGroup 6 0x46b2484c017224d240e00b91289203005c88f402b802e00aa2ddc0170b7523fe40488050fde1fd467546ab8d56140c24946438e1a190a0fbc1f7133523ee01a88f78d4624ba477c379022923b6013801d0046005447784e912f923a6b178da291cf06d4b2c48e583d207947e745558b421552471c4ab121922a629688a891c300ec8ba48dd87322bea13bc277122d236e1bd928c91af1bdcac848d58072361a469c08f2a8d0e3e2db838e866b1b4419a48cf8f06589a466c6c92845232e3ba8b849193067c6d248c7833e3952462c19f1ad1230e0cf8eac9183067c75448b5833e380a44fc19f1c3121f60cf8de08fe7067c75747cb833e3a2238bc19f1d4d1c560cf8eb48d8f067c73c4607802e09c405592228beb17cca2145e786ca567a2c3c1cb2431120e2db84828aab16a4a8b44e187763c8a1d9d5b9108105c60e78170871f1b4c8ce438d846e53f219ac5a929f10cce0e294d6860f15bc3f943058a8234ca177c5f524610ac60e4930c826b16dc01392031f462582092c555056204d4092838105db02ac17682970536255a176ccc701550ac6052813484fb02dc89a4135826a0ac413e84e0856304d4158871684fb09f416788fc826b07a40f38125242e09f448081350ef623f41ad83b3120509f613e95728563009c00a811484fb049409a877b03ce155413e826f247e09ec0f0877b0ae602ac138802703ca005422c80d5105e558412386db2206490408b81332b6109f613e85551bb602ac1388917056204d40f08125004e079400a824b01aa56dc08b82ef0e2e1b1c473810112710ac613e81351bb604943bd81e903ce485c0f282b12b2e092a158c91d06ba247a13ec217026a1554092877b03ca09ecacb8efc84f716942d6861a84ef179c05541d78ef64a3a09ac307026a07a40f38125242e075c481838d1289075e09a81e903ce049490b81d712020d6c47e41d783d2079c0929217026a0d741b38930826b079c092830503ae0c1c09a894101560a644a141d783d2079c092921703ae09dc183894483af07a40f2827b1f660ac4199833503ce09f413781d7024a194cab980c51bb60bb4481858712ae05b48d884a685db253c6ed88d284fb07a40f2827b1f660abc05582990aaa24f213dc2b1066a075c27080ab04f609f42b58125071e079c19982af05da04d430341d783ae07540e589031bb6230a303c77112790cd605595731bb625542aa8334860b181c1824587920614ec4a74305860a161c18280ab0aaa179e14880ab052a255a2c3c0ab04e2245c2aac58702490ac609282b123c255ca158c1250156079c158895504de194c19ac29913310ac6158812503ce09bc32983351206255c4a78147039614ec2538871235e05b41c6c36112650cd6055833506ba0a644894335824a02ac2d281e7002a0a64489898125ae14ec4cb8ffb0aa23ff44c683cf095e3fda158c1e903ce049490b894504ef07a40f38125242e02ac1378653053225220a9c53125fd04960a98277024a079c1c6826e824b009c00a8125127e0ac448a8367022a23e407f871685df02ac0f281e70bcd049609282ef1c3e0cd41b4909e866b0bbc05281630ede0c3c0f3826f0c72155436387cb0dde1c5445a880d066a22e23e5c0a51c3e02ac14b88ca8d8f0b44270455581560a5c46342ef8ede0c3c36385550392406c177893b11e624c4709893685df13840f3826f05a252dc403889f0ede18e48d182ef0e291c5e05581e503ce3d041398f368aab1b1c270876f061e079c137863911fa0ca447f8335055e22e4480880711e6227c48792fd0a5a1552363c36906d623f2311c7852315155670f8908866b074c0e788c1014a2392177c1e903ce1bac3778351128d09de0a9812503d2079c4ac82ef0aaa2514479834f066a387c4a98143128215b43118125120602ac01381e5002a24cc4748115038a03fcb2482771e6d188e296894e8c0f07a40f286068aab04940f481e50aaa2504303c3292cad179e7e582731ff9155609284e1055e24ca270c0ab03d207940f38feb04e63eca1c6c5a50b66475430c86568717067c71a42ef824a256417788cd014a240c1b6893285df04944ac838b05de25121c5c0c51c3e55ca177c363126507de274899282a7054c09280ab03ee247c4818293014a2332158c0ab014a0a5c47141f7824a054c055827105224f9c05288fa82a7054c092897303ee0ac40a382ef12890ac6092815302c6252c4b981f705621fec45982ef128a255437793410eda14f438b82d112650bbe05581e70ede0724148826f123a249431c932885631ecc092815302c6252c4b981f705624ccc4aa42b18f6602ac1489333124907de17781630bcd054e0a9892901560494148895882a707a40f3834f02a604941c681f712060da447e41f7815604940f481e7069e054c1c684e1066a15540fb88f306d60db44a98531071623cc4a980ab03ca0ac49d386071faa0a4c14a88cd12ae3b544a783ed12a1181e2d285b30cae158c2f3c45d2ae50ac6479832f03d216940f281e71f6a3ec47f285e71fae188c04491f105621f4479d87bf244a1c2c7e845e7802e16dc2d285b30b5a2d322aac94106d623fa270c91f06d623ea1c6c125015615541c681f709c1155619a80ab12820a4448d438d83ca0cd409284e1071a0c4c1968fb889c307a40f3834f02a623cc48f892311f6)) (q (ReplayFast.packedGroup 6 0x222a378c389029a16e43af86f11c1e391c16f8dbb01da4e6457d88451af608bc5c2939d1ce92e1624c92d895f71bc4723939905be36ec1c48e0f0ebe1d440a685b90af212542618e7500722bec1178d7b28f23a1c99388110f1a13dc5a68dd48de30b841c48df705ca363c0a685b90de200f40c693fe969b014c59346f185c24e641728d8f029a16e4378939d1c591bc61708d5b0ebe4e643a8941910221e3437882411b8213dc3ed8e2e8de30b843af849b071237dc3a88b4d05f21bc496c4b4da7b21d42593c2411bad1d7e2468ec305c238da246c14d0b7211ac24682cc8ea31d44713875f05c238423afc751071237c471382e522e6362a1c4c2ad071214843af93989513003c970475f829a16e40c7848d055a0b445449485092a130c73a85d1007245dc00d8a311d0e3894a0e4751861e1d443af86e295f705342dc849509864b6473a4a318aee15e45184a9b8446521a518c5ef07d1277611793c6863b2774190831d14f52776525831f16fd267601e811487130e2472382cb1c1d1d662f8861a8e6334040db8a928de3370410e8d5a8d7f35446b684f789a646121c4c2d105c237da166c5750aee14848e189991b5507e62e782d10d7d06de2748cf8835f38142698dfe829b147c0d7814d0eb221b20d7c1af070605360fc814d0aea27720d7c14d03f2147c3b18759037e1d442ba899d06fe28c4395865304d20a2c0d7852716560a6456941af9a2e0a645fb414d83f215cc0d78cb5036e05342b98a9a836f15cc0fc81af196a312c0db8c9106b60e242ba8d150af238dc8db8b4c829b13dc2b981f9036e32440d78cb5189615dc68883831a3a4d9463b814d0ae61d8c0df828b17f21d7c14c82911a360b345ce414d8ae60e0c68e835b0aea34540a686f104a20cf43fa8a9d100a4c6227bc1f90ae606bc65a851f0ec61d640df8751133a2bec2b981f9035e32d462581b719220d6c1c485751a2a147c3ac87510af238dc39884f7256e38ca0dbc57303f206bc65a8389189615d468a81b7164e2674594837b267e0d9c9d18e37169b13dc7194b278ae607e45938bf9035e32d40528297143d2c9e3ac81b72b42096c99f899c871315cc0fc8389196a06be3a881af074e4ce41bf899c9537073c54e4389a45607e42b98a9b1922312c28f87590ea20e2468e872f0ae607e4625922b153632441c48d1d0a3e1d8c3ac81bf0ea22bee395865304d2346c145829917f10e261ad83890ae615d468a814d0de215e468285771a221d8c2b48a9d0246073c98c880b100a069495087f524962fe254dc759036e0d4c1bd837913392a2676182d11c0928c66598b0a933b07e42b985750a4a347468a8531165114964ce8b2d0a4a2c9a4eecd0f09d22a842928a9a933b149c29e8d1893330b9476145218a4236ec1688d848a430b941678e0e87f30fe429b953e87f32c9c2908b2483f34f840fc85730af20fe4202840927fa4eac9f081f90ae615e422f899887f307e42b9857907f2394420793f887f307e42b9857908be4eac4cc41f9a73227742bc857503f20fe491d899d1ca23a74207868d1d152776202840d08124e644ee868d247639ba4eec7630ea21a649d58e5683f307e42d385b30b5e24da0fcc75127c207e44ce8e9d081239ba4cec415081a39424ccc9990826103474549999d3a101475841f98b3e16cc2d7923b03f1265636586c90eba24dc9ae45078a0e45a24adc7792581162e2a6858a926b00448e448df83a203fc29e930125fd22a629c930e8da35264976419799ca01ee67084e9151101de368812909b9008e49a807700f607a401380150046065c0ca8995022a046c454934511bd065e0cb892085db09b409240238af601dc0928023002a02a4176838312b513e60f2899880ef01dc0f284f8932b07a40138015032a265408a499b85ca3d1a476c6cd0dc5054e0a4815285db0494011801506fa02a203bc2ed003a005447680770b4a07942d6861b13333bf449048f9838a559a476c01d002a0cac03c950a83ef23b429c81f711f121fe298887e932f11e426e499586fa0492454c0ab04e20a4c9f344f98c3213e41254835906a22a24c9c05d28812646846840d213526360609544931702fc01549898892532a4c2c0a7013e240a43fc14923e652d4a5b44ff8292072c27f485d882256a2368c4db25da1b4416144198dda0f641ea85e1083221fc42e925093074dec0f6410b8002002408540618b5a17c42f78061005525fe309895d0df605824bec345070925ce37b872c9113469c44449598ed618f497e495785aa07b23cfc0450c5703bc260811a8c1718cc2dd46098be2090c30d406f8d02032c037879f1116163e305858f0c1117ce2f98a30802f005c3154955802e30224a9c0172ba9254600b92e8929f005c72c494b802e277240ac017102919f600b867c890b005c242483d802e20f24a4c01716991bee00b86fa9027005c40941f9802e07e20acc01702b1251e00b960c928b005c9544943802e57da4a0c0172c2d24f600b926e9273005cb0e4937802e49aa498c0172a9124be00b942a925b005ca264929802e4b52492c017268d248e00b92b4923f005c8c9491d802e47d248dc017255d246600b92c8922f005c9344915802e45aa324c0170c91198e00b86629227005c8c64735802e1cd245dc0171175244600b91d0921f005c8da490d802e) (ReplayFast.packedGroup 6 0x1b542dd4e33a04a0b3c7c344e589ca32fe65f8cc11c5f13a454544e589ca13ac2738cc49c5b30ac62b8c531152311223dc6b10ece11ec0984e27857a0d5c712c7010b75387e3b392029c331c9c2bb4e119c2212dc25c905c9c23415c25d9074896b12d47b146d7896212cc25690c48da71b5c36985ba9c1f18c42bb4e05859e404a701cae318863104a638c369bff00840984197832e32aa392cb3528162a2a38fc71f0e4a15da6c7c23d1b1d37f609b8a649bef319418a8a7a9bab04fc6ea44d980ba13626f8c7530eca1a526f0c90328951b864a086e09bb73fcc7f884031fe93766a49935c9baf17e4b254dd582763b9a487c187121d3736ad28f089b3b41fc6ce907c9b9307d408381c11212247a6e3c7770e59370600d89468833090c20c47758eea05c20c9c1b30356064a6ddc18702f607026d9c39b16fd36ae18c8ca09b4f04c40e04d119a221f026d2d04f05ca3d5a6ced07f1b3936861cb82830be236526a8cd512131367684984092111366e118822f1e2536564a0869c97cb1df45f24d8f8b863b8a6c5c2f9275126ae39a8214934726ac6c589a3020a267a6c5c101020626c24d5c9ab13d203fc4db47a38f464d5a185cd850615361e13086369b0b1d343ae86989aff03c40984d7b8e261c4487c4d6d8b9e00d49664d698b96173c7d74d6592061372447c88f09d9358636694f69ab724b434c4d5597222e542748a4a93a7274c5008291138135461728f7092ff21ec161401d8036007400c860d12fd35361a682649a871bec2b94d41872625742bb4d33a37249348e14d1d8ae61322395c5770e560e4c1c24443988230dc2218c3e82b7056c0ab802a9a3308bc42e4d17913a34463c8858e89b313649614d0fa75648ec34b4d0588b644fa07dc12701f533e63bf8619245d0576010815d22961472679c32925a133ae18a8dd899cb2104b0345d790264c8a131c26302b64a0200bc5d7002d33863468abd8ba62af2663c22f04623cd265ac77b24e50ef62e883bc8cd3016c02b81c082a306cc0a891190cd210da659c0f90d5e1f92604c5c122552fde1a381c097bb0b4ca0f403d807a16e25d7c6f906ee1cba5d3c1c9063e36ca5a6c2e52be12d2645d85b49327034c06785210381182e1c895e9123221ec30545f78eba17dc13e83e481cb03944c945f381ca17ca59fc0e52c3d2cc6072940c8a1b03942864b2781ca555a57dc0e52b612a360728b4887a703941e942b381ca0aca540c0e528692946072952494630394b14491f81ca442244cc0e511312466072963092230394a2e487b81ca4a72411c0e526291f6e07292a48f27039448f476781ca4c823b1c0e512311d46072929e8e8303948ef46f581ca1bd239ac0e524111bc607287348d7f03948e6469d81ca24422f2c0e522991786072918e8b73039434e457981ca44ba2bbc0e50ecd070607281c08aeb07241ae8cfb243515ce072962928f9139654184e5150115a62b48573175213a45d3457389d62eba2b4ca4f14a21394529452592821b8a290c0e502e61a7227bc0e513260f92278c67f13b9123659f8524883300ec73f43d980a6090c92d438986d64c3a166d16f22cd06fe2d485a10c3506be0a48b30829b570427284eb15190396072814d14c9065e65384e914f5053607285730aee369c61d413d887a065a072c13d01ca4e643ed8bdd1b3504f60d780e50de205342dc818f15121d0407286f1029a16e4a4284c3092a063c544875107124e645188dff1c962c9c09e8dc881cb06bc24686f10ea20e240a685b901ca38141668d6d031e521454484c3092a39749cc8b271b9a04f610e92d881cb06bc0df939909a61bc40a685b90aee15d427b80e5031e148420c813d009633cc1ea413d9af60b946a640e5837e13dc24681af01ca1bc43a88389029a16e409e94851512130c6fe8b271b8d04f60df84f7091a06bc07284d30a4204f41ec44198ea215d42bc841905ca35fc6d08d9d164d10662ba85790ec6367475143d99cea0b946ca413d8baa1d442bb8a8d16361f4c07f800f164e35fa072c4d30aee0eec24c80e5099633a2072c4f70de21d441c4814d0b72063c5448763273203946aa8b270d7d0396269849900724c9c40888470d4211cc004939901ca11bc40b8855112a13dc2e88751071213c409e8793164e350c1ec85e50bc205342b484188f270f642f285e1029a15a46a0841989da1adc376876d10f6106497147638ea20e247078dd5164e4e620dfc1af0de205342dc878d102206fca428afb092a05120dfc82310aa06bc29081bf1b7635ec24e813909e106fe411879309a61bc43a88763037e0b942e786a1093635349cc847301b62d346bf82f904820afca0a91fc969b00c441387c913ad2bee41387c90de21d441c4814d0b72063ca428a89098639d46b08dfd0b9e00c49cc8b271b8e275e10e81ee9333130ca4247419aca28c49cc41af835e26643a8857913ae14841668dbb2732126ca3c8b4d1b3635fc02685e90e82365401c9489264d275e24686f1071205342dc818f007a521408a93ff092a130c06d8e0f1c0a37f435085cf13ad06be24686f1071205342dc85770af22bec0c7803d27fe2a241f181ae95f726642bc82cd2732134ca3c8d9a933312342bc80fd13324e64a3c938909962bec2698bdd85ca3a1a57dc48d133212742bb8ce8908b1e3427b475fac6a))) (q (q (ReplayFast.packedGroup 6 0x342421d8ac7958e2e549878b7e9a13099c3bf90711a0a30848fe923b013a005466f86992a5234246ed8b4e9f771dfc83880d51b0a00543714ddb9bb609cc7de8fbf08223eea881c77f1fe541c6610864b04da005482ec77f024a3fca7facef10dc61b346aa4f6184be491a76ac77f0dc537c655f8b9906d62dfa69bcb5d157e2e54a658b7e9a1341746504c21802a1b924c3c987184230bc1b08c80984350c41b38c20930f2c3ca188b0292e715042a28d3692d7055c48b49659a0233646558c89163e1dbc709448986560e1222dc2bf09120b02176c45b05d907de6808cd9163e57bc65594b70a8a4ae40b74015802a18640fb45d78ede49ec45c401588ba00544b585d703ed23ae39989730ac107de47581f6925b2ea41488c0083ef07dc4964925803a3a1a0fbc45d002a25ac76a8267248e47f47b0877f130e3414051809d014a117400a89650eae1a24a94832d06ea465c4928481163e25a40fb4965814602943bf845d0d32034406b89651c3616e24b2d23b0c2618343bf8df10d7e1bec2b184cf12ca3e8c5d48d37166634242a28efa9ec31dfc4c38ed52476028c052845d002a035406980cf00fa1a640288765038224b42dc8da70ace340458f8c3f25be33b25f7ccab17de0a445ca4f198df61ac276ac77f130e25d2755cb1f03ef34045478c6f187e55f4644401583ee194c00a861912c137c66f8923b026538b671687f9185532169d4824a9777240c26f41f783ee049400a877f0c32321213fc64f28764d9c6ce41f7802a186400a81f71776079412541f7802a0cac18780731ba210ec22d8bbb129a543c1ac857b261e09fc03881f684ff009c13f8130990b265436f4bbb802a175e4ca85d6948725cc0b04963824a250c908401591d600524b0c77912e923aea16832c8d57337464287af162914de2bd931d0a6d197e35584ce89f32b8c613836b188506de46e95f2802b15ec0db865f002a16cc2d280270b6e04943e98a43065a0e441ba811509f21a2435f87050a06133c47584eb12c113e690f84f88a07159c28184ca8cbf06dc5218bbb0c261dfc32f89530d120cb41c886bf0df633c436d830f23b60dd41c8868903be116c068923b014616e4267896529ee3e8c4b18c3897771dfc32f8975a6a21b7a4b2c767164d14de40d85350a6e2cb232fc1b70d1a12322ebc77f0dbd12363bf864b0ca23aba0dbc2ed036e487ca87950700e223ac2748964836f0bb4838877f0af60c3c52181b7013a028c68785d70c263aac3ab86670d0a198ca94832d23b6465c1ba892509123a4c240848d0cbe08bc4ba864e930f09b4496d2ad0659175e91c8697177609b477e92ad16fd06deaf394911ba20bb4a3c8eab0cc2175c3098663130e4e24521877f0af60cb48ed8375133a0afc4968fb9099e15ec327807b0ad206dc21e82191fb53aae3bf8699065a09b48ed4dd18efe3d8436f4a4388aa0cb24bac4e11e31175e30980a30bad193e7fa8a86836f290c29c81b685db1dfc76a86651a0a25d434d9125035a183436d85e505da3aaa324c64f0ef219244868dd09c6b38d42bb50bd92861afa856c77f12a5429e0fa810700a64b1c334509faaca0afa166c40b059941fe3338c0c9de30864117822d1de10fee4a0942286870d0c1604097812e0fea050c70f1e59026e04d80a100553c562038f149df708bc10c8efaa0e30e641964975a396249c4ba4ff78dee15da6acc107043a3562755c6fb0c62466a68ec1f5041e1cd608387348da352642f794ed07cd14361ca86d11a390ebe1d7932a8a0f15dc2868a310a0e3fda368c6d11d552b1e5cc8b950a7a2afa291c5230a762b1a1a8c35502ae25fc1a84cf188ba158a41dc1591075197e5cc8b4f16d22e345ae8b73172a2e443b6865f2929321e64386de9153334c6768cf1115232926d3c4cf099605f428285628a671d046d3452b87f23454684852b16510fe629983f88dab2ec42978ac88bfb1b542fe50659282350282ecbe905222e2a827c39303814096018934ea03715e43b384caa02718dc4a74ffda0e23f427fdc4e11e393f4e7e6840b1fa53fde31887049feb13a466a4ff3929e1b8a7f8d5bd17153fae1ca85bb0da621eca84400d893600327f2c9730acd34366868eaa8d571aac2654fd5a6a245924b4c48d12d13f3e571853b187d38960698e249f970b6c16e8f9c937307344dc4fc990f624e27e2c1b90c8e0a322c3c1470b0d046698381189d5b3ab462d4f3b9e76091a7e0c90906593ee6a1785629f6b1d04a774e25819e15e448046fd86ae1bf47124fb38dae3ea27d8c09108713d1e7a686452916065279dc5f1123d3c8e3c092409a87350c2bb4f138506091a777c75d0e9e1b8a771c81502661d9a761c6fd0e0219f275ad3bd22a93ac6a12869c9c6f17bcb1545e1872615dc2f08e369d5f250436f494581362512756cab501fe2d02381c70329353aa636582149d4f055c0e080f106ad37fe00c8dfe9d4717443224e9d8b3e1f4a745c735123d3a269e682c29c331c8470c4e8781ae03440e04e798eaa0d0c1844e75872e0a2414580571ca139be02b82129b8300646e04e5d94962e542758b8e9cb3293456080ff16bd38167028f669caf1ddc48c4e558cce09c405583970efe25042bb4e518e6a084a3b1c5790ec501de8c480769c9712dc1da4e478c4e38de37e85ba9b83003c6e04e359ba2) (ReplayFast.packedGroup 6 0x1bfe5b58ba115821bfc5ba44e789ce2f8a62ccc5b14da13a462c4fbf84624b6261dcc3f14ca13a461d4e3da8be16bc71e4fb58996133c5538501275d3ece9c88c4681eb03d4078904f058114162828492977b18b41ff4b3593460a843924aad966a2ab24b3c967053e0a545de4f6184622e5a707c77d1fed18b63168e0e9c9745245454de3978e2d7a6f0c49525b12f1e5e082951899259e6188291178d1b4e4b383238b8a360a18ec6d3063a0c8c6134d8da52e4e4c336827c9b0b395c1964d53a8f63d226a1c9191ca134a62868b679aaa065c14f949e968f51ec13e464f8c9e33624e6c0ed2b4526f64e68b67137a0a6c5a349cd939a0a4c1508bc6939b27b414a89cc92b31e0c367895896e331344f3844f189510f621e8d2896972dc414c8b4a9a8314ec5914d399a0a16d2370c7770dc1343e6778beb05323292612c7810dbd2ae69d68bfa87f719541fd4973984a4c5a4b2c97312ca0a7c55c4d0da4063e8a684cd53058d34162d3859f0c352ac689c924889cf139c5588ab489cf139c69c4947a922579c4a395de99e333bc5c7829f194932fe22f843917f7364411a93c092e725cc588492f8eae1ac44974bef806a36325eed5a719b12ebe6f18bdc96932e2c6508ad9853e336a32fc65f0d7d09de46e8276959f24bc21b4a9b923a0a32546c29305422fea4e9c797125125ce55c829115b1259655c8295159d20de2d788368f2b133c265854b09250fc6457879507e125862e28231297125661939570802f237400b45278efe3502288c049153513fe29384fe80df08f40374345868a144237fc6b30dfd254ea878de092a3189c5a4494b8a5a2562496d35f12a1248e2cf894a8aab16bc2aa491391ba248a1a1c8dd1225098e3568342817302e413149218efa2eba2c5c77b0b15242e223924491bb539c011473583ea1cd2454c5f90aed144607b851091330e5c546459b8b82166a1e9c01907a51bfe1b286fe8c4b189444c48258a6e25cc59947f985be0b847b446f58dea10449d946f5a0ce100c83646638952198a36bc6d724c11aae6848fbe8cc712bc7d945e18996133c2a984928a1b005403f445d9f964d62176c9d305260a745ed427f807624d4054413d853a328209ad4ef2bce05843a0401588ba04d4329801512c100760a392fe802b1dfc09a86531a0a0054367839519ae00747b0850d014a028c04e923b091a0c3c4b1835904ce491c09e81a90372541c17e89090b721a2449089191c323bec37b84cf121504f668686130c1a1b3c1ca86f511ca3654a12851f17de065c987813d0c9d04d609a80150efe0ae209ac0151ec204d4346827f025653bca83427f826a1a346878015072a1b3c2f286850c26183466b801d0efe3d8412a88e5061a0bb42f086fb126e58b40388897146202941368a3919e22594262827e8a1b0054367801d1ec22094a774135802a335c00e877f1ec20e5433186890d5606a40dc812f0256049c05280a32476245c49481250b720e144798cf10a1a04d2191c32314c91aae3bf80150cc61a2448c843b1a0a184c30686cf19ae00741ca825511ca0c3418786fb2c5a01c405280a301a2035c91d8cf11a8616e42678fa30ff222a2331c0151ec20e5433181b103523ed4a834663802a007430691790efe1a64afc8cd70cc6069c0ec88d32a5609ba185c8dd0615198e00e8f61002a361491b448d86125404484430ba6ce32ba03dcc350d56336200ec07b0efe00541ca86cf014a034404e81e90146242406b81c101ea245c15c877f0d1200742bb42bb94f603fc58442b98d9e1b7a03dc1e9002a1dfc24686990d2e184c33182bb0572254c33094f322f257e46828cd7014a48ec8d393cb22ee09bc1c28b5700f64b1c28e8ddb0ac101ee24695f90efe1a640f486970c26198c7b091790cc2005415c82bb014a335c9e5826f070a2d5c28f835922ee341448b923b12a653cc367830b29460c3c2aa8fa300f632fc987892c80f75384669892d087a01ea250c4a11c96430277bcfd31dee3ff41118ffa9fa73c7caeb82231fa53eee1178f0a9a133424207841320b50c2e04e81e9014624241ca80d51f760c2a77bc407045e086477b4fc98efe07a43428fc89f7707a406980cf00a63eec0e0506ba5b2414a834c23120d51b4e18e8b5c891b194400a81e90c961b4c1ca848d12721ab42f247f99c5a1fe4661836d161912360f4848ca0c7159c2b18505099524f6a80893c9f7703d448b4f61ac9e00526edc37b2372132a6ecd23b049d34268369053082a41a266fca3109bd06de30c86531bb1005600a81b70c324754610c99522c92e0e6be8311063e29c20dbcd09184206dc306861317060e5ca7386671ec236525c1cc2123fa00540db8c2120c63bc45c186891bb52e0e00a8cdf036e194c3bc8d051842028c052895b0876035c068934b1242250c91d86530ef21d8490992110a3e0d6413385b91f762e548db930f11ae14044bb8b82a0c703546edc6530ef2376a82ec22f1e1141362059062a0274134824841120853efe8399057082241a2492c0f5038106de0528c210efe183430981b7072e491c333921d1ec209ac34c96232952249472a4fbb8efe1b8c3a59012836f06dc684c01519be48020dbcfbb20e230848fe80a5002a337c7788d0904de3ef421d905d04c206dc5634fbd8efe376e6c286e29a13029400a8cdf06b2)) (q (ReplayFast.packedGroup 6 0x4f7c8bb8081151253040778211242a49249ee87571d26131269fd1771a6f530407480eb1d0d2f66136812507f52df660d8c2706ba2b8a5a5d5e10a5334dc5c543f9a30e45149d4430587f214a4182429192ca0d745a58b7d05222f625a5c29f1695303e6078d3e9d473a8c7a3512585420a74656511fa42a58b41a19609050d1ac64aa890d0d61084610a8329042144460fa8106a2170e14afd835695ef4d8c8858af71645442e1b683611919405e1c8839306150dae6568d0306d62c826accd59202d44264f28c2705463102881c2531e2d3bcea4c820d181a015c21c4a81950213e47794b2d965a0d8c57f498b86da0d8464a40bb8176262a87ecc2916160d8463f490786b62bf236ad11119b517f64a393e91afd10f696c843d120d16ae3a785aa8a47148c36a443da5b210f21eec3dd0bf9431639a8954a18331044f282a116b942165ae9085257935fe6bf955c8307443c4a34177830605dc0e05085988227942268c3496b300445ac50739f9a087478b5017a5b2000a7c7d0b721d6128c87b4e43895e390a75fc4af09323afa752c0031d66128c7524b3b8bbe1a7a4ddc1250caa24343974907a02e0b4484248bba5b241f21a5c1c1069626ea186c909061910b66578bf30532340a160c2bf167e0b04078842d0ffd213600d884c904b241c412452b90da22eca11430587f20c1429548e395162e3c0338a10904b238c862849921f914a629585290a822cea40dc82510350b2e1658f8e81ef03dcae45071989e2b941b28c1ca0df4654a2c91b896872d0c16087ff167d2d0e1aa835103661ffc73f46258c4a16d2581cb4306c62c0a824c4cb231238826bfc2e12abd0b2e17082cb207935463aa875d0ec238d207ac0f5058526266778ced19a632944c48b1896e3251c71091891f4633bc508844f19d9264e4c98b70928f251c6a8499393264d4a563cd7f0c810ee61dc869688c31044203907a87730ee42304a819be22b1a0d7cb09035e32a23a8c75120922a027e9c42b09ed37de486872c984b03940e084f7017600aa540c75118491e2e0768a808e930f841f185a70f1502fe26a83e7003202fc3a491349afb35f45c18df686930d247e94dab9b5631aa836c77f002a008c2938a80a09b18b48cd4ffda0fa422420590969f6329d407f8c1a9573022c7d8409981322ae2708c18d24cd13e635284f8896b38447ac84b51ed135fe8ae83c097ef35fc5fb4e4b9ffa392c20a904ca0b704440b980e500553ff682d90730812419a4d6c1c71359267e0ea81cb133d38de71b8fd58dca1dfc00a80230c963fca71bc2471c6e3f527dec2c7271a4a8a725d057081a4142528ca51015138de3068e4b002a008c71b8923220538de7de83a9002a0bb61768ffc99bf1b349a448139c6e16ec4098cde9e1f3c3c1728ee4a09f28c424549d38cce274a824c2610b753fd65af8b7515822e843d78b9c9f7b005401190ad1fea392e7de86890efe0054011874b0dc624644a78e4b041d3fd63bf8ff49ffb55444e04ffb8e06158a725c25f0c0105360a68e4a9127224c0f746f58dea416caf5905297ff006c5ff4ff793822dfc1518b969fcf1e543ff85729fa718cc3824fcb9732493c5c94e7f81e20b0a713d2d9208523c6478900e9b4f00542304d298e962d5a672c0bf24b5112e5c589c108962e52612d2910b7518062f886009803006400d95e301c92ffe00c81610cd12f8e01980371dc92d9e25784b11ed11b068aa91228d7715e488245938d82164c35d4a0585c24122478c2d120dd0c8692d801b11e10c6e89194a900e10c4e18d8a0506260c845384a95802a27922fcd1452246136c26e85f9295128265f0831c940b292c18a8b6886373054532831b16b926ee07882c49327113422489ea92bf563465c46d786b60da464a46a592be32bc1b68b08875f1a941d746638cc61b5a4afc36906ce2c8a4acd367140a310a4a3c2e12b0115a62b490ff093a3eb22b4c49b09663e82182c305166505660ac80968a6742ec16890208a2b04140818a3c831306246148ae506d6313a282c2fb0682070221ec2e10596409a1fdc64d07f506260c48cb906da2c2a0c4c36712bd05f60c4817d0381009603f8025072e0e4400a95de804b53bc028807f0076264c03f80d51c2a53bc02a80252712014403f80d5002a00ec73f807128f635543278ce5087a4972012c07f01aa38540124135899e14142654025a9de0154028807100fe00540128be116cd009603f8015141206fca77805500a201c405280d30e82033c01d8e7f2bce04d44ac8b07285a099c29990632466387c0128568826b282436e807f002a06fca77805500a201c405280d30e8200ec73f9491243e577c4a3947517fe26ec337875704ce04d441e9063099e1452504c07f01aa53bc02a805100e2005401d8e7f1a522c1c136826724662f8c6aa925d1fce1044504443d952a442c21e95ac8a67133c2658da70ac611e42994bff8076096c919451d82b2147252fc1571c4d296616f870a948b06140bc81c0924b0e5407892f289734d6c05444a195a60a5459543b5948a296452f8291150903c60788924804b00941da84b9094125ee3c0897a95e330941964a59853e29622b4c56909ce0a545458c0109d22ffa341caeb15e22b9c577868315c930963678c2496ab310c60d87fd15c5259e4b38b5497c7336c5c5829517d1) (q (ReplayFast.packedGroup 6 0x11f6010847d177501de976807693bf080c973497f93be25fa0bac175022939be9108e6f05113fee7fd83849f7708b47dd5069845a41a28c0c6531f01412e1178f30a03b1cd410a4fb994fa2a7c15189a8819b07340664e279c4e08c482548a9841e30348f588a88de33bfc11e901c822304443784f198ac63ee478c51759dce08dc7bb516f8c9a36528b5cb3d168101b63ce800900d937262e29406836b184c6e441a7836a069a856c2252301419698987f8890b4e842424e0f802a55a254dc8dd1535297e0138a5e87bb19b41ee47e78722383a1bbc3770fcd16b62d690ac924723744914981804600544c0496f804600544b7447b837211ea281c6f70a053b8e0138ee2801b1a840064da183ca3682305c7830c15237e1b688de91d323a49b74dc98efe4192290c1e51b91069e0d38520872b0e542dc483d824a20f26c7c0331b1d45a63fc93ff22250e8e1d293b70745044e08981110055267e0e8899e9cd71dec2a68e6aa2cb247414544a389463f1a7c7d0b71f1e4b62378c1f5020e1bc26d2cc4f18520d7c60e47f9a29a1fe46d24d518e9a3542502ca0505ba47a28aec2532175281650291e8a29b0b6c16a82dd1ef5452e62689e7054630a2897c0f1057d416e5118cb90546347a0c9d4570516064c0544f81a7560182779c32904960a0ca8e4bcb963e2c6c2748a3a976f448c8838ef284c7098ca918e8a94671dec4868bca9397272c5198bb698770a8c58542bd857a0e12501c205125110f64948214826709140124061826600940304133865609b450180a500c2280c82d8f811b960494039843d0266388221ec075042e045404093ff092a4e4470a843d1875447e3669322a0b7018406a8a0380c2280c82d50c193ca41be620829b177d06060c081750e81416e4d78f8180c208fc01d826b193e51d4721c01324e937865068ca10546336a099c0d3019e245c09980f09ab302ec21b4be7813a38925b8c6a108ed277e1c982be92fb4b6485d4493870a0e4c24946b98d460b4435c81ec929b02ac4b78299129912160118bdf0909248611f80248d6301544f846af85322f0a313c77b2481160605993a88a5709043ac417d8b0616040be8493838225f42bb43e3898a3e7c249434397ce277a059d2150165060eaa280bd01820f8a0abc343057a327a059d11f2c5a1674a5640618a560294030852b02ae060c01193030b6a34e412080b28a5709b40c181570b6a189c2e9957b0a55055e030855b00c258640c185d302ae57343ac86af1e92577a357c06102ae58647fb415780c258643268183048209ac136812502ae0784a3a867d13a21abc6e54673961214bc654415784da060c030961917be2dc48bb8557142226bc7d1906f225d01860c185d300c209b40ab80a50b6a55ec313852b8b561afa0abc0610306055c5dc818300c214aa0abcd390482055a295c5d30b6a55ec69c8bdf0c4e085c29586be8bfb05fc82d45ab8006405c7218d588a57000c0998de12209055e01185b50167248c4d7406180c20dfc0ab80b30efa478439789210de611a436a85fd218102ce0ab80610efa0e440c185d30e3a02ca0abc32b00c3055c136826b00c2060c36d85ab0a560a24aef455d81a24c7a0abc26b00c2060c38e87232b9a395c73a95de8167244430d40618aba060c12086b106f63e041c9864d0ba609ac04e80a323f651d40d881b3258e055c48b8061016619cc6ca46b18aba02940c186b104da2dc27cfd575099d2dc636e861113751ac60c182410aba174c394826b28ea028c092864d061e1b6c194867d0c222f043579049097e4ffc35846af9a1e02047d186af1c4115760c1855d07261be48b2914d0abb452c0c18ff70daa11a41c186dd065218444dd855d22123e7c5b8514b8306452c1c986f922ba4596ae686bea2bb452c8a6c37b030609044d7825b25160a1a8a5cff706521b54234830f04da2f7c5e082bf1afd3e7e9778d7e97832df47cf418383062f04895c26d23c50a169e78b3f050a427a5e0c26d178144865cc950317294436abe8b72a10b53645b74c9f8c0e0a1a581cb0306c2327a5e0c183160e2f0441b93df0daa11a40c188cf0f060cac99c910d22422a246bf82132109443636a8469128e44aa36ac6d5221a11342248a16a25711a44c994cf16b93f3e038814c9783060c3be864d0caa04947574b2d93ce313414d8bc09317262c5964c85864a3212245c48b1f45178680d85e0968746f4146418384da060a1fdc2a31961060e7e7824b03062bc4135912b07f6060c8a580a327be0ca40f081f5020e247c3c095fb03661484a628b431c42372a8a5d12b135d45263c08eaea25744ac0c1512f9c424422895d47b04d64854924828b2253118c0d58dbea24b4b9c7a484629fef3fdc8928a19053e2802893d2151b22441a1fdc3fb1f9f2bc40c143fb849607941fd418384d6060a508cca519de0a8c5084bdd84960ca49d4417782ee46ca5ecd5ad17ba1124add4a81854631c24c4c09f014e00aa0c1c989014a060c1258efd1fed060e4c48bd9106e02941368a8108d2060a540c0a508d207d408386f1031a03ac07780ed022220941a78c3919da17f42be82ca8307060c90a89ae8307060c8844989861e09b45ec898904963bf4af08a80931309b45ec883709f2449c1878f9f257638844c489cd0fc93e7e61a8c41184e30fc7e78f9ea24f) (ReplayFast.packedGroup 6 0x1466020917701de4ffc0408e15092a0ca499a8217061e0054133824b0b0214641bd877711ae2f041d98bd90a663efc7c74519808245dc07593ff0d5d0d4e29680170102385426195fb16ae1e7c022811501d614644b4939127fe4cd435783530616428416588888d5f099c8854683abf62d5a296c0a50a5917d623c89688a5b34fc00b4483816a3d242418a9a858315142968b1c82fb05f496c853282fb440cae980491c3a3f3200bc3a102fa049400b86dd0c2e18446fb8329266a0c3c00a80a504de48ec160826f09f24aec8ce90490fae4292160c017014a0ca430b8611266a05f4120801503c2147470a80d105821b7436d897f07f228fc04a43f98dba049446986bf0ea218cc9e542c1802a3d2412d909f1c42309c6208ae3188630d460d95ab0ee6384a0d7d205046a158a0bec769002e09041339475014a0c3c0be93350c22185c19486db05820dec1fc81af258e541c34191890be91a0e00a894d0df906be1fc8359002a10ec0d791891f46343a0d7c70312d206ba1fcc4cf099646247fd42c1802e1b7436d83290c2e184499a817d0ed2099c0528241042e0c3c24482c12a0e0fe48c48ddb0beb137c0a643f9a8ea00542fa8f4f0c8a54eca9a95b3235a103c3ba84e68583099ca3a826d06b2005421d80d705820fe44a691a30a3e3ac22fac01517810fe600a845f04da450c05280c5092a133c70c84291e8e2f020bec26d002e1da48a1824104ce51d4052809d01460d6410b830f002a03140f0851d266a184430b83290db61b7470a858901a2147c4bf85f5070a297c3818565092a132c7f3846b07f205f44a989031e8e23f449f893b10fe24ca1fcc703014a17fc00a80c50eae55841ab89170286011c1fc80150d061ffc3578bc88fff07240e28a628d5f05b43d691af10b6201c8f988b9185917d60f08015018a274465a8e190ffe17d4a598fa31e8e1aba41bc76b265d1da691d80168a3b078405b845901b1139e00a8a9108922a3a1c3cbd911ae0eca1a3c3870fa5005e0528016812f0b8416f8f96802f005c12581e5012e57ec3bb88cd218a371a04bc24b002e0dec04b88cd2809025e00b837b04ce092ca168097061e005495f832928f649249d4884117b23d3c5e04017a66a14741258cb305f2025c0518347061e005470a947b002e362c41b88410fa62f642658fa3128e38b200bc24b0a3a025c70a8a3928f632cca838ce305f207d41a382ad061e005400b926524921da4185826b2142222466684e7073a132440488050a3e1fbc3fa8a4102e2556c57c4889802a316241bc59d0b423a2200bc24b002a02d4103888904de018441b80169113092c10282f91de6096c59f43478a3a025c051824b2a0e32cc1a383851c2a51ec67192651b16210444484cb029922263e983c90b3e13244448562868f0be40ef91ab068d147628e8097258e4cd4710830f002a3854afd83531781147604b92c704ce4cd488540978742025a1fcc19527ca19121f4c2f901e90e8600a8f80812f4cd404b43478742098a04bc24b068e116406b80d103ca005405280a306521e04afd947b0dbe1b2407a8097040a24a492492650ece099c89c8f510a3a38841858e02812f034419480d7068e1e0412586df0d9203d492095fb014a1164b168217002a26ac74580470036025c1f48e211b8e0fe493b854b09f2380a4c6c0151b950fe63c086df0d9a1b2409a8e1f1f4629e21f4c0d10652035c3c086df0d9203d4920947b2bf60294125845903ca0054062835904ce18dc8a485d924ee27442a58e03032a0e34a1c42bd84ce0af21a3c3f901ae0344125830f014a028c04e8329068e017c2fd91b317ba1d9c9c1898d07d10d1ea3d826f049600541a38e21233232fa1a3c347225e01dc3348bf68a131d5c71443f981ae0344125801501460274133845f242a14248d9876707f11426133801508be485404e80a501ae034412581e5042e0ca4afd947b0aba14241c28ea31d4e245c02d866900e2548c0af83ff0b3e45047da866314f114261bd877716ae26ac745850917fd3a8e052838504ce158c7fd815f222e3a1a59ec67b05512ade8b58b3d231529e600a80c51d461aba520c015156e29049a08a78999b0054a4b45e1899e36ec48185e0981f303c666434990f60d242bb41af802a54ec6e5930f11960aec0d7498b931641c2100c5df040134d68da8d34a3470054a9d930f2b853f967f2856095f7341413d85d32b9a34e44a08afaa1db315462b863d18893be66218c410c7a30d26a6c74f0eae1cb224bc497095643b25bec2191df12b3e2cf8ace8be717cc1f3417d9c3205f2483cb7d23460d9c48348e78df2371a04ac09511ce18cc6a646af98561abc62a51b5aab2330279dcf3b049d450e2e891c68fab1f548a151b383ca017c0154a43aa665442486c125121a21b21bbc377148525fe078897ea363060c89343df87be4bb28d6cb21163e112458a51a3aad62c221a3c347225d46766e5919984b62f028cac2df26e1464e20a9360a31f3cb41688f009cff38545ec497f9cfe1ffc4bf40978a12025a424c74d10913f9e7f384caa31b170435b504b8462412a5e4cbc918ba0a646194fcb8aea2dea5c6cb8d172e2afc7e58b8aa31714bc69e49ad838a26b278ec26104dd257e0c594c08daf1b5c4af4f159e2a3c7277ac22f04323bd27c8c23129a52eee20a840b1f21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x407c03083a9242a44544df43c18cb60314295903f046217145f390411962409c01c82790f8e206436090351f7e0f042078403207a40b44b88629272a1642360c52b207e17141188cb1204e09e43e087911bda40a45f390410d821f4c8c3915504d61602360c52b207e17141188cb1204e09e43e087911bda40a402f85fb0f8e20645f3904103ca382c78383ab28ca1254b1683e71cbe10ac8168409207a1b04030838708ae159c053809f121d32fea4c8cb384d602ca360c24f0d8132c65f393ab20812f9e5f3852b207e32c48148c871e0e00fc32d80c5283532c65f3852b207e08c42e285fb00be32c4816861f07ce13446598f0722da4f1c3df87c1081a211c3c89277207a12543028d47097a165c7aa94bf207132ce5f3805f0cb60314a524cb180be196c06287bb206a032ca528f0697cf196c062852b207e08c42e29027007209e43e387c30f8220644488791278a37b481690291f7e0f0442e8415206a40f42118971236e1f762808fa28cb714ac81f82310b8a196c7838cb1208219ec5f3902704f21f043c88ded20521f744934be78cb63c1c029803f00fa4544295903f1962410433d865b1e0e08c40f28e0b0d2e1f748148c5914322f9c7aa47dd8cb63c1c11f852b207e32c4820867b00a608c42e285fb07ce45549d4858104e20aa43ee87c103da099c8894cb18cb63c1c3e9852b0dc9196e031865b0a5640fc505902922da1f043c887c30fbe08c460990410cf6163a609c24f182609c45ee4c13855219d47c0465b8a5640fc505902922da1f0c3ef8231293252ac13880b3054a2cf41cc9041138214ac81f8231014a499413495f5203d14ae32d8c130a552f2611780311791304e117803104da41045e4c5cb03de1f1c40c923b204e56a496c8bc9082a12547aa9485207914ae2958e211eaa196c1178b5d048237f480a4bc98ba2518a295c52b0cb71064783452b979241049d59027182640d434685d3203e14acb2890152226196a609c22f04f21f1c40c946925b2103c24a8d4f20792f265e4923b204d2f265e4824319612f265e48c1299633c1c5e4c22f179256a2643c5c5046e399c8b64c598b8a399ca584c13804a3c1a5fbd18722aa16025f2c09920592f267058411082a40d4466903c978314046c84bbb8cf616fc6c78595158d2e369c490268fa71f4c03f9447047e40fc5c68fb711161f2446a93ab204d1f4e00a87d2971b08c42e28bbb1f6e08fc49390290bba2e325ddc5df046217145c6c6050cea1f4a0d3ca89009e003c0d3817f0e8106160c28fd314892dee334962286cb1bbc1b291ee930b04944c24a41814a1b52370c65314822434030864d0caa0e0c09286e094834eac1c18849284624365208383121a2dbe09287770c22185c6fb4af985be26fa486d3ab070e0e0c32a8a4115f218444864af987061c8c3268655024a149253cc09904dd29060528a4107023fda529c35b232129061c18962891753542454a3f928657f2449c5cb112526ae2ea8758934b3e9c5dd8f83081a3df24c6ccb1191e0d6c622486590ca0f124bfc249004925f610b80251e19252600b9111049524fe1c880410b7124ee9b98017190d21360af8703222e07023f2c5a10b3a21343f24933a3124d3497b4931a5ce5892497cb7d227e36f247ec457227d23a61208dd68c47117c311846288bf369c22f48d384864b9a013cb07004e15ec0c5917101024e446aa4027804e4c1407e81df14a61e0c1d38bb91592234ca168bb491a707141938b6f16ca4cb4ab6837516f5143e01280d8804f01040ef8391160e0d64a42818f022a16e401380b711a6143c6aa48d3802a152c2ab8b8c919b063469f450f8082143c9c18ce30b0a045402e809a8fd703440d38e868fa7576c030450f897e4daa03ac62104b100f601280750c2e1f4c06a80a50a1e00943f58243048a00f22dbc01517b100f600a8bd90b6e034c0678025042e234c8b99171007a036c08380031d66385c70080391199234e2db845d004a4cd41339475131916de04e812501a6033c0128073042e2404771801517b216dc2bc80f11f4628144be86bd8b9e07b43e288950d7a4ddc350902e8b6f000c7598e171d4a4ec2287c025048a304c0128245266a1844469892f00ea01cc06988fd005616cc30b8eef0e96210413e81a1297a1b8c3bb85b711d2143c8cd45b7824a16dc2d981e709be06c41ab8931032251444a44931870a0492497c1e9120223f6777845291a7009405b807301a6008477180750c2e009c469884127060682469c75d126224ba466c2eb1c6122269b0800290ff0c6418f8c168fd7035470a47d7a17242ac20690b48ed3105486b46af8822102c86645ed8caa186c2f6934a8a5b0dfc5f245198ba636521d8c5ef0761120e3f589be85a700c44d242b585a60ad21fcccdb141a111c66843dd872e0f2e1c882ec870f194c03040c3809e030a1a9c3dd0df506be51d8545152505f69338e112451005e1d09335002e085c0d782410c2e1b741e5852d258e05f405280410c2e1844120842f01022a249ff826f09060fe20bece15002a03140c5917322e2020454493911f3e1254133936f02fa0e1c7fd41f7831634fa0d7c0a50a5a005c1a985191ea21464020917701d64ffc70a933501fa0c3c00a86af0a3e06bc18581f7178242844658a91195a1d460b88b208d5f0204299cf9f22ed) (ReplayFast.packedGroup 6 0x26fc0528e390ea61d6c397901686871d4c3ad872f0d824fec0018643072e0e441a187450a6a303c052854515ad14d636080030e8a0e441cb864327f61d4c3ad872f068614d429d80a515b62c4c14c8b448e8b1b0400193fb095222221a1c9db068614d629a853926c11b063a9876124761b7a321d373001a4fec32146bb804a38da321c0152476000c8a182790f7e1f0c3e888910d761b0428f86428d83005433a81070d824f147658e11011e50246f246c1820e3a647478e110106023c6ef827310951aee4b693c30d17062c1374643800609e43e188910f8a22548a1821b002a19d43218edd1c124f8c0fc88890e22102471f8e99031625b2321d3c5082a190c8b08e9f278637a22f2cb83032d045e02081171c8600f42f2465b8b8a4fbc31d45e581a6033c35d911112fd16461948b5c8afb316c00a89ea8a5727c4029897e8a2f01dc2474511816a143a286c1d3117112de0c1931682eb03ac0ba44ad802e093a1fbc0ed11de4bba1eec3dd0f6a2aea1eec0ff2a250f3e37781c5028e150c3a243cb8f060c9cb2d435da56222fa134c77711d5039e87e80e715fe0d6c57240e786ba0d9c60e40bf8f724d52006c619001a009405f400d8d1a1a2c00a826905da003489e81ab25950036136868d0ca61434134801505da4c5c6de83cb0c960f3c342868b004624e43a58a3112ba3f24a2a875527560f74965828112b23c4483e90872112406484c90911ff200cc04480e700190f763428fc5291d09a61e5864b079e4eac34686850b1a09a494c81ab086e00546de84550eaa192c329868d0ba6008c306895d12723f2444b8af700f63c646ce42698d1a163422a850d0796192c1e787550ca64eac34586850ba6005401182690c1a24e47e486fb14623c64af48969098a180477d8e5c879f0054011894f0bc90f2e00a861907b902fe2f785d30d1a1a2c3428015004624dc32583cf293238dc1fb83e1017e1bec1e58df287ef0f2c36485d300461afc51888130df653dc0dc93a722690f3e1cb8931030628c42fc43cd92fa17c4778406f827e01ba1e0c24113550546117954a818704fc9c7406b8b9e00c416e823303e100461cc8c8504e22582003c3c11f6e001c81a8011207e087c2ef806b1e0e00c4191406b80220f0403590410fa625fa035c3cd006a3d5401c9027000200b4035802307823edc008903f0bbe087c2e28007206a382c33c860511021e34896913304e24a5481493f707ae40b420b80910fc2030c0a8817f0ec50f361e08fb7002240fc2ef821f000e0c8c81a406b879a01ac81343cd87823edc008903f0bbe087c003903500720c8a035c3c11f6e004481f85df043e001c81a806b1eaa00d4191c3230c7501aeb008015002240fc0039035098640f41fb857d0d0233fa008c01100d603141e6882f204d0f361e08fb7079a3c1c2e8917a80230104008406b87823edc1e68f07009208740088007206a0f3c81385d100d6032ca3b43cfa74a00421e6cb8d002200f41e08fb700d6196a18bc7c911a901ae0039035081e100c81e8971205900467aa806b092a004478383cd0962409a008c06b092a3d54288902d062e409c2ea83cf0022004c256849d207a38f481c431787823edc024821d1eaa001c81a8591096e0c5c81e84110a024e9c820451187823edc024821d00d63d5400390350a22409c20183178ba2145c08183168a23481c035c06b000e40d41e08fb72476409c2e885111e0e044e01e86b080d73d5401a8007206a0f047db90290bd2013410c92d9204e044c2e5904127123c1c065917f0d8201aa089c007206a40a41e08fb704324b64813804d02264e2478341138196552a003c3c11f6e086448790410b96044c81680070f7e220446a902724761eec81f9029013319ec6f64007822640b404c890f2082172c1e08fb704321f4489688471ce240a43dd939b0846409c7f780390c42095c003800b236e1a7c27a87490b2e134423b90390a0240f4254919282270264487904107823edc10c81130816409c91d8043207e14ac3df87c3225a1f7c89893f3167a011c78380c500f114ae48790410226102c813840d207a172c1e08fb7043252c46a38f548227026448790410b960f047db8219022623540f79027000248ec81f880322be44c2089c90f20820f047db82190f862244401903f247614aa04cc3c11f6e09cc7f78113205a099c04c4113921e41043e6903f0cf60f047db85df04e63fbc2e58219059a409c9dd808f03ce243c82085cb07823edc10c8e0b22da52c47838f55258a50440d38112859b172c16688d48f9b0f047db82731fde09c448790410b9648ec81388d50f8622443e68f0701aa099c04c902d278a102c33a829b15791f361e08fb72476409c46a87c7103209cc7f7890f20821f345e48be4957b11a49dc826723c5243e1e08fb7121e09cc1358fee921f0f047db8be7121e1a349d5902711aa1efc89682191ce240a455e8061048d2f9e48783c11f6e4eac81388d50f7e44b43e8821904d63fbc1398e71115e40a40fd902c921f0f047db93ab204e23543df912d043240fc3cc8f070fa609ac1248fef124e09cc73890288f33177c46a87c10f221efc89685d104324fcca35917a8d8338843cc912d270e09a47f7465b843256a2295d5a9204d0f06295903f07821a0481a867b2082196c33a80c504d609b49d5846908c6)) (q (ReplayFast.packedGroup 6 0x55b232bc0151b79190600b832c8c2b5734a11434386863282307c00d24f9176e2ed826d0c1e194c94c878719ba078c30a843b1b7a1994006869a8c2b4a640f18cd9150e115458a8d71061e4a1443988710f5646bc61a88df051e586a307c5db141a09b466d8f8104d60a6c1d18be88bb709b400a8f810865137626f919f09b9154eab1880f19fd1466006913e89b300c401a8ee889232a3c4d3844f152111b62e285d1216d0f5e1eb87730ede347a1ebccb70ed632e21d8c4951a190eae267881a849b16346aa421fa2b60932089ca1917e20a4c5cb407982263eb403c8faf00223e246db82311f7e2174ad486631f3a102c1d58f968227044c10f8eec875712540618fa2843f01e47d780111f1236dc68c822f1f3a56a496c840b092a3e8c3318f9701874e5428085af01261244a29876680f30044061807900c21b92065c0d50925030e03c801100c23da47c485d1043e044c77683ab1f3a032c06143ab82261adc776421f845e087a113c42328d9004691d8fad1b6e0044776822700f203542348463068e3e342ee84172282167c01193ab1f5e171401f8e4313e2300c24980bb008e014452281dd1f5207041eb8f7b223220843898f97112244ea1a3c0d5045300fc94a42279f3a4eac7d782271f2e101c7d6867900f2336a113cfad27563ebc0088eed007e4504962859f0b4a469c8cd80910cf201e46db8cdb08263ea42a994270a96121467f88f509ce240ca4e421f85d63bb210dc22923fe089a008c21f01963e740628fad27563ebc33d8043047a018c03c927708c611a40188c8704363e343dd8429172e3e5c6ec8011081a26bc7d4945708d9087e7d693ab1f5e19ec11e806300f236dc10f833f972e005c6ec421f80f228620dac04b02a101e603c833f1f2d01e60da8f89008601e4776822f043e35a401881ef0f821e443e188911f5e0054011867522ce101c2068f9d1f5248ec7d69351190e1d147708f8d00ae176ca468347079212f423e914508790cfe0da8f89043e01e4776867524763eb434b8c870f763e320dac21f1f5e01e47768d191f3a19d46b4822f006207bc3e18891278a3e5ca38809107761efc896878d002a36dcad492d9082a3ea4731833f1f5a1a442bb83ab1e7a01240da8f8d0762136402c8dbb274106d62f493d3270e06d21d5cdb70cea087c6b48faf00f23bb4117803103de1f0c44893c51f2e024468c8f9d2b5210547d48e6328e20eec96c833f1f5a1a442bb87c70f3a005402b83b111d23e349ed8f68867f125410f85ff0d2a1de43c287dd0abd087e10f80791dda08f41d5421f80f23bb400693ab1f120cfc10f95a8875700347d6421f87563e7203cc07900aa3e3428c95db0c1e044c7d6807900a63cf402a8f8d008e19d47d7821f0b8a25e444088850f1a224444191670c82105c9da8f9680f318547c68519007e005403c4615924e183c5ad86151f124eac9ae4615ab52044c1188fac8c1f185430746498076581230ad5db1f5e00546db8615009e01449d08dbb1f5210342098f971f3a01fca38935c8c2b576c08988b08c1f14647c68055002a27c228ccf8902263eb433a84fb807217141188e6709f50eae7d68675190e45b43a28f8d0f8e20649d585fb0d0e3eb400a80231b6e3e241d584951cbe58b48c38f970856115c32484091f52159c0c889851b75086e64389dd04363e3430f8f890f763e5a19fc43b067e3ebc68c8eed02261a5a19fc64b0ca219d44b7801504d6174401c833f1dda032c0a8822f1382012c0f7800d1f1a1f0c3ef8c12867f00e4089803b1f5a08c419195a90bb617742ef84030b763e3479e8f97197e1604048823f071d0bae10b8024836b105c0da4113822600920dad1391e89044e9c48f8904863cf446a87bf225a1f4410b803d004636dc0898faf001a09ac7a282731ce222bc7c68f972bb217bc31485188227090c9c48f891e7a23543e388190072044c8ec8f9c8227044c9c48f88822706d401e81fb042e090c1228f3d1ed223543df912d1c86454c0898f8d009a17a4738958b270e09c417482eb1e8a001c684833f2ca2120a28cc5d30a32195a0fdc03d00fd06d601e81b5048601fa0dac68d1f5e4e247c486751e7a06d41668f96836b1a44344868d1f5e4e247c481fb1f1a3cf430785c9007a24d42f4804d0046086401c869f04e209cc7a28635036a0992307c5e9009a19d46db8217048a183c30a8f6904f20b343df8f97225a562c9c382eb1e8a001c43d920e83f71a347d78675124e07ec1218f97059a3cf23a4c7e311a91d1679e87991f124eac7d7822b0bbe00c427d87c10f223b821c6c5c5006208ac024838d09f61f0422692428e570b2400346c188464f7235bc6b71ed204fc7b4826d229a299235bc68d1f011096314850128be10940108491164e1684391868f2715190e025878f270114d629a85450a722c7a29acd411a010d4e1a98e34892727c4601804f00a236ea02bc1f5020e4e8402b805b1b750d0e61a831f150d0b2e9be86b6843700cc5dd41bd855e3bfa0d6c2cb037a049410d86c10ea606b49ba858926e6063412286170c22020451985aa8597086c3b09348837b06b43a9821b031606ec3b281bd0ec20e442c4849313a2521210dc6c1020e086410d80032b9e3afc96c421b8436062c3ad87650ea61d841c8826d0e55086e1a186c10c86086c16583970722) (ReplayFast.packedGroup 6 0x167425e8151230e0f9c023801900b2017435c8eb91e5e3f8c6dd8139043a02a4062902482a3002493b84bd2282168401080430b9609648a280691d723cbc09c8151018a12b489193d71fc5054609c84b305ca229c3df87c70fa21e948b1800501b603840b1903701520b1c047832f23e24022034c5cb0d7100862e5800900d236bc010914124ee168424a84bd1f42032c775815109a2451408e86a10f7e211c9b684731ea6036c16141519dd645042ce8daf0086461c1f383e11e72006402c805d043a36ec05484ad0a3a3552010c00900d2008477580d51b5e124a010c5cb001201a47c5804304b2012c01081f1092a12f40d28fa0804300c42e5861f004208bc0a881ef2c6e1f143e18163032220044488f77299a0b8438782a306e507c600485cb00d23e2c02582590c3e07c40b181911eee475c170870f0f8a1f0c400889106e65334151815083e300241e3859d229e172c0348f8b0086096430f81f109a24bb4117804b006207bcb1b87bf0106006404787d10f1a3d0c12b918504e2085479c41f18096172c12c92031f4215a40d2c6a109a60fb43df811d8062032611781ee80d3010c08e400984b2103420390ef0816430c0218ec70b96002488087511e6207dc4c891d705c21c3c3e288950eb618ac87d400984b2102c20690c324ee09642069101092a09642068fa50816430c20390ef0992002409c8f3101aa08a460189f10c46013ca3d8438801309642068fa505ca00d420390ef0b96002406a82eb03e21f1c3d2800502c6300a004c259081a3cc4004822f0b960b9401a871b03e10026172803504b2103420590c3080e43bc3878709114e1f1c3d280dd0ec2002c00480df01c240ec237800502c6187479888a70f8e1e743df87d1213600d47628ec904ce402c8e9807504ea0cec11787fb00d203240d2446f82723cc406a822908dd1d868b1810d1e62058c30e446f80ee34ca1f6c78d108e0f541f6846e835b0cbc8dc411d898606b40c68d3702391d6e24d8fc68d731b5c45342598d72436412c90af082a438432a8f93215e2d3487244ef8216409212cc6b921b209647c992770982437426190e121ca13bc790875181aa069e0d392f489df3a5401881f7211a48f49bd849e84b349dc12c84ef21c2439424a870d05ca229c38dc7c5112a164a277c163097a064487290dd09de423212cc6b921b2096430e8f2084b3439417285cb24ee125409c8259018a08bc81280090f45096609c90e505ca010c0548083011e229c8f690030f7e1f1c86e86210fa21e9412c9163065e03848dc902a8d73268435c92768dfb1ef423a46e7897a49da36bc7c5112a0b9449546b9880e268420990e121ca12f486e86a109863e4c24a86ad85ca00d49bf4673835a389232ac1ad1199069e0d681a68c9b17249e246118b8637b21c9c3931d4d11f620887688027004c23e434b8eb60d2a1e9c1ad07a5182e0d68792820f0e6408343038ef60c0a2fec78511f916a60e589ac88f7084c2d481e50b3a459410641bb837611ea190c32123f916ae642824e8a9b01042fe44fd97ba093a148c399052113e62e48ac686a30e4c1a844a783b22512226c1e70c1510b62e786b8850b4f44142434b8d5a0d2a176c1ad1a7d0b064dd873284c71b5c6d24169889a110467340af820e098c65482b705da29ec00a8cad17b602945849535038a05243398c27057605a43d68833015e3b3c651426385da0adc1318107002a54d473580a5184e0aec53d8b09038a028c00a8cad195e13e43b5863d1c2631f4929823504d64ffc7bc42b784c60bb40838a7b002a54ec15b8caf05821bdc2758ca50aa221b21c3c2bb184d0b061768015020e029461382bb161232a40a4953b195a1dc4a9a95b323050ade17680a5020e309c1768a7b002a54ec15b8b0884c70bb4052835905da041c53d8015195a2c240e28263195e0dec6138c7d028e0e1c97f87ad235e216c4389535094e54ec16085570a9a32940408ca9085a53aa1c3c10716120bb400a8263195e0e1ca9e953a870f147c160c62705d9098e0838b092b0a041c65082ed002a041c656876b14f62c241ac863d184e0aec131894b0e3632a465282b12a760adead98332856307842a5960e84c722cc3d9816e820f0bb400a810704c6549c6678777129a0ac432a864d24b225041c386e285630bb400a810704c6549c2ad95392a6a333ca9b854103c21ddc3b08dcb01020b041818cfd02920ac415b87ad0e6e216c27e842d88d649dc7d143038dee45f2160c77305320adc0a48cb517d90ade0e78367063e33ec8f3426385da0054052953904c614eca9a426385da00543b087751b95041e1768015020e54ec216876f0ec254d429c8dcb24aa11245208750820f16ac17680150dce00f4a9a95df0c2e18443c081e1048e0bb400a87611b960c7c216894d2bbe0294051809d22d209b41338385020e1bf4381814302ea0b0486f8e050c7a2c82083c1f5020e098c18182b7287e00aa2d5c2ed002a1b9c01e95df0c2e005c05291411c3616aa373c2ed002a577c37381e1129203546df476194b60a6454846e785da0054aef824f00e609243c086e712f63aa234dc69b001a1a62176c2ed135e008c3bf89950ec11d8e18889f28ec326bc17686190dbd1d4e332845e888b30fc61b8443088a2a523a2cb5d177e0a4c4f246b78082062c52846918a8a))) (q (q (ReplayFast.packedGroup 6 0x1bcc1f142cd845e3baa15ac697221d0a7625784b100f1044e10b8112844f176c09e8a0c8227044c1509588844b085c0128efc8433081c723419388fa436c20490f08107461c9c891b2803300647bb8083053900660c98f790cf617fc00c91751dce1d7c2c740198bfe020c7b581931ef24de4962859f00f208647b68019097a3dcc2cd84d30b0a335200cc07901063dac03781931ef23dd4399870d003210347b787e1233653d49a189970e6108660418f6b00de08a2041c2191eee064c7bc80831ee208c442e408384323ddc04182b51dce064c7bc867b046213ec13c8f6d0f8617ec11388910c9a3dba10cc083056a106477340839e6e064c7bc80831eee19ec2ef82191eda235416687bf0f823dbc3e8912d0f2242b431d8f4127363dc2110c7d1225a42b210cc1931ef219ec112804d05f618441398881110a3d043c688911106193420b82d281073cdc15a8ee7044209144938f6d0bd201340c98f790b9200e410c87490d3e56a420b82730816020a169d1391edd088679b82b51dce3d5c11088d50f7e44b41699651015d0b4e79b827125ce39c4a3c8f6c856b08bc08481931ef256a45c292d9082a102c2088f73092a3dd47b780c31ee101be0378f6b03263de415a8ee701aa00947b8821710b90ad60c9826f00de3dac7bc85c9018a34641178f712a9a3db49cd8f6f081656a2037c06f24763dda037c109002a064c7bc812500de0ad47b8867905a63b9c04e80cf004a034c48080f11c423132169c2b51ee201bc0c98f79047a13c4018859506450ad603780c503263de406a8ee7141645b47b687c30f7622444018f6e80df042400a81931ef201bc7b784071ee20354773867b047a0cfa037c0c500de1eec06a8f6d14163b9a037c09d014601bc74e83fc80df064c7bc8f71082602dc15a80b703263de47b88679014a17fc00a82d31dce465c28e823d00de2e1c52a8acb176605bc8d78807027e203a037c1091dce005c0378f5685a7009411f86e4856b04240c9809d024a0ad4773802501a624040788a78856b0e3479b429da4763daa0c9d3ab03260a7400a80611eae10cc1a1429da7563dac0c985db03262834650829d2b51064e15a8ee72bb63dac1698f750812103c7b78f71007609ac04893a728e203540c995870d2611a494d80ae85f752ec30842d385a6042415a8ee7007a124a169c109056a3b9c7bb82d30d02032c7b842d39eee0ad477395db1ed608c46888278856b4eac15a42c7845e4b6215acf6b045e4aec96c4275808a4ffa12cc0b504b60a1c051891a8457096c1458287040a1d5c4b5835482af096c0ab422384b60d3c0d9835c843b560cac341f192d2062484941db8ea611a20d6c1db065906961ee8a8b146a0414523415d806208743694151892a164a085c5cf05ca0082084c3910211004e009891681c746040714109872e02ba071c77710922dbc36f40e1946e2aec03389b0817f1c3c05f40df8456302205fc331017d037602585e904464e1a049c187012214049ca80c3012616bc2f040bf86e20ad2046c0e30fa9022e006810881073dbc89c8f4080eb15dc0df8d050e0901b60a3952c80331a0c66e40098b96213c3e481f2800b000c0168259081600640208f850012432400290810b9607cc38781a4800b000c01685cb04b2102c00c80411f0a00240f987c70f4a432401d8f1b1cd23994206835904ce3e4480091d304ea12cc8b18139000a037406f84ef038e02fa004c2e52191000e12c840b0032432412c840b0032101c004806d1f0a0b940858f1b0966000c0b181912102475c3e387a502a1000e12c840b00120064203806d1f0a042c2598f1b05ca172c45387c70f4a000c0628f91027213ba001c259081600640368f850012101c85b810b09663e1478d815d114e1efc3e880a90106023c8008075065e474c045808d0f8622443e387a5103a0b9400185cb0c3e18e4265813901ba458c00280df01c2408c2aa938d035a07c40e081c3058e0fcc27a85631bb609ba163c417254211943fd8675268218fa0f8c2fb0dc906b62658bdf0b061e540d68a5082bb229c3df87d10152020c047900100ea0cbc3e188910f8e1e9440e82e50006172c0ae858314a21b5c8b190bf01c2408c247938d035b135c976415d8c3e159c2b0870709ea18fcb2983f282173e1425990b701aa3e1435686a10d4642fc811810b2822561c8008083114e1efc3e881ad00e9042e07c90b701aa008c001817b030e1d0404f802a80db09642058407003242dc0018009031a34dc4ce85cb0006063469b9385097e42fc35084951e3600c47c881ef0f8a22548a381f72101006612c84070012006487b85cb24ee130c25e8f990d7243aa010c0351ada4dc403687c6803300242e580191a8e49dc00884bd004243fa034cd37220900860108f350272038c24e810b20f201a48a0410b85b608cc9b840698b42038c07e80211e6a01a406280d701a2331c9b893d728720fa47f440698b42038c23580fd00423b640218cc726e24654a1c90a303222f7c05482c3058a022c0ae850506f6160c2b140219db2032a00cc0090042006496284bd00d2035475c849280330084004801900d212cc2e5810b11f607c2085c2e50966229c3e387a50272042c11782d283e33cbc78184bd0a2d06963e288950966164a0a8c1390009006601082e5008600242e5914124ee) (ReplayFast.packedGroup 6 0xe040a0811f14e606de08f816b00ea007cb0a830713ea319c63c877301fe36ac2ba851f0c4e31dc274835d18e9059e00a82f282830abc1b0814702d6007c0a081b700f60bcc0e280ff02420c5447f816705ea1ce41ce8ca082cf0d840a387f10f66059a179c2af06c2051c03a8a7d153e07241889563101220143f787f5066e0cec128873f28ea07d4179414182120abc1748361028e05ac03a830f028229f40e483890cce2a7c7dc95630c82201449087f51a8a51d21c4c109003e05ac03a96131f7219044908f4882830abc174836102d603fc0909181021201d400f8cf9038a0c3c0a38de10c82018c490814128ea1ea4128953081c7038c00f438186c2051c197816b070a32e408f8c7b06220abc55080ff0242006447f92ef2a1a0f5c00a8df5018e288a08fc01f00ea0ca410186cf023e49e4191807a82d7007c99a801f065605ac03d422b816a23741154323816a23749688203124a09747a489011e25071e052807b9bc24d6c6f08d3100ea4acc1d481c700f62a7c5508a7714ce28f49988a9c80f7378469880752566071c1d4832316562ca4227807a8647378469880752566071c1d4801f25b60c8c63c8c1718c231dc9988c7a8647378469880752566071c4c583a9003e4b6c09083231896324407f8315055e031c6f792ef1b110c8e6f08d3100ea4acc0e3943d1bc234c403a92b3075201ea183cc67054631e2113c6170a49072e5958c3b136904f609e8d0a837b0d9c1ad8b2b2556324a09ec3fb1439022e501892c80cf14f41c4401f97160c1c506813d060e06f40338a2317420a8400f8d1e80cf072c00fc30700ea199c03386130c1a2374045801f242a4b9c12f844d2246395437d91268117199c045917883970c1c0de8075044e4acc5dc81c705422cac6268c932c42072a183c109037a019c03a80c5002a02d401e832323561e0c5f081df19ae48ec18786db0c4a0e9c8a183590a1207dc48885770cb24acc0528267213e0a1c44c81f522460c6c0a18307189e06540da8f4c860f00546358cd5060e1dac66d4307860e4cdc37787f115fe29dc60e87b3038a03fc0b34323802a2d22160c67117b106f61918ca100ce06f400a8323121a01d41c08b9f0ee60e5c46d8b750582147c5608ff11cb215d2160c067037a01d41cb8f490be249243bb826705810e5e0de801507022e7c3b98067064624345608ff116be3964a86836710161eccae68c1928490e060de801515b10c8ea1681bd86460e040de432380ce01d446e85e30cce184c30689431caa395c12f8e6e837b019c03a8323037a19bcae58a2c837b0dfc46781bd0a590c8e08488dd0cce0c8a0ded3a12c45019e03381bd014a06f40128b8b28f601d405a92632492099c58380e71b3506f60de8ba1044e01d41b9c33f0b61089e4e180750bc62e7c5dc92b3149a2b045ba8b5f26622e741d48327260a2dac28f957c837b01d40de85e317724acc0e382a11a3e2a7c5958c93189a07340e5c1cb0a3e14f49828d1a83972a7c07f956d25f6072c63c41c7944626a44da89fd13ce588407f81c72ada4bec4fa81cb855a57a20e3c51f0a7a4c1450f41bd80ea089c2d84067a8f6019c3bc86530d29019e084947b00ea1ddc0e385e30702009446d837f2c3234c4467830f167e019c4e18a4d15822dd45ce8b5f1cb22dac2b5950480cf072c1508b2b19262a7c6268c7900ce0d840de41cb93fa279c4da89f506c20abc37841c780ea4924128877711b650b40528ff101ce072c0e38b9f149a2b045ba8773038a051c1ce88050fea0cf419b86eb12322dac1578b5e838f00940e341cb804a50b45c081c79e1a50b43bb893a82d719d44c0816a80eb071c03a8015141a2e2c1498be8838f01d433a8981015e05ae195834280eb02bc03a816b14422a345cf81cb1a3e2cb4a7d8d1b038e2ee459541c7838e14f4992828f06562a7c0d4837501fe324c97d957d055a095463c41cb82d601d45108a8d173e153c057416b80ea02bc0b589d505422d440e5854f17f9072e0b5807513aa0a845a880af165a072c5dc8ad28397072c5ea8375051d072e99894fb17f105ae03a80af05360a544e18373136a0e5c1ac837506fe27f45968a2306561dac0a386ef0752287c0e587af0a7a19fc0b580ff13510e5e03a829b052a270c14780ae86e72ee40574075815e4cd41f080af07220e5ca16807506e60fa420983ed173a14f45838cd706ea2dacabe8b7487db0a541f6441397f214f45838cd706ea2f34abe8bd487db346c29e8b0719ae0dd463c957d19250fa61f48bfc86e72f1c1c88b5e80eb0e446f18109072202bcb088373004a14743c492f9285a0fb45a88cd7056222a403a822487db04241c8839701fe02bcb088373004a14743c492f9038a50b41f48cd7056222a4982851f00ea08945ba956d16d501d608486db148601d21f4cd1f052a2e821c8d335015d0dce1b980af266a370c1c843e1814a0e462508ac086e702bc1b98391160d0e5e54f8a5d052a29321c8c163015e0dd41c6839117ea342c14a933517350e4604080af03be01e49928be119ae0c3c6f186b30dfe347c14a8bfc871b058c1c68a970a2a299a1c6c0ff020231121b9d42d015d0dc6332935c86bb1ddc1a7c1090d9a582c371803d002d0d0e30c8c20867f0054328864b0efe00340118eae8663199434d4323a17a34c2169cb570dee)) (q (ReplayFast.packedGroup 6 0x2d42bc8511070915e601e8081002a01bc06a90a1155915de01e80b527e21b244898955258a1762288d49324c50af65f581f102de0e6405584ad016a185c48986c90482081448b934b0102005415e822b0ff231542bb8a6883e32fac0b7839903e20714194857283e300f46a941c5816a3d240f8828682df32943c1960302de32943c181df234a0e9c5e7816f15aa05bc5e18a8b01fe0714652942d06ea30145eb869117e905be65281df1516005405a93350f062f848d28511004a0e9c1878359256650b45dc826d04ce143490a947508f607d4891805b02de1c941ee8add0aee03fc59b8b25160218f4157822f1e0915de5748c57183e43b441b8c4482df117c038960f0a3e2c640b787b10fde31b499b8ce8803b0d8400e4481816a58b40598f49288a096c24095ae859f15dc03c82cf000d15de168899a8aeb30e44718194821303fc00c40c38212030a065c109019515ce084864081270424049456982121ada212c10908490d4e0848352895b042425644938212124a0c0c1090301061608481848ac304243f5455b82122dea2a6c1091099005e084801683ef04240fb452d821217ca282c1090a09145e0848afa869304241a4451582123cea286c109225d141e084865e89ef04248b744f1821215320bbc10902ed135e084906c89a704243c544bf8212204a258c109209d129e084904c894304246dd449d82123092247c10917fd12060848c0088fb04245de44738212406a078c10901e111be08484a688d7042470f446582122912226c1090c59104e0848d4287f7042485e43ed82121c7a1f4c1091c690f86084850687af042470c439782123a1a1c6c1091ca10e260848d9487030424334435d821215ca1a7c10909ed039608480e486730424598433782122c9a183c10911e90bde0848a3085eb042448f42f382124b72173c10912210a26084882284c704243b3421982121d020e5c1090d7d071e084869c838304242dc41bd821215e20b5c1090aed059e08481c082830b7403c413d86c20062087cbc50af903ae6c1860281cf195c5ec4069821201a200fc01f02d63282071c3832bfd01ee2e28b3a80eb0de412d826e803f01ec052801f01ce0c3c071807b02d601d47dc914b039e4c6482d855b255603ac1ad81bd054627f2075d563101e346a00fc0e7061e038c00f816b00ea0054b0a838904c603ac0e788b919b903ae4d4850d1541039e03d801f00ea0d0c0e340e3803e01d407182f300f605ac0528fb881c7038c40487e900f6039c0758307014a05ac09e914b06d2040c359814105cd03ae03d801f00ea4d14075810f19f2117c1359214828301ec03a82ad055e0a2408fc379044503ae03d80a50281039e0718cdd100a1fd403d816b00ea156c1c192ab0dc21ddc60895ff01ce32446258a531a29039e07384eb1a0d039e40287f509d626346479191188901ee03d80e3823e31aa03dc07b002a05ac07183d7003e01d40738a3d14fa299c188950d02ce202453b87ef04b64994a3a874f03ea4cdc1a78a9881cf05ac650810902420ba4073807b002a05ac07183d700ea007c0e78319073a202440287ab0fde1fd410c80eb04a2072c1c282f5174e018c320906485eb307493f8c4e83e3005433894731e2600f412440eb863201ec00a816b01c60f5c0e780e7073a20243f7807528ea007c102821911ba028c04e891701d601d490a92490cd6469c18c801507ae073c1ce88090fde51d40fa93370eae02d446e81cb070a0bd40f080d709023a4c0f8896902e2110a17ac1090b72070400c890301fe311a075c31900f600540b580e307ae073c073839d10121fbc03a947503ea4cdc00f821901d60e1400c81cb01fe3ecc1c6421991ba096c93294750eae07d4102955b055a25ac1ab40e780f605ac00f807506b208ac07341b7828e202440287ef0fea422c17b40e3836e0ba40b58075003e01ec1c080e70e0e00540e580e3189a299c61487ff0ee621fc1ce88090fde08640fa933706ba311a10cc16b18520ba4533887f0ffe00546268773073a20143fa8075003e0e0460e94751e920944135874f0eae497c6248b5711ae147c1c6857483970ba4073801500ea28f45958b0b15fe2b940e7887f0242558c1578809100a1fbc3fa955b05ea07d439f833928e906de08f8075003e01ec1c08c6115ea29cc0db8c1680f705ac18381cb00f61c1c071914a80f701ecafd821885130cdc4fe407b860e01d403d801f04820e5c0b5914b05120e145ef9483057e499c710428980ea096c144875704310e5e183807b0652007a1a1c8dd06850e260848cf90ca223744ca86670efe15dc12d8e47040e46fa183c075003e0bce19f8cf88433042400f807511ba0504333877f132a15da0a0c16b1bc1038e084814102d6007c03a88dd05e6038c0c48c9504b60c1c82d86670efe33e44ca91bf0aee194410c430780ea096c0b58cb90622072400a926528ea347c1eb8aa10eae07d4ab180ff10121fbcaad82ad06ae050ca9640e3823e05ac00f80750eee5854071830707030dec1154307821201d405a80e718fe324c53b81c90622558c09088090f561fbc5d386c300c6190437140e380ea007cb0a816b00f6038c1838c7f066f0a8c649430786f61be47c08dc681c701d400f961500f627f41bd80e285e7047c0b5801f00ea318463d837b2c2a08ac18389f48283) (q (ReplayFast.packedGroup 6 0x8dc008849b2b9e1c5a004c2370022002446382970e2e36e442787c924ee130c45388c8852f08dc00486e7118d002611b8011021e1fcc00f80090e2e102c3e58501272a16bc89b8b4d1191002601c856d1b721bf400488c905a20b8445a9173071508de008810f0fe6230414b8237118e10541df8867102e0ef211bc8c1052e043c3f9801100860ce446483c90e1a15b48a0859d0b3e175446182e506a2103437e87cb0e2e466c23c8293046e1b1c9c988c486a31c341df88691142164a19cc8c1052e043c3f980110e1a0ce426087170d4236e4423889b231a48ec46143398e1a0f1c2ea88c3046e4b1446242378ade15ac11b84ed10aa214c443889d103d0cc60a288a6862f15c42b789f8852f12ac00842938ade15ac447939683f300440cfc4af033d07ce6ee84511c9d067e2b7856b033d00862e0823705ca04e401041eb8936396a0d1c4af0f4d067e8dd94608333173c36b41658f8e21a42a441458f9221aa087c26d021e09ac0cf856f0ad605149d5806102ca21f4463889f140a1c2c11687bf103a11443e5862927ba4e9c90a819913b60a3c4e34199a756018413691e31cd622f42da957682cb4eac030826d08d2118c8f1921519be27620a2c10f04d615ac0a280d502ca12b40cc826d2756117c0309215086629220ccc14501aa0594256801f014a09b4087826b0ae215b40cc873d08b24eac0308f0d17462b0c9298e6b16ee384c5d24165828a09b4087826b0ae215b42b5923b00c210cc0b281a3197634b414f82091745068e2b5826b021e05140b2826d08be39ac1048d3882cb09b491d80610866035490a851d041229220a2c0a504da09ac008856b10fa0e2c1708145118600f42e988c5045e00c40f587bf103a11443e5862927ba4e9c707851d24a6261a0a2c01104da0e2c170826b10fa0294087856b046223643df87c70f8a20744238869112a11443e58629274e494c0a2925900c210cc4c3858b061505162b6856b092a36e438b939508fe2304388854903f2059445a93e91191043e135810f028a117c90a93ab003e1a3c3468687002a066439e856f0ad609b4328864b0ca6068c92981f31456326c69d8c071c260a5c59c8455198907ce00a802307d235441a986fb0bf602bc55c8015253211540d481ab17be499c27183e10871068e00a856d0ad628bc6058297052633241478bb0828b043c34685710ada15bc22b81450346349a0a2c65304da043c22b801f0d1e09ac2b881990e7a15bc929958f028a2cbc64b8e131a55051634681a2821f043c3c293ab118e09ac43e801104da0e2c01c88a50f7e207422887cb06624f72087d3ab118e09ac43e8675002215ac136838b00720b8445287bf103a11443e593dd0cca4854006927d021d00460088edf04d637ac38a80111dbe4eac73981451af21744117835104f23a143df86c1103a114475041458e2a004476f8145062e3b6c0f98ea12bb639cc01c826b1bd611444308830862f00f4346846919c20914a5e934883e705140088edf0d821c520a2ce8500223b7c38a95db1ce615c42b781451db6174c34686091ba601342f483db062e209a0a2ce8500223b7caed8e73272e20843c6882d102205140f98ea108a209ac6f541f380223b7caed8e73092a004476f87150952126476084251da5014e2b8856f2c75004638a80531ce607cc3df881d05be3a8400885cb045e0d447428423003e46dc20a8ed30a022e1476042df8816210a0f9c0110062172c0644053802200c42e5923b1db608dc6c0871524763b6c2b8856d0ade1e3440e88471a923a143dd8ea124ee187c42183f3092a10340058ed308e212f476040119af21c540298e73258a1d4400881f31c8a0b7c75083391da6103400f433981961c5216fc71501aa0ce424241f3806a12542e5856d0ad60b7c0f987bf0f8e211c43496411d8212f4769871302ca1522029c03b0e2a035401183bb00a63a840488485003e105476988e11c22024c72280791d82296425287bf108e5902029c03b0e2a03542b8856d0ade187c20583ef106220ac3e487d904f2085cb0294ef1d0a011c02983db0bd2374a1a8c0390ae215bc117804b03de504c1ea434b8cf613ea19cc71524763b6c3dd8e85031601e433d823118b109563aa834b0611085638684ab03f1082601e801527560184123826d013a0294051843312a2082413585810be204942e98eef249213dc10a938b00b60954963855d0b361e041a8830a84ab10cc1cb8e15056d082600a85f1024a01842e9838f1212082436785bb04aa00ac19c89cd1d6a1e040a6459b8b3616c65f08d7c8b3710cc135803d018a3c2482e90430ba25534822858f816602ba2bec00521e915e64ff89f71452289c29e956c8aef03fc5bc950516d914460df86c91da90fd60728da287bb04a448b416f853e2c12037c51f0c4d01a60b7806f00d107c655583f5166501be00a829f19dd01a60f8816f002a2d4c5d58a4f0ee60294562857717522e6c0348bad0a8a05c45b04069804a473c05280690a222b1400a8bab0ee6293c1ee8b6100de0c7ca96837b028e2de22bbcb9b014a14445628a4f039e00545d58773089214ecb198879101a0e7418f8b608a232b141b38b6083e32fac0b7839903e2029415ec3590456241a0f8c0a517d607c410380b502de0e6405582bd007a24842bb851104d6524c1454511807a) (ReplayFast.packedGroup 6 0x4620c2c18504dd04669498349023105f600a805f00fe1a2491d800f0efe064492d962328ae05f40c3419180ae4d0c9d041878d12183400a80230c261dfc367891925da1b8c37d84b105f23e8c2ba4185870a4f24914405f8d12184c306800f0efe0054011845f1572061c02f81850d9205ac4a74187801e1a2422f81fb1572184c306877f002a008c71b86db030a10e40dc8fce82d7017c2268631084e483c367828b1a39017e21c910719c9014e26282f707c500de10783211fd50086218801e801f005400794c1006e0054007860d004605fc0b98021069e10ac0de8988806f1dfc00a800f0dbe008c365819f00424e82007c33f0b5a003c00a8037268a115c6ab4037867e16b4007877f002a008c0ed845f07724d7421586132476192401b83fb0396133c26586fb1392014a01bc77f1c6e3b5402f87550825003e007801b067e00dcaf6935c806f0cfc2d6801517be006c22a877f2bda067c1f386951daa04a41968037030e09ba007d277067e1dfc00a8023001e064430c860d0c261a246d18877033e05ac2fe84d7038e1bec19b855f104a15d20c8c77f001e57b402cc33f0d29003e00a877f067e017402c805500be4e8422a84a1001e38dc914877f002a076c9ae832d0572274c0c8400980122b120cfc7550d9a14b20c9c3351271064636780150046149c3068619294e1b441f3801b09ad061e00a80230c1a184c3bf89190df61b3c0e386190c660d2449c82f7228a1b448c38b42809f013c21c404b87ca5484096804a830b05ac37d847c82f72efc6218c37106a30f20bcc271015d0596796870d1e55058e027846482830b6c0a0414583261f5a087d215015d02ae13880ab123900260048576821b00243db40c78012031a07ec43b056903e651f8412817f0e0c48686e11ea1024e83a82d12021023629b8d01163e150c67640538942158a025c4a1274100de0bc8184805f17bc6b084d48043017400d804102e605fc24e40118062275a005c1b900e1002600580432c86002c02183c90016008425e802f006e002408780110526012c0298dad1b6a366407c87bb1b3d014e008879b10b21f248fb404b8016008425e802f052600dc029804b1b31014e0058021097a002408780110f76014c6b78d6701f235d2029c00b068e0022025c009021e00442b6856b1ac639f474180d50e1a03e40258e76805f00dc004800b2476043c008856d0ad63b5c6d88ec90e1a03e474b87bb1d0200bc6b980d5009712140b18165114d00be2b7856b027239340294021806e002c91d80110ada012c0108db11d7600bc09c82e50119008601b80110f3621444238db9004236a2025c0370992002402580cb1ad5012e00480111b72211c44d80cb00221a8401b800b247635cc6a582e51da100de01b800b0022580424a84f2806f002c01b878d0f3e002400587512476043c008856f1ad63af475d93811cf61eec6a396011d1a3adc24a80f8806f002c004875124761efc01b8d6b22da3aea01bc79f0017004400581a3012600dc0878011009600cc05f817b01fa051474d84090219051608780110ada15ac4b681630316390438882e10a920514385417b8016012c0498033006e02fc08780111d9a08dc748896d031638ec1708252821b00442e683c5102e219c408881d021e15b42b580fd0a8e3a6c38884511c82099c6f340bf8016012c049803300220a5c08780111b5a03f46da404b806e002c08780110ada15ac7368e610e1a03e4727804b0f7e218c2a4816312da229c6c9404b8022043c736800b1cc203e4727870d006e15b42b580bf0a92058c4b68d93009635dc45140bf8022043c736800b1cc203e47278093006e21ac43487c91142012c4b6818b28dd012e008878d0012043c736800b1cc203e4727870d012615c42b6856b1b26012c7248423099e348c69083031a49012e2b8856f00960f6c2cb82e522b1024e01b80230016043c008856d0ad6067c7368e611abe1c3404980f91c9e12140b180bf0a920cc46c940f9881a0a9a05fc56d0ad6058c0b9817f0a920864431881d108e03e46dc88151cb5024e0cf800b02f500de00580bf006e00240878092817f02fc004810d1b26035c0688041014a07020bdc7a7002103f62e680fc821b004425780110ade15ac8dd941881270354049801e81fb105443283be817f03f4005856b0cc6133c7918cec812735bc20a8d74806f002406a8d5e80170024008856d0ade15ac01b8093017e364c259800b01aa357c09c810d15562acc23c8aae821b15c42b68459154a152c551400b8016004401b80bf1b2612cc2b7856b114e1efc3e3881d10ae03e4ac3883f1abd03e6048808f03e502feae78093806e024c6c986550011024e008803703d6396c6dc88471136043c73685c712560b94008400b806e00440878e6d0b8e15b40c681911b2638ac259870f05c6002c72d83b708e9002e01b8011032238ac0c68d93021e39b417181630966002c6ee80bf1bf6029c04f80a5024a05ec0c38009012603e4727802b08a2015c072882b1b8a39243ec831680170b8c38785710ada00d491e8d130f7e1f1c3e28e5b103a1e9444a8bc1021a451c727800b0b3107e600a806904e234d201bc2df001219540fc8033006e352a16fc0cb00110a5e25d856f0ad6455ca0c423785be20a445b419f802200e40cf40098022002425988c90012))))) (q (q (q (ReplayFast.packedGroup 6 0x16749c941d985ba1caa0e3c127122d010e02180a92756560a0a0c49721d2126c879412da30e091a087c373001a003c8bc40eb84621714075410594da18f453740cb89be136c0968da28187030c0e340c981864eac7ac40c381863d9c0828ee5045e2d9c96c40c381923b9400f80c3058d03260a08f5f0196068c7ac8f6302823d7c0ec801f08123d7436093dd0c523d6c20b80c91eca37e41358d31021d03260828ee517c6170c6a488270f9203220eccf6303463d647b38415003d05060a081c79eb2068e91d86e4828305047b381051dca0eec0d141418cfe05047b38411003d05060a0826b1e7d05061dd81411ece041477281a3845e56a496c8403081e3d747b18629272a25da0a0c0390822188427c410582823d7c06a81048283576c7ac801f08063d74136803b04d64f7404884c7021d041629581411ebe00f49c48f59004a090c30c8105003e0ea420180af1eba058ea4193ac828300f42e9868d08d2118c30492e7075202ba082c4690daa3d7a061c49524ee12547ac8977096a102c2088f5d01863d7a02cc63d003d00de0828217004a05040828225006e085c0128783176e068c39a805906fe0dd48f58513079a0e7c1c08163006e085c0828225176e109c0d1805906fe1e0c39a837523d6144c01283cd073e0e04133847a80b300dc0d1866d020a089410b91230f0601648f183a723b606ac23484368347016410b8105044a00dc10789730f06068c8f191db08d1068e10b8105006e0894107817b84ce48520a0c3271e19016601b86650f060164082c1050282078c0bd8195801e11a20bdc14103c6041401b8217004a1e0c0bd85190daa3eea0bdc14103c6041401b8217004a1e0c193897302f505060828037042e00943c191a5028225cc2c6817ba3fa146436a8b7c8283003c3c191a1074e0dfc1ba9339234a041401b84690b1205040e586710225050610b81bf1a0a0094382854b0a162cd4040855b0329041601b8217004a1e0c00a80b719ae2f840ef851d01b20e9c07c923b1a0a06fc0e581f70a1247f477a829d26720dd41bf87050a060eac77d40b193c226c44f587fd13dd00de0e380b1006e003c34b40378f0604141d281c7016247941d4817b06ea184c00a80230b5a085c0128ef123fa496c3678a89006e1a247dd8445045e0504787417b820a02c43c191a10356488400a802304be3fca082c0b1038e1e0c10b8327020a41fc0078698820b071c0588783002a085c012800f0b1a24ba058c1c7042e00943c1933903460c9c0828d0502f62a24217962324ce077c020893f01a202c400f882f1ded05ee0d18105042e06fc193802502f606548fe87590be2588c1e0831b0fca006c1d881f30aea141c0ed81d903f60b047a741f3804a1e0c0f98b06832b08bc711417b8346041410b81bf064e1e0c99c802502f61c941068c41032a04e4548420d858648ec4e641fb804a1e0c0f191e303e64cf20bdc1a3020a085c19387832672009414a817b160e07cc52d8ad101fe2efa0f9d1ab01f2099c2848e7482f7068c0828217004a07642c6910f16fa1d643f28f4f03b504160f981fb044a068c19387832672085c58381df06ea0834853848f08be0ac40828069052a33ba082c217004a08dc0bd8105147508de11882cc841b0e34284820c83f708940d183270f064ce410b8a89041a07cc0ef80b5127d07ce0d18217004a0764a67910f03c64cf20ecc78303b2119c1cf933c83d723e468141db98820a844f241a3842e00943c1947f0752068c0ed41d9a3c60e9c0ef8466838f07640e38217004a1e0c7c0947f0752076e8878fba83b3071c10b860f0cce1a141128c0d064e58f20e3d12b08bd068ea3f83a908cd067e0118c20832343c438790f2813707640a781250135061e1359248820b04040828a6482f704040818ae282c725cc10640f98e9e1d7401e80f900a6117c2148671014a007c2f5817b013a028c21d801504f61d749918eef17961d3c15b91db064e28b41ac83750a6a1cc475594af0d8a3ec2029c03d002a014c0f084590e9e005405281632c5a061452184810b11061601e817d802e091a0bdc0150412572a0b1ceef01a2116405281e1007a005400b827b037e290c03f827102c605ae0de917682c7078408c806908e61e5208cc49508d63e8a07cc0170dc501fe038812d07b9014eaf280171ddd01464f893a100a2058a007c053002a117c007805f89264d0c601400f867e003c67c805308be593c30c801500be092c0c8951c80bf003c19f935c80a7003c19f8370801f1dfc007833f12e9003e007833f0efe0054011860d0c2648ec344805f00fe072c36d895d0df6129c07c845f1572449c21c9293035606e413780710ad2141c02993c917bd03e619f923b00fe450c00a80230c1a184c34481cb0df625741fd86db00be1254007843b0af64d1422b8bdf04fe530428384d7099e1344038851f1f8a03e43a281950066191207cc119186a05ec07c4119a41a191207ccae7159a2baca728ade80ff017c3448613067e1dfc00a80230a4a046422f862300fe0ea49d08e3724b6104c07c825f12ba31a208cc0150046184c306877f0a4a16bc344800f02d61aea02fc6890c26183419f877f002a008c02f807f02fa38dc0e586db07f6257437d8119033e061c0c2419f88aa1594982418784ce478c1964119867e1dfc1938185011e) (ReplayFast.packedGroup 6 0x85c00f8681080610144b78917037a03c408b823f1f023f4471985df0cb5045e00a8b2115221bd482b80c304da049c0808e27160e0daa064c0d5042e03248359053092a045c5b340c981aa08fc07e80af28ea0af41358267212d026604b80d5002a02648308f8121b5026604b80d3004a01cc067801500f602640f2823f20ce41443408fbf15222c8448b8101037a032204cc02500e6033c00a85ff042e092407e8681015e3e04138944521623f5c17d90ce812f0354067801500f6009431c8097013219e466d86f5082208fc07e80af28ea0af4133907a813301cc83090ab047e03f41a5801f015e511435740978c72034c06a802500e6033c00a807b0132007c33d86f5081625bc5488b21122e08fc13181bd01e23f348598f7f2042177c01a80ff075d01ee012807b012e300c00a80cf00e6035406991410b4a026433d8917037a03c47a78c408133101cada4097812e17fc04c4097812e005406a95532756076c73f90d483b717749d580d50b8a17fc01282170dca08fc07e821d1fbe02bc138851a812f4e84a52407b8bfe009410b80970132076cac393ab011e433c8339005047e010c7eb895f009a09cc7ca803500f5076e2ff821701aa4eac86d90cf20ce439c34085dd047e07ea04cd1410b3a51b411480d5168d025e04b82292282169401d83c903b6015406a85f70025025e31c85c50bfe009410b803b05ce079ca08808f01521a5c13395530ce600fc04b88d90f821e4417a809921990bd670a844285cf009410b8c03019e035404e91410b4a19cc173906120be2fbc06142e7847e03f414380ae85c727943b18a00821b043443c42df8c5e18cc0e542d9851a0bf40b342d79a06286c14d8bf2859f043c05742cd8eaa39e42698308858f1e0411342c3985a30ccacd8ae08583495c7c384b3219507660ec88f0857f4b9c05742b9807a1b92049c1d901250ad688f814c83af03f415a82bd03ad0ade6a69264856b03f4584801516420a7c55f42b18bea02320ebc0b516120c3c00a8b212b56558c40487ef120a075c13380a3013a02cc14594750eba07d41018af3266e4c8c58d41d7856208ac57e8015164256acab188050fea3e0458a826f04a2497c58e81d7164618f437785d729be0b4457141d7964256acab1880b10ea075c37b8b1f235a58cc28f886c856328ec1878319046e2bca0e0c6cf127906ee00a8061024d06e628f9342832b1bbc1578363067503f60ef80fd032a0cac0d7c43b002a143c05b95c4832b03f421d81df042e143c05b858d01cd03f66e180fd032a06bc99a8327160e0dd40dc8037285a42147fa41b9835e2c1c1ba9335037206546e18037064e4c1428f8b69221a2afa0d7c1af03721dac0ca8dc301fa50b400a9335004a2c1c1ac837515c6306c61f851d1df2380c1e782b1187106e6a169335006e2e620d7d42d002a340c0d78015188106be0ca8dc3002a0c9c583837519162c8466d94c318e1065607e942d002a2a445498a87151e478c98192f914ca0d6451d81af14ea1bbc67a88ad0fea013c1938a7081fb15eca16832717722c1c1ba80fd032a2a4c53a8a3b01e61eba0cacbb901fa2c1c1ba942d002a06546818b23191a1dc407f814719ba11248c1419583a22ee407e8b0706ea0d642bd942d002a06545908afd0dde2c548d685352aa906565838375266a065401b8b72832b14f42bd80152afa04643d740fda66a026e01b8b5c809f051c978403f81fa069c01f92c501fa130c027802500e6026c260819509ba06e40d481c0832b4b1407e84c3004a01cc04d803f024a06ec06780d30ce60e546ff40fd81fa576c962849527120ad406a8194856b013c21d821d9c2a16da07ed5db258a03f415a931b04390ad6aed92c5009e188c10e40fd809e4e24aed92c5092a03f422f81958032428484c9095128e00d4075859726fd013e9bc859f056e0ad43a880d513e2300c8a9804f07fe1a4c0ca42b7856e4de215ac2b522820ade2ea947a856b114c01f812526f2167c15a805503b600ac4818229016e09f406982f323350ad609288411c863562153c2c91b910a5e9fa8d6c852b006416d9578809f0154027427f842e0094a6741bb87a619ca0d8c0390b4504c60408a7f0185049e37287230e3a0b9c2e98729024a3bbc27b411998d631c42248c6e81e7139c54340e99202033c07840a785b20b5c03c405b80b6029c30c827e814f06c40988c3901d204c402d8647037206a40f280a7025e049c1e581bb023203cc28841bb80b6049c09881e5135603ce1018917137d029e32380e90186016cb118617014e450482a40a78352016cb1193250362191c07480c30be2079407989171dde10f405382948363016c0d885f10426049c18081e5122e496c09895e9021e278a0d8c6190262016c0d481b10be2079499281bb05ea071c4df41bba476185c074805b0c8e06e40d4820312261b242aa874b03750a4e087861a84ff043c92d40e981d2016c0f280410056262421741318526090c02d8647037206a40d885f104fe0c04078918905860afc28a81310d52096c90a94f684ff191c16780e904fd0a564d18a7f05461c92149c5f100b6084c18081270c8e09fe8899171059d02ae055828a846f53c4191420f8eee235a0fdc5c10c06536c0fd420d865602ba0fdc0c50556354c08341f38afa007a0f1d40f176a14fc5d441dba6f2)) (q (ReplayFast.packedGroup 6 0x6c120830f005a0dfc2ea85d30b3e243490a84190c26013c22f91a71696007c1178108809f174c181801b009e0904016837f00a2184c05982ff0baa168402b81cb16ae5204a42812919e1015e2848ff680a3006c02782ff005a0a0c1eb8613005a006c1bf85d50ba624340288081008204549c882d280a3090433184cf19e1013e016801b04820dfc196401b805a17542e9859f00ae013c30c801b0406099c00f9215234e392c37a805101f24922027c04f005a0dfc167404f80ae00b41bf85d30eee006c133804f0e423bbc48c8600809f48543bb805b284a2d5c9248601009e119c88782cd08ba278a02bd401005a0dfc30b920080a31c9c390805708c6485480e402d8c2e00b40a685d30e6609bc48694110b3e04f49e5828104e2560c6a685f103ca191c0d2821300a202a45ef80e10b06258c23440e19a9a0b6408b81610dee3612054c5d501ae245c13184731f4601a2028c0f1298100b62e9826f0b3e04f49e58d4d12b60144ac181690e6621242ea85a10be2243438381a1034a069ca16877d23c61f9c93380a9107a3f946cb8e21005a1bac24a899322ba007c084822f01c22e5c5b28b630e322e220d3c5d31a9a17542cf8d850dee241c047801e834b1e5c02b91e10ae506862cf813d0ba609bc9e5816910921754b1c801f034225cc8d392010de90686184831d00b505a609e9437029b174c424934a827b174c085c37b11cd006e2d085f10eee185c92d91fd244e006c16286f906f620f2084cf1f09c23c52047d19b02e5013e9099348801300240a6800919da2ee458c808f19de013c14d8bea809f04240278bb90102153c959810b034a2d8409e8b788213013c5dc808f19de2a2c040828f02d204241508b6082d30a845d6404f811e2ee41ba8081163233bc5458169009e0dfc64c404f99de1dc41ac8147009d05a6227928510e61eac0d386c5183e318c07f83150242373c061832b16f1023e0048a8b1772023c51389b702d228a404089a313d2068400c8e2f144a0dd42bc81a7864e53fa0b4c54f02d100265dc83a90012478a0d0c9b706da27a2004c32b001205a608589c480130c9c195830f1516042c5b083750011013e6ae8cd28053051c18f81c906ce048415788ff073a1cdc39c8029009d042e01b8cf08027004c0b4905321763dfc78b84b30466042a0b4c29d08ba094a0b2c1450dc9058e0b483f8828b0cfc7c0412d88960054af0410986da0422047c5a9133e26e203ec77716de5932030c1651e4d017e0d0812c80a3004c01e805e802700f46018061048a090c028803d017e16d40d3892326b609b4009406180c201460288025007a00ec12284b9007a454a028c0510c2e0092028c419007a01f4028826e80fb00ec01e808f00fa22f4a888dc0811f00f4047803b037a07ec00f9389048a07040f986ab028a058c24141f3807a124a030d38900c207ca0fdc03d0da907ce68285ed0b69003e72e8b97001e16320a2c145003d060672192f5030226720f4cead18462bbc4f6928918b9078e00a83b512ca03fc4b341b99baa37320c6c015150a2c4407f8c30824f1cb4093872e82ff31445748c5318ae1bb43b684fe82e73ff4230908f0806420a0b3c14f017e053c0b381b903c5059e0b38b990a722e520b3d345029f2afc0378545173101be28f8167157e1504037852317521bdc107826d10d901be0378abf0a822e3c55f851f0a5e2e4c01186f7041e21b40f4814f08fe1b2c4aa41678a762afa0a7c61507d9044690a8cbc817701dca60409f990607ca03bc0a500ee003c0c6934308d101de0c58125031a05cc0bf80410452053c1548077014a027c1968dd103f60aac0b3409f831605fc0c68229029e04940b9809f0432262204fc229056601de04f8619026601dc9df8a40813f0aa409980770082062c0bf818d0452053c9df812502e60cb404f890902ce02ec0734077855208a49df818b05ce0cb415c811116fa01dc2c842b98452062c09282b885cf0aa411484950316186491d80bf042e22ec05789591f0201d215cc09f09e10ace088824a80ef35fc03b8d548557027c48442a983162f42114c04126d6046c9c193bf029908763ed850c83f7181c45e41f398620d7c61141e98aae1314264923b1c1a1a0a027c361009d076e3808d8682a70db40a941bd807a11a20acc0fd17c104a624a848a822f1df41bb40fb875a190a078c0410ac103a629c955481ab1e24067c0fd28fd032621d80e710821b5204cc6e906563f5204bc5cf0b9643e2039c09d004a000c187803d23aa00ec039802b01a6033c1598003061e16c2048c03b0122121401e80cf00e60354069809923aa092401586730192364489c809705e604a425b40c997ee03244c7828a819303242d385af0a422b3c0ac40c980560ff441d884101f60bba04cc0d303d203a2001c0030122121401282b9047e4eb407e80ae812f099c5fd407b85560aa4138810680271fe44df40039806009401d807301aa025c6c685f700060f248a085a50025000e03d80d5007a00ec00f80f10742000c0f9409781aa00f403d80250076025c04c826b003e0324078d00d20b1032611f80fd28ea02ba04cc1f3003e000e00190e30806431a04bc0d52aa600f400a803b275607cc5ec923f0b1a1d3c00f80af00063d2411f907680f7300c012807b012e026406480d301aa01cc06780150bfe) (q (ReplayFast.packedGroup 6 0x7b417482d107ee099c7f640279c1a004487c93a50d2e19ec0c58035172d00469d2816504ce4e94803868b28ce00d487b85cf0dca00947948049006200440ff87bf011244b486c81fd0fc20ba40138572806b09240b0824a805f00bc19582be805b21143df400d8006003413f938916fa00b413f86dd042e1e7c32385f103ca17540a28045006a356c4d5403581da0be49ff8915035a0872016d06927123eea009cf2b01423c42006c00d042e000c1758fbb028a00dc1178ee91e5a0b9445384b30f8a066444a8f25021e3cb4678800f897a01842c9400d842e00941178217299e3eec5be8ee923fa3cb417482f9114e2ebc7804003801a004c4938f17001e09c400185ef0166060c12d82930b7a16842e990bb217200c4117811d0f7e1f1489688950d9a00b4b1683e52a423f34023805d03fa0ba47de9021042a23dc85a849502ee010a016c013001a249c78b80030bde003c149822f006a2e5c2e990b9005a25cc97383cb009e01644e54035821e003a009c0030026414c120800f001a17bc9739521051a02cc12d803b1f9a00d478b804904e2085c0a291c5023a1efc89681fd05d21f1444a90bb217200b4ad7938d2042085402590b48077003c001801320a6090400692e709a9004e0068003061e017c007804d242a097421a800d000600d478b830f007604f408e87bf108e134485d80132366036c02a80ed01de408485986a308ee13d47294055861e00ec007804d242a097400680132366036c00190bb05ba00d410b8f7f00ae010c3d14013801a000c007804d242a097c85d825d086a0c3c01a861900823dfc02b91ed2166517c3a38012809b0034187962d00770034001800f048e00d64699478801f003c026802d13ca003c187800d005a00d449394991c6e26f201ac0030c3241ba007c00f041a414a007c00d124e52648398fcd169e02bc1398fff04ce003a001cdd1001a00b4358803b04ce41f4001825b216e00346598fab006a085c85c85bf04e23c5c018811d29721f043c886050732085c2ca809f112500ee00680b3000500d60068927172e08f478b4003805a0154001907d006a01c48294035800641f402a802d006a2be47bf40358076000cac1802d00ee499a001c03b217200d4006806b061e000c11f84fc8007099c7ff90b70b7e085c7e6824b04421efca58800303163dfa035c055005a414c4df82db059204dc7bf4055801a00d42d5800d00aa00b44f8403b828a00d400682492752461c01d806a80e30b544df406b828a414c01689bf009b0b7485d403b851e0dd4a7f4035a16e003449394991e2e3f341128b971f560514829846d0062086a006c035001a00ec85b8dd11f563d8201dc035007600b40358113009901ae01d80af001a00d40168023115616343308665006e35540c98e5c801b01ac006806b028a00d401d802d117a34c469c406b828a414c01a803b005a42dc6e8823b009b55044e04035807600d404c80ae806b00d401d80ae806b00d41959052806b0c3c0358217007642a401a90b70bba0a3c1ba897f139e4f3c1539020806b0c3c035803b21520f647e685e9009a594409e83d91f9a0c3c1d4935b1a62085c0168375006a06047bf403585b600d40f4869f053609cc058406b842e01ac85c85cb1e2e00c40f787c70f3a1efc89680712152034c1338fff01ba3f3412093db20a5034e10b806b2172172c78b803103de1f1440080710c3200ec016907d04de560c069905321760b8438782df04ca0cbc1b78399137d034e2e5803103de1f1c3ce93db215101ae8548f17042e0514035905280e3042485b8f1721523eac643403b80e2085c13890a9005a034c82981330a5600ec721813d0486327c7e682671ce241f489687bf12ad04ce82982171e2e01ae01893eb00d5034e10b90a9028a42e42e580d31e2e04743df87c1225a1e44738954f1f9a090485b40d3828a42a40998921216e3eaca648fcc80e3009478b803100e2414c11690a901a642e42e593eb0239034e829826d04d641f41d18db280e300b4038810f1fed01c613890a9004a3c5c11781452172172c08e87bf225a39c47e687c10f22553c85b864700e20932016c15101a600b400b809d005a3c5c0a881e10352028c00a824f048e05a402f91b320a604fc00980ef19c505a6016824f1e2e082485c85cb018a06d48544151829a05420b0c30f000505468d4814f82b202ba0a6c0a500e500b670a801f014a009478b822f029e42d400a8b9702b200b47d5826d037637c483e402d805a04f62e790ba805b04f4829801f014a009478b822f029e42d400a8b972a0e056408e87c5112a145c85c863d240215643ac802d2176159c16e8150827b00540128f17045e2e5c00f80a5028a42e42e5863d023a1f1c3d290bb028a42e42e580c5085a4084ab78f7f008604e417284ee826f45cc810406b80d642ea094cb0f01fe30ba01ec025007a1b9400a947b124244941c8402b83ce00ac30582631f45045e59089b305462c22084c145049d026e12d870280870a7485d84b31efd003eb28800981fa0c9c19581090086026c8c48fa30996002433a8037001d026e0848e210656026a084cb070f0648b4a6040438f06476c5dc8042820b041454340f1aa3604040818aec81c332b42238a0081530ecc8db405ba2363caa02bcf17026e3dfa016c04f005a0dfc057404f80a2) (ReplayFast.packedGroup 6 0x445c1238ef11be100ee0c495ef1472158c4b4919b0afe392c43780a70736216c53f94e90585008609280d1014a035c0b5809d014600740ac802d0022001401e80170ae624241cb802103120c2c0af8563233626940f18259044500860518125013a056401e857312120e5c18780d1014a035c0b5801d005a0044002843b0032009c01d851f12d213340af80f7004100ee06880a501ae05ac00c80a3024a02740ac803d0ae624241cb8143002e0c3c0028a39003a00b4008843b002a00ec0c6803f119615fc43891af28422c54589863d20c6427201fc129150500ee06880a501ae05ac00c8159000a28e421d8015261e3ab4ab1880b0f6605b414f8ac8804f023401340318b5e167c0688031153600ec06880a501ae05ac00e8159005a09bc130830b03c6006201dc031007a05f2018c5a701a2029406b816b013a028c00e8159005a0044002826f1e3a097c31a830b0a42007c8318430804f00c49878a7e803b00741879401003a0564187877711da00142f2401d82b200b40088005007a10ec00e8027007602fc040803f06b2010c2b986cf0eee01145ab86f7060a4c3c00f8a7f094e2692022c15907ae19c4057403f817e00ec016800504d100ee01680e3005a042c01f801d02b210ec00a80451612328463e8cad120e0aec29d803a808b00fc0ac8c26807f009c022802d007e00541ac87330aa21ddc085807d11da46c4148403f805a056401e8015002e042c01f4045803a004421d930f0a3e14cc267404382624c3c28f8d28807f05bcafa403b8ee2161a00ec01d000a3362019c12b038d007600e80bf000a08e200ec0bf003a0bb4061401d805a007401e8159041e005c05f8005002a2924019837b056d00ce0ac8005002a29244c3803f00662a0c6408b0f1992051c29792ff0f5a1fd442d925f24e20944088403380762d0464e8ab71a7a486c3d687f510b6497c9388251242a34ba00ec0bf02b200b40088005007a005401980810062005c3bb88eb06f607e4160801d007f30bc01d8c5a803b001405f802d0eee23ac13380bf02b20014018803d0066005c016877711d60d641bd81f9010201e435a801d161e28e4640885f0f5a20cc00a8ccb0cee29242b98011087651d490a82f9197a00fc2058f4a807f106c1e892ed09c900760ac8005002a29241388707087600ec55a8b41193a1504036801d028e1cdc39d87ad0fea20cc19e82510c42485431f8d2f111a1f4412b88af010a107201dc773053e2b240378fca806b19c40aa40338102030c018c0f103e100be01983c2805b00bc104802c805f00b407c818702b20054ae5803d028a0f34ae3402d828a001401e843b014a09b4127897d160e14a401e8145049e0514504402b8ce24992013c00508bd006e07c94928023068c07e8145061e001491d803d002e51ecafd832d1b0a1b3c013822500220bf4052802b0c9e065c398801b179500ae8a295930562412a013c1a301fa00f400b832d000a117c05b8d55025e0f7c472846f000a068c07e803d002e00541878b4a8037001421d80150c7a019c67f401184623cca002c01b01aa0044578800480370044051809d014a005406a8277000a051406881e108b2014c36e8d05037e48ec2c481cb0db6006c03f802b072e142c1ae802704de07dc1eb88d08057005406a8011000a027405182771f81009e1a680950e0a3d240278da0803709ec68283f509aa58b44a980cb097e44941a2801a800b001400881e1002a009c28b960e804f007c008897d02ce00545cb80a501aa2dfc55f8a4b0ee605c45ae40058022035418e8011014a00142ff82ed018625f4a504005804e004406880d5002a007c052800500a648ec01580af24c64494924875904ce014418590468057005400880530146027406a82770f0203440f0802b1212095448c402b802203549004005803e001483b897b2401009e06a80af08b251c45584011807a005c008401b812a09ba008c03d049e0044104845900a600f46ec950b01a2078406a8027003609bc015939f015d00ae051809d279609c4045820508e600ac034401b8be202940f0838504ce32d43138721236e18dc00d8388804f03440f08011041217c422c8053007a028c04e92650a42057c8db81db2a160b1a008c03d048d00060008003001a00440a296010986009c01a8495098200b401893a50e661a5c01790f721f219ec681402f806200ec017809705c2260a01dc5c505c25772017d0f721de127c875402d828a00fc7889099212e3f0c84990910b8e1c34350803b005e047401690868077426478890950596037a01ac045105e051401395fb1b8e58042618035007e3c4484a815d1f8500d65cc80319af60642013c0272c02130c3a384c10061009e0088921002e02ea000c003001a009c00040318bf23552013c18b008a383400889990f3e009c018874702ea079421782751aca00d4afd8d5506561224057825b06ad00d63a382411aa900c6909882f2845009e02280110f3e009c0c58045085e020a013c1e501024f5408d8b59004e0a2415a85fb270646f41084027831e513a000c00d00064e9437280011fc21e7c7ec849b0f3e3f6435081451fbe4e947ee89991fb6500c33d8d1680234e9437240018022009c3cf8e0d0b8a01144cc8141000219ec8b986bd05a240ca000c5df0c0603ac440888b000244b43e48201270e)))) (q (q (ReplayFast.packedGroup 6 0x108420f844107e100e6151839922123fdc083825b007233cc01d83691a0500ee018837b0df24a0c093402f817e00ba01cc3991fee0a8c0e9810704b602cc6798c71007233f40af809b282e44248c482ad1a060c443b7839d10121fbc972858519ed00e61cc803b022e0524151803906f64424681853121be000a01cc4f5073200ec08b82a3020e4b3c673825b03a602e401e835503660a2ca248038807b096c37c8d030ede381a01dc2a3020e4b3c67383792b42516c05c8701080233f401cc01f08c6058ca714033943602fc4d94031817e00340a28011015e5674187802f822e00b601380028053107c210843f07e1009e00b801d001e04845408c64803b31f41518c8a802f27cc500802913f5004600680af002205141a14011801a33e4057400d801a0cac30c819e801b009c0088017001a53ecb238a1718de007458f8121062a003c6444027801a53ec61f4011801a4b6c19283a9002100769598010802f0034a7d8a8e801f03fc1b080c6801b005c532832b2ca24c940e19647001e15ec887800d0a9e0dd461b89e518362b8c96d8c43015a051c60a810d2509005e19596512c8e153c1ba80171522269c53a8a3b26622a4a00bc00d25b60cacb2883750a9e591c007857b221e119c00b8af316422c5c57e8b23062a19743b882af0dde4bac807845b1635005e00692db065659441ba854f001e15ec8878467002e31cc3d78c5e802f03fc1959647062a030cab781d8801f00344ef92cf001e53ec5dc854f142e30fc547823918de322458f8b0302420c54063400f801a485412892cf0af6005c00789a7092229d40ea8bb90a9e28ec9438a92802f15ec4c98bb90a9e2d52007c00d242a094497381f5259e277c00789f313f6048418a82af05e22ee42a787ed1366286c3fb927e801f00344ef92cf001e03045dc832b0a9e005c43987ef003a31cc579933118bd00763c18121062a1b0c37140178af6477429a801e801f31c46458bb90a9e07ac590400d801a153c16b400d801a53ec008400d86561db450381d121824d6c00780ff0a7a59441ba800d2afa1ebc97d85e7055a19fcaf48c70802333fcabf8a16801f26cc590829b15a1003664589fb05362f4a001ca7b15220a8c4d34001801a08bc0068063000a031400f800f04da099c000801300061744aa68017002205f4b1680b7232e02ba008c01f001a018c002800f04da00040098003018a1744aa690d5082a1abc00880a90a022e148684017800a02cc924921521aa54643574001800a000491d800304f21f1c40c85d102b200340318a4b005e02bc27591cf1729000600a8b97001a0014007826d014a000400195d104f21f1c40c8a4b157e00bc24a810101023e6a000c3bb00023e6c09c8a4a801f007c0068005002a03140078017172e007484a8a0b210e00860028b07214209ac2c7401d82ce424c91d8d050a2e000c04781730a022e148484017801e007c04e80a3001a018c00280c50026000c2e882792a9a1efc3e19087108e1f7c00e80170412061402f826f02e646cc268863507fe036c27a848721322dc4848401d849e01ec0a290a0801f003c58380a5057a02ba009d23b0959003e002800d014a018c9638b07015e57d4a0b8df0801b00140098003001a00049d59277228212542de814d1dd2136479682e503de0a5c3e28f25112a003a009c14d0025006e1318090802700142e880c5002605141368f0b1f7610cc788839b12ae1f0c3ef81790549004e0028f2d01460294009801b1e4a00747749173231e06c200ec199114d006e002801f00b63cb4ae78b4d1dd1004e7958f2d0ba200e4788801305c248f43e2889509463c9400d8495097648d4774401b85c200e438d923c80230014062954d21a5001600e81590022001421d80150036029417684cb1f4633bc034829919822c345458cc3066630aa00dc01b0e9a056401e80210db624ea010c01b0eba028c06880d704c6008404586cd0d4e11ac052816b002200f436686cf026a1452010c01b01ae03443679189014a05ac0ac832d2402030c0f180d101ae098c052816b0146006c3ae801d02b200f4062926512520e1418580471e120a54ae94019870a0c2c00c401b807e009c2d780d701a200ec07a801d014a00140ac8021070a099c2cf80ab0b661c041c98917006600c44b4816b005a004421d80930086006c0ed404387d6133c331817e807f00fc01dc01d014a05640108385004e16cc04e80a312120e5c1a0803b091900ce0ac801d070a001401e85631ff6057c2a680f501ca550a013c02104ce056400e80a5070a034406b816b0022001401385630ace3fec0af88f3072e00cc2aa80f4804f00841338159003a02941c2803d002a00c4013803f0076005c13b403f82b200f42b9403b803a02940ac8021070a034406b809d014624242828397061a056c10580ae8063057c4798703072e00cc499402781a2029406b816b005a00448cd801f134a392c09d84cf0cc62a2a010c03101a2029406b816b013a00740ac802d0022001421d80210076006400f803f004e2a9c823403f807a08b40dc87f9014a00740ac8005087600545238a6b14c629bc0828a3714da0a641b28a570456298201dc02101a2029406b816b003a05640168011000a10ec00a95ef0312232c01f8563233600ec4d2403f814a056400e830b007a057ca2c8235072e) (ReplayFast.packedGroup 5 0x81c014800b0046096c00c82410c2e3b0cad08d7d070e030c020811501da297a00cc00d1fee00640a295768033006400680af259e00a400b8d7d08c6447200cc00d1fee02bc884800b259e328c0708029006201d46578117070e1a94a578cab003251ec9314019801a02bc9679128800f00347fb80af0032001c12d8287049602f44f84007802e00340058ff700520064884801d006232bc3b58003028a0c3c05792e7194619740708c6518fa009c15786ef16124bac653845b000e4d1423390312065001e014800d1fee02bc973800b003a0c3c63e8017221200c4657876b18ca328c32e86ef25d6329c22d82af14221acc003401d801a3fdc1248019801a02bc49180231fee19f430b800b25ce00a46329109003201040ab8c7d25de0abc00e8d7d001a002c65180e108c6403a00ec00b001a00a463282af002e328c32e8ff7061e00c40038caf0d661dac3778a1125d60cd46534019801a4424057892300463fdc33e801700164b9c651865d00523194016830f0062000c657876b00320aec081801d142231f419a86ef25d6329a00cc00d001632bc88480af25ce01e43598a11066a329c2748cab268a4cf400c81ab04b60a1a016c029001a002c0168d7d070e030a016c00d015e248c0118ff70cfa002c9738017017e00746578c7d0ed61bbc0069109002e002c651865d005231940018d7d01864bac0818ca7066a2842014c00d1fee02bc0118203124600fa00ec25b24da5682006c017001a00dc4e0829b169e00749598bb9064e2d741d48d312bc2448200ec00d006e005c4e0829b169e4acc5b98b6917722afc5258b5d062604840074017801632b40068037172d002e1cc80030732442400e802d1fee041c00b825b19e60b8c01d8a1b26d2202c3d988090fde27cc00582ad023e026c08b81531429002e05992e52ab6284c0fa800b050d005e00e802d14320e648848ff7042e041c13889fb06b6005c90a8cf3141e27cc171865d055e558c0178809101620143f788390fea547c8c880030242556c47f87cf033a00a2016c399039e000a00bc01d07324424128802d002e000a017c39922120abc1ad801d143200f4ab18a1b100a02fc3fa8aa9022d005e4f989fb0732073c00b803d006500b6083839904be3fdc0118042803b0e648848ff7020e008c0e982a300720074016825104be00bc021c203007f0ca49698227043d00be1cc8c71062200f40178d02807b0abc188835b26224da2016c399221200e400e835b0546074c7fb8217020e09c490a8cf319ce31c40568311055e00b459080bf1a061bbc9b493651012202c402819b0fde20e43fa87432322537c001955b0f9e)) (q (ReplayFast.packedGroup 4 0x9ac12e825f024a00240008005014a0054007800b01e656cc0968435096e08dc102883b1206046418383190026404c03e830a801f000c0038b07015e0014007401180e6473a006c003000e2c1c05780051c2a485400540078006001c0578005001a003e0a691ce801b000c00380af02f6002e07380008013000405a92650056096ca3a80e7000a0784acc90a7122d001e00180cf0e9e03f41d481df000a005400081af06fa027407395bf04fa02dc06c801b1201000e00580030022001c22a80091ae20ea469883750e8a00dc09691208013001c004800706ea0d64187803700060044005800708aa27045b994a1157e292c063812102462da4a538b908017043c0014007859e000e005800d005231945008ff7015e005c00381f5003231f4007830f028a09048848003055e00c4aad8caf12b21fc43f6876b0dde1e8441c87f729be06541288087033a052c90a8ca301c219744859429019a007c23192eb07d6019407d857c801f0034005801918fa00a46328a010006048400e8117221235f4007401d801a002c05f8caf003a32ac9a28a110052001c00c8c7d003e14fc0ee87810006319488489591afa0a14157810319d640440c780c2803b0034005801918fa02fc65786ef1402000c0e68017089e007c9b380e8803300347fb80af000e) (q (ReplayFast.packedGroup 2 0x137a003c003001a09440038125160e02bc0048001016a00140528015001e0c3c0eb801103ea0a0c49080d9239e070c00580f32b6604b4064803504820af408c80210aa604840db8c8a8023001405292e70022002a007c003000e2c1c0578001002a003c97381c52b89003e0018007160e02bc00f80a3001a) (ReplayFast.packedGroup 1 0xc0a78003000a001c10b80252a0e028c04e8001239e039c9739215086a4c5c25b897304be466c8d986d9090e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31637 : (runProg 6 (evenMask 217) (s31637,get4 s31637 0) p31637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,Z7450,(R u1 Z3 1)⟩,⟨(R Z941 u17 17),(R (R Z4849 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1923,Z5490,Z1923,Z1923⟩,⟨(R (R Z2668 u36 36) u60 60),Z6422,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3793,Z7694,(R (R Z193 u76 76) u100 100)⟩,⟨Z1167,(R Z5006 u76 76),Z1167,Z1167⟩,⟨Z2116,Z5659,Z2116,Z2116⟩,⟨(R u24 Z2878 24),Z6591,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z472,Z4142,(R Z7850 u122 122),Z472⟩,⟨Z1381,Z5131,Z1381,Z1381⟩,⟨Z2326,(R (R Z5785 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z6811,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,(R Z4610 u102 102),Z709,Z709⟩,⟨Z1542,(R Z5259 u102 102),Z1542,Z1542⟩,⟨Z2494,Z6110,Z2494,Z2494⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7131,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,Z7590,(R u65 Z28 65)⟩,⟨(R u24 Z975 24),(R Z4873 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2003,(R Z5528 u90 90),Z2003,Z2003⟩,⟨(R u49 Z2707 49),Z6487,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3848,Z7730,(R u70 Z284 70)⟩,⟨(R u24 Z1201 24),(R (R Z5028 u76 76) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2143,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R Z6627 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4214 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1408,(R (R Z5154 u36 36) u100 100),Z1408,Z1408⟩,⟨Z2349,Z5818,Z2349,Z2349⟩,⟨Z3213,Z6860,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z737 15),(R Z4736 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1645,(R Z5284 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2527 113),Z6140,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7160,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3692,(R Z7632 u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1005,(R Z4918 u76 76),Z1005,Z1005⟩,⟨Z2034,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2034,Z2034⟩,⟨(R Z2776 u22 22),Z6527,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3974 u76 76),(R Z7758 u122 122),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z5064 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,Z5734,Z2171,Z2171⟩,⟨(R Z2991 u60 60),(R Z6671 u122 122),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z586,Z4426,Z586,Z586⟩,⟨Z1479,Z5187,Z1479,Z1479⟩,⟨Z2366,Z5890,Z2366,Z2366⟩,⟨(R u63 Z3239 63),Z7071,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4774 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1735 u36 36),(R (R Z5422 u90 90) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2543 49),Z6252,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,Z7345,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3739,Z7660,Z139⟩,⟨(R u86 Z1058 86),(R (R Z4967 u76 76) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5589 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2834 127),Z6555,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4038,Z7812,(R u1 Z414 1)⟩,⟨(R u18 Z1306 18),(R Z5104 u90 90),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2240 u108 108),(R (R Z5762 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3119 u122 122) 124),Z6732,(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨Z669,(R (R Z4562 u36 36) u100 100),Z669,Z669⟩,⟨Z1506,(R Z5228 u90 90),Z1506,Z1506⟩,⟨(R Z2396 u102 102),Z5992,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4814 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1812 u100 100),Z5458,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2606 49),Z6323,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3551,(R Z7382 u122 122),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,Z7476,(R u1 Z9 1)⟩,⟨Z951,Z4856,Z951,Z951⟩,⟨Z1929,Z5496,Z1929,Z1929⟩,⟨(R (R Z2672 u36 36) u60 60),Z6442,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,Z7705,(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,(R (R Z5668 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2891,Z6603,Z2891,Z2891⟩⟩,⟨⟨Z482,(R Z4154 u102 102),Z482,Z482⟩,⟨Z1390,(R (R Z5138 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2330,(R Z5798 u102 102),Z2330,Z2330⟩,⟨Z3182,Z6818,Z3182,Z3182⟩⟩,⟨⟨Z713,Z4654,Z713,Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5267,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2503 u108 108),Z6123,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3300 127),(R Z7136 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7604 u122 122),(R u65 Z32 65)⟩,⟨Z979,Z4888,Z979,Z979⟩,⟨Z2009,(R (R Z5533 u90 90) u102 102),Z2009,Z2009⟩,⟨(R u113 Z2732 113),Z6494,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3866,Z7734,(R (R u70 Z295 70) u102 102)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5033 u76 76),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u44 Z2147 44),(R (R Z5712 u36 36) u100 100),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2953 113),Z6639,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4250,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1429 124),(R Z5161 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2353,Z5825,Z2353,Z2353⟩,⟨Z3223,Z6866,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4742 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z5294,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R Z7169 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,Z7636,(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4926 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2044,(R (R Z5554 u90 90) u102 102),Z2044,Z2044⟩,⟨Z2781,Z6535,Z2781,Z2781⟩⟩,⟨⟨(R u24 Z370 24),Z3998,(R Z7767 u122 122),(R u24 Z370 24)⟩,⟨(R u18 Z1290 18),Z5069,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5743,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6691,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4502,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z5209,Z1491,Z1491⟩,⟨Z2371,Z5958,Z2371,Z2371⟩,⟨(R u63 Z3247 63),Z7096,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4781,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5430 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),Z6260,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,Z7351,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3747,Z7669,Z162⟩,⟨(R u86 Z1111 86),(R (R Z4972 u76 76) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5605,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z6559,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4078 u76 76),Z7819,(R u65 Z434 65)⟩,⟨Z1341,(R Z5108 u90 90),Z1341,Z1341⟩,⟨(R u44 Z2249 44),(R (R Z5768 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),Z6741,(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4572 u36 36) u100 100),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1513,(R (R Z5237 u36 36) u100 100),Z1513,Z1513⟩,⟨Z2401,Z6003,Z2401,Z2401⟩,⟨Z3264,(R Z7117 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4819 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6346 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,(R Z7396 u122 122),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7574,(R u65 Z20 65)⟩,⟨Z966,(R (R Z4861 u36 36) u100 100),Z966,Z966⟩,⟨Z1936,Z5507,Z1936,Z1936⟩,⟨(R u124 Z2682 124),Z6452,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3813,Z7712,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1187 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2134,(R Z5676 u102 102),Z2134,Z2134⟩,⟨Z2902,Z6615,Z2902,Z2902⟩⟩,⟨⟨Z492,Z4174,Z492,Z492⟩,⟨Z1395,Z5145,Z1395,Z1395⟩,⟨Z2340,(R Z5803 u102 102),Z2340,Z2340⟩,⟨Z3196,Z6832,Z3196,Z3196⟩⟩,⟨⟨(R u70 Z717 70),Z4682,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5271 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),Z6130,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7148,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3670,Z7615,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u24 (R u18 Z983 18) 24),Z4898,(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨Z2024,(R Z5539 u90 90),Z2024,Z2024⟩,⟨(R u113 Z2743 113),Z6502,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,Z7746,(R u79 Z328 79)⟩,⟨Z1248,(R Z5044 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2151 44),(R Z5718 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2961 u122 122),Z6648,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4374 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,Z5173,Z1452,Z1452⟩,⟨Z2358,Z5840,Z2358,Z2358⟩,⟨Z3227,Z6878,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z747 79),(R Z4754 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5303,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6159,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,Z7305,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,Z7644,(R u65 Z116 65)⟩,⟨Z1023,(R Z4931 u76 76),Z1023,Z1023⟩,⟨(R Z2051 u36 36),(R Z5567 u90 90),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u86 Z2792 86),Z6540,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4012 u36 36) u100 100),Z7776,(R u70 Z383 70)⟩,⟨(R u18 Z1297 18),(R (R Z5092 u36 36) u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2189,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6698 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4522,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,(R Z5213 u102 102),Z1495,Z1495⟩,⟨Z2380,Z5968,Z2380,Z2380⟩,⟨(R u127 Z3251 127),Z7101,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4802,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z5440,Z1765,Z1765⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6290 u122 122),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3517,Z7360,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3759,(R Z7677 u122 122),(R Z167 u36 36)⟩,⟨Z1129,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1129,Z1129⟩,⟨Z2105,(R (R Z5614 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R Z6566 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4088 u76 76) u102 102),Z7828,(R u65 Z446 65)⟩,⟨Z1362,(R Z5114 u90 90),Z1362,Z1362⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R Z5773 u36 36) u100 100),(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u63 Z3140 63),Z6767,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4580 u36 36) u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1525 u22 22),Z5247,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6016,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7121,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4827,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1896,(R (R Z5470 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u113 Z2624 113),Z6404,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,Z7424,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7581,(R u65 Z24 65)⟩,⟨(R u24 (R u18 Z971 18) 24),(R (R Z4865 u36 36) u100 100),(R u24 (R u18 Z971 18) 24),(R u24 (R u18 Z971 18) 24)⟩,⟨Z1978,(R Z5514 u90 90),Z1978,Z1978⟩,⟨(R u124 Z2691 124),Z6467,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R Z7717 u122 122),(R u65 Z239 65)⟩,⟨(R u24 Z1191 24),(R (R Z5023 u76 76) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 Z2138 44),Z5692,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2909 u88 88),Z6622,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4198 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1400,(R (R Z5150 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2344,(R Z5810 u102 102),Z2344,Z2344⟩,⟨Z3201,Z6844,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),Z4710,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,(R (R Z5276 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z6135,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3686,(R Z7622 u122 122),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u24 Z987 24),(R Z4910 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2029,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2029,Z2029⟩,⟨Z2753,Z6518,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3881,Z7752,(R u79 Z340 79)⟩,⟨Z1274,Z5058,Z1274,Z1274⟩,⟨Z2155,(R Z5724 u102 102),Z2155,Z2155⟩,⟨(R Z2987 u60 60),Z6662,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4394 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1469,Z5179,Z1469,Z1469⟩,⟨Z2362,Z5857,Z2362,Z2362⟩,⟨(R u63 Z3233 63),Z7065,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4764,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5418 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6167 u122 122),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3462,Z7332,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,Z7649,(R u65 Z127 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4955 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2065,(R Z5574 u90 90),Z2065,Z2065⟩,⟨Z2806,Z6546,Z2806,Z2806⟩⟩,⟨⟨(R Z404 u88 88),Z4024,Z7800,(R Z404 u88 88)⟩,⟨Z1301,Z5099,Z1301,Z1301⟩,⟨Z2235,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z6706 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4550,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R Z5222 u90 90),Z1500,Z1500⟩,⟨Z2387,Z5986,Z2387,Z2387⟩,⟨(R u127 Z3255 127),Z7108,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4807,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1789 u36 36),Z5451,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6306,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3524,Z7377,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3764,(R Z7686 u122 122),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1136 24),(R Z4999 u76 76),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2110,(R Z5622 u102 102),Z2110,Z2110⟩,⟨Z2871,Z6575,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),(R Z4118 u76 76),(R Z7832 u122 122),(R u65 Z452 65)⟩,⟨Z1369,Z5124,Z1369,Z1369⟩,⟨Z2303,(R (R Z5778 u36 36) u100 100),Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z6772,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4594 u102 102),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u86 Z1534 86),Z5251,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6027 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),Z7126,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z934,Z4835,Z934,Z934⟩,⟨(R Z1918 u102 102),(R Z5477 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,Z7437,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7465,(R u1 Z4 1)⟩,⟨Z948,(R Z4850 u102 102),Z948,Z948⟩,⟨Z1925,Z5491,Z1925,Z1925⟩,⟨(R Z2669 u60 60),Z6423,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z194,Z3794,Z7695,Z194⟩,⟨Z1168,(R Z5008 u76 76),Z1168,Z1168⟩,⟨Z2119,Z5660,Z2119,Z2119⟩,⟨Z2880,Z6595,Z2880,Z2880⟩⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,⟨Z1382,Z5134,Z1382,Z1382⟩,⟨Z2327,(R (R Z5787 u36 36) u100 100),Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6815,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,Z4634,Z710,Z710⟩,⟨(R u86 Z1546 86),Z5261,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2495,Z6118,Z2495,Z2495⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7133,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7594,(R u65 Z29 65)⟩,⟨(R u24 Z976 24),(R Z4875 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2004,(R Z5529 u90 90),Z2004,Z2004⟩,⟨(R u49 Z2719 49),(R Z6490 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z3849,(R Z7731 u122 122),(R u86 (R u70 Z285 70) 86)⟩,⟨(R u24 Z1202 24),(R Z5029 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2144,(R (R Z5709 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u49 Z2921 49),(R Z6628 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4234,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,(R (R Z5156 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2350,Z5819,Z2350,Z2350⟩,⟨Z3217,Z6861,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4737 u76 76) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1653 u88 88),Z5287,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2528 113),Z6142,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,(R Z7162 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3694,Z7633,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,(R Z4920 u76 76),Z1006,Z1006⟩,⟨Z2038,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2038,Z2038⟩,⟨(R Z2777 u22 22),(R Z6530 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z349,Z3978,Z7763,Z349⟩,⟨(R Z1285 u90 90),Z5065,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2180,Z5737,Z2180,Z2180⟩,⟨Z3018,(R Z6672 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4458,Z618,Z618⟩,⟨Z1480,Z5189,Z1480,Z1480⟩,⟨Z2367,Z5902,Z2367,Z2367⟩,⟨(R u63 Z3241 63),Z7079,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,(R Z4775 u102 102),Z758,Z758⟩,⟨(R Z1736 u36 36),(R Z5424 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2544 49),Z6254,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3742,Z7663,Z141⟩,⟨Z1063,(R (R Z4968 u76 76) u90 90),Z1063,Z1063⟩,⟨(R (R Z2079 u100 100) u102 102),Z5591,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2837 127),Z6556,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4046,Z7815,(R u1 Z415 1)⟩,⟨Z1307,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1307,Z1307⟩,⟨Z2241,(R (R Z5763 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),Z6735,(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨Z671,(R (R Z4564 u36 36) u100 100),Z671,Z671⟩,⟨Z1507,(R Z5230 u90 90),Z1507,Z1507⟩,⟨(R Z2398 u102 102),Z5995,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3260 127),Z7114,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4815 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1813 u100 100),Z5460,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2607 49),Z6326,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3553,Z7385,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,Z7483,(R u1 Z12 1)⟩,⟨Z960,Z4858,Z960,Z960⟩,⟨Z1930,Z5499,Z1930,Z1930⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6446 u122 122),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3800,Z7708,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1179 u88 88),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,(R (R Z5669 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2896,Z6604,Z2896,Z2896⟩⟩,⟨⟨Z483,Z4162,Z483,Z483⟩,⟨Z1392,(R Z5139 u102 102),Z1392,Z1392⟩,⟨Z2331,(R Z5799 u102 102),Z2331,Z2331⟩,⟨Z3188,Z6822,Z3188,Z3188⟩⟩,⟨⟨(R u70 Z714 70),Z4658,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2504,Z6124,Z2504,Z2504⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7609,(R u65 Z34 65)⟩,⟨Z980,Z4890,Z980,Z980⟩,⟨Z2010,(R Z5535 u90 90),Z2010,Z2010⟩,⟨(R u113 Z2733 113),Z6495,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3868,Z7741,Z300⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5038 u76 76),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u44 Z2148 44),(R (R Z5713 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2955 113),Z6640,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4327,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1438 124),(R Z5162 u102 102),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2355,Z5827,Z2355,Z2355⟩,⟨(R Z3224 u122 122),Z6867,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4744 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5295,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6148,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,Z7170,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,Z7640,(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z4927 u36 36) u76 76) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2045,(R (R Z5555 u90 90) u102 102),Z2045,Z2045⟩,⟨(R u86 Z2783 86),Z6536,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u24 Z372 24),Z4002,(R Z7768 u122 122),(R u24 Z372 24)⟩,⟨(R u18 Z1293 18),Z5070,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5747,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6694,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4510,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,Z5210,Z1492,Z1492⟩,⟨Z2375,Z5959,Z2375,Z2375⟩,⟨(R u127 Z3248 127),Z7097,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4783,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5432,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6270,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3498,(R Z7352 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3749,Z7670,(R Z164 u36 36)⟩,⟨(R u86 (R u70 Z1112 70) 86),(R (R Z4975 u76 76) u90 90),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2083,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6562,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7820,(R u65 Z437 65)⟩,⟨Z1343,(R Z5110 u90 90),Z1343,Z1343⟩,⟨(R u44 Z2255 44),(R (R Z5769 u36 36) u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3124,Z6745,Z3124,Z3124⟩⟩,⟨⟨Z694,(R (R Z4574 u36 36) u100 100),Z694,Z694⟩,⟨Z1516,(R Z5238 u102 102),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6007,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z7118,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z4822 u90 90),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1871,(R (R Z5466 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2621 113),(R Z6347 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,Z7412,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7576,(R u65 Z21 65)⟩,⟨Z967,(R (R Z4862 u36 36) u100 100),Z967,Z967⟩,⟨Z1938,(R Z5510 u90 90),Z1938,Z1938⟩,⟨(R u124 Z2684 124),Z6454,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,Z7714,(R u65 Z233 65)⟩,⟨(R u24 Z1188 24),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2135,(R Z5677 u102 102),Z2135,Z2135⟩,⟨Z2906,Z6616,Z2906,Z2906⟩⟩,⟨⟨Z503,Z4178,Z503,Z503⟩,⟨Z1396,Z5147,Z1396,Z1396⟩,⟨Z2341,(R Z5806 u102 102),Z2341,Z2341⟩,⟨Z3197,Z6836,Z3197,Z3197⟩⟩,⟨⟨Z720,Z4690,Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5272 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6131,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z7149,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7616,(R u1 Z39 1)⟩,⟨(R u18 Z984 18),Z4902,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2025,(R Z5541 u90 90),Z2025,Z2025⟩,⟨(R u113 Z2744 113),Z6504,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7748,(R u79 Z331 79)⟩,⟨(R Z1259 u17 17),(R Z5047 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2152 44),(R Z5720 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2984,(R Z6650 u122 122),Z2984,Z2984⟩⟩,⟨⟨Z567,(R Z4378 u90 90),Z567,Z567⟩,⟨Z1464,Z5174,Z1464,Z1464⟩,⟨Z2359,Z5843,Z2359,Z2359⟩,⟨(R Z3228 u122 122),Z6881,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4758 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5307,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6162,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z7321,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z7645,(R u65 Z117 65)⟩,⟨Z1038,(R Z4933 u76 76),Z1038,Z1038⟩,⟨(R Z2052 u36 36),(R Z5568 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u86 Z2794 86),Z6542,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4014 u102 102),Z7778,(R u70 Z390 70)⟩,⟨Z1298,(R Z5093 u102 102),Z1298,Z1298⟩,⟨(R u44 Z2191 44),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),(R Z6699 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4534,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,Z5215,Z1496,Z1496⟩,⟨Z2381,Z5978,Z2381,Z2381⟩,⟨(R u127 Z3252 127),Z7104,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4803 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),(R (R Z5444 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2568 113),(R Z6291 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3519,Z7370,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z173,Z3760,Z7683,Z173⟩,⟨(R u24 Z1130 24),(R (R Z4982 u76 76) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2107,(R (R Z5616 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2855,(R Z6567 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),(R Z4098 u76 76),(R Z7829 u122 122),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5117 u36 36) u100 100),Z1363,Z1363⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R Z5774 u36 36) u100 100),(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R u127 Z3151 127),Z6768,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4586 u36 36) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1526 u22 22),(R (R Z5248 u36 36) u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7122,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4828 u36 36) u100 100),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1897,(R (R Z5472 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2632 113),Z6406,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,Z7426,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7584,(R u65 Z25 65)⟩,⟨(R u18 Z972 18),(R (R Z4867 u36 36) u100 100),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1998,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1998,Z1998⟩,⟨(R Z2696 u100 100),Z6470,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u70 Z275 70),Z3842,Z7727,(R u70 Z275 70)⟩,⟨(R u24 Z1192 24),(R (R Z5024 u76 76) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2139 44),Z5694,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2910 u88 88),Z6623,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4202,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1402,(R (R Z5151 u36 36) u100 100),Z1402,Z1402⟩,⟨Z2345,(R Z5811 u102 102),Z2345,Z2345⟩,⟨Z3203,Z6845,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),Z4718,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),(R Z5278 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6136,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3352,Z7156,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3689,Z7627,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z988 24),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2030,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2030,Z2030⟩,⟨Z2755,Z6519,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R Z7753 u122 122),(R u79 Z341 79)⟩,⟨Z1277,(R Z5059 u90 90),Z1277,Z1277⟩,⟨Z2156,Z5727,Z2156,Z2156⟩,⟨(R Z2988 u60 60),Z6663,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4402 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1470,Z5183,Z1470,Z1470⟩,⟨Z2363,Z5859,Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z7066,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4769,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R Z5419 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R Z6168 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z7333,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z7650,(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2066,(R Z5581 u90 90),Z2066,Z2066⟩,⟨(R u63 Z2811 63),Z6547,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z4026,Z7801,Z406⟩,⟨(R u18 Z1302 18),Z5101,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2236 u108 108),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3106 124),(R Z6707 u122 122),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,(R Z5224 u90 90),Z1501,Z1501⟩,⟨Z2390,Z5988,Z2390,Z2390⟩,⟨(R u127 Z3256 127),Z7109,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4809,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1791,(R (R Z5454 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2594,Z6310,Z2594,Z2594⟩,⟨Z3536,Z7379,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3765,Z7689,(R Z190 u100 100)⟩,⟨Z1141,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1141,Z1141⟩,⟨Z2112,(R Z5624 u102 102),Z2112,Z2112⟩,⟨(R u24 Z2872 24),Z6579,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z455,Z4122,Z7837,Z455⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2304,(R (R Z5779 u36 36) u100 100),Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z6775,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4596 u102 102),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u86 Z1535 86),Z5254,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2454,(R Z6028 u122 122),Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7127 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z935,(R (R Z4839 u36 36) u100 100),Z935,Z935⟩,⟨(R Z1919 u102 102),(R Z5478 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2636 113),Z6411,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,Z7440,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7466,(R u1 Z5 1)⟩,⟨Z949,Z4853,Z949,Z949⟩,⟨Z1926,Z5493,Z1926,Z1926⟩,⟨(R Z2670 u36 36),Z6428,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,(R Z7696 u122 122),(R u1 Z206 1)⟩,⟨Z1174,(R Z5009 u76 76),Z1174,Z1174⟩,⟨Z2121,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2121,Z2121⟩,⟨Z2886,(R Z6599 u122 122),Z2886,Z2886⟩⟩,⟨⟨Z478,(R (R Z4150 u36 36) u100 100),Z478,Z478⟩,⟨Z1388,Z5135,Z1388,Z1388⟩,⟨Z2328,(R Z5792 u102 102),Z2328,Z2328⟩,⟨Z3175,Z6816,Z3175,Z3175⟩⟩,⟨⟨(R u70 Z711 70),Z4638,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1549 u90 90),Z5264,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2501 u108 108),Z6120,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3298 127),Z7134,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7595,(R u65 Z30 65)⟩,⟨(R u24 Z977 24),Z4883,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2006,(R Z5531 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2727 113),(R Z6491 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),Z3854,(R Z7732 u122 122),(R u86 (R u70 Z287 70) 86)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5031 u76 76),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2145,(R (R Z5710 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2932 49),Z6630,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4238,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,(R Z5158 u102 102),Z1425,Z1425⟩,⟨Z2351,Z5822,Z2351,Z2351⟩,⟨Z3218,Z6863,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z741 15),(R Z4740 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),Z5291,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2529 113),Z6143,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,Z7167,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7634,(R u65 Z70 65)⟩,⟨Z1016,(R Z4922 u76 76),Z1016,Z1016⟩,⟨Z2039,(R (R Z5552 u90 90) u102 102),Z2039,Z2039⟩,⟨(R Z2778 u22 22),(R Z6531 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z353,Z3982,(R Z7765 u122 122),Z353⟩,⟨(R Z1286 u90 90),Z5066,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5739,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3036 63),Z6689,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4470,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1483,Z5191,Z1483,Z1483⟩,⟨Z2368,Z5915,Z2368,Z2368⟩,⟨(R u63 Z3242 63),(R Z7081 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4777,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1737,(R Z5427 u90 90),Z1737,Z1737⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6255,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3493,Z7349,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z152,Z3745,Z7664,Z152⟩,⟨Z1075,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1075,Z1075⟩,⟨(R Z2080 u102 102),(R (R Z5598 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2840 127),Z6557,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4050 u76 76),(R Z7816 u122 122),(R u1 Z424 1)⟩,⟨(R u18 Z1308 18),(R (R Z5106 u90 90) u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u44 Z2243 44),(R (R Z5764 u36 36) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),Z6736,(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨Z690,(R (R Z4566 u36 36) u100 100),Z690,Z690⟩,⟨Z1510,(R Z5231 u90 90),Z1510,Z1510⟩,⟨(R Z2399 u102 102),Z5996,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3261 127),Z7115,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),Z5461,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2608 49),Z6342,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3557,Z7393,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3619,Z7567,(R (R u1 Z18 1) u17 17)⟩,⟨Z964,(R (R (R Z4859 u36 36) u100 100) u102 102),Z964,Z964⟩,⟨Z1932,Z5503,Z1932,Z1932⟩,⟨(R u124 Z2678 124),(R Z6447 u122 122),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3810,Z7709,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1180 u88 88),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,(R (R Z5671 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2897,Z6607,Z2897,Z2897⟩⟩,⟨⟨Z484,Z4168,Z484,Z484⟩,⟨Z1393,Z5141,Z1393,Z1393⟩,⟨Z2338,(R Z5801 u102 102),Z2338,Z2338⟩,⟨Z3194,Z6826,Z3194,Z3194⟩⟩,⟨⟨(R u70 Z715 70),Z4662,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5269 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u108 108),Z6126,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3318,(R Z7144 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R Z7611 u122 122),Z35⟩,⟨(R u24 (R u18 Z981 18) 24),Z4891,(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨Z2013,(R Z5537 u90 90),Z2013,Z2013⟩,⟨(R u113 Z2738 113),Z6496,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7742,(R u15 Z309 15)⟩,⟨Z1235,(R Z5039 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2149 44),(R (R Z5714 u36 36) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2956 113),Z6643,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4330 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5164 u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2356,Z5829,Z2356,Z2356⟩,⟨(R Z3225 u122 122),(R Z6868 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4747 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5297,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6155,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7171 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,Z7641,(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),(R (R Z4928 u76 76) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2046,(R (R Z5556 u90 90) u102 102),Z2046,Z2046⟩,⟨(R u86 Z2788 86),Z6538,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z375 u6 6),Z4006,Z7769,(R Z375 u6 6)⟩,⟨Z1294,(R Z5088 u90 90),Z1294,Z1294⟩,⟨(R Z2187 u122 122),Z5749,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6695,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4514 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,Z5211,Z1493,Z1493⟩,⟨Z2377,Z5960,Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z7098,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4799 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1762 u100 100),(R Z5434 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2549 49),Z6272,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,Z7355,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3756,Z7671,(R Z165 u36 36)⟩,⟨(R u86 (R u70 Z1122 70) 86),(R (R Z4976 u76 76) u90 90),(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨Z2084,(R (R Z5610 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6563,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7822 u122 122),(R u65 Z440 65)⟩,⟨Z1355,(R Z5111 u90 90),Z1355,Z1355⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R Z5770 u36 36) u100 100),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u63 Z3127 63),(R Z6747 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4576 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1519,Z5240,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6008,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z7119,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z4823 u90 90),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1873,(R (R Z5468 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u113 Z2622 113),Z6402,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3574,Z7416,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7577 u122 122),(R u65 Z22 65)⟩,⟨Z969,(R (R Z4863 u36 36) u100 100),Z969,Z969⟩,⟨Z1941,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1941,Z1941⟩,⟨Z2686,Z6455,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7715,(R u65 Z237 65)⟩,⟨(R u24 Z1189 24),(R (R Z5021 u76 76) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2136,(R Z5679 u102 102),Z2136,Z2136⟩,⟨(R Z2907 u88 88),Z6618,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4186,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1397,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1397,Z1397⟩,⟨Z2342,(R Z5807 u102 102),Z2342,Z2342⟩,⟨Z3199,Z6840,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z726 15),Z4694,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5273 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6132,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7150,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3682,(R Z7617 u122 122),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z985 18),(R Z4904 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2027,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z2027,Z2027⟩,⟨(R u113 Z2745 113),Z6507,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3879,Z7750,(R u79 Z334 79)⟩,⟨(R Z1260 u17 17),(R Z5051 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2153,(R Z5721 u102 102),Z2153,Z2153⟩,⟨Z2985,(R Z6651 u122 122),Z2985,Z2985⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1465,Z5175,Z1465,Z1465⟩,⟨Z2360,Z5847,Z2360,Z2360⟩,⟨(R Z3229 u122 122),(R Z6882 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4759 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5309,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6163,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7330,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z7646,(R u65 Z118 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4934 u76 76),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2055 u36 36),(R Z5569 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u86 Z2797 86),Z6543,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u70 Z392 70),Z4018,Z7780,(R u70 Z392 70)⟩,⟨(R u18 Z1299 18),Z5095,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2229,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R Z6700 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4538,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,Z5218,Z1497,Z1497⟩,⟨Z2384,Z5980,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z7106 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4804 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),(R Z5445 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6292 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,Z7373,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z179,Z3762,(R Z7684 u122 122),Z179⟩,⟨(R u24 Z1132 24),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2108,(R Z5619 u102 102),Z2108,Z2108⟩,⟨Z2859,(R Z6568 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),(R Z4100 u76 76),Z7830,(R u65 Z449 65)⟩,⟨Z1364,(R Z5118 u102 102),Z1364,Z1364⟩,⟨Z2295,(R (R Z5775 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6769,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,(R (R Z4588 u36 36) u100 100),Z703,Z703⟩,⟨(R u86 Z1528 86),(R Z5249 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6023,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z7124,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z917,(R Z4829 u102 102),Z917,Z917⟩,⟨Z1911,(R Z5474 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2633 113),Z6407,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,Z7427,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7585,(R u65 Z26 65)⟩,⟨(R u18 Z973 18),(R Z4869 u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2001,(R (R Z5523 u90 90) u102 102),Z2001,Z2001⟩,⟨Z2700,Z6478,Z2700,Z2700⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z3843,Z7728,(R u86 (R u70 Z276 70) 86)⟩,⟨(R u24 Z1199 24),(R (R Z5025 u76 76) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2140 44),Z5702,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2911 u88 88),Z6624,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z510 u90 90),Z4206,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1405,(R (R Z5152 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2347,(R Z5813 u102 102),Z2347,Z2347⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),Z4726,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R Z5281 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6138,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7157 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R Z7629 u122 122),(R u65 Z63 65)⟩,⟨(R u24 Z989 24),(R (R Z4912 u76 76) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2032,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2032,Z2032⟩,⟨Z2767,Z6523,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7755,(R u79 Z343 79)⟩,⟨Z1280,Z5062,Z1280,Z1280⟩,⟨Z2167,Z5728,Z2167,Z2167⟩,⟨(R Z2989 u60 60),Z6667,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4410 u90 90),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1471,Z5184,Z1471,Z1471⟩,⟨Z2364,Z5863,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z7067 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4770 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1733 u36 36),(R Z5420 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2541,Z6242,Z2541,Z2541⟩,⟨Z3467,Z7336,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R Z7651 u122 122),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R (R Z4957 u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2076,(R Z5585 u90 90),Z2076,Z2076⟩,⟨(R u63 Z2814 63),Z6548,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4030,Z7805,(R u1 Z408 1)⟩,⟨(R u18 Z1303 18),(R Z5102 u90 90),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2237 u108 108),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3115 124),(R Z6710 u122 122),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1503,Z1503⟩,⟨Z2393,Z5990,Z2393,Z2393⟩,⟨(R u127 Z3257 127),Z7110,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4810,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,(R Z5455 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6311,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3546,Z7380,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3767,Z7690,(R (R Z191 u76 76) u100 100)⟩,⟨Z1142,(R (R Z5003 u76 76) u102 102),Z1142,Z1142⟩,⟨Z2113,(R (R Z5653 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u24 Z2874 24),Z6587,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z459,(R Z4134 u90 90),(R Z7839 u122 122),Z459⟩,⟨Z1375,(R (R Z5128 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2318,(R (R Z5780 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z6776,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,(R Z4598 u102 102),Z707,Z707⟩,⟨(R u86 Z1540 86),Z5255,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u44 Z2465 44),Z6106,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3294 127),Z7129,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z938 u17 17),(R Z4840 u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z1920 u102 102),(R Z5480 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2645,Z6412,Z2645,Z2645⟩,⟨Z3596,(R Z7443 u122 122),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7471,(R u1 Z8 1)⟩,⟨Z950,Z4855,Z950,Z950⟩,⟨Z1927,Z5495,Z1927,Z1927⟩,⟨(R (R Z2671 u36 36) u60 60),Z6436,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z211 1),Z3797,Z7698,(R u1 Z211 1)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,(R (R Z5665 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2888,(R Z6600 u122 122),Z2888,Z2888⟩⟩,⟨⟨Z480,(R (R Z4152 u36 36) u100 100),Z480,Z480⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨Z2329,(R Z5797 u102 102),Z2329,Z2329⟩,⟨Z3177,(R Z6817 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u70 Z712 70),Z4652,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1553,Z5265,Z1553,Z1553⟩,⟨(R Z2502 u108 108),Z6122,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3299 127),Z7135,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7596 u122 122),(R u65 Z31 65)⟩,⟨Z978,Z4885,Z978,Z978⟩,⟨Z2007,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2007,Z2007⟩,⟨(R u113 Z2731 113),(R Z6492 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z3861,Z7733,(R u86 (R u70 Z290 70) 86)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5032 u76 76),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2146,(R (R Z5711 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z6631,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4242,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1427 124),(R Z5160 u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2352,Z5823,Z2352,Z2352⟩,⟨Z3219,Z6865,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),Z5292,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2530 113),Z6146,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,Z7168,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7635,Z88⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4923 u76 76) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2040,(R (R Z5553 u90 90) u102 102),Z2040,Z2040⟩,⟨(R Z2779 u22 22),(R Z6532 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u24 Z359 24),(R Z3994 u90 90),Z7766,(R u24 Z359 24)⟩,⟨Z1287,Z5068,Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z5740,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),Z6690,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4478 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z5208 u90 90),Z1490,Z1490⟩,⟨Z2369,(R Z5951 u122 122),Z2369,Z2369⟩,⟨(R u63 Z3244 63),Z7095,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4780,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5428 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,Z7350,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3746,Z7665,Z158⟩,⟨(R u86 (R u70 Z1110 70) 86),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨(R Z2081 u100 100),(R Z5599 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2841 127),Z6558,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4066 u76 76) u90 90),(R Z7817 u122 122),(R u1 Z426 1)⟩,⟨Z1311,(R Z5107 u90 90),Z1311,Z1311⟩,⟨(R u44 Z2246 44),(R (R Z5765 u36 36) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6737,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4568 u36 36) u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1512,(R Z5232 u90 90),Z1512,Z1512⟩,⟨(R Z2400 u102 102),Z5999,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3263 127),Z7116,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4817 u90 90) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),Z5463,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2609 49),Z6343,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3559,Z7395,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7571,(R u65 Z19 65)⟩,⟨Z965,(R (R Z4860 u36 36) u100 100),Z965,Z965⟩,⟨Z1935,Z5505,Z1935,Z1935⟩,⟨Z2680,(R Z6448 u122 122),Z2680,Z2680⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3811,Z7710,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1181,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1181,Z1181⟩,⟨Z2133,(R Z5673 u102 102),Z2133,Z2133⟩,⟨Z2899,Z6614,Z2899,Z2899⟩⟩,⟨⟨Z485,Z4170,Z485,Z485⟩,⟨Z1394,Z5144,Z1394,Z1394⟩,⟨Z2339,(R Z5802 u102 102),Z2339,Z2339⟩,⟨Z3195,(R Z6828 u122 122),Z3195,Z3195⟩⟩,⟨⟨Z716,Z4680,Z716,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5270 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6128,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7146,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,Z7612,(R u1 Z37 1)⟩,⟨(R u24 (R u18 Z982 18) 24),Z4894,(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨Z2015,(R Z5538 u90 90),Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z6500,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7745,(R u15 Z320 15)⟩,⟨Z1236,(R Z5043 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2150 44),(R (R Z5716 u36 36) u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2958 113),Z6647,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4332 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5166,Z1447,Z1447⟩,⟨Z2357,Z5832,Z2357,Z2357⟩,⟨(R Z3226 u122 122),Z6871,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4748 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5299,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6158,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7172 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R Z7642 u122 122),(R u65 Z115 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2050,(R (R Z5558 u90 90) u102 102),Z2050,Z2050⟩,⟨Z2790,Z6539,Z2790,Z2790⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4010 u36 36) u100 100),Z7774,(R u70 Z380 70)⟩,⟨(R u18 Z1296 18),Z5091,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5751,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6696,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4518 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,(R (R Z5212 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2378,Z5966,Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z7100,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4800,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1763 u102 102),Z5436,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6280,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3505,Z7359,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3758,(R Z7672 u122 122),(R Z166 u36 36)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z4978 u76 76) u90 90),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2104,(R (R Z5613 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6564,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4086 u76 76) u102 102),Z7827,(R u65 Z441 65)⟩,⟨Z1356,(R Z5112 u90 90),Z1356,Z1356⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5771 u36 36) u100 100),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3128 63),Z6766,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4578 u36 36) u100 100),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1522 u22 22),Z5243,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6015,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z7120,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4825 u90 90),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1892,(R (R Z5469 u36 36) u100 100),Z1892,Z1892⟩,⟨(R u113 Z2623 113),Z6403,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7422 u122 122),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7578,(R u65 Z23 65)⟩,⟨Z970,(R (R Z4864 u36 36) u100 100),Z970,Z970⟩,⟨Z1977,(R (R Z5512 u90 90) u102 102),Z1977,Z1977⟩,⟨(R u124 Z2688 124),Z6466,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,Z7716,(R u65 Z238 65)⟩,⟨(R u24 Z1190 24),(R (R Z5022 u76 76) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2137 44),Z5681,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2908 u88 88),Z6619,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z507 u76 76),Z4194,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1399,(R (R Z5149 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2343,(R Z5808 u102 102),Z2343,Z2343⟩,⟨Z3200,Z6841,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),Z4698,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5274 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6134,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7151 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7620,(R u1 Z44 1)⟩,⟨(R u18 Z986 18),(R (R Z4907 u76 76) u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2028,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2028,Z2028⟩,⟨Z2750,Z6512,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z335 79),Z3880,Z7751,(R u79 Z335 79)⟩,⟨Z1273,(R Z5055 u76 76),Z1273,Z1273⟩,⟨Z2154,(R Z5722 u102 102),Z2154,Z2154⟩,⟨(R Z2986 u60 60),Z6659,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z579,(R (R Z4386 u90 90) u102 102),Z579,Z579⟩,⟨Z1468,Z5177,Z1468,Z1468⟩,⟨Z2361,Z5849,Z2361,Z2361⟩,⟨(R u63 Z3232 63),Z7057,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4761,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5311,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6166 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R Z7331 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,Z7648,(R u65 Z126 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4952 u76 76) u90 90),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2064,(R Z5571 u90 90),Z2064,Z2064⟩,⟨(R Z2800 u102 102),Z6544,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u70 Z394 70),Z4022,Z7799,(R u70 Z394 70)⟩,⟨Z1300,Z5098,Z1300,Z1300⟩,⟨Z2230,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6703,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4542,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,Z5219,Z1499,Z1499⟩,⟨Z2386,Z5982,Z2386,Z2386⟩,⟨(R u127 Z3254 127),Z7107,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4806,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),Z5447,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),Z6298,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3522,Z7375,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3763,Z7685,(R Z188 u76 76)⟩,⟨(R u24 Z1135 24),(R (R Z4993 u76 76) u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2109,(R Z5621 u102 102),Z2109,Z2109⟩,⟨(R u24 Z2863 24),Z6571,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4110 u76 76),(R Z7831 u122 122),(R u65 Z450 65)⟩,⟨Z1366,Z5120,Z1366,Z1366⟩,⟨Z2300,(R (R Z5776 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6771,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,(R Z4590 u102 102),Z704,Z704⟩,⟨Z1530,Z5250,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6026 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7125,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z922,Z4831,Z922,Z922⟩,⟨Z1912,(R Z5476 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2634 113),Z6408,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,Z7434,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7587 u122 122),(R u65 Z27 65)⟩,⟨(R u18 Z974 18),(R Z4872 u102 102),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2002,(R Z5525 u90 90),Z2002,Z2002⟩,⟨(R u49 Z2706 49),Z6480,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z3847,(R Z7729 u122 122),(R u86 (R u70 Z281 70) 86)⟩,⟨(R u24 Z1200 24),(R (R Z5026 u76 76) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2142,Z5704,Z2142,Z2142⟩,⟨Z2912,(R Z6626 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4210,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1406,(R (R Z5153 u36 36) u100 100),Z1406,Z1406⟩,⟨Z2348,(R Z5815 u102 102),Z2348,Z2348⟩,⟨Z3212,Z6856,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),(R Z4733 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1644,(R Z5282 u102 102),Z1644,Z1644⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z7159,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R Z7631 u122 122),(R u65 Z65 65)⟩,⟨Z1004,(R Z4917 u76 76),Z1004,Z1004⟩,⟨Z2033,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2033,Z2033⟩,⟨(R Z2775 u22 22),Z6526,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7756,(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R (R Z5063 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2169,Z5732,Z2169,Z2169⟩,⟨Z2990,(R Z6670 u122 122),Z2990,Z2990⟩⟩,⟨⟨(R u44 Z585 44),(R Z4418 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨Z2365,Z5870,Z2365,Z2365⟩,⟨(R u63 Z3237 63),Z7070,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4773,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1734 u36 36),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2542 49),Z6246,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,Z7341,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,Z7652,(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),(R Z4963 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5588 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),Z6554,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4034,Z7806,(R u1 Z411 1)⟩,⟨(R u18 Z1305 18),(R Z5103 u90 90),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2238 u108 108),(R (R Z5761 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),(R Z6711 u122 122),(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4560 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5226 u90 90) u102 102),Z1504,Z1504⟩,⟨(R Z2395 u102 102),Z5991,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3258 127),Z7111,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4812,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1809,Z5457,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6318,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3547,Z7381,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3774,Z7693,(R (R Z192 u76 76) u100 100)⟩,⟨Z1155,(R Z5005 u76 76),Z1155,Z1155⟩,⟨Z2115,(R Z5654 u102 102),Z2115,Z2115⟩,⟨(R u24 Z2875 24),Z6588,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z471,Z4138,(R Z7841 u122 122),Z471⟩,⟨Z1376,(R Z5129 u102 102),Z1376,Z1376⟩,⟨Z2319,(R (R Z5783 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z6807,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4602 u102 102),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u86 Z1541 86),(R (R Z5258 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2478,Z6108,Z2478,Z2478⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7130,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R Z940 u17 17),Z4842,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1922 u102 102),Z5488,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2647,Z6416,Z2647,Z2647⟩,⟨Z3598,Z7446,Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31637 ok31637)
