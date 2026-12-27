import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 115454895603724) (lf 57349)) (node (lf 6509830161) (lf 107213658980392) (lf 945866978596896842) (lf 6509830161)) (node (lf 1630279) (lf 7822284264148849655836) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 945860934235734024) (lf 16040911015) (lf 16040911015))) (node (node (lf 756683911430455428) (lf 3457327) (lf 753700) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 981897979403911246) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 6715398563727063498796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 15906676909) (lf 1564728) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570453523) (lf 3359063) (lf 972870983906426922) (lf 5570453523)) (node (lf 16443220147) (lf 7822257235954015617040) (lf 16443220147) (lf 16443220147)) (node (lf 9076798002144061571270) (lf 123156980039726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724918087124272316500) (lf 9126903816) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85232590957988797898440714) (lf 3416479) (lf 127557442535506) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 1080963973643681816) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 13825409102) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 74772965359624) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335435) (lf 3260685) (lf 91269397528596) (lf 1335435)) (node (lf 1466531) (lf 1080958479508570156) (lf 1098993765584699474) (lf 1466531)) (node (lf 12175256455500754599946) (lf 8265096193911231774748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033582820) (lf 111057050353676) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 15944059559947) (lf 3440955) (lf 1062957271447273508) (lf 15944059559947)) (node (lf 33538124898341) (lf 756683904919994384) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369477) (lf 8855274919476792344620) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 14967046232) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 3342685) (lf 134152364916786) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 8265069165716397735952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498068) (lf 8855301946572114755638) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 7986896951) (lf 7305577260705321746440) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129237020685) (lf 10939924496) (lf 945859281344233528) (lf 51129237020685)) (node (lf 12953559213) (lf 16912449560) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 138553095848026) (lf 942183) (lf 942183)) (node (lf 1139548161054703804) (lf 103358119837708) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 81369229623316) (lf 13221666949)) (node (lf 127005875314855) (lf 1080963977066709046) (lf 127005875314855) (lf 127005875314855)) (node (lf 15839346884) (lf 8043555127638289121320) (lf 15839346884) (lf 15839346884)) (node (lf 16846266603) (lf 945837291984273428) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3227973) (lf 1098993765584617508) (lf 9731956871)) (node (lf 129754989961386) (lf 8264843985735028801552) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995510293) (lf 138550008840236) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837160) (lf 972885278027612228) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910023) (lf 3211625) (lf 115461338054716) (lf 1677910023)) (node (lf 66524816023593) (lf 864776894657298456) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825607806998102042) (lf 7600923351756606799930) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 113643749955258445950943320) (lf 74772964999176) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270363) (lf 1335320) (lf 115454895603768) (lf 270363)) (node (lf 1564859) (lf 92369446043676) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 8265123246295321624660) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 458764) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 11408850980) (lf 13356032135)) (node (lf 57728185999397) (lf 1008911880586788928) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998018190) (lf 8265006128515753967656) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13429788191944845590572) (lf 12818448420) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035389073414974177288) (lf 3359055) (lf 129753513033766) (lf 10035389073414974177288)) (node (lf 8781505959233624260750) (lf 7084324422609508073488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972894631594852500) (lf 819750797746552878) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846332147) (lf 115461539381328) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 3539313) (lf 13288308806) (lf 31337759285257)) (node (lf 138001394393267) (lf 963864884028997656) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 131954281152576) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 108860778528776) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269903) (lf 1008895937198424092) (lf 945863680062013508) (lf 1269903)) (node (lf 614467) (lf 7895990175650529263644) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 105012487356424) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 118753161838604) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 134148203970572) (lf 155655)) (node (lf 15100813469) (lf 819749701120606252) (lf 1098989367538188362) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 9298023790048298139676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 105012488011784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3195187) (lf 846774590507466788) (lf 1138699)) (node (lf 129204361732267) (lf 1008923975214694486) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361361107) (lf 8043564137036567134252) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211023) (lf 13154115652) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 3539287) (lf 846770194608521258) (lf 14161191059)) (node (lf 16376103090) (lf 8265006115321614434320) (lf 16376103090) (lf 16376103090)) (node (lf 9076798001593970114710) (lf 927837188803641390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 909801896485683208) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698127515) (lf 3408255) (lf 127557845188696) (lf 14698127515)) (node (lf 68723570745373) (lf 102262634922008) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095471648) (lf 123159530176596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792886373586534460) (lf 81366276538380) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3408145) (lf 103364025614356) (lf 872488965)) (node (lf 10773348921001831055364) (lf 864786790262095907) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 8265123215508996046876) (lf 14698537163) (lf 14698537163)) (node (lf 131957033582760) (lf 127550328922124) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9887580933094851559428) (lf 3178813) (lf 108857825738788) (lf 9887580933094851559428)) (node (lf 59927477723179) (lf 9663873040) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 7822284272944942678060) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129856946281) (lf 15570108511) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046450943836164) (lf 3440993) (lf 13556596792) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 9298113855443775946768) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564376788) (lf 119858981978166) (lf 14564376788) (lf 14564376788)) (node (lf 16577781975) (lf 666607517815701512) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 981874338628845584) (lf 1098981670956531768) (lf 85837127537679366701088780)) (node (lf 139101174472877) (lf 117655797940248) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 16107110512) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 6174310412) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 7969876226739257507860) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 12483584058) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 95668786282536) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1044916484390510612) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3162439) (lf 1099005860212703268) (lf 13892706443)) (node (lf 61026049810471) (lf 6346436645261274316816) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400518164) (lf 8265096202707324796972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663525096) (lf 909835982755938374) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12282159251) (lf 3178861) (lf 129754989428796) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 85769960259608) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 999919527894007962) (lf 9298023806540972556346) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 113643749955258445145505848) (lf 91268592222216) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 221207) (lf 123156241842200) (lf 129749620588600) (lf 221207)) (node (lf 11806208975238779568160) (lf 9297915703657241051164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 8265123247394833252438) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 13556596748) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541129293831) (lf 3227943) (lf 945849385739436068) (lf 22541129293831)) (node (lf 128104447402121) (lf 1135012670153392192) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434513) (lf 117659019165736) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057873069) (lf 118753631862820) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87970662170760) (lf 3178833) (lf 972868784883367974) (lf 87970662170760)) (node (lf 11289920815357025861650) (lf 7895981161854204739600) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761367) (lf 837765196256067630) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 115455097012306) (lf 16577880243) (lf 16577880243))) (node (node (lf 84626873552489231146975240) (lf 3309941) (lf 118760812511306) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 837765192095219736) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441861148) (lf 927847084408291392) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 118756383326216) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564823) (lf 774711505823563816) (lf 9002983993249698086980) (lf 1564823)) (node (lf 1663171) (lf 7084369465202851627036) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 74773166325768) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 103359462211596) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 882786895388770324) (lf 1138821)) (node (lf 1008911880453062800) (lf 11544059948) (lf 1098993765584617552) (lf 1008911880453062800)) (node (lf 963883583311200390) (lf 119857237147676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 1062924286098661384) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885902347) (lf 3359031) (lf 115454224302116) (lf 2885902347)) (node (lf 102816082649227) (lf 1080983768276009050) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 7084369473998944649260) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449731119) (lf 13556768842) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3277145) (lf 1044928579018391594) (lf 14161240211)) (node (lf 16376103060) (lf 116557896908816) (lf 16376103060) (lf 16376103060)) (node (lf 48934106603545) (lf 981880384332185646) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980549845) (lf 1044909887320064008) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698111115) (lf 94568939282476) (lf 15838576732) (lf 14698111115)) (node (lf 106115557187741) (lf 1135012667535654936) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958062240) (lf 119861129461846) (lf 123709958062240) (lf 123709958062240)) (node (lf 141304224719085) (lf 909808493555515404) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 9932767252) (lf 1409392645)) (node (lf 56628540203047) (lf 95665565057059) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 1008892086491807772) (lf 14698504331) (lf 14698504331)) (node (lf 8255283307) (lf 9932627988) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652997286160605188) (lf 3408193) (lf 1044946171204288548) (lf 9887652997286160605188)) (node (lf 59926403915789) (lf 6198808649475800924176) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 9298023798844391161900) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242088) (lf 16375513183) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14295408787) (lf 3539297) (lf 753720) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 981863891657768976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 138550679928886) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393785) (lf 801715503818375176) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736230924) (lf 92369915805720) (lf 111056043720760) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 123153356161048) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 8855392031758801862734) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 91263223513100) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 8560199058696801173524) (lf 9597689991)) (node (lf 1384489) (lf 981886984287633466) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 7084387486198430908456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 778276) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 103365233573926) (lf 7600842263877932630150)) (node (lf 11142328850567594819598) (lf 7822176171160722800656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704470319301) (lf 963864886311043116) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679251) (lf 1044943972181205062) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 3309933) (lf 115461874925636) (lf 14429905047)) (node (lf 32439015923739) (lf 954855485616750616) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 12483231802) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615723) (lf 6936741458422261956616) (lf 8389615723) (lf 8389615723))) (node (node (lf 778263) (lf 756694358065217564) (lf 103360267681852) (lf 778263)) (node (lf 11806492703664705568800) (lf 8043555121041219354652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 1008926171352268890) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 753676) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79790579942186610048679940) (lf 3424553) (lf 458788) (lf 79790579942186610048679940)) (node (lf 127554691580040) (lf 16107044899) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513271052884099088) (lf 11275272232) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104396091621) (lf 129749620613156) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87970662170760) (lf 3342673) (lf 107763548586026) (lf 87970662170760)) (node (lf 12550824083) (lf 774698308798349328) (lf 12550824083) (lf 12550824083)) (node (lf 103366625961301253300994070) (lf 8043645202929371578414) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 118753631895640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 14093533264) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 1008901980485435416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 1008911877701107776) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 134149546344456) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214830105) (lf 11274616867) (lf 9003074065242245660740) (lf 2214830105)) (node (lf 1459212463387459588) (lf 7084387479601361141788) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7986798663) (lf 860285394489851912) (lf 7986798663) (lf 7986798663)) (node (lf 17249050817) (lf 945866977925742604) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 945837291111481364) (lf 1204359)) (node (lf 352291) (lf 963864889196724268) (lf 134148203970640) (lf 352291)) (node (lf 1663051) (lf 138548935098396) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 93464864047116) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476885643) (lf 3211577) (lf 129749620293668) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 1135030262339436640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206032956583854226) (lf 7084387488397454164012) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194287) (lf 14093639762) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 3178845) (lf 115460666966066) (lf 15944596496403)) (node (lf 30239992635415) (lf 131951059927056) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 7084387493895012302902) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147507) (lf 6272559592575707807752) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944730714125) (lf 774708755769425936) (lf 134156257230956) (lf 15944730714125)) (node (lf 16980091067) (lf 14630469656) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 138552827412566) (lf 876645) (lf 876645)) (node (lf 1153060609606975724) (lf 1044916484389896204) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 127553281785876) (lf 4630683653)) (node (lf 100617059377319) (lf 12215148598) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 6862963506918730334248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 882810540257738772) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 3522881) (lf 6174670884) (lf 3154255887)) (node (lf 12617883818) (lf 85771570872336) (lf 12617883818) (lf 12617883818)) (node (lf 64327403610181) (lf 119858310889516) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132188991568) (lf 1062952873400983612) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14295408773) (lf 3260771) (lf 107764756545596) (lf 14295408773)) (node (lf 31339772715033) (lf 9298239956233342550032) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626072694859) (lf 9298167919530025418806) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077785) (lf 891787497707962376) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 846764701413228692) (lf 100066497314840) (lf 118753162035256) (lf 846764701413228692)) (node (lf 516155) (lf 6346436651858344083484) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 9298122896727891165262) (lf 1990891) (lf 1990891)) (node (lf 909375) (lf 93464662720524) (lf 909375) (lf 909375)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 7969939277134040809492) (lf 11208351879)) (node (lf 31338833174537) (lf 1135009371618508858) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 837761897721184296) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 107758515421220) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3244363) (lf 115459861659686) (lf 44531361898505)) (node (lf 855780147877691534) (lf 9297915697060171284496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 1008900882584829996) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255332435) (lf 972888576562495562) (lf 8255332435) (lf 8255332435))) (node (node (lf 31337759301641) (lf 3408241) (lf 129755526299716) (lf 31337759301641)) (node (lf 94905178124558541550665770) (lf 837764092583575576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 116561118134336) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 97865662087176) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 864780749122306076) (lf 9002983988851651575868) (lf 1319063)) (node (lf 1153027620231151776) (lf 9297933718055750565916) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 9298240000213807661152) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 103358120001548) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 92918464454791) (lf 3375405) (lf 13556596772) (lf 92918464454791)) (node (lf 32438747504683) (lf 16912449571) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 9298113868637915480104) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104396091565) (lf 105014769614890) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812111379) (lf 3277139) (lf 11409260586) (lf 1812111379)) (node (lf 133602945163411) (lf 7084369458605781860368) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415315) (lf 113261375242286) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867093) (lf 1062977062656868447) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 3187075) (lf 15838576720) (lf 6107144219)) (node (lf 35738222026781) (lf 12214255640) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 117661569302606) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 891787499184635912) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214797329) (lf 981877088682983464) (lf 7969939304621831503942) (lf 2214797329)) (node (lf 15369674949) (lf 8855274910680699322396) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 891787499385962504) (lf 16577798375) (lf 16577798375)) (node (lf 1157563658807279808) (lf 118753162035212) (lf 1157563658807279808) (lf 1157563658807279808)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 1044950569250865164) (lf 90117)) (node (lf 6510092321) (lf 1134999476013858856) (lf 8560235117180634153034) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 8265006121918684200988) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 972882532000006152) (lf 16577781959) (lf 16577781959))) (node (node (lf 92368171745412) (lf 3506479) (lf 15570108452) (lf 92368171745412)) (node (lf 90068884532267569981440010) (lf 1008919577168183374) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410953392339) (lf 6862972516317008347180) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980484269) (lf 12819333180) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 3424599) (lf 93464662835242) (lf 10134659219)) (node (lf 16443138197) (lf 105562780467216) (lf 16443138197) (lf 16443138197)) (node (lf 8191327264458147414166) (lf 131953073193006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781798484) (lf 74770548883464) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361555) (lf 3539325) (lf 129756465823826) (lf 10537361555)) (node (lf 35738221912093) (lf 1135007169977434136) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555800657) (lf 138552290541646) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792889672658419772) (lf 945830694713180168) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335443) (lf 3293453) (lf 93468420816916) (lf 1335443)) (node (lf 10773096719422698307588) (lf 94568939716652) (lf 9003056058540317540434) (lf 10773096719422698307588)) (node (lf 12175328513094792527882) (lf 954848890963263516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461608) (lf 115455096930316) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 24740152582155) (lf 3473723) (lf 1098986069003108388) (lf 24740152582155)) (node (lf 24741897609229) (lf 774698303697911824) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610195) (lf 9297996777246626889772) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040714415) (lf 1564764) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 12616958008) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 9298086833846011674640) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509781) (lf 9298023804341949300790) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 7453151213295266594824) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569877) (lf 927831143100301328) (lf 972880879511109688) (lf 51131384569877)) (node (lf 12953559197) (lf 963883575726948376) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 131956428636256) (lf 942187) (lf 942187)) (node (lf 1153060609204256956) (lf 111055640756236) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 107762072748165) (lf 3490073) (lf 81370034929684) (lf 107762072748165)) (node (lf 100617059360903) (lf 100066497855542) (lf 100617059360903) (lf 100617059360903)) (node (lf 1933514) (lf 8264916056523206393896) (lf 1933514) (lf 1933514)) (node (lf 15906726091) (lf 972882532805312532) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 3260741) (lf 127550328897572) (lf 11745239183)) (node (lf 15839232173) (lf 8855139796094808195088) (lf 15839232173) (lf 15839232173)) (node (lf 64327672045589) (lf 8265069181109560524844) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507124990184) (lf 107758515617860) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3691192343) (lf 3228009) (lf 118759872987196) (lf 3691192343)) (node (lf 66524816023577) (lf 10469212184) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 8265006138411358617658) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 1044909887320260616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270359) (lf 113260637044760) (lf 1098993765584617528) (lf 270359)) (node (lf 1564855) (lf 7822176177757792567324) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 9298140914424935563348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 12616957964) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 93462246801444) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 1080969474624847936) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 9298023796645367906344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314358828) (lf 115454224359460) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10035389081661512728588) (lf 3457359) (lf 134151559610406) (lf 10035389081661512728588)) (node (lf 1466419) (lf 94567664025616) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 7084387489496965791790) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662547) (lf 118753631862864) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 3178869) (lf 129755660517446) (lf 48929945329673)) (node (lf 103916399583387) (lf 1008900880973791256) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 12885884992) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315739) (lf 111059801817096) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 1080953531236483100) (lf 9002956971651933814852) (lf 1564827)) (node (lf 680003) (lf 8043564128240474112028) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 860268901815189512) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 6174474252) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 1099005860212703244) (lf 155659)) (node (lf 12953329809) (lf 837764099630121004) (lf 9003056054142271029322) (lf 12953329809)) (node (lf 127008023109831) (lf 113260167282716) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 74773166784520) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3277107) (lf 108856349229092) (lf 2885787659)) (node (lf 102815948431499) (lf 1080981569252753494) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410819158163) (lf 8264925065921484406828) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584210991) (lf 13289119814) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 3178841) (lf 972870983906623530) (lf 12013723795)) (node (lf 134153036513428) (lf 864770301345923088) (lf 134153036513428) (lf 134153036513428)) (node (lf 1777753) (lf 954858786567913518) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 74772159496200) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627475) (lf 3506559) (lf 129756868477016) (lf 12550627475)) (node (lf 11658900734477227884572) (lf 12885426200) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 106390194929471083827036192) (lf 131955623329876) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139105067245805) (lf 9932275724) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3440913) (lf 107762072190996) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 11678277678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772278987) (lf 981870488727535644) (lf 15772278987) (lf 15772278987)) (node (lf 131957033566376) (lf 129749620613132) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9887652990688889487364) (lf 3277117) (lf 111056043720740) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 963849490866044944) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 8265006130714777223212) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129856913489) (lf 15839256684) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981046451145187332) (lf 3473761) (lf 655416) (lf 10182981046451145187332)) (node (lf 1107989974220161190) (lf 8265105194513416765456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034163414) (lf 123157516910646) (lf 15034163414) (lf 15034163414)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 1008895936393117712) (lf 945863679390810168) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 1008926169741606936) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 138554572243056) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 127550328438796) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 8560172037099036901396) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 927843788759089210) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 6863008542915004121128) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 1062930883168428052) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3211591) (lf 1099008059235991588) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 6862945479326081286160) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311307530437) (lf 954857687056285740) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 108864469598278) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 3195245) (lf 134153036005436) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 1134992876326060056) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1126021967331868826) (lf 113262180548666) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 113643749955257345633878072) (lf 6936723444023752441864) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 221199) (lf 10939727896) (lf 134148203970616) (lf 221199)) (node (lf 11806492703664705601592) (lf 94568469331996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 981902374564741206) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 655372) (lf 2056383) (lf 2056383)))) (node (node (node (lf 22541666164743) (lf 3260711) (lf 93464662720548) (lf 22541666164743)) (node (lf 11342758024) (lf 13825761358) (lf 11342758024) (lf 11342758024)) (node (lf 62128917192721) (lf 119858042454056) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484331) (lf 12818546724) (lf 16980484331) (lf 16980484331))) (node (node (lf 87970662170760) (lf 3211601) (lf 97867943788586) (lf 87970662170760)) (node (lf 12550856883) (lf 8043555114444149587984) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587207) (lf 105564793733166) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 1044950569250971730) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054144109948558278664) (lf 3342709) (lf 13556744266) (lf 84628054144109948558278664)) (node (lf 7010609527555859234970) (lf 864786790262095896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492372788973043740) (lf 9298113881832055013440) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 9127559176) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 837761900606865448) (lf 1098986069003305028) (lf 1564815)) (node (lf 1728707) (lf 7822239228152575868956) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 860280996443275272) (lf 7986815079) (lf 7986815079)) (node (lf 8657838145) (lf 972880879511109644) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 891794094777729044) (lf 1204357)) (node (lf 1335331) (lf 11543273516) (lf 118753430536272) (lf 1335331)) (node (lf 1035941177349128326) (lf 123155772080156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820840) (lf 1098983321566609416) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033385995) (lf 3424567) (lf 118753161838628) (lf 5033385995)) (node (lf 129205167055019) (lf 119857707155546) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 100067101294636) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194347) (lf 655423) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 3359067) (lf 11945836594) (lf 14161436819)) (node (lf 1499191) (lf 117657408552976) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 8855446057362144362542) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547861) (lf 1062924286097981448) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698373275) (lf 89619861536784) (lf 16375513180) (lf 14698373275)) (node (lf 139101174472891) (lf 13825064984) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752589668512) (lf 123159664394326) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224719037) (lf 81369229328396) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 115458653700116) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 95665565229102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772246155) (lf 9298167905236374257692) (lf 15772246155) (lf 15772246155)) (node (lf 7315742795) (lf 12819005460) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3440961) (lf 1098989367538040868) (lf 1171471)) (node (lf 59927477723149) (lf 6346382602065745772560) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076869) (lf 113261241024556) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577312605488510992464) (lf 1044932977064927282) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537312389) (lf 3162467) (lf 15570108472) (lf 10537312389)) (node (lf 35737953558569) (lf 9298140877041540218896) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978131) (lf 927841586850152502) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528440295513) (lf 74770549080072) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 103914386186389) (lf 107213658325016) (lf 945866977925742648) (lf 103914386186389)) (node (lf 139100905906333) (lf 1135030259721961496) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 8043744299713359953998) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 11408850956) (lf 974959) (lf 974959)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 972858889278717972) (lf 10134560903)) (node (lf 31338833174565) (lf 1008908582051905594) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644899552838074382) (lf 102265856147496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930667) (lf 105015306240036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 3342663) (lf 107763280150566) (lf 1187857)) (node (lf 96218744414351) (lf 8043537100045640073232) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 8265123224305089069100) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679219) (lf 1062958370959122502) (lf 7852679219) (lf 7852679219))) (node (node (lf 13745439023113) (lf 3342701) (lf 118760409858116) (lf 13745439023113)) (node (lf 67623924949035) (lf 1008898681950502936) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 138550948364346) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 7453250292487068925960) (lf 8389615707) (lf 8389615707))) (node (node (lf 778255) (lf 774708756574732316) (lf 972880879779774524) (lf 778255)) (node (lf 141300197728417) (lf 8264916049926136627228) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315693605) (lf 9298167939321234718810) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 15570108428) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740061023700435124228) (lf 3162411) (lf 12616957988) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 16107462768) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513271053890756624) (lf 138549740404776) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175177957) (lf 12819152934) (lf 16175177957) (lf 16175177957))) (node (node (lf 10738606216) (lf 3162451) (lf 111062083518506) (lf 10738606216)) (node (lf 16308986035) (lf 9297933711458680799248) (lf 16308986035) (lf 16308986035)) (node (lf 103367511432038939215151126) (lf 8855301942174068244526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1044953867785855064) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 14496235600) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 1080959575597105176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1080969471739166784) (lf 778331) (lf 778331)) (node (lf 68727732019293) (lf 846751500763332616) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2214830097) (lf 11275624488) (lf 7748542346939895201862) (lf 2214830097)) (node (lf 1459221259480481796) (lf 102265050841116) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798631) (lf 105012487716872) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 111056849027084) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 81370034765844) (lf 1335431)) (node (lf 417827) (lf 981879287706239020) (lf 972892974407680082) (lf 417827)) (node (lf 58829979639883) (lf 8265069172313467502620) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028456) (lf 1564684) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624369291) (lf 3277113) (lf 972880879511109668) (lf 13624369291)) (node (lf 8633913990596238000266) (lf 131952335061104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 102266124582956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943823) (lf 14496235583) (lf 16040943823) (lf 16040943823))) (node (node (lf 46730922074131) (lf 3244381) (lf 118759201898546) (lf 46730922074131)) (node (lf 65424633258023) (lf 9664659472) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 837769594302578742) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 81372987424776) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069837) (lf 819744752043212816) (lf 972875381953134642) (lf 51129237069837)) (node (lf 103916399599773) (lf 15033171992) (lf 103916399599773) (lf 103916399599773)) (node (lf 942181) (lf 123159932829786) (lf 942181) (lf 942181)) (node (lf 9445872513900345131196) (lf 294924) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 129752305074196) (lf 4630814725)) (node (lf 96218610196615) (lf 927841589735833654) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463941) (lf 7084324435803647606824) (lf 15906463941) (lf 15906463941)) (node (lf 8255266859) (lf 882786897200971796) (lf 8255266859) (lf 8255266859))) (node (node (lf 5301739535) (lf 3547567) (lf 129749620490276) (lf 5301739535)) (node (lf 129754989961386) (lf 7600761199080276983824) (lf 129754989961386) (lf 129754989961386)) (node (lf 48933972254741) (lf 123156845821996) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 891820484734795844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954848892909928580) (lf 3309923) (lf 108864268189756) (lf 954848892909928580)) (node (lf 66524279136297) (lf 1134986279257047056) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626072694811) (lf 1080963974181027894) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528306077753) (lf 909801896485879816) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103364831715482) (lf 102265520603160) (lf 6174670904) (lf 103364831715482)) (node (lf 516151) (lf 6715371533333206204444) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 8265123242996786741326) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 1062942977795899404) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 8560235087493820203028) (lf 13355835527)) (node (lf 57728185999399) (lf 12886237248) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 9297996775047603634216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314408036) (lf 108864469516324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44531361882121) (lf 3260747) (lf 118758396592166) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 6420241635954756255760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771093) (lf 9298167914032467279916) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255332403) (lf 111057050501194) (lf 8255332403) (lf 8255332403))) (node (node (lf 48929945346057) (lf 3457393) (lf 134153572876356) (lf 48929945346057)) (node (lf 94905178124558541550665754) (lf 864785690750451736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 117660629778496) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 9127264264) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 10940022812) (lf 9003056046445689634876) (lf 1319055)) (node (lf 140750441922720) (lf 6715398554930970476572) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906709733) (lf 1135030259722158176) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 107756703383564) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 92918464454789) (lf 3457325) (lf 655396) (lf 92918464454789)) (node (lf 58827026571307) (lf 16912769148) (lf 58827026571307) (lf 58827026571307)) (node (lf 63227757748243) (lf 1008898683561574440) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177901) (lf 93464864456746) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 3293523) (lf 127554758180906) (lf 3422724115)) (node (lf 133603213598867) (lf 100065222246416) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415303) (lf 116559910174766) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306045013) (lf 666607512983797768) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3959644179) (lf 3219847) (lf 16375513168) (lf 3959644179)) (node (lf 68723839311931) (lf 927841584031383576) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 119860592590926) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 7748542312855034740744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346521) (lf 1008898686447255592) (lf 972886377337913414) (lf 4362346521)) (node (lf 14295801989) (lf 9297996768450533867548) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 909832137216704520) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 6174670860) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 1098993765584617484) (lf 155653)) (node (lf 10805813393) (lf 783720896249823267) (lf 9002956974950468698186) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 8855301932278463594524) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 972852292678778888) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368641532038) (lf 3522863) (lf 15838576676) (lf 92368641532038)) (node (lf 102816082665643) (lf 1080977171206242382) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092925651) (lf 7084333445201925619756) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298240007368016167084) (lf 12617244732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403094675) (lf 3473751) (lf 1044928579018096682) (lf 10403094675)) (node (lf 16443220117) (lf 7822284257551779889168) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002144061571222) (lf 11677925422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250566740) (lf 846751500762972168) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537361547) (lf 3359103) (lf 134154512400466) (lf 10537361547)) (node (lf 68723839311917) (lf 864793387331960856) (lf 68723839311917) (lf 68723839311917)) (node (lf 106389051217826615441096736) (lf 117661971955796) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 114852675792889672658288700) (lf 8707809033486695284744) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 97866467393556) (lf 7158066364012550996100)) (node (lf 10773348923201055662114) (lf 107213927415852) (lf 1098997064119582808) (lf 10773348923201055662114)) (node (lf 12175328519691862294538) (lf 9298113862040845713436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080992019110461608) (lf 118753631862796) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944059559941) (lf 3506491) (lf 909835981346619428) (lf 15944059559941)) (node (lf 59926403964965) (lf 819734300642705424) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369429) (lf 105564659515436) (lf 48933972369429) (lf 48933972369429)) (node (lf 8855513644349823500462) (lf 778332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046451145187346) (lf 3375457) (lf 13153894456) (lf 10182981046451145187346)) (node (lf 100617327796375) (lf 8265096187314162008080) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 113261912113206) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577880279) (lf 666607517010395144) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 954852740864573456) (lf 103360267518008) (lf 51131384569869)) (node (lf 16980123837) (lf 981902372551442456) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 15033368672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 5369004044) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3244315) (lf 846758099175309332) (lf 1105927)) (node (lf 127005875364007) (lf 1135007172595253302) (lf 127005875364007) (lf 127005875364007)) (node (lf 15839346884) (lf 774711502937882664) (lf 15839346884) (lf 15839346884)) (node (lf 15906726059) (lf 972858889748545556) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3293509) (lf 134148203970596) (lf 13892722831)) (node (lf 1433647) (lf 702640714760290320) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 8855364991469339918380) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541484) (lf 1044942872669577284) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838675991) (lf 3309929) (lf 12617220156) (lf 5838675991)) (node (lf 66524279021593) (lf 981870486713761816) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855771) (lf 8855301948771138011194) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950812216) (lf 1062924286098178056) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270351) (lf 117658683621400) (lf 1044953867785797688) (lf 270351)) (node (lf 1564847) (lf 8264898035527627112476) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 8855446078252865290324) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 13153894412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122313) (lf 3162407) (lf 846770192460890148) (lf 1122313)) (node (lf 57728185999369) (lf 105564055994432) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192783) (lf 113260972589096) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 115461539381284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035389081661512728584) (lf 3490127) (lf 91264834273318) (lf 10035389081661512728584)) (node (lf 11289920815357227327522) (lf 7600833256674315042832) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098995421161226388) (lf 102266258800686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 12818546768) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846101) (lf 3195253) (lf 134153707094086) (lf 48932092846101)) (node (lf 138001394393259) (lf 94566053412888) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861204) (lf 138551351017536) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846315707) (lf 9127460872) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 89620667629596) (lf 972885277826285636) (lf 1826971)) (node (lf 1614019) (lf 8855220867485170778140) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 666607518017028104) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 127550328602636) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 765693303332306964) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 864785697394393132) (lf 972892974139195472) (lf 15100813457)) (node (lf 118211393151111) (lf 116558702215196) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642343) (lf 1044909887320743944) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 3309875) (lf 111055640920100) (lf 5033271307)) (node (lf 129205167038635) (lf 117658683899990) (lf 129205167038635) (lf 129205167038635)) (node (lf 133604958691475) (lf 783720901215895596) (lf 133604958691475) (lf 133604958691475)) (node (lf 7449960527) (lf 13288333382) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 3211609) (lf 93464663031850) (lf 14161207443)) (node (lf 16376021140) (lf 9298023783451228373008) (lf 16376021140) (lf 16376021140)) (node (lf 53332287348821) (lf 8265105211006091182126) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461525) (lf 945830694041518088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111123) (lf 3539327) (lf 134154915053656) (lf 14698111123)) (node (lf 12953559227) (lf 981890277923356696) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441441) (lf 14228062292) (lf 141302345441441) (lf 141302345441441)) (node (lf 139105067245757) (lf 81367618715660) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 108861583835156) (lf 2483101701)) (node (lf 1368103) (lf 1080959575597105187) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 9298140883638609985564) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 105013292859412) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605194) (lf 3350935) (lf 945866977925742628) (lf 9887652997286160605194)) (node (lf 33538124849165) (lf 1008885487810838544) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 8855301941074556616748) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926084186217) (lf 15838576735) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537312403) (lf 3490145) (lf 14093533240) (lf 10537312403)) (node (lf 1107989974220161174) (lf 963849493148254224) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15034163412) (lf 131953610063926) (lf 15034163412) (lf 15034163412)) (node (lf 16577650871) (lf 747672307484622856) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 1080953530431176720) (lf 972885277557686328) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 1135026961187029016) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 16912449656) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 134148203511820) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 7453376399873705295892) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 954865386523361338) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523106831) (lf 100066832859176) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 1098983322371915796) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3227975) (lf 93469628776486) (lf 13892706439)) (node (lf 11142328850567594852390) (lf 7084306408210998558736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704738771155) (lf 9298113870836938735660) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986913395) (lf 945864779774967878) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159239) (lf 3244397) (lf 108864805060676) (lf 12282159239)) (node (lf 1531963) (lf 774711497837576216) (lf 1531963) (lf 1531963)) (node (lf 1126021967331803290) (lf 123157785346106) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056315) (lf 93467615510536) (lf 2056315) (lf 2056315))) (node (node (lf 778267) (lf 13087211544) (lf 1062977062656868408) (lf 778267)) (node (lf 96718788228421268288241696) (lf 7600833263271384809500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 9298140915524447191126) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 14093533196) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13745036271621) (lf 3309863) (lf 1062942977795899428) (lf 13745036271621)) (node (lf 15570641062) (lf 14631067738) (lf 15570641062) (lf 15570641062)) (node (lf 1513271053890756686) (lf 123156577386536) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127639725) (lf 6376095780) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731948680) (lf 3244369) (lf 11408965674) (lf 9731948680)) (node (lf 12282388627) (lf 8264916043329066860560) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 7822284274044454305838) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 129755928952906) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 11677319192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441811996) (lf 8043744292016778559552) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9298289549712696230074) (lf 127552476479496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627507527822) (lf 864783498371137576) (lf 8707908145663846449220) (lf 8191210140627507527822)) (node (lf 1613893) (lf 8264961085922410414108) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 12818907144) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 103360267517964) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 909808493555646484) (lf 1335429)) (node (lf 303139) (lf 13087637548) (lf 1044953867785797712) (lf 303139)) (node (lf 1035945575395639430) (lf 131951865233436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 81370235961356) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3506487) (lf 6174474276) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 1135026963804553306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056162730178) (lf 8264961094718503436332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194343) (lf 1564752) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 103366038880306) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 119856431841296) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 1008901982096457774) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041812513980628) (lf 1098953083653816328) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8043618171440365453450) (lf 734172510832263184) (lf 129757942218856) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 14227767320) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909216) (lf 131955757547606) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304224653501) (lf 945837291111350284) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 118757188632596) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 837769597188259894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1134992876326813724) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 9932890132) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973579) (lf 3473729) (lf 115454224498724) (lf 1140973579)) (node (lf 11068532865973856059404) (lf 6420169578360718196752) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672078421) (lf 116559775957036) (lf 64327672078421) (lf 64327672078421)) (node (lf 13577380161132323242064) (lf 1062947375842844722) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 117108525670533) (lf 3195235) (lf 15838576696) (lf 117108525670533)) (node (lf 35737953558553) (lf 1008885489422041104) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 8265123229802647207990) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440295481) (lf 846751500763168776) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 846764701413228692) (lf 94568939094040) (lf 111056849027128) (lf 846764701413228692)) (node (lf 9298023808194401632412) (lf 131949449314328) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892547) (lf 8855401038958056620110) (lf 1892547) (lf 1892547)) (node (lf 974943) (lf 846770192460890124) (lf 974943) (lf 974943)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 81370035126292) (lf 11208302727)) (node (lf 22542605918217) (lf 1080966176089964602) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 7822257249148155150376) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792478765) (lf 12818251812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 3162443) (lf 108862791794726) (lf 9346855575561)) (node (lf 131403384971431) (lf 8264898028930557345808) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 9298140892434703007788) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896979) (lf 111063492853834) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759301653) (lf 3285391) (lf 13154091076) (lf 31337759301653)) (node (lf 67623924883483) (lf 783720896249823256) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555816989) (lf 8043744288718243676218) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 7748398197666958622728) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 819744752848519196) (lf 8560262131081817030716) (lf 86441664369572614215221262)) (node (lf 106115624304800) (lf 8855211860285916020764) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 1135026961187274842) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 15838576652) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740061028098481635332) (lf 3244331) (lf 13153894436) (lf 9740061028098481635332)) (node (lf 15570641032) (lf 16107044931) (lf 15570641032) (lf 15570641032)) (node (lf 1728595) (lf 8265096200508301541416) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 12819185706) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 3195219) (lf 11409162282) (lf 1204243)) (node (lf 16308920467) (lf 95667175669776) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215052822) (lf 864786794020339758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867123) (lf 1062968266563772504) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 3506553) (lf 753744) (lf 1269787)) (node (lf 1548349) (lf 95665565057048) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1135012667536113728) (lf 778327) (lf 778327)) (node (lf 68727732019261) (lf 74772965163016) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 4362346525) (lf 11274838056) (lf 7969903275824812474438) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 7600896313666168111132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 882810539452432392) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 1098989367538040844) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1044916484390027284) (lf 1597575)) (node (lf 1368227) (lf 1008900885470511148) (lf 9002984000946279481426) (lf 1368227)) (node (lf 50033081278475) (lf 8855364982673246896156) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789404841) (lf 778252) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3359035) (lf 103360267517988) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 1135039058432458864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 7600896322462261133356) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 14497079384) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 3277149) (lf 11946131506) (lf 46731190509587)) (node (lf 65424633159703) (lf 138548129792016) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 105565330604086) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147447) (lf 6936642379230459625480) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 837759150552727568) (lf 882808885621522488) (lf 18143888187405)) (node (lf 139100906021037) (lf 16107044888) (lf 139100906021037) (lf 139100906021037)) (node (lf 827459) (lf 131956025983066) (lf 827459) (lf 827459)) (node (lf 1153060609606975676) (lf 97859890610188) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000343173) (lf 3326229) (lf 134150351650836) (lf 10000343173)) (node (lf 127005338443943) (lf 963870386754863158) (lf 127005338443943) (lf 127005338443943)) (node (lf 15839346884) (lf 94569274638376) (lf 15839346884) (lf 15839346884)) (node (lf 7181262891) (lf 909808494965243924) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3178821) (lf 115454895603748) (lf 5301985295)) (node (lf 15839109290) (lf 7822122127965194256400) (lf 15839109290) (lf 15839109290)) (node (lf 64327403610133) (lf 131952938975276) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 909834883244310596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 3342691) (lf 111063291478076) (lf 1237015)) (node (lf 66524279136281) (lf 783712100156669976) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 1135007169977974838) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 74772159692808) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103364630364308) (lf 105564055535640) (lf 127550328799288) (lf 103364630364308)) (node (lf 516143) (lf 6862945485923151052828) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 9298167932724164952142) (lf 1925283) (lf 1925283)) (node (lf 2105595) (lf 1098971775351734284) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 1044916484390486036) (lf 11208417415)) (node (lf 57727112241161) (lf 927847087293972544) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 105564391079976) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429734148749317144620) (lf 108858027065380) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44532435656717) (lf 3293515) (lf 11140825126) (lf 44532435656717)) (node (lf 1071961176664260750) (lf 6715389541134645952528) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 1135001672419835948) (lf 134704470204565) (lf 134704470204565)) (node (lf 7718199347) (lf 1044946171204460618) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143619751945) (lf 3482023) (lf 13288210502) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 11543085080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 119859653066816) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 103363220307976) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 927831143905607708) (lf 972885277557784644) (lf 1564833)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1135039055815180400) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 5369167884) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 756683911430455428) (lf 3359023) (lf 14093533220) (lf 756683911430455428)) (node (lf 58827831894059) (lf 16912449603) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 9298167911833444024360) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980484325) (lf 1044928579018416170) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 3391829) (lf 129753781469226) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 819734305072136208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 117659421818926) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936103172250681444) (lf 74769206706184) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6107127827) (lf 3375485) (lf 118761349382226) (lf 6107127827)) (node (lf 33539064438813) (lf 981884780365135896) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 123159127523406) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 909801897694150664) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830169) (lf 1080956280485314600) (lf 972888576092667978) (lf 6509830169)) (node (lf 15369543813) (lf 105563585773596) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 909801897895477256) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 129749620490252) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 127550328897548) (lf 90119)) (node (lf 12953329821) (lf 783720897659125804) (lf 1044946171204436042) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 864776898415689756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 74772965220360) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368641532036) (lf 3162419) (lf 16375513124) (lf 92368641532036)) (node (lf 96218878664843) (lf 1135020366734786638) (lf 96218878664843) (lf 96218878664843)) (node (lf 118211795902611) (lf 95669054717996) (lf 118211795902611) (lf 118211795902611)) (node (lf 1957999) (lf 13154902084) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3490135) (lf 7969840210036866383914) (lf 12013707411)) (node (lf 12617924756) (lf 8043645186436697161744) (lf 12617924756) (lf 12617924756)) (node (lf 9076798002144061472918) (lf 138550143057966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576213) (lf 891787497707765768) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550643867) (lf 3383707) (lf 14496268376) (lf 12550643867)) (node (lf 68723839311901) (lf 12482723864) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537184) (lf 119860995244116) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672121417788) (lf 1062924286098636808) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3375377) (lf 9932570644) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1135001675037114412) (lf 1099005860212703324) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 8043744272225569259548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542568) (lf 6376095756) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 24740957921293) (lf 3522875) (lf 945864778902454308) (lf 24740957921293)) (node (lf 33538124898317) (lf 864770297587499024) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 7600923344060025405484) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 15570821224) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 3408225) (lf 13288128568) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 8855391997673941401616) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687700) (lf 116560447045686) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577880247) (lf 7748299118475156291592) (lf 16577880247) (lf 16577880247))) (node (node (lf 85835946946058649289785356) (lf 963859940119330832) (lf 1044938474622779448) (lf 85835946946058649289785356)) (node (lf 106115557073053) (lf 1008923970718318616) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892581) (lf 138553498501216) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 115454224138252) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 7748515297854340235284) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 864793393975787578) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1933508) (lf 9297933724652820332584) (lf 1933508) (lf 1933508)) (node (lf 16040943819) (lf 81370236551188) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3342661) (lf 1062977062656868388) (lf 11745222795)) (node (lf 25841409253391) (lf 9297861653864642740240) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 8043735273822407524396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541480) (lf 1062957271447494724) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3691175955) (lf 3342697) (lf 127555966140476) (lf 3691175955)) (node (lf 11511056563710617518104) (lf 1008892084880637976) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1126021967331868874) (lf 864793391090106426) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 113643491687329514818043960) (lf 1098953083654012936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 778273) (lf 117660831105048) (lf 1062968266563715128) (lf 778273)) (node (lf 1581121) (lf 756690507358601244) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 9298167936022699835476) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 13288128524) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13745036271623) (lf 3211559) (lf 93463857414180) (lf 13745036271623)) (node (lf 10920940896786378440712) (lf 107215269593152) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 53331750412305) (lf 116559507521576) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177963) (lf 115455096930340) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389081661512712200) (lf 3539279) (lf 7969840207837843128358) (lf 10035389081661512712200)) (node (lf 11289920813158002606098) (lf 7822194185559232315408) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098997070629994644) (lf 8855274920576303972398) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577880275) (lf 972892974609006674) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846089) (lf 3277173) (lf 13556645962) (lf 48932092846089)) (node (lf 102816351084699) (lf 819750793317302296) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839366271999406669852) (lf 7896134310629814681664) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250203) (lf 115457848393736) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 1134996726765027356) (lf 8560262135479863541828) (lf 1237135)) (node (lf 1630403) (lf 783712105122873372) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 105012487553032) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969249) (lf 134148203675660) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 9932406804) (lf 1106053)) (node (lf 15101075617) (lf 11543085091) (lf 115454895603792) (lf 15101075617)) (node (lf 1035945575865442498) (lf 117658213859356) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642341) (lf 1062954524547579912) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033287691) (lf 3326259) (lf 5369167908) (lf 5033287691)) (node (lf 129204227498123) (lf 1008926174237950042) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605361377491) (lf 9297942734051098345516) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449927727) (lf 13557555274) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 3227993) (lf 1062942977796210730) (lf 12013756563)) (node (lf 134153036513428) (lf 113259361976336) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526426882133) (lf 963865985822670894) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 74772964802568) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 92369916026920) (lf 15570108508) (lf 12550627467)) (node (lf 106115557187757) (lf 1008911876090232856) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589668568) (lf 138552693194836) (lf 140752589668568) (lf 140752589668568)) (node (lf 139105067180221) (lf 882786895388639244) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630585349) (lf 3490065) (lf 111060607123476) (lf 4630585349)) (node (lf 30239724216359) (lf 1080959575597277230) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 8855446047466539712540) (lf 15772377291) (lf 15772377291)) (node (lf 7449976939) (lf 81370236092436) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 3375425) (lf 111056849027108) (lf 9887652997285959254020)) (node (lf 59927477723173) (lf 79172890460176) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 864785694508711980) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695761) (lf 16376127604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670547) (lf 3514795) (lf 14496235576) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 8265123208911926280208) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 12214796342) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 9127100424) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663780156267462668) (lf 1134996725959720976) (lf 1098986069003108408) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 1080987063388209176) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 8265096221399022469198) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 11140382732) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 8560181044298291658772) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 963872585778118714) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 8264961092519480180776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 1564708) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3260743) (lf 11140530214) (lf 13892968591)) (node (lf 11142328850567594852366) (lf 92368640737296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307530389) (lf 8265105209906579554348) (lf 119311307530389) (lf 119311307530389)) (node (lf 8255348851) (lf 108858027245638) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642887) (lf 3260781) (lf 13153992772) (lf 14429642887)) (node (lf 33539064487979) (lf 11274616856) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 131953878499386) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615731) (lf 6567806576947399835656) (lf 8389615731) (lf 8389615731))) (node (node (lf 188431) (lf 138549404860440) (lf 972880879511273532) (lf 188431)) (node (lf 11806492703664705601568) (lf 7822194192156302082076) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 1008923972329013334) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 14496235532) (lf 2023615) (lf 2023615)))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 11945787428) (lf 22541666230281)) (node (lf 127554691580040) (lf 15033720928) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513262256791076880) (lf 131952670539816) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906726061) (lf 127550328922148) (lf 15906726061) (lf 15906726061))) (node (node (lf 10738606222) (lf 3260753) (lf 103365502009386) (lf 10738606222)) (node (lf 16308953267) (lf 8855211853688846254096) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 7896071250339426730030) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252196339615170568) (lf 3375481) (lf 134153975529546) (lf 84628054252196339615170568)) (node (lf 9224227824150620029082) (lf 954858784151683096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8855446067257749012544) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 129751499767816) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 878307491728326696) (lf 9003056050843736145988) (lf 1318945)) (node (lf 1459221260487139394) (lf 819740902141902876) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274535) (lf 9127583752) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 1044942872669356044) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 81369229459476) (lf 1138823)) (node (lf 319523) (lf 927836092177694764) (lf 127550328897616) (lf 319523)) (node (lf 8486466157489704943750) (lf 10469965852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 105014769303564) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476787339) (lf 3522871) (lf 127550328602660) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 123156242038880) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929188018558074372242) (lf 819749698234925100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194319) (lf 778320) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 3490139) (lf 11946033202) (lf 1220629)) (node (lf 65424767508531) (lf 123154966773776) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526426882073) (lf 1080959576134516782) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 666607514057605128) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 756694357259911184) (lf 134155988795496) (lf 1286173)) (node (lf 12685107357) (lf 14362001432) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 14362280022) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 81370034634764) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 9932865556) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461643) (lf 6715389554328785485864) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960523) (lf 105013293023252) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973575) (lf 3506497) (lf 118753162035236) (lf 1140973575)) (node (lf 130304812884139) (lf 7084252365015470014480) (lf 130304812884139) (lf 130304812884139)) (node (lf 51133264076821) (lf 117659287601196) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577380161132323209296) (lf 1044938474623066172) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14295474325) (lf 3228003) (lf 16375513144) (lf 14295474325)) (node (lf 66524816023607) (lf 9298167898639304491024) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 1008906380142968886) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122617) (lf 882780298319003656) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 87971467575444) (lf 107213926793240) (lf 115454224498744) (lf 87971467575444)) (node (lf 532543) (lf 138546787581976) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 963883578008715342) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 93463857414156) (lf 909407) (lf 909407)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 1044916484390387732) (lf 13355786375)) (node (lf 57727112241189) (lf 102265521111098) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 8264979106917989695528) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930661) (lf 107764957872164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44531361898509) (lf 3195211) (lf 11140726822) (lf 44531361898509)) (node (lf 131403384971407) (lf 756683910288834576) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771141) (lf 8855446056262632734764) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896947) (lf 945866978798223434) (lf 7986896947) (lf 7986896947))) (node (node (lf 48929945346069) (lf 3375473) (lf 127556503011396) (lf 48929945346069)) (node (lf 94902964506261946789871642) (lf 819749693805658136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605909) (lf 113262583201856) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332443) (lf 765686709618032648) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319067) (lf 837759151358033948) (lf 8707836083671761879100) (lf 1319067)) (node (lf 140750441922748) (lf 774704905868115996) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1080987063925211232) (lf 7852564517) (lf 7852564517)) (node (lf 2105473) (lf 16375513100) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061028098951421956) (lf 3309867) (lf 13288128548) (lf 9740061028098951421956)) (node (lf 1400875) (lf 1335416) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 8855392010868080934952) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980517101) (lf 891817740988891178) (lf 16980517101) (lf 16980517101))) (node (node (lf 1543675923) (lf 3227987) (lf 118758665027626) (lf 1543675923)) (node (lf 133603213631667) (lf 8264925050528321617936) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 9298023799943902789678) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867109) (lf 127550328922204) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959660571) (lf 3539321) (lf 15570108496) (lf 3959660571)) (node (lf 35738222026797) (lf 837769590141796376) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 116562057658446) (lf 778319) (lf 778319)) (node (lf 70926889558109) (lf 846751502910849032) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6509830173) (lf 963862690173468712) (lf 972886377069412422) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 8264979100320919928860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 882780300131205128) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 115454224498700) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1098959680723779604) (lf 1204363)) (node (lf 1400995) (lf 1008913530458210348) (lf 1044950569250947154) (lf 1400995)) (node (lf 12175328519692063694914) (lf 8043735265026314502172) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789388457) (lf 103360468844556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 909820593553129611) (lf 3391803) (lf 1044942872669356068) (lf 909820593553129611)) (node (lf 1417261) (lf 702640708586242064) (lf 1417261) (lf 1417261)) (node (lf 51133264076883) (lf 8264979109117012951084) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911055) (lf 14496292952) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496389) (lf 3293533) (lf 129754318340146) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 7822347307946563190800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769369) (lf 8043645207327418089526) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986896983) (lf 7231790284410349322248) (lf 7986896983) (lf 7986896983))) (node (node (lf 33537050976269) (lf 864780748316999696) (lf 909830483788398648) (lf 33537050976269)) (node (lf 139100906021021) (lf 983064) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 14630715482) (lf 876647) (lf 876647)) (node (lf 1153060609606910140) (lf 3758391308) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 13221568645) (lf 3375385) (lf 846758097833099284) (lf 13221568645)) (node (lf 100616656707719) (lf 981884785264377910) (lf 100616656707719) (lf 100616656707719)) (node (lf 1654980) (lf 7822194198753371848744) (lf 1654980) (lf 1654980)) (node (lf 16040960235) (lf 105013293219860) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3195205) (lf 1044950569250865188) (lf 9731956875)) (node (lf 129754989961386) (lf 8043483056850111528976) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045637) (lf 11543707692) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 945863680263340100) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910035) (lf 3178857) (lf 12617121852) (lf 1677910035)) (node (lf 35737953443865) (lf 819740897712504856) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 105565599039546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 945830694041714696) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103364831715476) (lf 107215269134360) (lf 129749620490296) (lf 103364831715476)) (node (lf 1581247) (lf 7084306414808068325404) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 9298239990318203011150) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 11945787404) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 11140382756) (lf 13355901063)) (node (lf 31338833158153) (lf 981890282822516800) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 7822284270745919422504) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314407980) (lf 111057050353700) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10035172900632860393480) (lf 3342667) (lf 127554489745446) (lf 10035172900632860393480)) (node (lf 1071961176664227982) (lf 6862963493724590800912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098997070630109380) (lf 7084369475098456277038) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577896691) (lf 1062960569982378058) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338296188949) (lf 3506545) (lf 118760544075846) (lf 31338296188949)) (node (lf 103916399648939) (lf 954857684640038936) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 123158187999296) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 107761266884616) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269911) (lf 981874339434151964) (lf 7969939303522319876164) (lf 1269911)) (node (lf 581699) (lf 95667980976156) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1564767) (lf 15638241477) (lf 15638241477)) (node (lf 8658067521) (lf 115454224302092) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79174032212100) (lf 3408175) (lf 14496235556) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 963883580894396494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 1080956277599633448) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127590573) (lf 1062942977796333610) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570256915) (lf 3424597) (lf 134151828045866) (lf 5570256915)) (node (lf 12685041813) (lf 102264245534736) (lf 12685041813) (lf 12685041813)) (node (lf 135804116066455) (lf 119858445107246) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936103172250681428) (lf 765686706262343688) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107389979) (lf 3391869) (lf 14093615186) (lf 6107389979)) (node (lf 68723570860077) (lf 1008906378532012056) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 131955220676686) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 972852292208951304) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346513) (lf 92369916461096) (lf 111056849076298) (lf 4362346513)) (node (lf 1026937276495052932) (lf 7600923335263932383260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 105012487913480) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 134148203872268) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p37501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8843b0875b05f94d4e06580c700490fd61ee83f4a6a315c43f58586a0b340dc8a2819f1fa141263f5851b0abe04844df92d92699411e82484a3097a12e48235049a0b212c42569048a0b3416426291dea63f4d4498f8b4f066a313298fc33f263d4d465c58d1d0672317224bc3eb092d4d3e1e280c30d914d360fa8379269705dc0d55349832202fc0f653478bb6189a9a2c7e30a32157c4df934383ee24c40d5884d9176213299ac20326694d063b0836c8b1715c42c543ff807e0ffa99fc5fd0c4d2e9e28e85190a1e2e9a99ec6950d26170a99dc5710fc621a43a089ef925225c64b98970937f15c40fb855f0b0d26ce4df89b3068627ba4dfc345068226fa78ecf1d2676068c0d28efaa6773ca40cf8f0e9eef17f43114f1d9e3a3c140d08f76a6731efc3e28798a66f0f7401c812726060fd224bc6ef092d299e8ad903d095e461224bc113092d28065cf806f163527365008a67067e273299ac5710fd6161c96283cea6670fa432785c286df0f041b7533182121262997d32926554cb617e80250522063c1b8532b80aa093224ac57b0afa1252994c6050c021f52173c21b05cd4c9e1598f9aa64b0fac0848496a6471d841b7532187d6125a98fcb7906662e2a4a2c945102f248c40b531d807a020a98dc32f029a020a98cc3e70bf6104a938c21d0bfa092243ed27110f94c5e05c82d08daf17cc36b831b0b4a08d4407893c86e30f041b8531587821d841b85313830e06ea988c64f013a0a6a16fc3c505bd4c3e1df820707a94c3616d869d8d421a742e143f187ba0fc259dc21901160a02598c5170a2a36921edc7f707b52b165988ac50ab62cea985cf5b01b63f02984d0271eb6058c89753078fb61e12931c3e10c7a498c10c809505010fde2e883f6918b248c462530581fa00dc258928b2506049a41dc92310754c0e463883d915a20f2980c2090f931f243de8592a49316c42d9876c90eb181c92448698a32161a416c7f70b25051e23582010fce15c434583bd01720d34492892b130e2574427887d130a20b44ad92fd05a2038c07286b50d6e09dc2f78047011600a431a85c7050221dc43a892312da202449b8869001a169411a81470e4207543dd81750e9a0dc297fc7f7041e0f6297ec68b077a02e4167495992fe26044ac52fb818603ba97cc3ab25ef1fc41ec52f58d16196435a52f38fbe0f32978c5710fce11ac2c452ef84160f62976c3dd0ba20fca975c08b253d49ae2e7926a910f03cc41945958fee1652079c979110d03b607981db01d916562bc820f0b294ba606280eaa3e34ba42eb85d323e14ba685085cf21454b9e089849a863f0eec18f52e5902622fa961c3b725854b8e01783f285f3009492782f906594b8645792df930e21f296ec1dd03d603aa96dc5710b1206a496cc927108f260442352d78eba1d6c2e152d5a0f6435c12a8f64a5a7191c352424b843a092a924c21d24914b461df83daa59f072c07152cd8ebe1e7a965c68b0d6d117e2bf80cf08bd4b263b184890a954b1e06180eca58b22dc496c92f12594b0e10183d0a5831d640bf835aa57f0f043b486930fa94af62bd83c10ed61f520dfc20f07b506f60de81d7037d4a6e2d2929b0cc14aee26280fb02514ae62e68228a56f17d40278408a56b48d4959c0732563216c409c97b10254abe34c86c4a55b0abc11552ab8fda1e62954c65f254f253442e52a58cb6168c38152a39202261c41f52a18ef2198294fc02901b602aa94ec7fd11794a6e4a4897912654a663bc84c30e054a5e069807ea52b08540199294929b25b44a64807900e259c3815295856208aa949c72d02a20cb246ac8d512f22162113c03504320a8c2ec8226a523175401c84c507ed4a3e35e86bb0fa94a3625880fd02514a2e2eb822aa5131cb40a88504a50f07dc0ea8587109e261c492528582524a0e42f883992aa20e2940c0af24ff23544bc881aa4fb06840584975908624bc4ba527b8d2e1b1293cc1db03b20b7c3e6832e8d931a6416f40878ebe152a042c087001e0212331c5790b29197e33185990cbd1b0e36187c10d9149de3198660820b167c30a4103820a040c0f6445f8d46117a3d1c3c505b91e863d087bd0f4521be2bf845e901f203c437527590da234649188d0a4e71eec35b898524e3261c4ab48c992f223523fec7fd119149be4648979127d21ce4bc8872a4db232c46b52658c6a4992935c77b0cc123e640388f8a4d317b420349418c2e200640089409117201c44548cb9002232a933c8d912da23da433c86712f62222932c9490cc1498e211880b10ed498646a89791291497e3ed86b691bb25ec43342d9878a0b62405c80b11b949763f08744a4b7136492c486592f2219292cc3e507fd495e495925592ba20b2929c205036d49460a5814f0049493e0a6814900490f661df83d8a49b02e4072524b8d8a176c363524980c20932923c57b0852117a922c89d130e25f21e7c3b7079d490e03c807b0049490605380dea47f3ecc15890fca47b3e6c84282ab20c148ee1588fd69753146c28c850d175148e60ec81df0375007610e801d0b6a093a91bc1db03c206ea91ac215044d48ce3e187bd030e0dba918d1490d5e451a917c05900ba07b2916c3dd09760fc2915d22b245a00a40168f88a45b48ac78b80331df548ae0158031006e3bf2154c2a9055e4182914c2030799) (ReplayFast.packedGroup 6 0x1d4c29f53cb885215329e4c5d305624a549e3d2a70cc14ea60fb93a8a78b10a422f53c38eaa48b434582792723255c96f889d27220b3a9e0c0c501dd4efe4af86b6a77b10a49ddc1930ed615329dcc12103554ede3e685068d730d7413b87a28d671ae43d486b2a76b07d49d9c7e9079d4ec641788b6a75f030c3d153ad8fd60f3a386c67d0e1a1e629d5c1a120714ea697893a7a5b206b29d2c17903594e2e061938aa7471fac1e793a1a58a16229cfc0bb089d4e762ee8626a737256c35b535da6ba1c129ccc7a5079d258645c8960a72f08342c95395867e0f229c9d38d0b15210e42188b6a723072c1ae538f8b124e36496895ea7171a643d153898d461e8a9c3c69105a14e162ef85fb0c4d411e8238a66a7073da47af84b91ee14e06072930da61a1ada424d25510914dfe47c88c2a6fb1d4c29e495992b21e1a9bdc58726f31e1c9bbc955124d4dd69789373a4ae03929acc25d21054d264aa878687b70efc1ed533b918a214a997c05100a607b2996c80910a54c9e2ed8622a637075449c531781c61ad4986c83112c14c1634b8460a5eb17549af52f38d2e1afa975c0bb01c94b8e83a85d5210d4b6e3ee92bb8ac2161a95cc4ad20554a8634c82da914f229c49852998f0a173c3c341478782051a945c22126590be61e182f8a50f15c494342dd843a0b7293ec519267549e61e1931a8daf085c36b5269878a4c32931c21d265d49360fb92daa48308749ac48698fc621a2916c7db25e948a6018927c939b173c94c49b38b9e4a824c6c1f3248115ee2bd9348931702549314989936627324c3c2af264d26161de9316905b15e44164981876e4bca4bfc21526090fde1ee83f692f70f74971497985564baa4b9c1dd24f106fe3f981be92db0f7c9344967806e4a2a4aec215257124be01c92ba8447085411143d1876e0f42167c3bd059d0a0610c828085070864141427f843209fa213c3e1084d248e0ff924c8b1315c42c4440387be100a204c3df08110c861dd8320846b085c11a4233842e08ca11bc217046d0b461de82d085970ef4165442387c2108a191c3bb06450d661dc8358859b0ef41664229842a08a2112c215044908ae10a822a85d3086c17442e584360b9248bc3b724510f361db83cc87970edc1e543c9876e0f221f9c3dd07e522ee01c922c87df0f741f7447f87c611fa202c3df0809101e1ef840688fb0f8c23e453f8ae614fa227c577089d213e45d884e917322ec45c48a79176229a44bc8bb112d221645d8884906322ec41841d5925e0752425c92f1095239649788e4915b24bc48b482f925e20ba421c92f10850036456800c90c722b44314825915a209240cc8ad1031223e456888e9013248c404491f9246247a411c923104523ee49188fa92b725744ad48e392ba238a440c95d110121ee4ae887a91ff25cc47f490392e6240a4aac98112fd24564c0891491fb260447e489f9302227a49bc987126d20364c3880c9227261c4894901930e2402470c98711c122764c3889c9123261c448493d92aa259a48ec955123924464aa891091572554455489b92aa226a0c0c96d0301246e4b6891a91db25b447648d992da236240fc96d103d24364bd890c91d725ec475489992f6226242bc97910ad1fee4bc87fa91e725e447947bb931a1eea49dc9890f7524e64c587ba926f26143dd45a59272169249ac9370b4924ce49a85a490af24cc2d24855927a1692429c93b0b49075642a81d490a3214c0ea484f90ae0752422c85103a9203642781d4830321140c0400d901a0032404c80900192016402800c9007200c00647ff8ffe00323fdc7fb00194ab610a85cf25590d5e1dc835686b70ee41ad435d87720d722a0c5730a8114f62b9853c89e715d427944f18aea13c227ac57509e9114e2bb845288a315dc228442187c21082212c3e10849107e1f0841e89030f8c24045878ae2161a2c2c5710b094d461019350a6830f049a043ff87ca0ffa043c57b010d0f6e10783daa65708749955333843e4cca991c3c126454cc61f59330a5e3080497852c38fd64b0a9b8c20b25f54b9e37792e6a5230f7494852958ba64a52960c3b925814ade1ef92b6a59315ec96446c9878a1b229b7c5df24b50b6e1e282da85c30f1417044638afe118a14ac21f05290a6610f8298852f087c14b45478af6151a21cc3e9087111762bf845c88b715fc22d44618afe1182195c3c306550cbe1e1832e86630f0c198437387820dca1b6c3c106d90dae1e0836a849b08741264249843a0922127c21d049d0a6e10f829a89370fac24d4247843a091a20ac3e7082914262be85088a0f15f428345058afa1412194c3c306510cb61e1832c85fb088417e429d843e0a7220bc3e7082d104e1f38412881f0f9c207441187ce104224cc3eb093114062be85008a0715f428143d7877e0f5a1eac3bf07a94db634b92468a9f15ec2a7454b8af6152a2a4c57b0a9115362bd854c8b2315e42c8458f8af2163a2c9c5790b2512561f58494a623087c98852f9840e4be2944c57d25114a4e1e19292a6d71a64363536981f60b9c4438128a6cf05b49b2c929108325cc420536384f2418216ec247049a180416e530382524c0c1fa487192e621c2483c92f120d224e4b98892a6c301bc7ad535f8e020fd49aec8c512d14d6e41d8968a6b301649a9824aa6af199433885c2a6ab)) (q (ReplayFast.packedGroup 6 0x98c8384897912e24c2aaad24f004a0bb4196555385e20dbaaa8c62104e9371e2ad85591b8d553e6d2950faa1e36a2aa6c46518294e9e0fb81790aaa4e9c2c35537867a54daaa5c33d02861c7419055499fa60ac484155479f820ac48384b3197362cc46c9552daa5a2e7a5ecc1a117812f465e88cd50aaa2f625e8c5530ac22f42aa2d07f23160ac47e75543a0fe09848c4554182a21422a09c1fd28252d2e2a98b4aaa7f1d4c9ec553d83fa05c291dd08724764662a9dd53b1b2e147c5cb553b8a2614545cf55398e361d12a9bc1432a4d060e1d1930e8223060c0da410d822204340f65535807e020aa99c4830a0154c60dd9313030a0a6aa97c51b1b1954b628c8b94aa57082c96855298022005c04155278fc607f428f9412aa4b1f049685523841654863fa92d0aa3f0e9497b551d830e0e5c0da53078ea6155c983551b8782061c0f65519963636a42348d80aa2f1fd493d5515831210bc2a655138f7a1d943b4924b0b855446a0894e100490b8611c82e0aa1f11946c053ad840622bc9d6550d8d46033c23055039636540c6d4550b8546393aa84d0731f860a8c877550786ee541613c93e0aa0711ac6d2550186ba53ec1e754ff84f20ddc3ac817f275a53f61ae94fb913e22c2a7cc645053151c697082ce90f70e7ca38487984064eb215ac27906ee0ad443c887b25be22d416787a9079d53de6d294f59636119c6c054f383fe4bf43f492df115e0f42a39c0a71f354f96a63819327ca0dc2315c93728e518a631485a70c554b3e0f9882f10964b3aa78d43924af495c07154ef8196090c16f5475a8ea038a0abc2010ae203944139255101a24ac0ab858aa9db120c2824169908a21040b454eb808e08d2a66c6a3299953a6326829aa9cf1d4c3c354b9a97206aaa72c03d00fd538e1cd9312a9c3060c09781b6a9bf05140ea54db8aba07f4a6d54dd82a2141aa6dc51b29b3161c9bb8784a9af02ec05c8d08a9ab126c27253d98fba4f62a69d35305bd532ea6584830f8a152aa68c3eb07d21522a67c7c705bd533606782dea997120c2a4850508624942a64c45f26224e22a63c43103221532a62c42929894c5e3ed81f30cb2029c98b54c58f7a1f04a61c54d2983078443754bfa5a252f63df87c1295552ee9f181aca973212c45254b7a7c61e12a5ac2870f4552ce1dc889d101a0d6c09e82e3065952c60bc853ca95f07842a654ad900224caa54c23905b60b643e694a89017114422785ed10161092a55c23905be52a60f3832ea94f120c94454a58c0e018420a53e9871e4fa2a51c2852713033c9c454a1901221daa4fc801117d5276032822d0c1609caa4dc51b26a1526604e8298a7f34fe41e8545d87825172a4bc03d265e0092a4ad3770b0d524e42088b307a152463018414a7971d7c9e5548f8cf21b12a36c1f70a360484a3689bea91b137492c53a384064e8a9f2c299052a193c9f244f18a2a05142c584f12917240c494443da62210f20d4c121035152261e781ad290f212c45b54858176038aa41d40507e952068bc82af20f551fe3f793d2a86f1a5ca1253e9a7d20a141ec81d703b650da977c7f525dd51f60c18185248505060a0813f05ce222c402543182ee50c2a3dc183030a0092a18c381286151e60a18170a5ef082c97b5477831206eaa3ad25510a151ce4ab86b4a8e3061c98a546f8b1651b69b28172a8a71a2c05c88e711c220c4442895728a551ae34580b9124a24ac96f925512b6514e97e945301c551a63df87c50f3d519e3309465904a254aa31c27921dd518639287d4a8bf1a44227545d8eca0dbca2dc6e90fa9516610394578fea0f62a2ac691059d514e15586b4a8a3185ca27c80110b5513645b8853925a162a405c80b10a5512e02b807ea893193414e54478ed20dc2a22c4830a961f1428254438ff62164115544181721a2c98b543f870e1f7c1e7543d83e650e4347c3810d1d50ee05c80e2a87315843ee8588a7d30a143de87c106e207849f452cb9256256c92a892525be02e434592cb130a09740725437a7d250d63e38370a86705dca18c75506b950be3f98592a85b191414b542b8bca4962a14c7f327a5509e3ef9422a84b1fd43635423879e50863c3941f92aa22c2a0ec239065e079c364541b84f20d72a0cd36d0852033406485490916009240ec0af0c2e200440e46b98166072c35c54178ebe50560c493caa7274e4c35a54138b164d940b85411826a06da9bcc7e726f24bc2a07c801129550060539400a81b1fbc9cb540b8bb2502601d83ef280f08a4a02c863118d500e92b858aa80302e413c80e325fa4ffe96f8826a7fb01ec07653fb879a4fe64218170a7ef493c19753f5817a11429d4c56103ee11ac05392f1275224ac0e5925501c54a6633a85c28e4719ec361468f8eaa05dc1dc85610fba07dc2b88925124e2274423895506ba0d6c0d581ad0f0e1e1494c808b0c6a1b4c07d865d129221cc079885704fe0b9c391868f126d4fce23593a2a7e31fcc9cb539f8d124e7a9f7c0b927db0f3c9d880e2a7cf1a2c9f353eb81864fa614287a2a7cf4ed44b086b4a7cb064c2a653e3909a260a7dbc2b11f6d4f860bf875906b94f7e12a80dea7bb09dc15e53db80aa092a9ecd3790b114b3e96781aca7af17f412553d5828a05c29e9c2090b254f462fd845aa79f06242a653cd83c203aa29fc1790ab6) (q (ReplayFast.packedGroup 6 0x22c73995f31d1637d47474ded9bc237cc73983c1078a57bc15b829d011202bc75181a51d0537ae6f08df31c9e03c42e683c1078a37b413195ff246a21844119609015637ac044961c9bd737846f98e4f01e2173473995f31c2e39dc6f58e790092098c06d92b4928b01cc4a286149bff37846f98e4f01e217341158df31c9e03c42e68861118a0fcc7434dfbab3a37b26fac63d0896108a6f0cde11c9d37ce72780331c3537c60b28126928723644a14de78bda18526f1c0af28ca49da44ac05529c921de2e385ed0d5e1854a07865c902b112c4b6459d90ee208cadf40f19d4e39cc1e183c524e217f41348251049e003c0228dff01e2379c72a8e2d112a05847298075102a20e4093859d1cb6395a2cec49d2b7503c66ff8e7307860f142fe824f008a003c938825104d237cc07885d90bae378411188610b3a205c71c8de31c6e393473295e71c853786739829f2bde39d41518e1a8b3b39cc6ff83c3078a49c407885d71d02174c2ec859d04d237cc10a85fd049e0064022825110b221847008df11bea383c3fd843b1bc202346fd4e01902e582a078c3c31ce60f1493882691bfe37cc12880f1045137ce01b88951bc503c60788dff1ce60f0c1e285fd049e0064007927104d257cc0f487cf10c220ec4628e091be6378c709803707e637d46f88e650a0e380c0b28127093a12947008eaf8dc64c82732c5dd09ae49626f8c0fb01fa39946f84e099ce637fc74083c3078a17f412780452c1a38ca078cdff078639cc1e2927104a203c444a822901e22184462897b1d0238240788dff1ce60f0c1e285fd049e0114b068e389c13177c37983c31ce60f146ff85fd049e003c704830d2b9e138c92c4e098bbe0f0c73983c503d217f4127800f2be61f3c92c84cb0a121f0c0ee85930a5503c66ff8e7307860f142fe824f001e49c412882691bc600dc114885910c2217c479883b118a24f49488df50bbe03c492c849d0996380470486d101fa4a34381855b090137fe1e18e73078a49c412882691d5e393c2eb8dff26de37d4b109406a6df393c0168dff1d5e175c73983c3078a49c4128822910c223144bd8e869bff3abc72785d71ce60f0c1e285fd049e0114007927104a24dbc078802d0452218440b80751d02059c74e40f1878639cc1e2927104d2380c6f9873d2be61f4c0f587c303ba1184078866329ee37faaf6c7792bd93abe1e18e73078a17f4127800f2c46177ca468eaeac473a1c72785d9078639cc1e2927104d258841289407a80e0fcab10c03b005e379a777cd1d067a358a735c5b9053939961e083c32b9e0bf43728eee9cb70f0c1e2927104d20944af98e5b1bce38b401781612c1e205441c8e53024e13047354e5381f603f472995cf1cc9587e16182b92c3b191414e55d9abb248d2b0dc807119d586619e8343192157be1e083c3078a0a5caf78294920b205cb07484591262112471c8e31209585e4008612ac2b041c17e561392ea05b2b08d59910fa2612b07c04900e9583601b816104be55cab05c16100e9582604580aaac0f16c41275605918e218c4ae56038c9e027414e55f5abea11fab00c02d12b952b6a568616a8a3173413094509dcb18f42114895805a00ac716485390a62252770c44b1dca14c47704e3f9dca068471f55ff81b63a52afec8f9119d57ee2e69451a8a22572afcc5d704512cd695880749657145c28f8b2a965b2cb45578515166957de2bb80bd03a91ffe46587fe954b2a9419b8aa6abeb23ec430480990122182af9c3c3078a57c63038061049d57be2d88017049d57b62e9822b254e49daaf5c85910c221744648823129a108c05584690cb9576e2ec803b2bb557a6a4381aaabcf059c03a55e5811a5752a41d4830455100e2f68402abc71abc32e55e189ee577e02b8414abbb025431e8424abb708acaecc861118a0fcaaebc797076957564308823015d1bf642f893d0df9574e66f833d16d557463718714ab9f0f041e195cd82261bbc17e55cb80824dbaae4c2231ae756f40554d219ae60cf469055c7910a1eeaae2ccaf066a325aae1c3c1078a50b2ae0c12726b61c02adfc08b015d56f640f885cab570104ad555bb8bbe4962adcc65d0b3e184aadbc5ed2b6b012420455b3806e049c9418228a64b13dc99255b189ee17ec20a55af8dba040423f55ad8bca135c1ff55ab8bca5232ad4c7012b4f24f442f55a580824962ad1c5e507fd56863698700ab3f177c1ff559d87860f14acdc055048d566634586b4aac7145cab1559787721d5449b5595912222baac9c7e927db07fc9f6559191721eeaac7d58f2b2235f42348b16ab2311ac2328b0eab1f2c646bf84671b45563601d83ef280a48d2ac4c5b308265622ac5c21f043a0b6aac4c4930a11516e376945aab0f1d543c342f585ea0454ac2c6e3061952d601293532969560e01b8222ab031e8c16f8289047a170aabfc7bf0a0d55f610687f30cc555ee0ed886ea8bf02f4a2f55798f7e1f343605577840a06eaabac02d04be175cab9c0752ae34ac4114556f83261dac2a554d98fba5362ab6c0bf01820092ab5c7ef0b254ec69d883d0aad305dc3aa835aaacf1f742a98588aacb08042339484a8670e2413c9432aac7051438d84f2aac3082c1ea555f85c61bcc1874c798ac231e2aaec25f21055566aac9556aab744d4aacd08504c24652aabcf5b2266) (ReplayFast.packedGroup 6 0x5b8e2e594089bd7171c6f556e1806a0fcab13c0332c4d21a63ec8868ac3b00a4b0e55e38b8e578aa9fc5532a7d56362ec958cac231a2cb085549aa924652a6dc7dd29b54f963b593e4a7cf1fa49f353c386fe4f0a9f7c1ff27dd498eace9262ad7f12e4b684ba98bee5afa4e3c1f7138d2e9e5d38ba8ad4f0804b5356918aaa5a426fdc0331bf55b7e01b82289c1f12ac707563b842a58eab6ec03507e957de1de95f69b8f15546e3552f8a3e54ba9d4c38927514fce10093f2a72b07e49ca427f855609fab5cc14d2d7155063969540adb70e0c9da557384ba55caa4fc5e5293d55a61c09568a64b133c992543f83ea50fab6cc20928ed50e60fb9438905b082c41641bf877e06fa4b3c21512cd245e3f58916a60b031498256d783ae078407756d5830e0dcab69c5cb12f509fe045863504fd5b462ea83f4a9371544a4d54dd8e5a5372b67c5dd267d5b362fb85f90fa95b2e10a87fb10b2088a9bcc56126f121a628c8868ad931c7418f56c7890647e28fdcd9b162a119c6bd51f98312152a8fad1fb23f214c48fa56c584121642b61c7cd0f8e1bc499e56c180be1042ac4c1df03b206da0a5c01902965622323c64708715afe31f85db0b855af62ff8412ad77016c0f656b9847e0cbaaaec2652ab95ade8b996b59ed2036c7e740c1840a03040f656b381f636c22bfc57f018a07b2b58c1fb02d95506aa08151099a141a4e3c5550b0d27164e289c70b852a7e0fa81ff03f62a7aa9cc5132a71373e48d88f6951b2a3428a8a9697532ea45d88ba90a22373ab57c69b0b855ab621496aba98a164c0eb81db0a9a5aa63e3886ead4f02e4235925725e15a9632c87db0d695a8e05d84690d121142b50c6e50e295a7e3e087c70f315a7610680eead371d84175839906de077c1945699818a5a5e10580eea5d3081497456958d125922b48c1792d215a4e10084672acd5a460fb81acad1f0cdc19a8bb0aa731f8ca9c568d926222e49614e0f81fa383ab45c8f308fd4a1602a807e9b6300dc942822898430ac46f64c1f983e3082480c90112dd2c9e6d88dc508ce2c9ab1cc5312c7237d2b41c00f24b112562668494a5074a0cb41568184c25a026f8c0fd094a37c2b44c4b10e015a1e3d1824ead0b569c1145683806e049a9afc03b26bd58061319600ad031734a03c03b280d59fe02a9534acfb040436e888e909b21343dd567b89521c0a43bc63510ed59e63688700acef231c4129608aceb0404174567388965962b38c645053559be10187eb07a24b149a8566d982e15546d2566b80264962a01c46701760804a0180e4900b0f84b2f8101100959a602096678bc64962b32c6450d09207e40f80a8acc71734019822aacc309844ae565f8a623952b2ec5790afa14aab2dc4651b29596602785f5080d595e3688bb32519201647c88048097012c3fd5281a5021092b2ac5e509ae5692b29c0af104220e4095565189960ffaa0fc09d0c9e10e2a07c039281e4a429add41f0f052ece9ad8702975b0cb419782ef175709042e14b45968a2ecc5d5856117592ece2aa855b176522ee45d940fa81e231aa2ac0bd28a9593e33b86c0ac9b243445f5471817a1a44a38532d81fa1b44996564b8fd21a240ff846927374e6c1e856498fce11ac978938da71a1ada9cdd39b1169591ea0f8784ac8b015404144958dc61252973c3eb25cd590e02b84108f131f743c44c1f984a154c60f56418ed6064c1b854238fbe1d4ca11563f843a09b2434c5710aba1be443489ef0e8955361cc9322969755346054b45968a2d2c5a3549f89a20ffa443c0fb0da6049c44382e88c2b527c30a53cd821a13349904b2d83ae4f32595cb2b165958f60278232ac770ac44b356398b461202af5c08d0c6657aab13c2ad2c4d58de0948839104158c6b188128ac6b0d7c9885633a50a4a52b18c48111e620cab17c0a90842119c2b3562d8f8e151a446c8fb111958ae39c8520ac530e6414d5627833e4a141155625853216c41254ded8b8e37b4a279234ac470ecc1615621889211c2b0ec0db0161582e15e82c3072a0a72affc08d015557be04695eeabe717b40248406abdf18cc21155e7890257f44b64b3b8c6a0aac59d55cf8ec21e6aab9c5ef29d552262f686169d173a2c91a5483a9f60f329b7d36f08fd503e41e8126a6df13a42944ee18f8a1efc76ac70f0f35026e04d809d06e13b2e39695409d1f0a2c0c7836a9d17237442d4e838fca39e61e68e3f0e8939dea1f880d115d39ce0fa94889cab040472a4e5b8bb200ec1154e578bb200eca414e558dba1202729c16300e939362ec803b07e5390e31a86609c7f22e44bb488f85d2223c42a4e398fca1d144bb88b907a138de3f283d099470e1c6514e2d8ca20aea70bc5a91c2716e438a4e0f8a621202704c7fb1065380e02382552ae5380603f826a96cf0cdc1a18b669bff1cec3804dfb856248d26fac08d0a6210926f9c5b3049d251e4a388630449378611280f1a54e197200ece732be603c400e8e8a81e303c47278e7304a2098c6fd401d81e200746f08df31c9e173491a885b10023a546f6c5ed1bd71abc30a401d9d56386c0f58dff087637846f98e4f01e2173473995f307860f1400e821d03c637acace8055007e094412792350b62216443088c9104637b404f80251cea022cadf8df51d963b5471f863d0212109477084229beb)))) (q (q (ReplayFast.packedGroup 6 0xb0ab93c18f2e4d605610693c0b02714b489758118a3e29ba352c5b70b7a1a922dac7e507990f9e1f385b4b01f042409d580d86f62fca2dac3e90b6a602e062845cb0131f8c3f28d6eae2b1f94b8a47078f8e1f342468706a56b012469dc02d2569348669d8d20b00f35846d483431739601610181f703fa2d02c01d6b92aa9600628e85171b095ffe5ca8b970a1e2e7abfec64905395fee1068662aff35374a9d57f78bba5e72bfac5df2f395fce2ff840eafe3053c0a897daafdf1f3428496f707d65ababf6cb9b06863692bf5c3431b0154eea9d8b3085f35ae417c47a7ac321e9ab80c1d92e015fa65c781f118055f9ea968b30afcb087c15e57e38fca1fa46d457e18a2633f22ddc5db2f3916d62da85baafb71f4c3e387d10f825f6abefc05b08255f763248298afb74ca412757d985c64b02bebc2eb2a9a5f560ef832caa5f54bc6d257d3803e04eabe8c44b1aad5f3e10f822114be5c6c523576b83b25daaa6dc75506fe536ab99c3430a3a5ccabb2c51b0abe5d92be6c13d06611c1e38386f0af9705e40ea52878aaa05e494357c980ca05c2be3c649052d52663249498920f241c45b5613ac261d22be2c46517255bdeb7b850881630cf405857c3942a28442e157c191ca22dabdfc21d04d55e5e10084670b1526060fa8387130238fcbcb57bd8b6616e435257bb87464bfabdcc1d90b255cce09081fb070e158c4c088b3116e21044259732af6f0cb4195814d04955ed623a89032ac559f61b6967d06dd5ece0c78298af631f1c3e08cc8af0f15845e554e181da03bcb6b94e1036e00f4ab6576b83ce03bab7bd6f70a0d02c60fe976b13de147c3f180b0ae7312142824cc98cee1e623a5c74b16ca5ce466c474b8e965e1c66445bb8b761a92b2bc21b2cad5ebe10293c0891312242148546af5b18fc34257ab830e0e5cbd4c2eb06dd5e9e10e822106555e963e387c10f395cceb99816caf47565c3aa838112fa1e12bd0c5f70c455e7e2b19569070205dca5c579d8bee1882bcdc7c12a555abe34f96aeaf330bcc1b757978fb21be43a2416b8abe04842c2936502d55e5624491f8af2732fc5ae851d19695e460c3954caf1f08e4177832aaf1b1414280814f082558661f583e70a015716b0c95c4af1708841f586ef0b8552fea5f949d847225ca429ccbb08ca32ca058c8532a6e52740585789874a0f5abc3c74b2e722d7a4dbc9b5136e170a512ca23144a170a50fca1d143e170abc2c2ef06595e0e19b80b0a6cf146c0fe812126ce26fabc0c75902fe14f2b7bc4850a5933de10f821d2ded1e9e92885068e97147428c8b628e8f1d2c3d3874699db33b467b577f8df21e12bbec09705314a8e951953ca7c74f8c0d54ced99ea1be4676577b828a4feabbcc22d04d90d663aa8358a92b5254ac3544d86865132bb9c52b2ee614b2bbbc0fd1b615dd62658508aee7120c7654173824205cabb8d6130e895dbe1af8296aedb20bc452576b8a3e5da63f1858aaecf19cc3615765a6ce1612bb1c2eb25255d860a88330aebf083cab5575d8a165372a2cc3a328b11e26a4a8788aeb7336419e8c94a6874d0c2c44ae588d61194572575985fa0c32babc05708b95d5610280eeaea71f742ae8586aea3075c2a5574f9b5214746c54d3b86860cd469d574d8ac20e1cb7f574b847209b2ba4c1bd1795504e0a19412ae8f050cb6457458a9a151c0c69320a7431fac9d08916ae871f8c42944f58e3613d2429c1fd10a55d063f3858a9123050c0b6483f912220fa429d54b0a3e214aab8c14f049d01c6ab88070ae7f17b4afd573d8a3e358ab9dc71d067a1d22b9cc51b0a3e332a3b8c771126d52ee29684830a553a2e74594baae6f205c039497582e225d43a2573582a20cbab1ec03b0451576600c807eab7b00ecaec54bb8bea58f2667cccf19a122464488320922b245445841c38066070cb0448d5806602b40e1d5bd246906c60bc94bb29cd06be46a842482e706bc0e081b082df05cc0e1816eae6707240d557318826032c16c56eda5ca0184b76572f871a0a6ab96c5f5009e5c1c119572b9ac25ca6696833517395c9e0c59242ae4b0d7c18657238fca4feab90c05d04994fee0fd93faae3f00fc03f571d80a61422b8dc19306e54b96030824a80ef4b9403b5719973a5c5e6d4851f1b4556563f281fb2b295c561e697139c7e1d22401c71d10d106060c08802ae23017c27e8414aa5b54bca96570f8fc607f428f858a96c32d8c2898b60999f147c28b8cce99a32d9466c851519a14f5628b93d4ade70044b79570d85fe4a4ab85ccbf06863292acad54b2b2a0f32b84c33716ad3cde0158f36ae0f21b446892b6ae0b0d8c14d544d83f65132b81c33d068a30daa26c51f28995c060f380e8adff4d449628916a89b1faca268916adfb05dc94356fb84720cba058c71d0e9102b6058800301595be602b9318998b119c66256f781860b62b7ac2d50d4938267048128ade7005c03f56f1840a06d2b77c05708255bb635196bcadd700d430ac61507e55ba6094800b015d5b9e10280e892df25bc3a256e5802e0a62b3ec09905312ace5598adf07022bca76ac7c70f823b52b2bc3e32cf9201610d8804ac6712c4b2b4de18ba637829e6c0332c65125624a93cca96b562ca5a55818d3a5602a37c1fd28dd544e3e3951285f316fc17c4dff8b9237fa610c0331841) (q (ReplayFast.packedGroup 6 0x3ff602b80829f6b17dc2ef86249f433edc8878ffd054642ea50fc5c3136e287c28a8a188567095ca0342a985520acc7d082a51f690ace15882b2832b02641b3810f0329639600a801b0105638e2328a72b1c3015cb5e50e7a3aa439c12b909ab1bf41fc8c4825721b56376988843eb1b705c442183c8b1b30154c5358d78f8e1f3428498d583be152ac54c91b1181501e2ec9406a6bb0684094800b01514ae62ea8039098a4d72533d8a92572299ac67d8cf228d634ec69903d097e40aac69c4c30982456ac68d07b22ee095c86b58cfa0e6095c8684bb186822ec2887cfb7221d63363008248a71f1f9c9c786b4a0cf31748338c70b1970bac9a056f58c025bd2c64cf5b22660974867506786862d3a429c85319793ede83382a51f6d419e7d282ab20cd3eee1568fbab18f173402492b2b18b30ec6228337186d630e61d8b4d06863112bb2d23d054a48faa9bcc3718862d34a9b8c44a0cb07dc090976485670aac159906498073194636846518dd2fde5fb8c02a72752649c958c1818603aac5fcc5d187a0e0c5e0496192c24ecabe2d7c5173961d6388852c92c32584c3a4ee5812a3b92c5ecbf9195962ee1508efeb1733e6c80798b7834242029aed35d07e562d685e901b09624312c59c21f05754ac69588222a19317548644c9186820cec64858b184be3d22c57c31130de0c22c56c5d7233162ae12c905ea18f17442e590c6a3db17342e985d923d9629e300824aace71ff4b3952e3899e603a8d7d2e30bae17648ad51aba356131425791c2a35746bc25891aab12b0954c4a555d8d5e3dba9acd3591eda629c7975359aaba4d6482f555d84c6095486f5557aaae55747b682611e5d62a653384b1098a4542c53c26304ae3d22c52c93d31471b4438158a197362d745c58b8716da53fc5cc589f9e923cbc1298f5ab13b18446d25231a27e48c465e589b8bee4c9ac4ccecb0a55625e38787092679623e6388c6d0a2631a2af5d88330514e4e6388c5d18de319463687e504064e4aa4ccc7118da147c5a7479b98e2319c28c8c6c87cf0f9cc23988f31125034a96825101a645cc7e7918b2a8a41fc2e98033252a5724af590f722d2087c98883e929320e643cd5895808e4aca8f3c5c70ba2479ac49c2d52fb962462e992b3805a4acc114407792f600bc03b588f87ce5034c46d8890a594f1e15893c6b05b1bbcc1655c981160a8cae44f1f806e3c7ac45c5d30451519e2ec81c2815718d4155808b28ce02aa6a1c5d123e1300e6a18c02b1131f1c3e0984f8e221e62bf4d07b05623f2a76ad54530f51e6e3e387c10f363b54c2750fda1fa621a5f9cbf317fa32941be8d3ea1fb0aa487e82a121092d1e5a397e8b10f43bc8a482a520e55716ae28b5ab10b1f9c9c64d439a860df46554bf397e60e0c1bc8c9a97e72f2c1bb8bf2ae135714b848b64b00314b4bbad7750a552d26c008b48b0d7228c4409454afd36014bf44ca18ba6070a3a3c7e50e8e0f425fccca117aa0ddc5fc580186862cfa5c0c33706862e02bffc27928a91446bff98011b1a14446cb568f8f9a17fcbc697f29a6f080c0fd8b9a96ff5a3c69b834316fd5c2eb858b5c8b7707ec0fa8b4287cf19dc2dd83e6b0630e643ce56f79abe61ac6b043e787ce0f961f483e5087d0f9e07683e70d461a84b778cf70cfa19dca0687cd0d3a1c24bb596f72a7614ac8b998712a9d5ecebd9954e87cf19dc2dd976b0c7e19dc1f3867d0f9a2eb4c18588394ee60444e058819f9e462483f90f730ff17340e1552daa5a54bc5cd587d8fd20f42c3dd15315f241fac3cc5072a7561de7e9873b1fad61d63f486b4b0e734b42328d24a5734ae48195871a25e462439d918cb0df041c09d586d84f20b32c35c4651aad4e4e2329392b0d31f9c9c958678a3e357a0d4c1f1035126e61a183371371617e10187eb0b164b1443c4bf7b0be2fdc1bb8bd2b0cb10a422e58638fd21ac4c30c961276532861c183791941617e1c18379193d6176c0786f0975b5e9c5d64babaf4e0544b9a97851755070e15181c2af670d0c19b8b78a6474d04bd99322b0b7304c28f8b42b0b332ec28f8b5cb0af2d740908cb4968f60140fd81f5168d615629684870a554f8e3aa817727c5614e3a981790ab614f29f1d3e30f0d2d265f783351691614617e830eb09f1c2434e48a7a872229ca18583d9172245a69bd68f1a6d346e5c483351a3560a6285983c9a7b60a41884bb7976e0cd469e584d83920d6ac25c6f90a321574a6c584988ce355ac23c3af05851d1e71f8746b08b19ecbf25843843e0ae211ac04f0469610609b81bca773158c9dc52bb8fb2147c95d583f83b2198ac1ec7a72a7560ee0fd81f1156d60e61ca8370b06f0c1c184870b027560d6101858ab067104c284467f8cfe170ac18c27504da0154bed478192aa1e02c17c6830f3d60b60898498b0570e841eb5829872a5d62beac2eb2faa0dbaadec2f3060d561638e83372e292bf6bc5958495f31764ade4aa595fa2a941a1833d15f12bf65858aaf066a2bf2c13c1d70b2560961048662b0471aec2dd552faa5a54bc28e8d889a1f14546874d0d8a3e145c68658218212137ac0fc1d9065d607631a8de0aceb0bbc3784b858da659d259fcb41066e2cfa5bbcb85066e2ddac0dd53b23715f16be28b9aa92b1584a4a4e8f872a0bac74758198e120bbc1845817875a) (ReplayFast.packedGroup 6 0x34c2d585770aea15c4cca84b9098a12b4cb9997508de23a447587fd117e4bb400084051cba38bc73393251cd165ce06985c50aee15c4cc8997307e5665606985c511814dfe1fa937f332715cc2ba86d108f9664601d99911ce3176c73848c18aee15c423788c107dd664601a8e289b9f15cc2ba86d1095266446e7847cb32315cc2b8877909521592cc7c20d00fd662e01d85730ae2662c1fb88c3123a3b3ccc6c7790ac9662e25f8eceb31315dc2b98633083d01ce039881911e1100e2bb85750805661e13096deb30b023421059838342159acc0c6af08d965fe0848024b2fb1ff4adb597b8ae215dc6be59798fe6163a979c7f325e565de0248404b2eb15dc2b88e4d32e723042375971893a395aca5c5770ae2652acb7c87301220a040bd87fa8dbb1b74173596d8fe20f5acb5c4a71cad65a63198424b2cf00a403959658ac20e1c9f959638fce16229d0c20327415f1ebe3960310dd4a663349298b2b70184cad5961aaf61642cafc3b10f4165763f986970b26076c230522fa45e093acadc607082565663948506a9d30d94a74594db29a0b6acabc5b10b52189aa5cc177297250c2caac017018e093436459538dd61b9c3ea59518e4a1f543758508b29f12fc25690bcb29b031c14d594b9c9a23042365949a63217ecbef80610d91651e2fe824ca48b1f643aa9431248a1e12ca2c473118323b446059438dc21b7c3ea594183e60e2405381ac89131d8c244593f8ec20dcac9ec1ff070a0f3aaf3c12d02664d4a9c3c0bd270d210e348822f130914ce3f5820307a222cc4b8871b0e9222dc496858b325a051442183430e361fac1018571076e1194355966f07a222cc4578841120624dcb5884f52ac61b6429980fd0092579a421c343108549be45988b7120624b427a97971bce49bc4b6592f8bb6188233fc33f325d19b6336867eb2771a2423486b4a76307fc9d8593983fe02ec3f4868908d24e02c9bc71b0a2e1d22c9ac1e708c14ec69d880e4b2671a5cc98c7f30d8d64be0378843aa7a210c961592d828a1c6c3f283d11166210448189712d62558c258874489eb051428b84f4b257210cc3e59278fce649a3a0c7e108d6649c494892b12e2256c3a099298f661adac93c20108d6162ac92c3432585648e2ea892f0da62eca86fc1330379333e8c691930966456a12dcccf21be098412d905eb243190c21c591f8c061f52c8ed6cd0c41646ec828628b23317f413559178886599c21f5915a94a0b7c35197f2b227562c012935300aa0b7ac88c01500360202c87c1ff12c164360ff83ceb2171a2c35a887d05a1571e2bb83bd0d22571c16845bfa762038a17ac5bf0b820bd40124e138bc2384c342590980b6116ac83d14f22ea1304818590584d6640e2fe8620b20316cc3104a159422285401258ff8b665f7ac7ec4e709c21c2c24d58d3b1a645548c984c5206d63ee3aa81c0b1f30c4418386e505f963de2d385b10d0963d6040805100ae1182667d133199e41c202dc41500b621bac79c05701015c4eb8983d0b1e30ecc34187a0b1df1904342584d916622bc449889d309a0c7a360c7c70f7a1b02c76c3a531d71c443d058e9875e1e82a80c7c70f7a1b120e0c37704f21fa434581c1059e07140e59500838321fc96f889f115e0d740e093b2b1cf5154a2f88e5110504ae30e861f25ad0496095800502492ef61bd8bbcb13706840d29028a7574eac7e9588d87424bfaaa9c09d2c06554c0125889977e318c1c08c50b10b0b54c6c583b9fa60a8c87d58098b965b82bcac5d12dc153fe10194feadeb1924b7a50c78bb2431a6a1c6511a855e3e0fc983aae731c94b9c57898fc26022bc2c75f0a995d1e3f89788ae6b1c9cbc2571d8e4e5e3ab5fc33d2e8d4fd634893f482971c940a55543805e5afa6fdc5d31bf554563b19794a9a31d7c9e754cb8e5a5cd2972c60725c950663b39514a3cf00dcb65488f8436223a4c4d4d1299505060a1814085675344a0c40ab81560ebc3e387c105661e7a1f3c0572e390ace34180ab87ce02ac2fb988d2a8502ae4c4951f01da0f9c3e6952931ca02ac01f808300aa015c93c931f281a60a489740ab87ce03b4a9489890566547c3b780d30f9a5034c44952d231644bc8a98fcf23ce4c7c01a80ab2fae621487b4989a81a2622c46c70f0c4d6216324829aaddb6214ba055438f8e1f041598798a1bf437c129908293130accc4647d18c025bb2159d40d01da0acc1f3951f0ca250143e687d1263e4e4c30093db0d3226229c9d76b065d262698f86870c025bb49ed94dd0d4654ecaa193928fa31f1c3e887c1225e41c4899953b2932095c86792630c025bb4a6e42b3a81a0f9ca0282b301da547c4c45677860e1e5c18649898c7e1f34c72931f131214acb9a929305de180433e85c2a80b1aecc4d523f9b4636742aa8c14856703b41f387cd0566178c01f83ff01065034265805700a63346284852a85670f9c076952920e244cc7e091250b9a00cc91f82b3118e624c43190ed054608aa667c257219d2d866688ccf16c146f689a91251f8241c42e8923f280a4a52872d1bd21ca095c847523f87e6393401a8f9ea47b1f8c2c3510f806a59dc1f942b3a26641c486782b322492a36c38873d0e7e465a544c0130032020a4e2c9c5151a272a4e2c9c51392145c54449c58a3e144c4e250bba47a5d9491f82a31fa9))) (q (ReplayFast.packedGroup 6 0x1c942e141cd8d5e1012086c46f03a604343578eb10aee15c40e68237093a132c77499931bd223d211bc1d3039a04340518564839b04343578eb1014615dc2b88237105611b4477891d039a12742619259008238ba11bc0a31d6208dc24e84c307fe361211bceb10b9204343578779039a247448f894f12d24a920e9ceb1021a074c7618eb1021a074c6e78ebf080611bc35785770ae208dc23685b311e257844318df72c023962201ceb1021a074c35785770ae2100c2b48eba8807043435780a30aee15c446083ff08da23a43fe84031bf220ac72e48c188de04343578eb10aee15c424e84cb1c5623a4236456988062334476846c88df3ac408681d30d5e028c2bb85711d3e11b447789110ad2127425a846f0acb0ffc705882b1cd911be2b483ef896a3b0a113c04109a649620e9c5c9083e23ac45f8564821b074c21f822703a63ac42e4846f121e0fbc45e87fd08063a347588e1d0b92230406d8def0b920fbc45e88f333263a646ef810c921f074c744410d80ae15cc2b785750ae213dcaf096430b6610a422b8dc909360434009998e88df3a242e485770ae212fc2628e271c8e00d41f988bd117e1ff44758403123611bc767803d00ae4a5a485c4bf1de1089e74f81d31d6217241138e8883a7028c75885730ae2242c756843b121e38947788ed903a6236c46b88f9123a23ac4978e0507fe12742b3999303423b9c2698e44921f028c758890f093a36ec47488c91bca074c71384c31b65379624e8edb0986569471e4dbb8146243c24e83ff1d62246c2618db3125e36126d9d5a51c29246e713892f1c15243e0518eb112360ffc487999311ea23dc47588d91c3a24bc0e98dfc921f38741ff85751b66074c76b8dfd125e23a43fe95b7121e3b226d9c3ff11b6235c48e88eb125e382c1ff85730ae2159c0d08d85ab4a3792497c5770ae2383248dc5730ae21364265891b11ee664c7118ee91dae39040e981a111b624742b3491b8aee15cc2ba857111b2246c6c28e271c4238542b38421125e068c0448e191c3e0adca7c967108be4eec6dd85231b65361648d88d90ae615c40e98edb330638f2487c4f71b09242e7568eb10ae615c421d8e35093a15a4485890f119223cc48d99931c3a074c76d8ed70ace134c0d08e3c9c6b028c75885770ae238d425a8e271db6074c46b88eb08de036c1ff8e0a9c6b028c75885770ae215a4485890f119223b42378e1d03a6036c1ff8dfc9b6f15dc2ba8db69c571ff4479840333263b32708c6430b85383606d846e9bd323ac236490d921a259247dc8fb12d124be2bb8573012a18f421349218fde163a438c6333312498432d482b8d5e15dc2b8846d11e2218cb0044058aee15c4cc4846d11d6235a051c0a3080a177c2f188710d861abc41548718bc63ab2415c5770ae615c46bf8da32d5a36723dbc019027515a62ba85712c5510160518eb10bbe39bc71480330bc63be415885770ae615d42b883f907fa1edc0cb8ef70ef215a448c89210ffa209443180af2c3a02b46fd80071c1a034c128840531e63b423dbce291df215dc2b98ef70886373c77587b7181610a460847b78342603c72440a381463a2211bc5770ae21abc6e7846d1d7e23a447787fd123a100c0e68ebb098612d471d93251d81028e75882370145107e2bb8571330108de2e285770ae615c42b288bd118e22fc3fe88c910c623ac201846d046e1064210841f0006022404a85a31ca220ac3db8e8c90570a7c72d47b78b8a4dfc1138e991d3e16a427b85ad27760a6c73d84bf280e184497a45ad8ae615d46c845659c9a0fbc25f8e6c846f3a342e282271d223a7c2b285ad329e08dc73345ad80764dfc74c45658ae615d427b826708523642133c5770aea35e211bd99311f2230c1f742278aea15c425c873907de593429041d38aee15cccc240a39d62028c75485db03a617144bd8e111bd200ec97641d3918624740e98e111c1612fc0e641d3917a1ff42d585c50aee15d4017937f03a612e425f84c51de23ba4723932532ee3b3a0e9c8c3123a3ab40e68ea48147028c75840df8ae6361a051c0a30b8a15dc2ba80df008a015c0e983ef117a230c3fe891d080a073476741d381be015c02280a30aee15d425f81d3117a1ff4202998b1cb9074e7268e6c81bf028c73480df117a4bb4013807e81bf39a4a7280df1ca107362b985713319037e0519975329600ec72688c710c64ab4461891d127a20f443280650b8a1edc2b981cd038e074c2b8822701be20ac413882910e2224c96f88470b5a0b3c4978659280e38d426292b90aca1c0c0d685a10da604a409296bf00120d1411b8266925f3934463886312ce38d22d6c2a51cb5089eb1d8e34814739a403285c50f6e15dc2b981c703a61eac738803b26fe65d4726994b117a231c464883d10c61ff473e85db1dda3acc1138e4b12ce0a7c358895f105e037c4c680a305460ab449784211cfe3ae475a96351dbd089e2d785ad0aee15cc01e8109004a02242108edf013a38ac73f822704a201f2759c5770aea011402b84051da539f67388e4d117a1ff44638863107a232403285770aea39f47248eb3008a015c2028ed09d6700f403e8251280d39f63db85770ae6071c0e987ab12ce0a7c358895f105e037c4c682a301460ab44978e7d08423adc759835f26223b729bfc4ad26fd39c67388e6e9cd3) (q (ReplayFast.packedGroup 6 0x1bcc3da8577038e07443d585ad1b010fbe1f7856501be15dc2ba85231af123b62fd840e8b5b0d0c2d647b1924217942c881d711da1b8c268871487df037c2bb85731af615942ca80df0aee24843d8890b03ae23b41f784831aee360c6ab8d812e662e4a485c5910ac91ec606f85770aca5b1460543ef8aca24842ca80df01461bcc3d88577038e1eac2ba8d671b722e8c1c3858f1b6e1fcc1a183ef1b6923b62a587bd0b1d1fde0c8890a8b5b048428e97708acb037ccbd41cd8fda1c5206fc1cd298a037a1f7c3eb26b616d20e6c0df0aca073447685730fee2e641a18d5c839b15cc2b88d9b0ae615d46c880df0fe615cc6ce80df0fee23b405186f30f6a15cc3d581cd0a161d144bb88b91aba071c3d583d0839b037c3fb88ed0b5a028c2b98d5d07de17942f083eb039a1c4c6c343eb81461bcc3da81c70f561abc1f543ef81be15cc53687bf2c3216b43e099610b2210ac0ed83ef0b8523d6106859091db15cc6cf45ad8ae623b46cf88f50b5a028c37980df0dca23b43f787f70a1626042b9898325262df65c68343066e2df25c6cb8d067a347a4c1c0df11ea028c2d688ed0fee142c2b98d5d0f6a1eac379874512ee22e40e383d093031ed42b981c70f5615d46e68d6d1b962e544c08e788b5b23b44c185ac972b15cc2ba8375070e0dec61392331aa9260e06f88f501461b8c3df8dce91eb1594476c0a30dc6037c3e087bd0852116c6f2886e81bf15c406f898311d9037e5ca898301be15c421488f5090636225d2c42929852e565ca89839306163c29180df0ae65ab46c34983ad5a16b24c0c5730aea35b41a18ba484cf0cdc4c040df84ce037c05189831a5136ee37086e323f134a624e85750ae215cc6e4842911ea1b8c38a85e5087d260e06f80a30ae615c42ba8dc90ebe127421497450dc623d23a1c1930ed60dba2b7c98311720f3a133d6ad04cd153e1c3854e87d317ecaef42678b5a037e2b983e91b3e0fa42b985711b36037c0ed86630a160fa413343eb87a238fc3a143e987d210a406f81e127965ab40f5856f0146650c24e952d0e2a14b42f285e10bba3b041f58ef487d31f3406f81e708b2142428396ad2975037e1f480df248d115624e852c81bf0fa406f986509ee115447a454f8ac652dc9dc43e981be15cc2b28d9f0a16099e05185731732099c1f4441f8bba1c52133c26706863574107830107b10fa62b98d9f01461bcc3da81c703a21eac1f443ef8d3e102c23043e9aee204849e98c1084cf0cf49498d2881bf037c2c78564839b12747638ef50976128472593311dd904361f485e11c21037e92380df0852073206fc0a3021a1b8c3e696190d361a7c06f85c2839b028c2f285dd04ce0fac75e81cd1d890fae1f599891dba397c357994a87d7232445e88d711d6107c7268e6e84cf028c2f08eac821b1f346ef850508aa153a06fc5712d5a29ba051c0df07d6163c05180df04ce0fac6fb87bf1b7637bc758857707de35da051c0df04ce0fac6fb87bf1b7637bc08680a31d6215dc92c800f008216440ec8507263237a46bb4dbb9b7653b26fbc5770aea35e46f7c3eb2d5a099a6f4cef3097a3922485c18d00490fbe48584b907dd242e4858ec087d715dc2b883eb1af910d63b18de9086a170a6f4c48f0e4a5e3221ac42f0a8d0fae13380df014615c46f483eb172a123c53796af1bde102c3b185c3086a530a6f7d6af08b6118421a81e732b2170a6f4c267085223d4133454f83be079cb54854e9bcb078422b854e9bbf140c28081e71b671f3423042678aca15d42b98d911b66099a1e6d4210799099e06f82671b9f14146ddc1d90b2136ce06f87bf0b1d11bea4383cc84cf159406f80a31b6611bc2c785910f7e1f040ec83eb0aee15cc2ba8d911af629b4242850710de102c133446f8aca037c75885730b1e1fbc2374db381be076c2c842678856170a06fc2670ae615c406f8d9a90e3116c22e87cd03ce142206fc87101be243c1338db30aea15c427b8d929b6721c406f88f4972b15d42b88d92921f116c22e87c7295d23d62a385490f8e5302460c5fb0a1121c62bb857104ce35f23b3c7ef121d099e3b385ad01be5aac13387679d622e54051810d01be148c47a8871118236cc2bb87669b6721bc22d81db0816164c3f9862090e33ac4051810d01be148c5ca88c12f3a608c3538e911d5a173c43887791d4923d62b7956b1182076c47a8db3080a21ba6d9c5771b0b15cc6bd490fb04e5e123b3c90f1b011d8e3b187670b852e56086850b0a460f6c5ca4cc98d2e21ba5cacd8d0f6a071c3d58b951ab20d0cb89491b8bae12a43be98a291e3577c59640df8aea15dc06f84291af2037c21485771b02037c214810d01463ac42bb891b1dee23c44608d7691e3043424e848311e23baa48dc0df0852246ccbd492f8fda332248dc0df085215dc2918d770ade028c47a8eb10aee243e37c8d8291eb55ac3f7875f03ba3324c8e40df8a1615cc2d685650a46037c5cc83db021a3ac42b9846f1b3e3574a3f8343182204843da81c703a21eacb0940df8a46037a478c10d1d62373ccc98ef911f210ec4618ec51c521754b6e48ef818a1182476c5731b35230677b84bf09863b14ad28e489057218c6fd4569af3a18842fd84608acb15cc2b88d9a88df361c6d086f91b3d101634b979c88070054011813a846f0044be941d38bf2) (ReplayFast.packedGroup 6 0x4e6aa57c515295d366e6d38c130ab6366ab23c4c1095e47026c2c6991b09478e2ec85cb210547868b8917b206225fc83d5059807e0202822c7df2c8e0f2a251c4b90946478224fc4b50966127c8f14dd38ab2158c2af8dd29303260482c4fe99fd247440d09044ad1b088410f876b06e55a160fa81f3133d1e1e2b087869c23067c708564d82c205947b4539b8fd24e6ab1ec1fb32565ac2a20c46b288158ee45a83c8a9f71faca7d563584d21892b0dc68b2c3558c605d846726e65e5ab15c0a704f23eca6e6cdcd1b95226644c885aac3708b41684e77876e05e473b56198fba161a3a8c7510e9e24ca23bc47709e607249be56138e3a0cdc3a255e98f8a1e72af0c0ab0d893b463aa82031da1573e1a195c583f661f2ae0c7cd0a11554e3419846aa9b11ac35a53778fba0e149a8937729cd54e60558e5ea9fb0e943ce54fbad1a60d29b2d365247953062e4961b12d952de1c8808ea96343b483882a5226936e61008db8a95f0514b585493a1da41c41518fc0a90f1f74c9e92c52f2d51e61ca82eb060d5186171830aa8870bac185534b87024d2aa10c5810a551e063c089269c3f1a2470f5401a0e22be489253d9818a118a9dcc29921754ed616182bd071e0a729c6c7e90d6d4e06af4990c835707d40bc81aaa6ff1d4c3ef8784a6b7097ca0552eda9f655a2739c0a71ce54ae683f90f705463f3a0f2c1e50fa94ab683f825321b54a962ec963ca5470d341744889862a1b7444488dd04694a5e33d8624929f62944a7408f830e0daa025c08f00954a1e10a8033011a510a937c7dd250d48ce0a3846b259523f6175832b06521f1447e5225b2fa22f290dc5d9246908d62fa8234a3f31944bb251ed8fc202ec23486890c224e028f2c38d25fd21264249690a1931964ac350c783ae0f62850d0bb14293c1678298bb1df93be634498689def1a3ca1c4ef5ae8e1a12779c2eb06113bc61c095869ddb486c8f284ad24493bae13c8ee69dd31a5c22d4ee7aaca4ffca2a4edfaa9a1d84181879c92031c6c1a1956312021d1276ec207074606e244bc1fd2576225cb5f4edb874237da662d8c319893b66b9283109daf5cf45c54ed38b5a1e8a768c37b30953b3ea6696bd05bd3b363ea85431d8d3b262f08eac9d8f654c24c4ec58d8a1b1c2fd93469d870cbc301872d2bbd3b0685d8c3c9d7f11946324ebd8ac207dc9ec4ebb8d2e638275cc395058518fe31f86410fa93ade28f8143067a54f275ad74d15613ace34c8e6e9d631a0433785c29d5b1a742e186450f453aa6273810d09c13a961d681bc99af18fc32293ae998b2d346218c3b17723114623851f2e992bbe5778cc519ad3a7e14482ba9d3312eca054e91ac060e54aa94e8d8dc6126221bc0c9086d3a268f690c72142171c84f4e7f874e4c3a73ec7f12b9d39a63228e689cf70adca7c4e79ad420c1a738c0350b9617bc30a4e6f8fda1b1a086c6e30219313e6308337189d22ee01c80fb0976059445d4e6d8f7e1f343634e69ace20a5c04b82de886f10dc4374e678a260d140a292a309e9397e06182de9cbb03146644e5983ee15542c448e384025da2227c71b0a2e051423486890176113c47184f2930f261c84282ad1fa9394661e8ae300de2d72725c72d2ec116762ce8b3a88f7059cb0743e380920f8c3fe87fb08f656da724c5b30b561882723c8f30901241648288609c8b1ff4af94e41817607d41db857730fa592c45b97cb116a256c45b88e5105e1fa40ff993b0d1202ec2e3844f01c618cc05380a10cc24984cb4484582862114b5f4e3f86f24ed20d6c177070206b20d8c55b036138f634b840d08c138ee14a80c92f8d38d619a94789c5f216494a4e2b8afa5182714c5b30b56189a713c0c32ea93896241956e9c47516c17e4e218fe619ec3624e1f88d2258270ec0c32d3938661ca82b886af05dc1ab4e158da203f4ae0418d831a122c2a4434fa1da444c1a791229a4309a4c1182de976b34845da4e1181fa589c2cd963081cf00f4cbf40e181c207140734e0d8fc222cc45a897112b664a43a44e0b8776050c42748fd83be0dba264c587099223f44934e058fbe05e42ad8e729bfb0de49da817729f937e612c825d0e9137de3fa83d69bdf1d94bcc4de9875265b26f2d8f7264d377e34382ce9b9f633493886c69b9b094c12a8f5a9b9762c48674dc98d1636ee3f3992708d64e326dcc7e7324e11aca354db783e650020b7c16f1b6b07eca4946dd82021b726c8c5cd044936163e68d7bb1b20cba6bbc43f3242111a6b6c5b70b5e18825cacb952b89359e2e590c88c4716c42d486229aab16dc2d786229a5316c42d486209a3f537497294ca984f0bb419441b5a8f606d25d1c5d301e237ea5cac3c72e112e360fd81ff155919fe28f88b312e2240c420834304060fbc3f184f5028a64dca9c867f2a7a1724024926e93070ccc11790ce9303626c7c581a31f8525de22584eb1af1242e2eb968531451e263ee87888f6b03f425887ab8da212022d6d2e5019e656a2b2c56103ee53621f7d927258a61f21f5c2090371071e2ac94b081bf4cf436340a38aee028c06f8d84814715dc06f856507b6355c2b283ef01be028c2bb81c7285251fc6dd87150bc236045c98d7f06860fac75641d186024a4a0e3c3ef01be15dc0e885ad038e302a2d6c0df0aee35da0e8c0df0aee2e4a0e3c0a301be))))) (q (q (q (ReplayFast.packedGroup 6 0xa847cd49b9843a096a3d4c51f2e1e0cf4b848928859326e44e58a4285530b2415498432f32274a164c221043e023c9a082a925c2515c4ec42a9b0860aa4110821f011e4d0497082c91332626cbcc42c985920ad6a06808e85530b2497f8f4b0442087c04793413086288cc2182b5296e3d2c15481790ae607cc110821f011e4d043d48221043a04f4c6c814313690ad64e494b71e960b24c21808f15160aa450d867725990aa60f98a2b0172087c05382a905692a2e0478221043e4d04511d79914151ea651580b9077a20340ea88af110664343d487e5059e295c13c8a22939328aca5b8f4b03e602e404782c90442087c9a083bd043a2a4c725954d1392295454581770aea5f3440688af15355f36110821d027a0ca24e4c221043a392c51581f30172023c3f7821f26820ef42e080230fd24ecc4578e8525be4bf44e4880d02ea05dc528875f010e1e7499084cd12412726515868b044208741de813d06621c5c49b89c92ee3088410f808f26822922aa6c221043a2a4c51594b71e9607cc05c808f043e4d041de857302f2553434587e9276622dc45781d5027a0cc438b89370eb22922aa6d54d153764343f28a9aaa9b088410f808f2682295451588af113a541cc218a20952728aca5b8f4b03e602e4110821f011e4d041de821d152615cc0bc954d14aa290454d87590fca0cdc38e990d116e61340ea831921a155360bc8573145607cc05c8221043e023c9a083bd276622dc0ea954d146a050c4dd554d94561a2c9d988af25be261497e889d0fd215cc05c83bd25820c6c51c4a93a96e3d2c5398e85145607cc7a593b3115e4b7c97e87e90d16023c16487ef0442087c9a083bd2a9a2a4c5288a3f0e3a09e449b8a1b0e9a60baaa6c08f05921fbc11080150ebe4b343ce89210b26075c04384cd301e59da966c7ef259952dec218221043e023c9a08a472ee228327a5d2e1296e0de41be8f4aa96f088410f808f26824b845239457b08660d2970d2ff059143e615d8683011d3eee43c92e105a127261a98f508807291c0bb89d885930b24047868331660b267dd8221043e023c9a08a2b043a515c50589d3143a05dc0fb84031ea243441a982c9058e43e45048f051392283287cca2b058e0b242b883bd06361fac87c44038442087c0479341306a283404782210612100c1834f058ae228ac1de8221043a1fac43c88b7115e07547828936a8af3eecbcc82a1054e3e6a87cd74714193eee7dd984313a6087c8778fb3034a43e27ddc221043e023c9a08fbb28ae52dc52354578442087c047934120da64f47d94fbb843e3eec1be90eea0db4bdc0474fbb9f76023ca2b83772a3e27627ddc21f011e28ac154977113c2265443e89e32a9a19dc10f8fbb20d95536047821f0cee621a43ec68b0fce4bf443e954caee30df4bcc54b7853e088410f808f268260d4877547784f22922a2bc21f21dd3dce530899f08ce29720a3cf730ac2051a7b9c9df0aa627820a3c55b151d023e04797991ee5023e53d8f73053e051c110821f070a0e24be9808f13b120264049600a6f31d343a987552f9d495e45792df116e0ef405c81ff130a0c740ea4f358fbe6434a1f899493970cd419b89ca86b70d6c79a835c9ee7610cbe14f51844244527a5d84314193c1638b97cc9c5b495c2c44e0183ea509a0a3d561028e274600d821d002a38024e4c221043a0cac19487bf06d707641ec414786d664440a397711e9527061039476828f0dacbb8829f25fe2724515821f132e27f450182010d1611ac0a389eb138227441038f051c5a4e3a782c55328ee27e24e0c755043e0e047169378828f11ac4c78a2b0442084c10f94b7028e50e44e8436ba5fe272451585af0b7a087c1b5868521fa27a4513899914421f74100846b259650e498789d286d70dac4d089f300de27021b5ca7b002a006c0408221043e5f0c7a88f731e0a64f41b581d728ad64f64eb80a713393dce110821f296e005400d808114923d46515821f06fe09e47a84f3584fa1b5a4e4ca9913923cd450e97711ee53cd6110821f07120dfc79a4f7393f6006c00a807d1e973554c9e4f3594a652dc4f049c99356006c10e801513923cd403e8f4a9e6b26ac4e4801b002a3dcc03e8f34939327ec03789c89ee727ec00d801504a6095403e8f72938b088410e8e4b0b8216bc2de85b7138964f610e9358b257076c968530d8fce1a249869564b25313b44d358f38d0a42eaa92c1db2a496386110821d027a0c64c6cc32914110c6e1a9831906364c6aba9c5192ea562ee38b8330b1631f7cc9e58a581764ec2c4dc99f133a0de44ca53f3a7e64e8c23289a2adab088410f96d4b06b60d44e98379141560d61bb838313ad5f4e5068a6906fe291abe5c0a70712381270fc1ff1c3d4a861bd990c945728ac67bc21d043e33dc950801b043a005403f97cb0b5e08742db826b0c495f0e2e085af0b7a16dcbe157cba6b209bc4f957c79f960a8c83d5799843e5422bc2c6512fc95dc633d98b2aed30eb4c2157658442087c1ce9340aec3156c9bf5745875e087c34182ba88071c4497c8402a1931f6c864568d83265a32b9ec221043e0e649a05725841206da9c8c2790d164e4435850c78f8a1efc1c690c706dd5c4e1d68310ae131c740a18841112625c40b696bf0e8a5aae08b955ead5317f4134932aad2313dca52539b8d12) (ReplayFast.packedGroup 6 0xef410987bb09da4adc46988cd001a2364aee817d1e0a270e92b8a38936b023c1ba8a2b14ba29a41cf83b3148e283413c98e728aa106443f94d1113e541452f439b873629bc52d808f06ea28ac110821d30be21e49d188b7115e154c41788e525be248c4078a3b1c96270c28a8a7e901f0194515821d28be4fd4a2a93872bba237c40792d504690e6e047837514560ef44da8a6115061f7c2bb869127de643445b88af1162239496f895528be51544f18a5307365b54b468a1d0e9a2a3c155893729ce14dc92b49e3ab2e1c7454b49b59456023c1ba87dd136a617c43c93a327de22dc4578553105e239496f8923005229ac421d45f27ea51549c388432bba237c46b88191196583c28a92b6936b08040478375145629744da8a4707365a345068a5f2ace54fc492892b25be4954a2a82ab2ac926d65328a2b0d224de43ee8571077a023c38e87bb075a2214bff8a0c935b029c7754997b086265c54289b5153a26b44f181f31456023c1ba8fa115225a3452a875502ee290453183a11442029ca0d976d287529064d689e303e628ac3488577011e0dd41de8221043a1f7c79a88b7115e57dc49b813d0e2e495c1988a409f4326b44f181f3145602e4047837502f21d4c2ad8fa114c61f7ca1393ed0ca25f945104fa1811e0dd451583a1071a288452a80a728364b3c45249b5932e26b4c2189e303e62a140478a2b2e8a2884053943b104e4b7ca2a8279073229524cbd843011e265c1d7808f06ea28ac1de8221043e19dc7d0899913a6285c05c81f30aee5d7cab58a0d0886075c4da8419327e517c50588e702ee22e4418884f079205644914997843a61f4c0e991125aa265ac0ed843037e61f4c4b981d1331625e4ca9685133e26bc0478375043e0a7c1da968d13521d4c2ad8fb7284d621e04783b52d1a28ac05c83bd0b5e16f450d89d3144e285c50685730ea605e40f9943f0d221f7c73b88af027a24dc38b9257175a2822c3ed84330fa06fcc0e808f076a5a3451580b90442087410f8e9721ae43d488b907b1f960a8c50d89d3144e2834c7081f31ced6076128821f053e19ec87a907b303a45e2c3ed8453222087410f90f520f63f2c96a82a313d1613613789e8b08750a45395835a7862672c17c1e303ba06dac01c18924a55f4e2ed8684ad77017cb5d57cd83261dac1ca97a8a7db029c9f654fd8fe21c44a7e5463a8c606dabe3d47b036d5e6604e864f05315e0e0668024aee3073c0b84ee187064e8a336c3990cda0a3477085c2a8870e5ca215761a5ca117ccad537588d608049ba57278bae09846ff95a704492cd601d825f166a4a92b91c0fd09015c1e2db85af0c4d5b0e291866303b253b2b57d707046958d637184d12641186e2fe96348c33186c2cb86189ca700ac72955e78bfe647a748c429087d0f961f28e909d5b0f947564ec987ca3b22758c3e51d6119b61f2866ca9a70f94a6940e787ca039a21ac3e508691d8e1f2876283a70f940e947f787ca1fda0dac3e50369037e1f280deab930f94c89547b87ca51ea095c3e5025556561f295e6a7ef0f949fb529987ca4a62ac0c3e5312d2eb61f28bac97570f945d5556d87ca5c9aa3ec3e528f955561f29802aa9b0f94b5754e187ca5382a89c3e52d852ea61f28ba8a96b0f94a5a551187ca55b2a5bc3e52b01525e1f29554a92b0f94a88469d87ca1a72a46c3e52a25518e1f29496a4830f94920535787ca4d5a99ec3e526794a2e1f2928aa4d30f9493452d787ca4b5a927c3e5249d49461f29250a4870f94921402587ca00922e1c3e50b85515eb6b809ea7c71de432f53b3811e5d941d989d6948b023c1d0899e939f0e9451349b7811e17041d789ce8b8317042d785bd0b6e26da51fca6b31c629ba4eac08f06ea28ac13c8a35148a0e5cb46838d13aa28fc9d98a36948b023c51a83991489223e07d86d3111d4ece0fa855b1c0a0aaca11538d83f6636a9aed31f29254d4e2a58d76a6871f1c36341e583c6079210dc1f7043505ae28d816aa5431f7c9505341870e5d82864c37f2191128e25a84a2a5c31a2c9c64e05870e3812966c75f0f310fbe10183ee85f3170417c521b8076486a71ec0cd1c79359e2ec8d66a5771734cc34b8d84062e32613c1ff30f905260a48c268d370e64c6544378d3610da74bc0a31d2d3b8e0518ee2a1f30f941628a2b26a541b6018935c9ea30e049f14f4b83ee4d0a10dc7dd292905ae0f8816a8283086c0a04e85806657225a4c3c716910be639382f895370d0cb9144958dc61252549c263318d2a2e0f892ba94870cd4aca4a258fca5e0a511c21f143d09666e6905f20e209647974a1faf8e43d21a9c3a314190ad61f28221043a392c2e085af0b7a16dc50f42a98cee42ea040d061219a09540408f4c811f023c15482b50cee1e842d78015037a523422342b5aee2288c1548a2b077a17042d785bd0b6e0d4c54598431526290c5068a2114121a2c3f482b5143a15c443c88af2aee062450d8759126e1c7451242b5856a0d4a549c221043a0aa491c8328951741b41a9c2a9011e4be410f90f914463d44521977114560ef4110821d043e26645108a0d01721a2c0ff87e9276643bc8688e85115e0d441a9880d063624dc09e98bb1411290ebb88a231456087ca314a23b0865f0cbb88a2b04f2087c51182ad1f65288e10f90609397031443749c99f66)) (q (ReplayFast.packedGroup 6 0x58442c08571053e0e9c0a3835d2b2e5a8c42184ed2d5d0e6e1cd86590ca228ac2b080b926ea019434596490c1608043f3943925960874bf2984c87371964515868b01721f9c1ae839b277e28ac05c868b04020e6c44182d125fa194c32b86590fce15c410e860b092a239c41880e501c6019412e8047076609bc4c74495945602e4345839b11060b4497e86530cae19643f38571077a084c9cf96a307c20254027849504ba0eccab296a7104e154c3b9893710161c8438f96ae892b28ac44192fd273e02541f080b90d160b442f7860b0ca6195c3f38571077a084c9ba85530ee626e4aee880b1272235c38c894087672294047837514560ef4109802904ba1674adf8755103624e4cb7835a8737194c32c8201125a20bc472956701ca038c014939f011a4a021aec08f13ba29741d38a1682f728ac006868b01a202e43f38571011e0dd41de9965321e564c9f9985f10f23eec32c86570ee622dc45788b5126e20bc96f895b0be6248c97e92e1005209740458733103903461cd835d145605ec00680d10d16023c1ba83b313b2279cc8786510cb25f944e943b3811e0eb41ae800d0d4e16bc2de821f0d0a42ecbe1439b86ba0034068839b011e0e441d3800d0036005403f86a7145616bc2db83b30c4a26e450189e9278627aa1d9c5af043a16dc310826e8737023c1d086a70b5e16f410f98f313a50d76068808f06ba0eac4ed435d82f603444ed876f14560034345808f06ea008c00d8021043e00541d989b5321e1944850417b81a200340478a2b132a268c0bd89af07560e7c1d989b5133a266413c81c131ce1d343ac8419279e26a20bdc17b041f023c51583a7072260d44cc417b94561a2c0478375133e5da44cc865912c207ec4c940d194560b1400686a70d4a1a2c010801b01a205ec33c89a313562674107899906ba26bc3ed839b02ee28ac05e8577011e0dd4110821d2d0a267c1e788b7115e57dc96f9597027a0b4438b831d0662266a1aed7451331083e0bb857914561a2c0478375278609e44d798e728aa1fbc20c887f25be227c457895706ba38fc3d2874d0eb2267c35a89a9077e083c32885470faa16543cc84f9092919e6006817b0cf207cc51580b91052038c41392df25fa28aca3b97c29053008c00d8021002a029c50a4679811e0e8452d808f001a0dd4515868b2f0a643a0bdc17b0cf25d9453d46798046006c0108015142a00340bd85f1145602e40478375014e564cb9e838d14d117c604783751456087c4d7839d072626644cf91f927cd05eeb46800d011e17c41ca817a8be328ac006868b01724c5c2f897c282f71f6c0478375145626a44cc87530ab619644ac922c801b023c4cb8a7302f600344148679072a294a33cc08f028e19e41d0808f072a291a33cc08f06ea28ac9d188790ac215542af88b711ca21245258a5914a22934a2f87ed0cf21d7c9668419088a13442a34849ad1a5d9454a4147811e0dd44eb93b32d1a0e3c4f389d9028e4e8a414c8cd001a05ec4cb8829135a276c100808f06ea28ac42489e3014e50ec92a892b116a50e443c8a69148e1d84be74849811e0dd42aa8849274628324d6ca2b0172023c1ba8a1d13c229849f687e5152d20a6466800d02f6265c0478a2b135a287452989e1014e5a341c981f328762a3c54c882902f2051c4efc847328126b60bd88cd001a023c1ba821f040226b44e989d72d1a0e4c4ef89e723f254fa4d6c201011e28ac4d689e3014e50ec92a892b2872286c1d28a589437023cb4683931529278e505968d143526b60478849071a282a424c201011e0dd451580a7109250ea466c00d02f6265c047899513562674b4689a90aaa0e3404783752746267a2f8c395011d0036006984514e50e6e1e38a44801b05ec4cb8a2b0be20e6c0be800d143a2784407c27930d650ca006ca2b0426003413c89d3132250f2006ca2b114e515400688828be305ec4cb808f06ea28ac4ca89a3135626640fb817704f2639ca2a8419110621fc49688e52bee227c9fa941b0f4a1d343ac85890b1626a42af84ef0a8e269424189a6873705ec4cb8a2b07362a0c50e89e104f207cc053945527fe50ea1cdca2b017205ec4cb808f06ea0e6c2f889dd14ba285c3f593ec8be3023c1ba8a2b0be2274c50687eb30be21e49d193ef056a22dc4578555014a282441788e525be210c49145f1811e0dd451582791dce515405392df275a27621cdc08f14560e940be89e7135a289a0beca2b043e2774b158a1682f7023c1d1817c801b28ac34887550fba08042b880b9077a24b441788e52d265e5cab292eb28be4fd40148049001a05ec27687bb110a203a0bdd2b7081217c4ae3400d87c2023404783751456084c46988cd104a003446c80af02f65774c35941a82fb29cc4cb808f06ea28ac0be89a31356267c2bb86910fd6617c43c93a3116e22bc472945f27ea106415489af0aba154c4d289a903125a342a4899d090664a4acb42a9811e28ac1cf83b329a226744cc94ff135105f60478a2b073626d40be8a9915060e7c1d98a53143a09e4c739455083221fca68889f2a0e2a3a0bec08f043e05f454383b30552285a0beca2b011e0dd43f593ef10f222dc4178923005222bc96f88e52746617c348945f27ea51549c3808d02fa14d4407c843101d05f602483e1011e0dd443c88b90fd608042b88a2b0172) (q (ReplayFast.packedGroup 6 0x267c3a9855b23f23802040c09504a2006c10e821f002a02020a3d745028e0254128808f1456006c10e821f002a5cf41d889d302f6275a0a3c095011e0dd410e8197075e0e94b9e9685028e05dc201899d141664f410794731f5e4954129963a828f0254128808f1456006c10e821f002a0ebcb9e8147133226740bdc2790101051e3b7808f075e0e94b9e817b105e005404a82511456006c10e821f0172083cb158213028e1704037827d80fa3cba0a3c08f075e1dbc0a388af25be28ac05c821d05520b2c4c2827d0d164f24510867721c10aa651580b9105e0ef4110821d045e09542e08a0901ca392c05194df1431084e7cd93df1f5d083e51580b9032e025410e8a0b327a51cc4c682551f5d05ee04a808f06ea28ac10e88b7041e02e40a39473014e05ec7d78a4704a60f220a3c08f06ea051c9ca89b6841f22dc452808f06ea28ac4cc899f133a4e64a0d417d83fe07cc4ec417b945609e404783751106229416787af2835051e04789cf1419038e04783ad06a6023a068c7550002023c1ba87871de226ac2ad96ad135102564e889f280471d341b94021814e53c2006c5172ef50006000800d14e50006068808f00025cf41d783b114d65f0c5248a5b134207fc04783751456025413c87a50fca515443f889f283605dc4f2400181a22684000808f00420e5c1d68023150e29a452c8a2708ce07fc04a8a990fae4f4a011ca6b285200044d084671ee6287452981ff0fbe0252010c9db14f626840688a6b0042023c1ba80232d1a0e5407188b71e6a034452d40e383e6023c1ba884b01c6283452f80a70ab64e92071d887014e3814536402393420004515869108ce07cc051808f06ea088410e83b514b6292453787df1e6a05dc71088b7115e57dc3e69597027a0cc44e14021804219ecb8386c28043268400080230036008400a8a1501c6023c1da968d13b600842de8439145602e40518221003608742db821f03e6029c7d98fbf1f5e3f242258fc7082e392c4ea822f063227b45018e7713f1038e04783b52d1a285c4ee8a8714ba5f2c54040d193420034000808f07460e841c680d102fa292a068c46714de06fc5394095811e0dd4515827928e20f3a006c001134211a45354001811e0dd451583bd001a1a2c06885710fce051c0bd80b904020254000990f2b2621e47dd88b7115e22d441792df12b6248c97e92e10052011c31a82ab0b8e17bc12e8661129225444a5887310ca205c4118801167655cc03a95bf0c2e05dc18d8844812b080405c87e70ae21a2c47388e128a62214418895725fa0b4407280e32b321adc02380290c6a171c12e8661129225444398865102e208c59d957300ea56fc0bb8e0a800300340a3817b055203441008a2b0fce15c4345939f2d4602541ae8001271e61a429a853706390006515839b083610741f080b90426000497893752d4e5a5449280290092171c2f689130cc24a6c4a4875732de0f8c29e400194560e6c10085550a6a14dc0009565041e4954495974080030f841008a2b01721f9c2b8868b011e0dd41de80011b925d04b1885c7124a4b2c014804925be227449b859d06b60b42000c4010fce15c4515868b077a088410e850b00021adc939895f12ae1c5c27695f725be04f415a82d08003182c2e385ed137249dc4a4895112961ff441188012b7e185c000851308110e6e20e820101721f9c34592fd1dce220c96f892d105e255c72c80e52b321adc01485c71bc50d76068817b040200343f385711456087c6dc946b0b1214d429b8fb7063b142c2008a2b0d160ef4110821d2c221ad4315895f0e2e13b4afb813d056b0c7419885071479083e1008a2b01721f9c2b8868b077a55949869475104e182c27792df126e26e4168831d2d5d02560bd800d028e0aa4068820f145602e4345888305a25a8c02792fd273e02543f3895f2b321adc2e383e1056a390c93095dc856b28ac34587e712be1adc2e3860b0c6a220c1688571077a088410982ab054a202c7ce89b90db61b5c49c42a9811e28ac5438a5d07520eac1c98a1713ba36dc525420f840228ac05c808f105e038c1078a8714ba0ea41d58a17014e2772107c201017220bc07180e50fce24b42c499270ae20ef49cf96a3011a083c277850d03aa066c2b58919119265a4aee887c841f02e4345820f12ae4b7c97e82d12bba49b495b420f8d16566435b996924da56da0bdc147011e26bc0bd83a5133d05ee0a389af13460344515800d0d16023c1ba93f310f2080c4b088b7115e22d447292df12b6517ca2a92e10832171c15489950be215544ce95dd04f223249324147801a03443f3857114561a2c0478375077a051c4d1817b27e6617c43c820312c215742a987730a1622dc45789a5135224dc472871727ea10042769533134d05ee515899f041e2654a1c892b12b648b45228998828f003406887e714561a2c353808f06ea02e4100817b07361ad4c3494412a7e257c4ab882f11ca4b7c0728029056a051c1288d5513710ad62c08a2b14ba27144218a36828f0344100800d0fce28ac0bd839b288202e434586b512be20bc072802912ae4b7c472938f0ac2023c1ba953f30d21dbc35385af0b7a087c0a3868521761604515835d056a210c504414784021f9c515839b288202e434586b512be20bc072802912ae4b7c472938f0ac2023c1ba953f30d2) (ReplayFast.packedGroup 6 0x572c2659021205a409c8079033042e17d424a83db00fe5bcc00c835b0c4216cc2fc96b9061a0c4417e839507320d7c5ca98f721750d6e81b8e33207a127430e87f30b260aa40eb85c3259210e4186902f0e420d6c35d903a892b572c813902d000209442ef958f092a357ca908df707a614ac0ec82a903a6142213dc29f04f65dbc81144959afa36942258337205e08d421d88651f1638bc81d416982d202120cdd15f21b617d449a416982d254d4b7c8053134e014402a89f92d3a066a226c0ab07690aa634984948337015400b99570a5654ec14c819b257230f20b4c2a92a6a0144b4e96970036567c2e096f900a6269c501805500ca05a426c953b03374ab48974169a05a3e2c7188b47014614ac81a89eb1736364c6098d7d1abe0514226833f02d2066c81b49eb8b0640da154d53500a25a74acf96f900a6269c154988f0a5640d2154c01b0b8213641548c6d178231a463989eb0ac2461a4d3d59f0bbe269c31384cb0bf21422504d3330885280e0428a0320610aa605582a90c51280eacf84d922e6567c26c88f52a6a5be402989a72a7527e63648fb505bd27ae28a8b4e93d323d404249e78b8202124f2d56f283d278e01896370159192e32584388a8b15140f249e195fe352c2338d4c93bb2b3c2338c6493b72bec2338d2493b3612458149d7963a360c2338da693ab02340d080312ca5274e3b1854c929f173c3bc894f27c527460de89cf93022f2a4e2c017053e42eccab82989387462caa28fcf22d2461c83f918d006657b24dfc0fd034200c420b8833025124d68c5917d22d2436c8c3918d042e0d6a2d2c0ef088602fca88848b08710d6e2e7863307c214c436889350b4a236447c835a93770efc3fa8756936f42e40d08fa4936b10c42a449af87be013c94349ad8ac2154c608418f831e26ae0c580249337177c4d4803f133526a634b97a0934f65644c846138b421bd430949a59002186227fc4ff2921268e2c8858f03b255fa4d0c68b30d9267eb8792c532492676b20982c933723bcc7a499998de2b3c63688ef1d7d265e0e987a6841f0bac1c6820e932b0a440c794350f45264e2f18eac9323177c313405d80ba01640f6498f86ce07b24c6c4c52815262ea6584968fa31f4476992e48a1b0f141e1850d0039260e3b083930f39259634b886f08be5df24acc70b1d9125262fe96a90d7a52342e187270be1248e04c81ec91cf1d541c0856491c3421c8cb82631ee1233615b976e914b0b54bfe48858cf6111a43fd9010e290ea62e9822481c70ea4071487d87525aea424c3a92bcd210e1d494628c7f0ea431f483187523b32414c3a91d8d209e1d48e22903b0ea4ca847d5875264723d2c3a932a51e1e1d499428ee70ea491740c1875203023abc3a92d991c861d4945a8db70ea4a8d46d78752517235ac3a9265d1a961d493288cf30ea4931462b87524a3a2f9c3a9257d040e1d481028be30ea43ea41ed875207b22e0c20529c111c63ec977e88df07d41bc846f269901ce225804900e611c22cec3a92d76104a2bec3a9043a1e2c3c8866b2652170a276c5c909da1c022bcc35f05d65a1a0ccc0f9033204a22bbd799277514ce2d1842289e70d0c299447988f21c7c279457380aa09a49eb45379ae6598a29ad295006635ca286cd2b045e3402277c02d1c0513b64a08964892b199c362441d85622be21aec5e106b90956016804704aa01d220dcaad1556144c5574417919223ccb1c440382c2503a1d4d65d07510f8e1528e4287930c5436e43b382ca4cda1d5c4eb06d657f4ad743a98af215f4a9d8ea0873759b46cf436b89d64ada1aec6450f2e0adc342435bb2d2002c3d542af855e089442f885d127a253438185a324d50d4e5638abf0aa62b0213ec27d183105ee0bd8dae863b17549af43198aba154466a42cb826e3b7215ac11709c50ace28c89be85531fb4a47427db01a2ff2109c18905660fec748420fa18e5f5419687bd06d505f633386730b8505ee23384691b89051e0a38b6f0a3e342a0a3c5190a362dd2071c3bf0fea654a068d523263d02966bc8d810a2e2e4a04ac5f70bbe5fcc20997392d050206136808480fb058470a4001812a28ac0688147011e087403e800107420e5452c8a470fbe02940478375044208747258a4f1376295c0a2851700de0cfc9fd40018102000404a80d104a2006c00a80e30546288c06d827c81c7000404a821d043e3e6c7d78253292502964c18a34800301f451580d10172051c0008449011e0dd4110821f1322289c50589e3072e0e342b989d302fa2834702855b02f21f7c79a8e77014202949c088b7116222b44aa853f26fa4d044c584b10da243ac0a0888680fb025451580d1043e05ec071962b00fa01bc2e0407d812a0054128801b043a01f4c4f40e382f60254515821d043e083c0718279219a418412990ec81c7038c4e9420f812a03440bd820f1456087c032806f042609549b185c0842708746e5905e841f0254128801b043a0054107807d1e91083e04a82510036005413e8095145603440ff817b04a2023c1ba82210036087c00a8253079222dc03e8f4d1eb209e41a882a882f7025412885af0b6e5f9494b89b881a3051c0478375135e05ec5228395075a1f7c79a899d132a22c44aa978501a105ee0408147135e023c1ba8a2b043e266413c899d2d1a0e5c1c689a9132a)))) (q (q (ReplayFast.packedGroup 6 0xa7cbb58e1d0b8223d44d384d709965cac188837523c23bbc5a48343066a4f9c670415f8cf608cc43585df0c1600fc032815f00fe563c02983db134e12520afc67b0ca208cc43580a5022e567c2ef860b2ed6269c4f183db11ea135c188837511a62ed45cf815f13ca1a24c318d6293cb35a419a8d3291a7234c68e834316f1278e4bb89c5874255824d3c32f0bf218824bbd7b32ded24ce33d8628923745d48b389d51f95244607d89e291bb244465948d18f961532312d53b225d08ce435823304a2189432a88d1225e5be4a9a8053134e01444fc801713d226442d8960b16c12346a9a886b0032005c05281172b3e00fc26b84cb088626442d885b30bf210e493c956f2eb1233e2c18c128c4b5be411982512a6a014c4d3886b00a227e400c8017014a567c24e85df0876233c128912711a2191414c829d1cf619ec9dd86250b66126c8388037226244a47e09123225a14c470848d1a0e200dc89591291f822344876844b2b7e49fc77248cf853e53e4a4948cd8a46268a445c5090f7e1f143e687cf0d8a1f52119d59f119a222c05282330876177c46e88cf283e0af448d48cf822e1274297842f2a2a600c0c488cf00025c942e1861d2b1d246e08b81bd06ea1bcca0f9493142232e42e08ae3072e326c18683a332be0b8c6528cc125821f7c0ff94829223119c65d490d9fc614d48e448dda26244d446887792a8e2f2cc238c1891a344c40d08fc0919b0294acf95350036279c46648cfa11e46ec7ee91bf086206843bc8861123e15aa466d13117b23f02445d12b046621ac05296f9224e44a4867967310b241c4218c5d72dbd08ce435959f2df2177c01f8233087644dc73284d1111617d421888cd057a1c2c31086a732f228442e1862d05521efc2808b61212637848e348cda83e4cccab792c92c0618840f086c8886310ecacf84d10bea00fc73296f90b6217e42808431283e10e415e8017119a2d8489748cd91ea01fa218c03f1cca567c26896f90bf214042fb861d0b6e16c421d85f510d6029424e84310f62233401280f5119e563c72f960b10a5233e8dd8fdd211e46fc0d093cc919b01e4ac7981a9117567c268843b10d654d400b805113f226442d88439138a55bcb0182bd187921b60d085d311a921ae02a82692a6908ce119912a8cab551c89a4233adf2567c01f9127226e44a48988e6509a244bc896844b046517d614f90bb13ca4c42290c43b21550f2695393e286d7112c587423392ee160c4d18d7c833719144664169806657fa052c16904d25be4acf803f014a09445068911093a08cc26c84d30336436c82f90cf21b2435487190dd0bae13ac368873d0b061c0448685208337134c26c82510bbe066c26c88f509a6094424e836b2ed6140ca9d436ba0fe46348be85d70da21c044b58863045200cc7e7419b91ea12741b583c90b6216e42de862102fa170415487bf0fda1404a9d915f225e461c0cd8235067a10bc5a243c991ea0f242fa823522be1cf48b245f591ea0c4c18a833d0bea461c88d82210b820bfcab091431f9e069459f45f58e7a54ec89085010442074a1e4d12f2262160c5988a6f03a614021b5c86d11a217d41e4912f224e0dac89645f5a31a45941b59184879321ac445893d0e7a41fc8c3917d12360f248a182ff223508ce1288a0d122212742ef9021205a409c807903d042e013c2fa83df0bae233c47a93f1281a20b49cb84cb0f8218848198e5f0b621b4411988d3046a21ac43288dd127a2164c518225053e63dc49986552075234e19e827b866e2e2a119d00f207a175c10b8701061a0c444b1896b10ca215c431823304f60892467d027207a40dc46784cb206a1cf42c18da4919f403c81e85f5009e094424e84e32066233c274852a919f1b442eb840911a6233c43188f91415244624e8e6509ba134447a9035204240b481390372066160c2758b9b06d65abc467833d1222148229ac2b10a6902960b482512df2567c0528a0d893a41ec895915d2062136426e84d322e645ec8b8873d0bae13ac368870112c625ac4798863141711fc00282289407280cb0593b89407582c5ca41af8c6606ba1adc03f00fe5bcc00c97f52b910be600082692f3a01fc00c94d2814b02940b485812b1e0004acf96f90bbe00fc03f96f306b624d417c866705521efc3f6982913ae40d48c584dd230e1de48c642f98b02563ca7a861d0002170c4cb82f92a7644bc552846713b20d0c5c94935ab3e177c265852b07ce1efc15481d286b75bcc01f807f02d21604ac780012df2567c2ef95211bee0f4c0eb82a906b6132c29581d307cd0d6e2ef85812b1e187400085c3132e54ec96491872e8e47ec2a989d6814b00040b496f92b3e177c01f835b014a563c30e89352a4237dc1e996f303ae0aa44cb85c32a7640d426992c9230e45f48fd84390a6245a249ad59f2df205a405289352b1e187413485df007e563c000807f2de6014c4f5832f05f21efc15485c293d72dfc6af4935807e44bc813912709a644b42758d930a06053c03f40a582d25be4acf85df0c1600fc03285950b22163c4d1807f2de6075c3df87bd0fe65ae431085b1014a134c2a58439092a44bc893912d12ee44a224ad519154a1254b948343066e64e45bd44959aae11a46b040a5aa3240d48138aa5014a11a45c08d6086b700040b482692df2567c2ef803f09ae) (q (ReplayFast.packedGroup 6 0x5c6a5ecc5c10a592ed633e866b152916f62de85af0d092ece42484150e4a4d5a5c8d29329492e061b2829696ff1e949904b7d885a21ba5bdc7bd268521f643e841496df1a943b942678e3a099a59fca950be12cee020925a9663142cbfc4b2b8d4a0932592c17d2e6a093258fd48b2ac52c3e3208aff8eca170a563ce2b0e52170a2bcc55326ed0bd6061934f047a01ec03c8699058a28acbaa97670d860ed41b18ead06be0a4417a89590af10bd634c86c70f7a1efc0619755158e5dac17a4afba16e501c8ee4ac7860a6172531ca631ae92afe0fe8aa6955b54ec295954495571e942724a9daf364eba54cc7690b852a5e58f846516492a5639587270b85106e595841a952312b4a0442db9cd20b6a547c6450b8515e69d780c3047608f41628a2b052215e49218131061929162f68a44950f17b4276436386c60264b384a858f1e1e542f84a83a52614aa27fc0ab2f59017e02f84fe950330141be8d4494cb299454091db0e7a4752540c73b0e7e476253fcce1066a2dd2537cbb3025129b6c2a8cd094d7029c5fe4a69825a5442532d1a9234e1ce48d14a639a460cf45c84a61845a007439083270c7e170a52fc1e103b606e2523ca5f148e2ff252fc3850706306252eca5d070a0e0c6124a5d9ad60e246004a5ba62255bc21c4a5980ae656c7674a578f0e1c841874a55807a0c42529c5db320529462ed864504d22524a94829a92cb2594cad4a4f8e160c42526c2fb0b85292e3c88786949317b430a4a478712359230ac5cb0c2929162e596ea944f1aeca7c86451cd202645134945808e17bc4a24a418d76289a51ecdf70c4128ee6758b6d0686341251cc6a5049d289e047861d0bb61af436b85c294433eac39d8fac943b0bc40124a15820e00924dbc7790efe452a49ad523076921ae02897568d934b5c3cc435b8ec6192a17cd6f3142908ce5be8d9e814b177c4358233015e029417c835b00021b243fa8935267a1b1249ac2f904661b24a9081d710d602bc052835b2de6567c2dc92c90872110a364c86b046602bc05282f906b600fc4f389b70d91246e49a88211235280e941958293cf21ac11980af014a0be41ad96f90002567c2ef803f2de628545018b9505521efc3f989e7305255121add34f2a465dac1ad8a0d94160cba1adcb9521765e6422142f9814a02bc119886b0bbe5fd431085b105f20d6c72f976b134e2e5450190bb13230274221435b85f2177c31085b1014a08cc435803f0a425bcc1ad8a02926b41e4840907d137e3e6a48dd19122da3f544df91829043174c15895b301fa3f322d2d7e922f10f4e8bc907b22ea3f2c6fd81a111a6218217cc5df0c4217e42db96f92b3e0f6c17c95612b1e24d217cc821077e177c31082f90eae0f4c052959f007e110c07780bf2dae16dc2d884390b4a152a410c3db2b1e177c31085f90b6e567cb7c89348fef1fdc2a542f987b6177c31085f90b6e5be4acf803f0f7a54acac7891a814b029433b992f05f20efc3f8996d092b1e3c3ab42f9807e177c43582331042029433b85210cd62644057860b00ca0be4b798b95092a0a6450f4977a0f63f2c156913e926b00fc48dd6f313ce60a48b940a5815e177c50e80a5022e02bc4c8882112360004acf85df14361aec35e8a21061a0c441798721305e0ed248dc0012b3e177c01f83bf07b6287435e86bb1436038c03f8787126a138a410c0af1042548ca95820b07aa64bc3ca98f690435dac4c88079015e08cc43580a5022e567c2ef803f104216dc1108621065219dc5134821aed6264403c80af046621ac05281172b3e177c01f85c11042289c19789a70bf21c9c0be482190d600fcb7c80a504665dac2ef940d0cee19ac4d38a0d325e2084cac8977123528de0ee81eb01dd289e5138a35859229944de833d146d289eb6b843b0bbe1704510830d14420c441da835f05e25444511c09f004928863858a1b143b63dc3104a1b8c3a05f24c8c233010a286c435803f132217e493c931e9437548c31448dd91ba2b8a50cc443013a0af250bc7630a8d279602989e4942b0004927832f0a42282e3df87cd0d89234e018883b10465ba20afc0fd1be213acb458832815f234c0af80af05860e5415e886b007e580c364934f136f014403f415f815e0b0c1ca97e5057a21acacf85df02be234ca0f96032dae030c16f92c90d3925fea65852a9267218411148d3815e110a0afc03f0bbe21ac29080af014a045c03f801905860e540af830d32020bf20afc03f0bbe02bc042807f00a20004acf870b296e057a290c9a700a601fa0afc5df0c4216c4b79960a815f0a7c33d866f1266057c4698251087608cc05296f90bbe00fc29080af14162086310953b0b6e265ccac976b2de502beacf84d70996208405789b7034248644bf920e90433e947ff897f1fed148621d8165141a282a057c0312b3e127441096e9015e20e4046885f04461482410c821104620e44308129044603f485a4a0dab3e177c31085f913cd282e7fc921323fa42dc01881a1011a27e6aea822293cf00fc265852b0a120f9c4f2d76b00fd246e29589e31ff2068490948d382be24cc128867b0876194414f823310d6029408b959f093a177c01f83db0c4216dc2fc88d32de601fc9fb8045154a3a9448d89e3136e047c08c8fcb034202848ff83e12d95278e5a48bfc91a7177c31085b707b6) (ReplayFast.packedGroup 6 0xa9e7d482a720d50a8615682a11f7126fe25589be98f331e45e14eeb83be027c9274ee7892e411a76ec5e10e293b4e8848fed05464272763c2fd060d3b0e05e95c69d7f15846064eb38fba4dea6b4c20525ba5c0459680eb018235a2755cb2d24a53a860a1938c9cef157c2ae8bc89ceb1e1c38a40d181a203b2710c81d32b2170a70dc03f1ff935ee9cb852a964b1ca430445738a5a14ac242850881a3034401f976b0ae639b45568087053e54a454498e52c8a54449a7969729f238820e6cfd7210e0a8c87f40d1aed615cc736808701a2073434c8d7a839b034404398e52ed615cc736832f164a4c1430381cc964b03442b99931010e5dac7369425065e656c598805531ca54a4b6b8b7b155a07341228e771d7e648495c94bb0a95073602a8aad010e2c92068c0872a520a7c06881cd0d325f74a4941cd810e03445449529155a15ccbb3829f01a65094363935d1c363f04838912529f259c42d98e4d2b920d7c463803d061a20f44129027039a127483691309c372ab4043829f26ba4cac9a794f8929341ec86b8253225515ce55685730d7a54aa2b9cbc72ed603b40438949271615cc70d87c51c430cbc9ae4e1b955a021c35e8a371c4133867e29075054643c24a4d76b12922ab414f82051c4e33824a4caad0bb6191410f808701da28dc35d829f076a2524631d34f18c52f1e33b8aad955a1b0a038c02d00e12eee5e38bbb066e2efa616c55118593716015825c86e70ed417583729a936514b704257807617bc12b8614928b291c0c3827a84bb09744a24bf1ac8a2fc2685c5a70b661c5203ec02b00f930261a2833f1ac52fc6a9493f69393342c05246ed8dda27245f8837f1811342e9c2899a97632ec45c74aad9a160a7c07690bb010e655c9f88aad2a525d8c14d4d0b853e03b485d96a9269e5e6472e8d0a98c703b4cab8bfbaa520a625bccc5d30be31b25a4cc5d29f631b2520cc7d30be318a513ce1b1d560ac4727498f878605444c7929293930ddc1c28bfa8ddb0e0c1c4837d1a9109ee13d8d6506fe34fa13dc38506ee354a043c08701d9026e73a8b9f04f62de2043c087053e261c16486ed01361914bb5808f1d2209b411c8241285a0bdc0be46ed84d24d3c51342c9aa12272415682a720c1026e51b8087130e023c04d87bd0f8e19045bd924b0c3a170c3c382338dda0c2204dc0871aaa5b5c4c3808f053e08cc061938b269e4fc434c823d25f6348436382050f7e0b2472e94c901360dbc17ac2f124850b26977976b2dae023c14f96ef02fa37bc9888ec719a22d2428383832a76450a119c08725de28dc03c8a412a120b2413682f514721fcc1199841148d0b26043976b146e261c977808f0c3e09a435e862b1b8a4e5c1644dc5a60a39741f4864303a5290604392ef2ed65b5c4c38079053e1914bcc942d2efa3974520969d1d4209b251ac29f2b8628d26aad1231f820ab48384987930e41cc7e182b122912dbe272852c952341fca03915294ef41c44ded407224924d63f695e0810f021c07642f58fda02ac3634233aa5a14b495c4087937a2decb6b82f5146a01ec9c5963f04da021c3f9969d041a1b1c5b780bf0f9a5552043c9bd04da0a7c17a938b152228d45bd963f14ee656ca4995232ed65b5c03c865106ea19dc6aa852b0a5a170404389352ec608cc6e28e759dde0cd41a18d2e9b8b2d1c5a28b8b28462e826aad2b92a762cc45d9d959049d29de9828697018a5294af88bb32eaa355251ace752a16386a4deca9105ea4e2c14f8573146e5daca919493137a4fc416449bdaa461874bb58a370d761af430f93051cba4f041f48ec30c86081451a8dc50b850b26a4986bb0d7a187cb7c8eb30cce0b24295881d146a286a164d2b92a76141c0e98a77059260444de4eb3a9962cc429592b89c7f172c2e39158952342ec17ac0ed1522548c14f8e3f1d660bd271fc079152238fc75f826c9d9b2e3cc338d709d8f3344283953b22be45a4be891729d7f191414f977d2d3a5e6472e976f2a46087cbb58e911d4339dc1274e91865a38943df87cd249539decad860519a2141ca9d915f22d245cc897844b2fa25fac5c94a91aa4638fc322829f2b86087c128861f0c3a1af435d85c301da1e1c3d282691cbe2e04bcc977d1c563974b4e953b0a56279c83f918d22fa46bc54891529c7f03b471f934f04d21b0a72cc5d331592e1688e9193170a45fa71fc6c3053e5e6472e8d0b01d938ce1cc96709c63190c4374e2faf1a079c4374e25952a0cb2711d6f304d538863ab93469c235e6421f4dc59b8a38aa071c3bf01c61e1c2724e0b8c821db2701c0992e093806a5d85089bc7123c3234aab8f0e2aaa6e5c00f2631371630f861d0f8a04ac2f983b49b5f36bc13544959bca12549934b7196e2343468a47498fc21d226a1c7e30fb2376254cc5d50bb2350c865476586e61d9454c4daf8bfa1dca6c0c5db325e63dc3ca878f0fa935d617583b49ad70b541354d69817e5252043c52d2976389404383b495ff17eccac45f3878217c42f98afe9aab5d8c49a4d4b8f9e07a42834d4582fa2c3c7154d33826200925c2cb851a4b2234ad74d238eca0dca68ed8550229342e052844099c353e41b195c3017e07b25d9c0570fda2ecc2f84cd5a08246dc7ee91b1137e46ea668c52d2eea10fa659c63f0d092e063268b80984b57342724c058ed6))) (q (ReplayFast.packedGroup 6 0x13fa50dc93514350666018819887c7174c1f150218fca584a480c7e512013ffeac594d29ffb1314c914bab8e5a2eaa7fbccf7296d3fb667b926898b331647404d438fc2350a4dac1f725b5266e4cd80a4832306444da4995818e26524c1c7f113050ace3f182b282fb24d40be4fc988d24e7a1b1c2b706c524d649a80008d4b08b43524fc783e64e02720c4691c81153e3ef854e9c2b12c470a4845877621127ddc50f325939ce1c18e729203145c4804edf87323b7a5d1c2b1174513ce28b84f29f730e049224fb7870252e27dad7a7292d3ece26695d09f5f403c81182a31f153e9618882d3048a25627b9c2ef060d2c2e1a28b0a9cbb4a4c122978a85f70bec1b74e55a01e40ec1588f8a94d341fcaed9152949b29a4c61418b83162932712d64125cd35c6a0591dc96a71b947b94087a7e2021a446ce55111a1b72475cb5311d53186712821d0651316e15e829d17630af41af82c296a72ec419f83451ae123ae6308c7b06862d4a442c52b30aa3b2a37bc329065e088454a4493af4e4fda057cdad17420d0c6b2408781da221437b861f0c3a021c47597e5057a02bc29584932dde316cbb5888a98b714ac2969855090a490c14785c2892714ac2968087057a0b0cbf28269269e187c30e8e5d260a4cccb01809d09fa13ec27b95012dae0d7c92186f109b63472057c087110a0af4bf28269269e01ec03c8493015e021c15e97e52a025b5c62d449380f601e430f861d1cba4c14999809d082a282c921849319213e763d2850497070d0c19b8b829e0b142cc3c4a4d811e29341b84ec7821e07b2715ceef18da4e8462e4885910a03b262dc3e508812fa615c8be92c3d316600e82531c9d221637b89c9110a021a603cbc118e60e1c62e4be986d20c1a5dfcc0706762fa25decbbf1779312e6288c4b066e31625e4d32b0b662a24b22803d1d8d2efec44838706f2316a5decbc9177a2efa1e6c1f50fbe0f326e2d56d12cd14362868c6c99bb5ff400b97da949b0a34526836e998b30941874cab8f4a285a648d2510a093116241854893cf0de46a9496781320a7249ad845010d23ae33d808680c7494427b80628b131f743c085888def1c8c04346718ce21fb49ab92d71c55021e49a952312ce021c37b93f1269e389c4758239198923ae04386f727e2389ca918b951f491bde9f89523010e5c2c78286f72a46021c62289e711d52846171956893cf3c14a918967010e03b44f38c470a5a28442e04c47a35a2be48494c459e0a548c04397af11d5200e5b18cd9068632aa37bc6c30dee08744018f9d048205f4bb59734900703b437b8f9d00f25f6cc988f05010e548c5ca880319491bde13686f6900731140fd963f2a46021c6608cbf192632ec47588030b8232d2622c08716b91bdea918967010e30ec5a68c47188a337464880872a46259c61d834303f639b435380d3219e0f4489988b3108225c46e2832f0dee30da6e2c13d2f925c0237bc34303f6050cb09817102da1bdc6e24ac7958e17c2648c9671921086e1c0821a9f4b3c144754fa196ba324ca098cba9f3b021c4b38c3c86630f0c35e866702fa2a5439083309ee71b8c08a4e91997653ec6524e4b8d3263326c2d8ab1e5d2fc6186839905f926e610e87c5152a19e24b3c93512ce03b2475ccc119765e1c4754967937209444b3976b1b0926e607689b904a2272422389b917e217f4128934697e32fc4505939312cd366e8398e5722712fc64dc85db12ce0944c729957152a4e4a4dcc0ed04a2259cc9886c316f639b4a1280871372392c5f895290b62034cbb596d704b659141228607007a53e498296f106e2366c66897730871366e1288bf31b352fc6a948bf1007a5dacb6b832f048a53e41b996d724a52ab68a38fc320e643bc0458aac9c9709443618b7b3262259ca948e911c964f6c9c58cd705365b5cbd44e4b9e0a26e4361896731be14ac72582ef02f93a461289529137239b436189672ed60cbc9ed938b19ae0a6c1af8e9092cf259c0439523194924d633b893492cf4fc47ce80871ee644bc295852d09d212748388e57224a132c26c84d7225a409c89b86d101fa259a7cec08714a13dce19f833316ad32661c08c989eb30bac9914ca386f2328a4b3d5f512cd3d360968133004933763f287df19b93d260a293f89e6b33041c38bca9e0b021c285957d14a10f2e3f283ca9b372944a9491d521ce3fac84d966300aa00cc4309625104658248834c91810e142c28f957d1885318e6488caf0666325a604c52b0e5a60025e3d093238a3f84556c0330a6d2a6e61d8c4515362d32534ca69195e0cfc5b24a6986820d145ad4a51b0b232fa352c01d0d4923ae652966f197509762ab8cd284af30245c58341173d03462e4825c810f03b45e3808701a24bbcbb596d714d1021e5568677155a03441648a35011e021c14f82570d7629446314257853e03441648aad0c8a366cb6b86a7228e2dec12b913b11d644e421d93f1228a15344d648eb8bda41cc7e180330c2a09846aa425781a20a7c1648aad0c8a366c04386a701a63aecc989147227e41cc12b913908765d848a298cf1ddd095e7268257117e4344475962132b5366e713977d2ea929a60478a4704f60814b7886db026629a24d6cd9b135a30642aa8da09ddf31cc6368561178103ae10680ea91a3023c0dd81bd007a51ea0f1c1e311a1) (q (ReplayFast.packedGroup 6 0x91c9728249029e6562877c68b30d13b5e061977c9d9b3b5c7664c7b820e138a4d5d54d08b50dbe63d846b15ad0db61b6836f052226aa616cdd30aba30b24ccc5b9133143ae6b186111ac136f66398c5d06f6314a59cc1a111a50a261448a948c470ebc3114b2396722c8c59b84691b792c8e232846b16453be62328ef8a1cf32a41c38bcea1bb1e443c58b3e83631f640d84ec7a1ba44ca311c68331d5125631185db092a1e543424dd98ec6152a6dfc22128f52ce659c8dd908ce36fa64bd58d20e10ce6b818339192d2fe601c93028217042c7634a8197f22a04c5e50dd8d5e44d286cd40b20e142ae3888310a0d70e9c0de5067987a32fc3088cbc9f4b178431f878b0d093e3e3cb996c9e6b12ec8134eb9af320e3cb014e6baf7a1e1a5a5c29f1695150e2a18039006a3e2a710c45d2a4a116a70dce5d1d9537b6b2195df0d3e272a6f2c6af2109333e9db8e2098c732dc5ae8517197d2cfe1e18b3e944751ec5114c1da3a23fec0cf9054974f2e9c72b45359d72580a056ce5b183a088a041c535015a0f6c6678e1b007e020c04280532a561efcc00436786ce39ac17e499b8512437229bcc633189030601d8536815b2a24c7280850a6a02b4b6b976b146e333c70d803f2b5a020ca8880c12d3a14b4c008c0909961f1498f91312672152c4d645358a6a386c4cd80ad1bca44bc8c48fcf231655148af907f006609846f691729bcb021429a803f1c36266cc728a892c8a544412d969d293114d66f283db015a0214a9480d32ac24dc41d0838d052a3cd47e7918b21ee022c29a907e9e6b42ec52848e798e6314c63688e71781379605685ad237935d698f912e99af0e841614ccf815a111a61bc3111aea0c32617c55f0aba306260ec033006e3e3a5fdd031098645ea5ecc39704211d0e3a1960297af12142e14bd5aa225a5a5dec77b25512ee63e687c70de255325a6d29d2cb11d0e3a1941e96975e6485d4ac383c21e8a556c4a724392a6e2f183fe951b173446a4a1d9696304a4ffc3871a7d27f68929647204d27de66789f722a612fc8c349fb843e044cae6828b004927de25c84b522a927b651a8a85059126662d586848aff3cd465244f3b16e3e6a056d06b015a0214a8f9561074237949b898f727b6096c1c6942d2a561f043df83db0416034c1df80652dae5dac2bf832f09e65bbc4cc49b9951a61c48998739226d26c660e8ac308ce30ba47ed54d08c119e634e82de8a873f14018902a8a6f00d47cd44f3943e6344a9b42dd8a8610fa056c08501a60b74279931f053e41ac7e09071006618a489996630a6e2184045882321da02b415b9123034a44c2279c4f305ba0a7c04286810cde5a74bb58051017e318411082ed004a00fc86585ad84ae419a279c5ad010a034c16e829f09e64c7c33c47d1899e0f9a33cd06b1f8241c401986290a5a44cc24e85371cae023486c912489e70b7434185ad05ba13cc15c906b17aa25fa279c2dd0b5a25fc1d78395056e41ac3e88bd685bb0214069906b09e60b74b4e940d00a202fc0618de531ee19e4a7c824b263e43b412d8fc11d0a41c233cc0d31bca63dcb4e8051017e030c91b94f904960b2455688fd04b62ef216ec4f3010a034c2d6906b0cf24c7c4d8866b0156034c7e0907105ba397c3148bfb04b626e216ecfc120e200cc7408d55011e034c02a96a905ba4cac89985b3177214dc2be803d01120c2450e967093634c7c83589b11f8119e62d689ed12fe13ccc0c83c300aa15f433c49ed8b5a25fc83598f709e6021402a93db19ae1a142f08679a63a0c42279c0850b5a142c835806506ea13ccb4e940d2ed6014405f80c31bca63dc12594f904b619e49ae8c371536050c5a64679865e1efc9cb44f3810a034c2d6906b09e64c7c7408fc120e226c405583990f1e1e5424a867904b639a44dcce8521d926c683880331bca63dc899932b0b9a096c742895d21da2184b3288c50bc6449422a83f489e7021483583c317b21e5433e866b20f212544dc8a950e5a096c4d889ed13f627fc4fb84f313f92f6604285ad20d61fe45ec83b52ec635ea5ecd06b0b7a02145ec85ac97af19bc10e87f90a5614b4bb98ecb090a1db43528eb097ab015498e83110ff214ac2968fa525ca55025dcc1bd13022f545eb8611177100363f2800c8b5b41ac31480850b5a42ac98f88f52cfe096ca4c912ea15716b404288f521565dac2f180d32cfe096c194832f04422a543229880979306443b642ddab3a0154acd80c305b916b604285ad263e44bc5e4825b11ea5262871d40720e12f26835959d2b364cac06186a1275e16ccb22969d007a54b4273835d0afa2f249f598f692b3501c83f45ad8b5a256489750dd848a170a4acd15323125a0483f45ad810a16b412d94cb11ea623a2d6c085043a0154041803d11ea2cc4a9690dd0b5a181c972895906214376a9d952d03a2139a86cc43b225143568968fc1225244c44df9026a19b2a5424950cba24a576c8384fa58bc2023c1e198851f4a39d2863d10b1d0a3fe2855ce1b1661428683f8fcf055a450a84ecbb520f302ac542506b810e0212773c49d1dcd411e04690f2932733dc4c946138b92184a2bec67d0af940b61c193ec80fb12c403e400d86860032811c0bf28ad012e1ef804a9d5b33dc7564ec999ee3b220dac08f03693eee0fd8fba93731efc4dc44ff810e) (ReplayFast.packedGroup 6 0x125a8a6caf92299498e8438af922b53fb69c4995b1fda63fc16c480580922012930c9ff2361496e83d917704c63d928ffd0f90f4546c68408af922a927fe840918f04c63daa4f3cc73163a2e846c191b11b5509f613e89e713fe0d341c0827ca3f335846d58387182911966d58da708ca360a8f7cacf18de11ac6364d439a861f743f38ddca3d70324bc151e9ab4e1bfa8efc05908c145260858826a1a71efcaf44abb88ca2aea822c40b16493bb61bd90449c1b3834ae24e2b8f7a609a5ddcd670bae17348f74aad963a36ac2348d82920f363c606855b1b0d128e48384f4893f127c25149e793ce359224fc49f155a12fc5dd4aad893e2ab48f44c7998f231d2700c7bf1c01389694497e689473bb425191eb09424882359c6110d6530ce0c48548985330cc2ab8c288f6f003c3db4e018f8a1f345634cc5a4ea08d2187c30f09ca38946624c1b93622b042348c1a980f1f143e687cf158d2eee25491de933b2674ae6433386662eea5f7cc1308ce302a5dfc56317890d066038e2a86672efc1a0833317dd008610080209a9347fc61e441da26a4494838841d1f813466869823522992b5e7e1913f01b63d72491c55f2cdd025e04b8922941b197c95383a886df2b5c139836e80fb1cec2e4807c8bdf0cf468c436f941a17bc1b786731c023522816d1c5263d17be56b85ee8aff291c2bf4ad784d62b5a762cc9317e632fcac28ca495af2b5c1b78a0d07b6176c6a4d31f0fe6021c0008667152a5ee41974ad7941a0dbc9a38581010e1a9ca1486770cf6352419d8ad69a93172c19d8d0b09b63f04813913103422ae256bd125225644dc7e085d51a912abe5578ad69d6b04ac955483189f220c2738c0b920592836135836f0fe6164c0ec8e011ce2283498f4e7184b229da700c3db06dd149e205852694d729ac58147818fba1e04b0c49bb86d247e2382d14b22921de48a243f184025862119c23324390dbe1f8836f04d616b21b7cedb06dd0ce619c8c3c86df0fc4382827306de14aca65935922111c16135870492cb3e2c06d90308e0b1c1435e86bb07e20dbc2d693471d8a14ac6fb92d12e8e0e342fc89bb249207647004819a80e3e6a382c26b07e21c1429594cb04b244223d4c1fd0f510fc62f7844706761af435d8965225e44947ad90cf1f8214b4295802f008e127427483f1117a231c3fe8819256e659c89382511d8917bec6486a71ce217ba56acacd15aa3ad456c5257959a2ac41c38ad89bc7021c0008de32679493e5518af115da02c456e4e71a24a433c7389132a4975fb46af4fb196360d0c55445ef8bde3f924ecc9d91abd0ce612883389dd7079c775461595c22bc41a18aa28bdf3c0c7ed802f1f6217bc7f286151fb537462ad8dd086b7193c04e835b158d2596135924b0a1619ec4b2524b8a1609ac3824bf197e20c42922c5ad225d1c1638286c2992f325c8924f9d98e22d3c28b8c688e0b65e43824b0b95fe170c0e98f9c81e3174c078822a955f2abc19f8b0a955f2a9c1a08aaea45f0a34c1c521d8612585418847058b963b6c2d6912f293254eca968259267e17f42ef85cb14161c1409c80428e0b092438288750d3253bc90e4705a9ba1c1290ecfb51b9b007ca5a4c7f8d323ffa476c5df2b490f262e983c92469016e02d88ec929f12a44a745cb98fe172caab8c3c98ff18a463f808707b6172c7288a4d1eb5226699986d726210d2e1a5889904512d969848dcd16c9469e5678c5d18ca387c63745cba34e48bc63f83db0b02172c90e85ad2925172e07685ad22663d6c7e091252256036c2e58acf163618446a451a7a45e31fc8d38628a45f31fc1ed85ad0ca9487649085e332f259928ffcacf014e2f028fcc64d0ed947b6637865918e547866338b4f0a3a31c28e8c20d31814716cad91d0a34f1af42c749dd93ba31b25bcd8bf16f144b620a99152dc90dbe4b2836e8d1f1a3c4da436f86de021c7288f6898ff25941b78b5718792d96897964d20692d5e896912e92cb0dbc5284959a0f63d9412f912a86774c2c895433986722d9419d8b56892b1d5c2e1436fa34e25948978f6912b244b424a91c523c2428495c835d30e245cc076836f18fd47864b29544892b41fc89790db2a8a178c24a91890bde580442c886529d60c4c98f97472cca4ae224ace9d092a42828edca95065d4746a65840f2d82180c19751a792ca469c83f912f225a3da435391892c02216c40090a1231244bc30c8b4f137259341829034a34f25944ac907f225e44b47b48087270a457c024917321425ad455092b32c9a175c81a8305231925664b29153225e44b44ac405f8656017c1945109a2122d3a56bcaa115ae0d0c5665109989a0cf4638496592ca4422883c38d1bed259688396cf12c9441e12c94989b0b43648924965aa76441c8e8949932ae36142fe91a7268e261c85d91db2ec62cc49888964a3b74c7ccaa972ea20f41c489b85d720e23d6c74091d1010e00046aa865529261aec35e85db0c8a44ac985841b312a2b1c8678b8129d217f48838e5d32a947463149108a3932a541954dcd82ce059478d4d859b9a36128e2c5df1eed46de7b78f2f05623c028d8c06f03f247b2382d7210a0d1bfe382859b0dfd34ce09c8d32a34f347c938516db25621ba896cf6904be41fa597c55b165d4426aab9498a20f4a2443a85010a061814b9042499a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d4a43fc5dd10fd4e3e69497d298f3029422349f793ee41125dfcbbf18f14e3604285caa4cf120cb6186630f8a5d424cec033246914e658d80a7182d109e31c85392e46499c213498b931626728efd5f123be093a9c5ccbd15c611ac65d49cf8592273a592c4f71649327e0f08c9ea70331b45a78c71189a1ea63f187a8a6fb3e6c78082631fa54dee72890671ed935f66398c670aae31aa5fbd85b182d2a066be94551a010dde5408bf71df20dda3b2c0872a1e147cbe245bdb1ee178c2de96650ec9464e60b8d631b3e38146d64d419ac230546ce8e051b552a4e8bb907b1eca2a4c8ae4bff8a4660b22bbc57718092fd665f8c93194a290c5ae4bcd8ef2628a1c1c50b32b2318a1bbcbcd07062fd41bb8bfe87070df41c18d4081a300ac06849b78efa26dc8cc4cb1a3221dec8c949bb8e4226ec2f84c99993232c2773cee7061947c6b4b80bf276936be2e993c71bf527be42484148e9327bc3a44d279782305c3088c14994f36bc13a4c9d9ab2349c19b8d8c95332a648f8421d845a007410e90790cd619f47004bcd994e2f341bc8c9ca6f30c043b25377980e14229a7c6af247d4c364d689fea4cb587c178830684fb09f48914fa585160bf269cd3232cc92e365c68c6c969349945a44d358f8a1ef47d24bed9a722fb42ad8d348b8f396484285c7210549965c694fb21d515b60d0856c821707b40858098921b243484a4a9797a22a5a5c7c9ad230d2e36c4e8da28ee31aa43b84abf971a2afa584cb8d171e07e45845233a2b248bea059084993f079c08a91ea851b0a3415d4b8f971a2afc5c7458b8fba162a5e9cbd319b60e0464f42bf919620d2147c28f057d3a868a78ea122e5478e8f190750b9a455a90ad83b210545fe8ad940b210d45be11c94cc854f0b24153481990323f1255fc201157d439e1c29426a08b454ca05907e9f774554a0590809eb345bc8c985312309129e25f84a723093bae7af80db1f893b4e1c48eb29683178473a4a9f953e2d02750c4bb206139de7e5916720624c348ba4c7da2ee41ec130912a977f39dc5df8c7c9cfb1a9412743aba1a20eac89d418b803e062c14e4e79ab9a0904bc54df39be6487272ed2dd22e937468bf84ad2325350e90a91ce999b39e418849b1936205ea03ac817001201d24a3c5cd128e185a511c1bd246e04b451143678dca3ac2157c77b055d026604c8366926b1fbc3ce467999ee19e2109c9350425331e1a18fba986b1a7c8224a358b02350a3b4c769245d0e4e1c98e7c944f28d451342d78c920b5a50ac22114292a3e10f8a8e94e700040438a7285f30be436143d38b4a0f4a18dc3b9063530c63f39232866324d41984c2d867a5c22031c00f00c50f9610f83e481c71fd4071415f894a057a530c22114c10ece25d83b2855f173c157466dae7a19b22a7c1fb0a9d30ae72e94ca98530e647ac4c1f866a3a82593cc1f185a30a21b6c2f306d92a5e66d8cd30ab62f4a0bdcb2702f62a5a156c2ad20e92f3e6e88c31186a154c6154a5d9dd6476a1e6cccd179e331c6548a5d0ab60f3252eca5d21cd29fe53f8cf4998744fc7e581a522e92bbe1eb83d515cb1f04abd42a795de2b94576846919850a8615082a71da5306e267926490e344f44384b23952a4d3a55dd7a52f5926c64d88563164526c64d88c1b08d62aea7c6d03f034a068c7c64abb93622aec60d53639f2e40242589000a6bf26044f1417b88d605ea4fcc03313f14d7683d9357a80e453a156d139055a3f126eac9eb154a11acb9542e1a8f606ea09ad6fb03ce0b82097c135025e00926e8cdd10ac215546ea4fe9834644fa60ecfe9183940fe81f91a503423f629a7ceeb06594d0e8f5886ea6471914991942ca66f34ccc57532f9fb6502c7cf42d785ae5df2150c2a11da54cae11c94ca9c8b16cc39397b6892753bc12187cd0925308e72288bc980f1efc6034c01aaae3ddc12c4beb97d6308c19b8c00a6532a545d65283850e4a0a993c7bf307d4c7617e8995049d485690a9052a57f004c0209850a42b483407e90b71ff24afc90a4cab83d61f4c43741e38b66078c655531790de117434f8414a27b1bbc0899308981f21ac03f45159826303c28a8b42a0b3015482c50299f8640a489e9145137e45025fdcbfb22e949a622f92e524d14c364df9170a61347ac982d54d10dd4c0e8bd877d22e94bbe2e681a12eed3fa67c98fe8a5bb3dac06d8fd0a5b745fc81b84b12325376e11d8dda8993157426452cf847652d2965d95b08be49aa962d4b5049d428e8bd9175095245c284fc4cf3131359e00995d897772eec6b390a30b92427a886d1eb08c13fee7fd90b91d0a44324bac71d028625d26b8cd71216d2df601291eb16f917fe2ff95dea57f1734b1352b39fda57c2956c4bf28154aae8078e5720553fb69c48fec8197645406580cf08213fb67f6995b0b4e5cc2954c52329a9343e0ed85929a1b2bfcc974b7196e23434bf08b749a1b2dc46868d0ea53b07642844f93834606947c952978f161e443ea528fb042139a943c7af271d399e0378e669cef39dc63c4ddb85aa52d26e8cdd11bb54a0e11d8024a5031b4c7df407781b601da93cc20929c5259e0dd931312cd49de6c68c670c22362a93ad15122b612a48aa5273805e00e478b5271abb6456a936d1532b1a41fa935d4a5251257c2934c45d08b60334c53526589ee) (ReplayFast.packedGroup 6 0x255c4be86b10e761e0a52dc1fd1df127de1778e44900b1b44b4444e3ae965e74a5544df8fd20edc19b871d2b22309a24fc22d299506c66b28d5d03622ff20f4c67b32f2127c5b081e90d7a1aec2ed80870002286c33387a509be3804585850089bf127c5b0861d0d76016c77486bd03d2286c3c38251010e137ca9d89f7014a4ae4b5b88dd218d137e5b08a1b0d76127c2ed86bd010e00040f1861d00b63ba40f487210f4a094426f80110112645c21f849d014a54ec77496b709c63fe48fb91fd1efe48348cd921300522012271c0870d4e47ec8fa907f1ed245a4745807289bf127ca7c8b610c3a1aec02d8ee90d7a07a450d87870e421e94043843f014a09ac11d84df2cd20c3226fc0011a66138a24fcb610c3a07a435e86bb0bb6021c00086430b861e9424f93112f320274a468ac70196543452d449f8bb62d840f486bb0d7a021c000861d0c86170c3d287870876127c26f952d257232d2717ce010a012d8633d8087271914362b08ed283d307a474a86bd03ba198c74e850d0b063a8a0f4c6bd03ba198c74e81e90cf6286c5138b612e721d2a585c5fb00b638bc58552e19cea17f412c52bd8bba188294fc19f17954a3e12f8e98a51712dc0d18124a4eb18a499f836ea49300cc13086fd0b464f228f8c5d7005a097c11451e782261bbc27b84cb2641113ea448de72be656dc227960ea3bb000401e8d672219471e01e92e2a35b09a4041510b90464a7a874c11d01093af66fd8ba310b6167cb0b4c578eaa0e0475e4c5198a253ec62b4a5594aa01fa012c025047e0bf2866c6832c4542de043933f010a0dba850d52d3025414e1d881bc9ba31c4429444a7a4ea129c6e84fe184da020a7edd1c51d953b3e01995e513393a2e019802d1e0139ee12894051ceb094404195568dfb175c37e82289c8756fca328e428cff19fcc9242f1a43a0c2417883692515383624e8e0c9c332d145e7851f17db0cf45f64e0da642127a6b6d47d0105343601e808314974a14136466584ea172a24ac7ed0bba1e2c33286bb14961252537c5dd0be204ac73a4575a99a65221b6c23b047a0db42e1453b813644ba1aac02b0b92060636980fb14dd05c60fd85170e360d0c71c40ff8106172a048c3430fc21c6c28b868b017207e41de81450aea573ca7988b3116e22bc420890303aa24dc0b89563012214ec07f835500ce01b40c04cd186863832623cda32cde35825d4c08301d926be28f81fd26ca05b24b9c3bf07864c7a468d2ed287d2306c3092e08bb30adcb3245d1811e2c3c1194491875a2342245cfdb15f23e7a19ac0872f8a5bdc19a9873010e5f1419a8d2a8873027421f439d893a0d9683d940b229d0a16b9c9316823b020c03c807b010e39246b68365050a007c08e8b7d085a2ea4220411d850a02fc0778205010601ec0438d6d003e2f540448365091609a412880d32df20e74a96852d027610e414f8c4723ba42dc7fc90e923ee414c1ee85d92b1a2354027811d23cd10e6296952d146e021c21c90a11b02551221cc52d2a5a09446239172873b020c03d80871ada0a1400f8bd506ca122c128849d073a1244220809d057a42ec5288438892328dcbb580871a1a54ec21c829f1b02428221ccc471ae10e76b7c8285146e5dacb6b808300f6021c6b6801f17aa0d947248d29091609a429594cb073a176c46081d3297613342678cd1283e34f40438e491a523604be9931524390e7629594cb093a110404e82bd21763f82142c48b010e35b4041807b00f200941b282850a564944885844686cb021c05285df018a15a2142c365050a021c6b6808300f601e40128e49091609a4128839d2a8a10e40618ecf1d1510e60438d290292034c14c85d12a8a2e54b4c808701a6214c863439d9d3a021c6b68d290bb63604866956121422e548974365810e35b4041807b00f20094245953b2a5a494457f86210bba177c9474285810e35b4041807b00f20094694848b13ca5b5c142850b2a7654b4885898912e6582a142ca37010e34a424584911c320a1421c82c323e20e741b287f90faa177c22344398922021c6b6808300f601e40128e19050a279414f80f51a52122c1348251325e608c73d8683221617e42fd88ef2ac214ac05287f9257a10e462391dd216e3fe487491f723fa17644d74c47810e5f14aa796f70686311a248ca37010e34a4245849112e60a7415e992f30461a0c92485f9272a17c2885c087325e2304c2a8afe92e7021c694808304d2533406180a5087234842204491810601ec4f280871ada01e40128d2904d225cc24888c1057a0a740618e5f1d9e5702460cd6d1a52176cc9781d3118125ce0438d290916020c12880d30a560fa44b9829d057a608c47780a5235a477485b8ff928ce442a8d6c0872a9e021cbe289c52dee44061a1912ea18f431c85b4973810609a497d9371225e25cc04d5093aeb62d8a7f0c251172a325a2e8d1c7212646b47f091010ba2070a745c251058a19e42e2915321b641fc8af80c11d15436624e90d8a72b27143fc5393a24a41c48989137097e5632245d69d017e6054b7c80a5010601e403d80871ada00949ca80871a525daca068447325e17e42458d0d0a12148c089887f0619122eb4e80bf302a5b5c1069393087e083421c8591091614a29cad69d017e020c03c80871ada605405296d7041a039c9c9c5930f7a)) (q (ReplayFast.packedGroup 6 0x26f21b5cb9b155211ac5ce430f983a14520aec1e50d3e116c2fd860704de057212ec25d0fc61f946af425d9b4a1fac6b1415d83ca1a7c22d85fb0c0e4d6434f886f03b6116c205815d0b22623a0aec1e50d3e21bc059845b081617ec30384011dc6462481a91691d3641fc86d8f69006e0f8410a8047169e31a4638815d02a613d4484884f012603e440441e58d3e116c2fd86071fc10206040827283c75334303950c83bb0c3476c95cc83633b9493f8b60835f02346fd81af0c660ac4767855b1b5d04162e686af020a2e8a0c8c0490ffe56da095c1bd139d038e7dc88d480e7502c83d405b83d2176c35d86bd010e0004039805b0022005c00f867714362df498c80e32b96599c21d84cb025600040f18e77135a295c8b5836b22c104ae00b80112f8e56240ee881d0a55038e043800103d21af435d861d00e6016c00b8011003e2df450d825102561e940c881d323fe038c0d841d3a83e10fa0d8d6f306dd04ae0438001003e005c00886bb16fa19dc33d87cb1d0e531c513808711ba45d4730825d2815038e2ed824f165e14aa02dc07303d214b450d805b0cf601cc30e812b0cee199c2ed86bb0d7a07a4043800101c606c421f852b3242074c0f240e38e161aec35e80e3155613941e183c12b8612141da830e8363021c00084a71a6504ae2ed861d0876021c00081e90996285c1fd84d72b96127450d86770cce016c33d80730a161aec35e86510a5639dc27481d3151a49445d585f3289606c414d8e3d1fda47ec4eb88dd0ea6435409583bf07ae5484390837503de0cc42868e5d170a2b0457b880f164114365e78bed16890cc63a985531d6504ae5a389eb0a1a278a02dc61d143604ac35e86bb03d201cc09b85d10876016cac483fb0cce176c04380010a561214546995b06625164320c09b21a9129e71e852a879b07840ed81b680b71aec04380011dd221bc02d840d03c2076ca4a41b180e607a429681b1010e000430e85db0b861aec35e812f079a12149bb8413094e1746c178aaa894f0fec21d957b2f8d0f36039852b03d106c604380010c3a176c2e1807303d206c409583cd090a14aa1e6c07303d214ac04380010c3a176c2e186bb0d7a074c9bb85f3082634cc1e68677076a10ec8b643cd81c6575c27241b1810e000430e85db0b8604ac385812b0c3a01cc2ed86bd010e00042e186bb03d206c4ae584cb07f610ec36b829b05922f2c60e88dd195621bc3908c9e8363021c00085c30a56121469984e4825701cc29681e880e718742ed86bb0d7a07a432880870002164ca1483db03ae077403985290ce22d040d8867b0256190c44c85c3158e1e943a6876308760b242538ca916be332c1a183cc82571aec35e859303b621bc04380010bb6075c30e89d303b207740f480730a5219c409585db0c822c3c3b6881d1b96645a0d8c6bd0b260774039861d07b650a433d86bb0d7a021c00081e90a5219c42ed8d45076904ae3338ac680e71744095861d04a219ec8ba81e90a461af42c981db0d761a9c0d8805b10de10fc52b95cb014a45ac81b8fd122c23dac018807294af10fc05292dc8ba31af42c981dd0ba104ae35e859303ba04ac2e8d4290d76286c3908a57026204e4c1b412b8c3a19ec09581b183d2148c35e859303ba076c0eb83db2852176c35d80870002190c2e192c90e4219dc1da8d232f32507c896950c825719ec1ba812b0f8a1c5c35e859303ae176c04380010a9a174433b8667152a1aec35e859303b621bc0f783db285207a4285860b0ca2021c21f95cb014a06c45ca930b176506c60d8809b2e2a14e629c9192836329ac0d88d628ba31af42c987c503ae15340f783db285207a428585db0c1619dc1ba8717010e00043338a95154a2b14b8a8ab7161a156c583412b8bb6021c000861d0d7a164c0ee863f0b86021c00086bd0b26077435d85f10256176c30e85f307b650a45e885b90bb61af42c981d9010e000499481dd0d7617c430e87870ba12f4633d83b483cb1d8c0f292c89767187435d85db0d7a07a4043800122ea2c2c5d98cb1249e14b42658bd11ace00fca25910d01492f46043800106762b5c8498b9525a251641d281d71bb22f42658c1bf28522e545e58fdd034241025d9c1e90c3a1aec2ed86bd010e0004597852b0b2607643339328965f4a4c53094ca96170dd47c99748951b49449bb49b7aec65294195490d8ac22cba43bc73b07351e26af88bb28e0b1c144db8cb08d6b053419445afac0e0a72248d0811fa20ac48c8431989b200f4ad198ae83673a7426c83ff0b5e06cc6b69576836700f474e95cb09b2568cb3383ff0b4e16ac2d781b30a59097618c825d19b506ce9cb882d0f7a1f043e18529040a00f40d986b501064bec1288443032e034c248812d05fe5e649218b7d25260224a63859d0ee64cc404d8b0b296224343c48cb51da62a3443b4ed39fbe12a47f34ea38ef2492274ec03d00fe0154ae58fe09d2b01547f044958bc2125494b4e01afee1774371933c9ae71fcc9b544bb9ae6130425d91869ae740d4259903685af116c16b845c994309c42e546d7811e063c36b4b6180660a8cb044b0ba37e3f7484790e500660ac46b98dfa90ef418c84c887721151e268828fe5212e32848e646b1a786028c358451383ee158428987888d6319643f0868b06fe1d54358873527211ac63aa87e12b2e) (q (ReplayFast.packedGroup 6 0x1ec08195c30c8a087c0c5953b180e41e20c5ce33015602744e5802322e501ee074808301d2062c14582912cca01ec03c8abb21a6078c01186451dae5d5497b81032ed60ab414b8bf314b23c148e742ad85225dac10f86450316040c14580e9023a599403d80791576434c0f1802326524bdc06982ad0532022413689770f12318c17d42ad8ec201ec322821f06da397a0f1c6451dae087c4e58b7d2dae5e640f19310852303a40418103031603a433e828b0b4e178c32282ad1c060c6476b8377013a01e4128811d04da03bc10283b51db20a4411b824f093a5d8ca9d9317004635c21bbc11d043e53e4b3892432e960d7c18681310136428218cc6451dae570c105976b03d90ab6074818b0bc60cd402a8311061200f421c8a1481d30ab407442fb972a2f1a074c28b0206172c17d96650c8a087c074942d26460bcc2e199190cc903a610f86450516040c2e58ed701d20764994820503ae0becb3292f709fe062ca9c823d151e37bc98889cb32b62fcc8698f050136468a17dc28b2b86087c156966509fe1e3c3ca909d073259c4734801703a62caa156c28b0206176c332428b81da020c3408645043e5dac994811d056e062c7f0808327fa015410f831106120a2c08392831be5040e0818e1d05590bd65a49132850f13ec0654103855a0a1c34183c50206142c322821f0ca24dc40768ba9168e094417a82912992008c1bb913f0f1e1e5422685f1022214b42f1839c85eb0ab4143867d1752087c07692430d0659c4bb596d70186191408881e314b229b20f1c761078a1a8c0f18a8505f63ab2143c2ad0206062c10f82f5056e0a1c5d492c700f201ec99b831085eb1914be996650bc60bd48c791552102393401d88c710c6598489842f5acca178cc6e8103135a52ecab742ad85ea0ab4bcc96650bc610fa17ac2f51751074e0e9827485eb0adc081818b01da0c24188828b0632580c21f428b843e0a2c17a42ad8d060ab21a0d90504e90ab6a16839901da19f432282992a52062ca1697990206087c99187610f3a1f5cbd2940d0a5614b44c1825100ca142c5d582f30b860d04303831127b21364011809b1f42438c15643418a5a1274295811d164a30d4011843f06324d7c66a430f9f1a40fc7f1819f20850446603852a820719141878103056e380c06192532d3a04dc2964103861e0814322953101860f14102821f2dce0a1c041924302060442187c30f056e0e5ca16430f840a19144b3418b81da0d74041807b00f20efc2f096650c8a0d040c5822d003a1b845478241043e08f46e2830f0bc21b8438a86e109b62fa4183801f1f490c3e3e387bd0f8a19145a0830f0dc2087c1e18d3309aa0a2c5e443c387861382187c43b2b56527c2a489bb060d062e2f0864501da04741ae821f045a00740c5843b2b4656b4ad5949f093a4b2c2e088f51c5e602c011830f1a85062e2f08645077e062c54780ed0106087c11e8dc52cca01e403d83e5087d0f0e4fd830683170d74ab0822d003a0efc0c58e1d05aa1fe43c3418b8dca16cc1ae80ed010617841df86452cca01ec10f818b1b8a55dcc1b43bf8bc2191410f83bf0e12170a1dfc7910f161a941a0c0ed066b04747f0421d8c52074ec8c992e831f16b41a0414b84ee37f2051d54d1395008e1ad821d0a1a021c01183c30e5a532c8e297a729ba2214bb9852d213e550404185c100f609045ea92432656074c8118c370622111c9698a8480470d6c041825101460cd4892802321b214b2011c087043a028cb7b83352a9e5e24041807b00f2143401183bf0295008e04397c503f60edc1e8912f116622bc449802281471434041807b023a58fcbb5952b17aa1efc2e8801f14da1e9a011d2df010e553cbe280a314a2620c3b297171a022a043458d2b04f209dc38e96bf1a9a24dc171818f00450d6e286835b07fe169cb77976b0a5a142485094dd0f7e121a1adc11d0a1a0d6cbb585090ba3656c7f04487aa560cd21adc50d0e5a1c9439487cf0f9a1f143df83f9023a020cb1f8fe100f228e40618993275e0d6c221421d890e174404180792ed628dc286811d1fc2656c33883ff0b4e093c9b8821d214119c61fc85090f7e1f143928a3901863fda284d8010a0d121e041811d2c7e020c08e84870a1a5dac338850932b609b2338c7250e5219c2312c5050a06180c20944878106174403c976b0a1a047424380c314b2189428399590dce19c675884468c4b14b4c2a84cd099e121469e44878ce212142438625099a133c69e4625aed61892338d76b0a5a18963c4826c8ba34714bb5850d0e5a020c196822129ba3b2c3778c09088e3ac412094ca8a1b021cbe284a70ba21434b7b45d18ba217ce12880828ba3021c2e88a1d094e5f1408e95612a9e14aca9d833d137246241828301206a41fc88d81212576411442c949f01e61b748be45d1810e17440c196f68ba3021c2538515af8a14361a1954e894f14ac312421dae960cd20a5d50d19ee020c10e9243029613a499580c3058a094408e9371066a44cc8938fc12e5a433c11e9071184244d44c989bc843b020c274932b2a1a389c67b82c500f6094408e80d3003e2f5419a9133224e3f04b9690cf20e23084c3f913521da0a1c1488bf3224608741da43c1acb635e21dfc0c3023a021c52c845f226644ac71393c5077e10ec898934f22690efe041907104a2) (ReplayFast.packedGroup 6 0x8041c782070ae2314c1c881b932c624a449583311126256c8f696a532761acc3d987af18ca162410780cf0de61be439d8c4d0db6319c09e813728c20c7a0dcc391030e081c2ae81b9026e319a2b8c38f171a0b74567820123de210c63985712932162a2b8cc6f171a249c4aa8e7f20ce43241d18553138231aa1d3c13720d50e3e16e91ef159e210c6388c6f18e62e3451a85711a4e3bbc9d49439124a249c4aa833118a60ee43aa83812b0e1e143978770866330f44fa89f127d20e3c3388c4885bb210c6388c6f18e62e3451a857129322d3c16e8d27136a24a4492884112e24dc4624868b06620e341078c4d2212225c38e925d2d562132198cc7318a6239c397959685bb210c5c688ab18a60b7461e83a72ac10b766398755169e07f4a4c8c7118de47b41bf87cb30960cc46338c6b137a600ca0a84d305b922ae42183912ac1210e6388c73171a317445594990b5a5d34693891b030e53ec00e820513e6300c9748a892a52210a48dcc5d18e627cc6298ed10b82319a455cc5d18e22e348f7899f169d22a626b942a910f32f40538c148cf3653433c457d803a15f2376c6ed110d22460fd8e34910f2f2c6518c9890ab43ac62e484d83e2224240fd6bf2abe40822dac3430b69104e492889d08251bae3fa83768dcf293c666459983ea0edc3aa979f0ac611bc9a68317109910ce9678ffe88274f74a1842db8826016c22183fb09ae65e45058087000218742ef870b267a170c362842b08661fd4aaa80a52d6e2a9416d88dd2371104e26b997914a20b6e02d82db09a256ac30e82510bbe395485d849d0e161954999816512350b6e26b95448503261c4e84003915222ac439885f044a088c2cc800305010b5e9bc83b483375434bcc82d6820b0414a278dfa81eb0474076406b8fbe561c7a8897d022e2274508830c80d33f2c81891750342175c4fd88c72dba453c20991790bc610ec8b38e7707c2023403480f501f6445c377806b099645cc0b189d5053e25dc50f8a8f06be066c17e86a1048a0b6a034c037042a36c40948e09106e01a440f44138ef227b2035d07b20621bcc2f1966707fe3f2c21d800f0022004c8ba8bfb1eca459c73b81a1011a27ec46f806b0b461b2c212852f093101ae4b583e10bae1bcc01b82150e064c0c89f84130c5a18f487a82b705360d341af911701f6221c6d8806b1c11104e00e88df07c2215421184250bd2112429784130932266c37586e70c5639224fdc1a1107a2094431906d024a01bc21849ed8bae1bcc94a93c910be168c49e8bfb0e05273e36884b101fa4dba4dec3c5085258b2429c08710a5266e8bb85ed22b9264e2e985cd232925ce95d885f127a1cec26187790dfd259e42f893d10092546ad285ab26491f4e6da96b08f87134c47640758bae01d20f5c3df2535062e0c5978f153d007674089671d4e25442ef801d045a1f4c0f587c312e609ac05283770ad1259e305801d045a09b44b9495198b2289c7278af91d0d04ee6b3813a913313dc75748858e760994a444871a3d61172418cfd501b645e240ecc071921203e0d08f86901345ec06d8fd68fff234c4a847cf83ea38da0d1c779034230620cfc1a3033e40220d4c1c9124e211c0d447cb98ca2d3ca4c8a5b18d91ace359922d18910b4634582d08f4b3d6c892912722664894b6947898a5a14a41ed8765a526026a394c2510eca1ca23b6d2692b1d1d96807825f204d1ca60418f1a8c7f170c96b863f0f3d01d601b84312b6601d4430472584be56ca038d5b3001201c200dc017003506be2e981ae8e2b1c9cb3a46e18fe649ea36bc03f28950d46291926685ab0b5466e410f9612160455f4099821e026203dc08700f50be604382f886370d4418d4671840230c22e8c0172639148608e85208a1b0884438450984a2300227dc83116fd018e6a58cce8037006c03144f193da42ea170c08f05c11386110913c890f1a5c6f1444d9c36532a10fc21f133510e62f090dc87cb3314b2c4213831229cca0b941508525ab41098dab0f8e30cc0c68da308721f741e2847509060f9458c8d9508c6080420084f1173910e60c485c12b1e505421487c7031a491c1f2c1db282247aa1e2c42913950efe04383bf05850f0e0439817075a0efe03d82b8873b315c453865127b90dde363836d80b61b1218cd6ad18d508ce3f087db1b59040e11981032b86191433e821f180e1fbc3c585f106ba03a4291947f25fe1c242be869d053250b4bcc932327ca5a6c11b81e305174d7c86a42338206374407441e397fe4b9a0c5c1f103e607d455341038fde03a40c581e30cfa191410f81030f9a301c54a85292b8660c4b3898dd003e1364413967682071fbc074818b03c61e7414583db0fde03a40c581e32b8617c43ce83990cfa191414b931131ba117c26c84cb0205078e33e8645043e1f143e387610f1e4b5c14b93112ce2078c22f80170a461044304824504650bee9b182fb207a12ac80242fb8952130c7ca42adb16a0ab480f84ab21810ab625484c32031040e10f87cd0d3a040cb3a8291a63e4352145c39903c74c44b388011322d062e3f795c303c6294c0c5828b0f8e0b6a145c7ef051503a62c881db01d21fbc33281e314a6570ca67828b8cfa1f520f1d5c3285a062e3b08757325d040eb7a827281d31914be9866480f701ec08188f480f703a414582912cca)))) (q (q (ReplayFast.packedGroup 6 0x1c7443489b50aa62b9c5e58aeb03120b2a3adc71d067a050c3f1851f1082224c4b8953d06425cec6fc8065045a182c1398ac8808f1c7419e81430fc6147c0fe8ae10eb61d743b38841112625c4448816d2d7e0c84810973b1bf2011c01586d309861724381973712d11d9e57088b332491d7619e81430a3e5bfc9a889af06ea24a408b875c8eb71c7419e851f03fa21a4ba68ae7179604dc3ad8aeb0aa65bfc9a8837512521d764498971103d1d6e19e851f2e9a2f2c0fe871d10d22b9c0c4875d0a965b1c3ad847515d22c7c9a8475d9d2e1c7419e814307761f8c28f81fd0e9a1dac56f837b289a245c9fd95851d06290c45988af108224dc0b686ab01a11d6e28f974d179606242a596c708ea2ba448095630efa60f4484472990a62372364c6c91b4e304c2b18d888d9330bc75f8d8e8cf30e144ec464b8bba1d5c2e14649899a22622f4cb91256516fe2f087910cd61f2c2e1435186a21efc2df45d58a024c9c28145bf8f7a0cc22acc1892e4912562ea96d125ea22fc2d08940882724642b343838116411a17dcc272f825a8a0d3c1ff0b7d03860fc80a702ee0df40708161034d0b661d08310855b19641c28960848b194420940c3818608e4ba58e5f05b204746b541e38f2e023c24a414baaa61fbc0a581e30cee503400095810d89052e0f182fb048a0e0c2ac87970f1a0dd40a5940d2ebe1fbc6e8877303a22704138822d055a2fd217dc24505f615662ac81e28707078c1c18559ab5a2482278c0a500aa09b21c1c1e3048a1e340a5975f0fde0bec26b838309e217c41828399262214a43b984f9299609c414844f1848a0bec0f1864911520044b14438383c60e0cc49801111510e0e3f781e30f1a1a943cb814b0eae282217dc1e302961fbc3c685cb0ee609d2145c26b0b9509160f1814b0fde0914145879f0eba1d8414d80110e224962145c1e30fde040cad6858e848b078c0a5940d000251fcbaf87ef048a0a2c3cf866b0b1e164c16495ad03b22f2c135825923b6330c564853726150a2e12281e302965034000947f2ebe1fbc42687610eb61d7c96b90fd17960a2c04185cb25c2135c61f8c39187631041bc8558851709b413585fb07060292122c1e30fde09143cf87090af909160f1884d048a010414042458296503400092d70bfa09149428664848b22a40f1c1e3093a052cad2824503c609be96d89d5206612a481e424583c612740a5824508761d9cc1695a5061909160f1849d02961fbc966969f2cd61eba10cc23d0cf107ae84690910a6242520f1d40d2ebe091410c87ef0b1e07ac21d876704de0c340f190d5263e09d413680552e3d09be3f7858f02962cea0f5d40d2ebe0864394880f0fde052c00086c90b26076c3d0879907321d7414582fb0eb65a7c99c92cd048a1dbc22184f1172a07ac32588fd0dae57c413741eb8bd2005c00f971f0f0e09bc30381ea84df09bc9bd428b93220a6a10cc219048a50340a580010fde1dcc3108e492f3a1d842fd8383051607640f386631156572c18643839a1e23f2145c14b0c4217ec2f487ef0ee61d7c3b0979d048a203cbaf876f051610ec988864b003e1e1c470428b8fde052c3b987611c920914407947f2ebe0e0c3ea858f257e572cb3384cb05150e0e0a58245101e5034baf838291c30ab45ca81ea87071e8431085fb0bfa1fbc3b987610f8a5e747248d290c1651fc0c58679170213c41c18ec4848b052c470880f281a00043f7859303b224144e887a10f324ce4b4f86c90eba2eb4042832f26f609145c084f093a324143f7859303b2163c0a588e1101e5034000866b176a4ca4042937b020613c490a87c7065e49dc30084cb0e2a170a482c7ef0b2607640a588e1281a0004482866b265218a2482d3390d9217f419748e1a81a00043f786770e524ce436485930bfa607a407c68331d11ca6bd88e6e8d433cac4078f1284331fbcbd886770d8907ae89b913521da449c88985cf0da6086431a81ea85f71a843d142ad813652c211bd601005a24120a5c67d0fde17943d083f90bbe16a4a3f940d2ece0ebc0a587990ec208dc3db94e5053627420a5c67d0bca1e841d785df2ece1fbc3cc87612d3e4b341fc947f2ebe503417d874d02960ab4394825b20b2238426189fe855b3b04a749311003e1ebc156414b93da30fc63b8c551786317c0a590ba93db096c82c955685f719f42f285df26720ff4a06800113da5554b798274855b4b6c4ea82ad05f640ec0d7902e93db50342d585e513da359c5f849ed8bbe09d24ead2db0956130c8c249d184ea270685d937a8ab315648a2463f8d2e2e9200ec01d0c7d125600e8494812f007404b49bb803a38ba4cdc01d14dd25f600e89ee923700744dd48e7803a329a085c01d021522ae00e914889f7007427d4897803a2dfa43ec01d1965213600e8d34909300747354843803a2a12414c01d158d209e00e887c8fab00746c0405d803a01722cec01d0b391f2e00e88488f5f00744144787803a209a3b9c01d0fa91d5e00e87868e4300743b946db803a1d5a359c01d0e4115ee00e857a8c57007431545f1803a17c20f6c01d03d919c6235985e8ae310a40c4843f088659a40db4391962232d40538c0c871f00743f6875f0ead0cc6a76848331a90c7e714841e85bb2c9c6e38dd31b8615846e041b9971a28d46398c6f18e2210c16e8acf23de) (q (ReplayFast.packedGroup 6 0x110c5a58fd52076466488f81a109862442217c61f00b6187404380010fe6110c29282dd085e123c2e144f989f6225c3d789d309f2151200ec61f09964964009861d010e0004b1a8e012ba21b8c27c87ed05be0072014c05b00523f52280c90d1666155459b4029ab96016c1288029230614042cc462fa85214b22ccc26f2076466425290848a03572c1f6805b010e135c81d9085034212ac071800315791296218886110762164479890b0f6a156c946419580b61b840ca84cb0a59065602d83d30c3e1874252819527121a5ca8080870002110c21585c30e2a477c13544a580b61b8426b852c832b016c93d87f50dc25404505861f0c3a021c25280cf2a1a4f1422f971126661bc417994c9302e0654108c21103d9129602d861f0c3a54045058443083f5e64999864f18b61bc21e9c05b010e282c30f83d30a5606bcb2883e72e3d0f4e02d86e118f10e968929071226e2634813431782260c32174cbb10f0d06fe5ae8cbf19265d0c65d41af80b6111a0b3c05b02ce06bcaa28655130e1444a96970d07b6026a0d7c16711da016c128841d04d2059c0df970b035e026a0dfc0870d4e06fca2c8df72a5a3b6c88383a515c6283c5098cbb07a62f2a0d7c05b05860a7c0b388ed04a25c34288987a82cf0c5c0b3805b04a204c409c841f05d20b0c1ca8ddb2c0641c489a8fc1225206bc898441f80b60af4174c2e9225d0c5e0b3861f04d2016c30e80870d4e04dc18b82bd15c6283c65f8a132e162f2c0df8df7220e0e94c2c8cbb07a7326c66096b528790c5e1e98cbf16ba5c2c19e81bf1bee0e946499859062d0f4e09c81310586335c1ca8ddb05fe0c1404d96032526270ccbc953a862f54840eb8df728b206fc043800104723ae44e98b8e82cf016c32a954504d246dc0b38987173e1cf4182923a85d365e452842e7a852222c29541018202016cad684468393195464b41018bba56b485b40e38202038c18b902a8203038c2ee95d1083e1b7c04380010a02266c3f983d30fea016c379860b2b3e040481d8f6f1faa036c58e8b1b16062c4458b8203094a12ac3c087ad24f90406acf922b01c61774ae8841f0d961b7c04380010a02266c3f983d30fea1f5cb50805b04a21a9cc45885910c203cc0e48823204a3c6c7c58e5502020b9c17480db17462834b0e8b03162218bc2cc40e38bba574420f86cb010e0f4cb50805b04a21bcc8c191192066174c07d80370452216443080f310460ba432e959f1ece3f3406d82b112f22c7458d922901c519761288788862f00dc128805b083e1b7c8ac988b10c220ec04380010a02266c3f991251be214b48a941c98bba496400880f301fa107c3658e172d42072414f90bb05620a6c9518fbe8393174c42e894d2b3e23cc07980fd083e1b2c2ee96a104a2197c32e862f062e36c450184812a5e156c0e44317ab3e03f425284ab0393174c12885dd0de64b748c3911d1fa223540e482e705d20c5c40f43d380b609448b8903122ea12ac1e94789a80e4542280c7b90a021a5c13580a50f111ee62808697083e1b7c2ee95d12d421874128978d2d1e14448af917d21b6446c444912e8a031a5c20f86df0bba574402d825104d2656c3dc85010a22462c8af907f1ed20124b5b98908f73177434c8e170f321e24bed800f1cc91e665d585288f131774b5082510f1229da0e4d0710ba644c432a84471f822674ae583ff10c2409c19d88232451055e23582010fc601bc28f83452dda549ca3787b9039e07240ab475d864e09aa34ec42b13550e2e5f78ab8869f3d7cac68f2e854f142c7124219810e000499e4089858a28ac34e40038eba1e640008089054e1e5c2f081bd24720864181884f219a4be40cb8133000631841948643047e288a001c79704a21dbc5ca834f21da448c83880030715086604482a70f2e08640de484f81120a9c3cb81bd0592086618182a7011217843cb878b0f2243343cc80012f224c8c10c85f10e121a7210cc6450bc21f3436f8219151d166674b859889bf3a5c26f47719d2e1dc218dce970635213674b931a908b3a5c422481f9d2e5e8a406ce972b2d1eee74b94748f3f3a5ca59479d9d2e21420eace9703a91e4e74b880c8f1b3a5c427470f9d2e1eea1d8ce9712750e7e74b893885e33a5c49b42df8f261e342f842a781121c441d894690112433497c947f037a48e44c38303065a2e543a59875225d05ee384870f2a990226c78879f32be0ec4bd280890eba1e64153881f02f60a9e91b846082f709b413a806129c902263cc82df05e21d74128947f032e05ec43d839f29f20224ac7907b12ee27e47e5417b8f320b7c178875d28fe065ca16866b0cfa04dc1d88251061205ec3ce82a721451e7673c898a82f705ec1b2843b10990bc63ae879900021fb417897b12c9d0bc602d8eb485bf1d741d897a521a652ac3cc800106220c24aca812d02664d5416f87a30f3a08f411d82f10fda3d342d596f32aa1214e34c837680a7014ca72484d943e45ec83d8fcb22ce175c767481f8cee17ecc9747cb80ba093204bc09705351d768669053026e020c3ae85ca8f4319dcac7479f87620c423ccc3b1040a023c91b81bb1ada5b9a3b5c0ed01de0314011475da8fe14b23adc52b2719011e3f18aa30a3e07f40a1833d008e1d6c494923d0eba2bcc97c8bcb26ce15545738aeb0ecf1d7ca7e475da47a) (ReplayFast.packedGroup 6 0x3dcc94c9816818f006ca2c8377149a031c3e386990d261aecbd582972175031e00d9459149a0ddc04181df06de17f4063824b002e04cc17582952176176c35e8a608267006c04181df06de17f4063824b06ee053404b808700020cb418687bf0552192a063c01b0106077c1b785fd06ee031c39387bf02fa1b12063c01b06ee020c0ef836f0486025c09987a3018e010c7da413380360ddc0ef81330c565eac21e41338036020c2e58377012e077c1b785fd010e000400187bd0c9a192ca219311061a246c2ac94bb1865025e00d808303be0dbccab85fd268e0ddc0439459026e04b40999241302e4e34526852d0a5242ec1048151131e025a0efc01b01060ddc0ef85cb075a07a416141df8bbe006c04380012b96655c99f91db2996077cb92852a86ef060c98f434d847e1ad217cca7f16ce574a173c01b0d8508be1a2871d1d6e050c117883e85cb196487342db895259e20e4c0831ed906be8bb82651ec9053e25d902b096e454a071d53b166255c4782409d80a2118a04ac01b010e020202dd95b0101006e02d801b32f2053a031c46103ce141a02dc0e3013a54b4288801b0fe6198c0ec861f0c3a016c04380010dc20aa41bb85c300c6025422341238586261c528409d81c6006ccbc953b093a187c30e805b010e000435382511416048c32a81c9226a06bc52883fb0c5a18cc15e85c32252121404e8c908247016c50580e3003665e4a9d849d010e0004128812328160b948ac903b07f605945cf873d2332134416d8a1919210b96128805b093a048ca0580e3003665e4a9d861f0c3a1a9c2e982e5006e0594b6f95b310c203ec41d812505ce42ec410848514110b9ea9d825114a203c450682c307420e543168ecd175623445bb8b8885cb65e4a9d808700021a9c8158f8b1caa0fec5d18a510c5a18cc15e85c3205e027492897388247006ccbc80e300b6048c22341af9f8244d45d1907081c7006c81a805b23161a9c128907f006e55140d786a700b6006c8c5825105ca551483f8fcf1bf621744a6865f0ede21841f6903501c6127459c918685cb006c1288a9082cf1e4c45741238c3e016c0918269014a00fc83882f92a2e026a091c14f201e016c842801b0c3e1874797802b02c654b4a9d81670246421c84087791741048e274849d0d4e1344840907d01fa0b945a28197024620cc41b88f3129a56bc23f906f0b46166c180865b0efe41ca172c08700021d8c31f843482cf053c807800309e62fda0a7c14f02ce54ec00d805b04a21a9c8c5907f2a8a3da4534802d2b5606be8c683c9230d059e0a7801b02ce187c02d861d04a2021c000803d2bbe54ec8c590db225e457c0d785a30c5a18cc31a85c322d243dcb7982e7003231fcb01834d05e6446c18a823510ce0b92173c03d142a039c88d888922f906be353918b20fe55146f0414f8036187c02d8251010e0004353814f231641fcaa28de10c5a18cc31a8c0722d243dc04e8a69044e01046484195807a265c40e805701cd053e0ca861f029e089c02d8440829f053c30e805b0036065417385050f7e49ec0d742e783be07640f38cc90b39053e00d816705ce053c04394e504d50b9e02d801b0a06187c1138446835f059cb7c826a832b006c0b3805b032a15d45a58a510a6a0af20cac01b0c3e18740438001032a4ccc32789bb090a54b20cac05b21760af4528404795e22b740238aec8037006c0d7402990be168c403401d805a3c7a00dc01b00b6065200dc01d07a63dac1e9801d1cba016c2219501141600a430f861d04a2021c24882e72632103cbef994932b6003c00b801b1cca496420f8523057a23747fd42e789223974128908122c2174c95a402980b6464400ec01d085e130c02d808700021bcc75a82e7005220c43bc84a50996363a252c01d00b600a41738831085e1a9c25280fd0da2173c3bc84c30056253c4e69633014e25a47e0883b02c2049a252c2e700523f3406d9170890f516404d442f85ce00a4ae58964803b0b9c014861f085e4964007801110120074243805b09f21b12217c02905ce135c404436d806e12921a9c8fb1c1d0b9e1e9805b1ede1a9c1e982e71e02572c02d8251236e3dc49f1835312a620ac78b43538d4e0f4c78081a100b646dc26187ff27c50b9eae583d300b609443538e65003a009c8db82e706a63bec7868efd095603f42e99235141a03c46d888590b46156c72343539e3606847b384ab01fa4f3479742e78d423e147958f131e8a12ac4698932805300a426b836c8053016c1e980291ede0b9c1e980290ef23dc2173c05b010e000475a8b1c832b0654221402980520b9c1b684d72b96016c12883530ef240f491d8fd710da421a1a9c05b010e00041b684d71d6a10bc30f808700020ddc95782a90886544c5a58af31432316a173c36d07f6135c21795cb00b6110c1738195885a0652173c7f30fea1f043de87bf00b6021c0008eb50a16187c30e84fb0a8a1fdc28083532b120b9a2a2c5f5002e00642a282bd0866107a2a2c8dd16162bb4c2f8ae089f70f4ccad826a86db0db427cc7f30a590db6217861f24b2003c008836d090f016c34b96bd0886191cc6b8528885f187c02d861d010e0004265801d24b23ad400880130c5e10bc27c8443090e14a2014d5cb0c3e016c30e8087000200a426592590026007475a862f085e13e434986992f16))) (q (ReplayFast.packedGroup 6 0x6bc8bd410986ee0c7c746838f0c5102d601780f3093a024c00981092b76641a049c0f30756024c5fd80731eca45dc83d802f2c0221843248013115218fa049c3ab01e640c48bb907b0b9a0854039925b1eca457402483df005600bc23a8e932c022a4c11b885910c2216c0fc811b02a61ff440b88010ff6113c05a8093011a1eea1d5d17701e6127401780731eca41ec92d802d225619348a7804112a2457420182df8e765cfa0d7d14f097e45d2079c0f3206206bc16f804122ee41ec89583ab080722a48bd43ab8b9a00bc0398f6523e21cec42f885b127a2004ad08885222e306c8ae41af81e640c4ae581b281e701cc7b280f302c244aa079c07301e625645a840f3a0f600bc03984cb0956453a017c07301e600bc8bd84d7093a06bc079802f22f6136c26b8403206100be0398f65005e13e483d402fa2e21b44079849d10b2217c479802f09b240c48ba80fd1c1e11fc8b384e908763f2c2529178805f218446280f3093a01cc7b2914f005e5b42079d17101e645ec1d590310af6216447989ce8af741ec079917b00e63d9427cd1f1225512b621d9178875745c407983ab22ee45ec83d86d100e63d9489591f110be24f48518dfe89572564a0543aba2e203cc8bd95cb229e12b40d9c07312b20d92079d12b22e201cc83d8959036640c41d595cb229e0c0c88b92a510b203cc36e83150bea435a1d5c64d2b56453a0d9c1b322e212ac8ba41b3836601cc4ac41b3836640c4ad5836485bf01cc0d741b3a2e203f40398f65005644ac0b08127106a20e4409885f036645dcb00907a836701cc1d586351ec9039e1bb8d0b029614b2039c07301ce56b40d989c92b3e094424e84cb09f245d20d9c0e72b5a45ec83d85d700e640c4895917725761cec42f893d100a45c4b2885e322f225cc8ba40e780e640c416f864a80e701cc08e80e709b2192a073c03d010601cc08e864f22f601e4b1f81b30da21b4c8b8911701ce471cc16976b040a15ea0d9c073023a19348a79669007a193c8bd907b225645dc0d991c70b4a428cb93464f9152192a039c03d00fe0154039864f11da3f82327c08320f609449ab4073893a13648a7808304a201ca326cc7d280e41ea325cc7d26b906be89581af06c9125639d849488070b7c20185dd229e192c8b8440385be100c8bd464ba0f612bca058251267e4b52201d14f22e212bc07e8f65080644aa323c5fb09090b7e16f8083229e45c4257825106c90b7e89581170c8e17741bb8101099a16c42fb85f91f6618a4001974705be45d4c8387991fd22faa323c5f320f6453c4c6917a8c7f45dc462914f2da63d9231ad60f22b90b3e3ce8881059d05ee3cb80030f221e2c33e866b089200040cd817b0e12170c2be88fd13561b6c0f0843b262a2fcc89c913b1f86451c8688b4d301105ee3cb879100020f640ed817b08c118be3ab857c8c572ee49a1462784b61db492d46218bb612121e9c05507a63dda30fc7190e9e1bd43ec82f112dd0c5e18b8019328e09442fe85ef1b090c5e2fa849d002656ec813831723550f4e1e993d68c3b17f424245f58bfa0dda2f7c5df09091676ad382da8b3341c489289fd281515d601d92728aab00e401b8f368a93020c7b245478b6216a42424545892e532cae645358db61212283c7e50fbe3772140c2c3050114067f18fdf1fce0db47cf44fb8a9238ac2a344f9a2e245ec83d836d206101f682a91bb241e3e0490b807d243113ce00c9320894b1de448e94210ad9001e1588006890f176c13a44858c4e006c310424b84960b0c242867b0497092c24298230bbe006c0f486bd268e4cfcae586db02560c2c1b48e688497092c24286a7003627244c38e511ee23dbc7978f5d1e022ef494a44858c52006c2ef86210bfa092c231c26b083f000401f8d67083d092e2ef8087023a646a121c24b0485110600d842e886b006cc82442f8bbe5fd49e88620880b26a422d4195ab9600042ef80a52de610ac202819507d2477220fc5df1392029400d91eb0ad1106e69286dc87a7106c00d808307a61fd404396b7155e44ba20dc01b07a61fd43f987bf0d32021c20f938508360feca96441b8106172c20d80171b99106e04180010f4e106c19d931f29de3ed220fc1e9088d0f4e0f492ae875717ec1bb410584c604121bbd2bd00364e72154c035005e00ec77e42a787b6563a003c0db0ba6267469d8861000e442a14ad4cb04822cba04bc295302e025a14ac67b012d077e33d82e6818f0eb415c4097a8b25c2c013c0c7012e121c0ef82a92e96021c01383772af208fcb5c987705560a9c14a801100fe031c04b827486ef077c1bb8097018e121c154974b285a07321bbc0c7012e121c154974b285a009c164c73b242908fe8cc873b2329009e0638097090e077c154974b04a2021c1368275047e539403f96f3004e00fc14a8faf19c248540e684c509290aa624381df072e3bca153d0fb0e7643fa125cb77068617ba121cd1b1a8d077e24380c7012e021c0ef830304ea0d34a7241df812e077c18082432af25624196424383be0e5c06380972e9650b40e8826d04825164a14817d0e161b8c29482a725725c2a0efc097018e0c1c175974b0006077c14b98411c2d077ea2c82c92e1505368a091150756450a099c26d112a09d2063d4590b59025e00d80c7075a0ddc04b808303be0dbc2fe80870002) (q (ReplayFast.packedGroup 6 0x72c4ef892686935f5c34d872b0e4e19b20d4c55f20ca06a42c2433586220044c574323875a6102185d7d906150536b1b814c863f3cd489742978c8a59f414b428381723724c93860b0506249218ec0b903fe1fa4c8688c1115e182c141d2df2c3609c200ad58f0015004601e801504d60944141831d002208e4020809b0839004601e801504ea0a0c008831e863b0a0c66b401585060b0c1d082830082005412b91bc802b0a0c1618395308e335c007801500223d3469982bd04ee010408b841d169e319c5e08c7318a60c8cbc7831c85070cd42ed803d086a0cd401e804105050cd6341800f002a00447a68d33008200f414f955704ea319c5e08c730ac64982191c9c50b590c7e2a3960a863b158c7db42c7803609d2142d1ef286e2772141c5db24e90a0674a971e848b369cb378d6483670e345ec41af9b32364c6bc9487162506566c78d59181a38146c3414d81a60e0c05441238fca1f8465641098fbe15bc9bf40f9848a26d204ed2e5319a1182034c09d00d256b426c831080d3027408484dd029a0294532806900aa06cc07c4069829a029404e810909ba134c03494e5032a0a040d785d502450a0647a953a832b06548ea41b3829a13c20d7c14d32b60cd2084c1bd029a02944c08c170212450a0cad1d323ae3fac84d91d914ca3a8c89741638ba63af20a6c14d032a058c0438697035d065603482c282c7053408d8069130e48c20a6c28100d300fc21d80690bc602740478163014721ac4f2807f1396602c05197390bfd01a6034867b007e023c0528163227e059447a85910b1e053404186d72de6359c0eb87bf0f82015430484331d6237bcb0f406980d2058e04e84cb09b210ec814414d91ea5c7a034c163029a01a20b2c0232b1d053621d842f014901a60b1843b0bc6027424e803f011e01a449088f50b22163c3429665133263dc36b8d6700fe02140eb87bf288e274c46680552d72126c17e814c80d3058c2f1809d02ca56ac2698a6515760654034954f035f1b5c8ee419588762ea4bb589cb00f218941ad953b239d05968a181650015059e14280a282cb06f44c088cf2289058e043997903d2450c7368127807e1b5cb7995ea8213448c39f9146820326944a5409dab4600fc04e98ae81f3633c638409d810600fc04e807f00aa567c136409d811e51f4abb407392ce10c2038c1010c5100be02b809c801700bc039917700e2002c8bd8069206241ec2e68109093a13448b880fd18fa56ca017c0f900d240c4017917302c61522084c00b22f601c42f283ff01f201cc0349031005e45cc7b2925b02c645d425b8b5081f3042407c800b22f6568c038410980e609d207cd07b005e01a4005917b00e240c4268917101fa1274128807322ee45cc2e6912b02ca56ca039c00b22f601c40349031005e45cc895816500e6094400d80f91eca0294acf949f093a41ec8b880fd2b66174c256842e81f301cc00d800b22f601c42f28065323501ce034903100e227247b2802b005e172c14f9173225641ec4ac958310c2205c23d938522b901c60349031005e45cc0388165225501c683d800b22f6192c2ee807100d240c48a78039005e3a848b980731072049c07d9117060244fc945917480e7217c952825107a62522038c02f00d23d94750914f20f64d6c895400b801601a4818802f22e612f41b28069206244ac83d802f22e612f4005914f26b617cc7b2400b80e2002c12889c918f9002e034903120f600dc0179173225605942eb873d1c2a45c4379830d05c612f47498431069656cc42c886110be002c07c80f710e620ec49e889b024a1bfc380834911a207d4a1f85a30d9a0c4c45988b703ba224c0ea90f506460b1c141407180d240c401791732256059439e907b0bae00dc25e8e931eca256403891f10e4a0d2c430885f01f203dc0ff883b127a3f2c09286ff01aa059ca1f4069805e45cc0349177021201cc39c819480e704240399117060645ec8ba806920f645dc2e681af09a645c42ce907b1f9600cc0348c7d12ba45da0d7c1092cd206ba039c10900d231f4039907b22ee06542e695a112d6218cafc80331f9506be0348c7d00e641ec8bb85cd005e45cc8bc81af22f61ce40d991172b4225ac4318dfb1f9506ce017917300d245dc0d7917b0e7245e463e807320f60bfc89f94810ef647a41d441afab560422039c073021301a43254073805e45cc8ba84b5032901a60179173021245c4039849d094201a2039d175035e453c084917120f665ac2d2802f03d206cc2ee81af00e6453a0d9d07b035e453c0849171005e45cc8bd86d122561cf418e41af821245c483d802f22e656ac8bd811b0da23d9489585d70e7a56a48f84195ab5645ea08dc11d139202940ca8440821341ec017917322ea04248bc912b023645ec25a873d0ef21bfc4b488c5035e1f0c8a741af80760fda08dd175005e45cc26a85dd035e12cc08d41af8bba135483d8109060a44fca408e57023756948a741098f8600bc8b99175229e12cc0f485db00e741eca0582511eee2522034c8ed229d00be017807300d245ec079c2750127006c05a4069a2ea024c81884c320f601cc0348f648127024c017807304e9024e01780730036024c8bd80b58bba646a049d5cb229e45d425f81b2805f00bc079849d012602d4084811b2b962fea08dc02f01e6127404980b50212) (ReplayFast.packedGroup 6 0x63dc3fa85b703d2169c2d980de821b04342ca8ba901fe19ec00a410d8b2a053c09c862103a60434005816500461fd4736936b2de6049ca7c92b8821b10fc310963f029e038c09c85950876190c342800b010e54845bd94f72de6075c4dc810d26a5074e09c85950e52002a071c14f04a216542d385e30bc2176c339826d03a601eca958a9d0f7e5a64cad816501c62bea0e9c595027504e61d086810cf6053c1288595011e55841ea81d903b6359c09c80931c9218842528aff11fa107c706841a82730f5c3de87bf07aa075cab08e7f0d0619ec0a78595027210ec36b81270a9a3884ac789ad242504e6ab0814f07aa076c0ec8595087e023c34086830cf609447f0805529ca04e46668367149e181ccac88fd0835053e0a7867b03a5053e1fc814f090e3bd20a7c5470cc904ee00589b92a0504e621d84bb029e455207ac44b0841024e31085fd01ea118c00d81e307e21884c7b80f51a1617f42fd85f90bee16c42ee82510272136c26680932de610bc09d91c906020a22217d88d074214ac94e83d482770a7c09d41398c4217f471183f10c42078c68585fb0bf217dc2d885dd027226ec24180631aed04e600d83f10c42078c685843f31ee17f414f849d0bba094409c80931ace63f40c6841b07b616440ec89a7027504e62fd85f7060a0c0c09c8131221a10cc3a182b8883754ecac78d7085130a24a3c961e87e3000408e97be86ab098439a85eb2bf50bb6a658528850b0a1400541f383e626d496c842e856b154c1f840218ac20082122c1fb094638da117d55d1ed904566b396f3000201fcaaa91eb00ae36ca072c01b1ae503866b18387182d02c66d3851f01622c7425e89c5198244bc19e8d3126e2083c6838d5304f243dc03d95448163369c28f80b11aca0d0c1f78dab29f608bc1228c19022a1192058cda70a3e07f40588dab08d6649c0ab892b126231cc897925511720cf469884d5041e52fc60c8d531a0e0ee40bb80b90f1a056407240b19b4e147c15a82ed2e1e249c495884724aa02c4a2c912f1832083c76d8d5301c23302058cda7016234c2176c4670dd61a5c6c142b59b4e147c639806f01a602147b4422f810e2c746d3851f0fc6119c6c18697045e36844e38931117264946b286eb18e60d14897422f9b4e021c58e84671b061a5c3f193c508524db4683845b03c2079c20082b51aca1bac639834500de399c117946d1b3234c4a538d8e856b369c28f83c7068659bc33f8465288a366208ac4bd032e35946d39925115e227445b88ad116625c44498841133e147c1a1849d0fc6045469888910286408451296bf06aa1f4a08aca7b0b820c4c09b8ea5198214ac274849d1aca369c53d8b1d07de119c6d58d83056a1a5c71e8da109c604541cb8d5302fe1d64a7f92c11a0e106c22f84190a8104560a8813714be437c2308b7d28f613dc176811489c714ac0a88375128a09ec86f82eb1a3a2df225ecda70a3e44046b244659b1e1b2424e8465163a36b46d38ba11aca649424e851f116e24b425e949b1b411356ae784d488cb363c6d38dad1742119449888b9324a13560c18d6488cb08140438da703fa1f8c28c849d2e1e161c23285510ae2368225ec7e3324e5e5c6d58d8326da076c2b844b78b5216e432189aa86cf0b0c1b38310895b364472d958320950d9e1b3830689570e541df4289a9560a24a54441381fa14c420b8412882356b4079440f881e10442d984f2894b17ec31044a18bf2188224dcda906863582249c68b12c1122604397188873178421c8684890b1d5477640d18686050c51290211122552c06896b0889f0cf44ba44418e2224d221acc6d1f3a0d4463541cfa87e245429f416b88d605ac0e79374885f158434780a70359109e6258c50883b0c046124403826e14a21fcc2c70b950fde7d490091f2e4004130807287cf1e44317436d89520db20abc61102ad009e14f802687bf003c24940e78fd2141a01dc4d701cd007601d801c87a707ec2da43518a460d421e0c8490b850eae041937a87535074271401f803e4992110d2a909cd06461ef819082570ae4095402584420092155c2ab1c850e3e35687708707007c2e8436985d626da085c6d9084d031e06382ff06ca020c128810b053e0e84a72834d0277026ca00410b818e020ca7280551fc2006c3ea40c7a9ca01547f080c709b60ddc0f18d0a818f00f4a72805501063f8400d85db0a425bcc02980c70612176c041801b00a219146908485053a042c2fc83690ee6163429687d10a55031e15c88950706031c8e3803d1fc253946b3813b0bb614849c784db21a60c241f39355126a14aa1c1c895012b025404140c7a9ca04dc29680550106000c0639429271e09b21b2c4d915350d86175832886b70ed41b0830c869761dc7e042b5800210a4a6284890d2e243c15a85a70bf6037a198c0012b1e10a40c683f9087d0ad6214924732120784622418d88520634244930907f610fa088c111056a10a41e289bd121e1f1c34f848311e2153215ac0870b02008c2328561143a04dc75541118ebe1c44497858106b602ac1e297c500461d9cb7b8583069628fc1a192c31166210448181110f7e0d9419883c12ac652bc23a82b486cb1d7ca5d8b2d0a950446055984f0be21c343358111225d0d6e3af80012b1e53142448ba50e1a55321a5c0ab078a553a010c0212872))))) (q (q (q (ReplayFast.packedGroup 6 0x178cb2883ff093a013421d804f000a00cc04683e1007e10c4430885f1076208c49e807300fe41b4069828080ff487c2b891c080e710c442f893d10b200cc10a86d106da03f43fd804500fe034c03d8e85220637fc888403186ca178cb2883ff093a013421d804f000a40f40189219137e4842018c3650bc659441ff849d009a10ec027800500123d641b2903d0066023421d85e307fe013c24e9651006248848e1922303424aec42c88611192208c48f962e80630d9481e808d0876178c1ff804f093a00c491391cb2576216446488f3084a168cb91403186ca26fc81e4009809a0d942f1965107fe127421d804f000a0024862903d137e4302004c08d0876178c1ff804f093a59441b280312036405c80c901d0da214c403988db11ae23e446587ab08fa00242748069102a404a039c3652036178cb2890190a62405c21095dd08964034809807b0dad00c6046843b0bc60ffc027849d2ca200c48619095217242f439d85c90da203f44028963119223cc251847f215213a4034cded0dad00c6018808d0bc60ffc24e965108760684034908f212207ac20980fd0f6a105c47b881b11b202a4233842080d30684018808d0876178c1ff804f093a59444df90b51cc642fc39d806911be236c46b883d104a24f44008199025204940548dff0dfe03dc0fc80d70d9a1b3c3bb861303aa1aac1cf40698bc6594421d83ff009e42fc85a849d0946429c36b808700f637b483485231dca1124aa74005800a3eac7cf8f8914423ea47d68fa70b9220143688352800b0014804903d1fce4014805853101fa173495d8db110b2067c46488f300d25774b2f8fbd224201ec32282b706be5bcc14d40058bae01cc7cc90271f2e3e5439d86d10a620b6c4b1896b11e6218c240800512b901ce2eb850100e6401c39d83f680e710c442f893d006e0db42b89002809f029408e80e2809b178cb288365087601347fa8ff31f463fc41b68f90809b178c1ff849d2ca20d9421d804f009a01cc07180a480e701cc01980f50216409c82682df20a1042e2eb843110be24f40859201236a481c39d880482170db42b791b305be47ca07ad03d2412482c977920480e7423485290ad216642c4368873b150d013e2f183ff093a59441b2843b0dae013603d80d3009a3a14879404da02a42bc8568031034203f40a6404b88760774176922b009e012c7b885d70452218402680f51ea60a8c03940f5a456175c114886110462164464810b01ea0a8c7ab81a1098626fcb598f5523ce3d3a085cf291e323b9431e84491bea103c79340f59d9e05a472e81a11e3501ce7be8f2309862ce2026c2ed009e07747b885d70876013414f82b71e3a3b3c7b1404d85da013c0ee804b1ee210ec026840f04e23dac2998f1a809b10ec22f8ed91c75012e7b882ed00963c6c2618f6a80970bb4915804f0bae08a442c88c903ba10ec10b8271011a012c7948f271e4a3c8429880f4809702341f085d70452218441d8859119208540cc85331eea381c7bc8f811f06112c07e928d00e6042c21187fb0096067439887370c6e01344264533937e3d9a138cf7d1e460db47bd421785da013c0ee843b0a16132c7b18f61011a11d491585d70452217c49e88611076216446482171eea381c7948f810332112c21184210b4618dc31c853d0e0222b43988737073d085e78d808d2456175c1148861123e208c41d885911920684836830d305a14bc210856b0ace1ddca01404f85da48ac0ee843b1e763c5c7a38f41011a06844df84c31e7e132c1388f432b76003cad88f39009e17f4310404f9e760f847968217009e382407d8f31305a4eec2a242719e823c5c261843b1e763cf42e48f330e76182c1388f390bda128c4a1861684e3132cb48827118cd128e2f6844b0a6613b2176c5e3167507762f18b3b1e1e128c26596671e2a3bf42eb8f03245608a442c88c91e1e128c2658efb098610ec7848f0b001e15ec78895b11e0e112c7728eff0c4217f417681dc8af7175c114885f127a15c639d8dff0b4257ea2b7d20b20a20db49014555866226b2232c4651741154638d8b968a93163c2c887bf303d095601692b104a901c60fc9484807700ec0388093088d15060f081db0f92152a283c1e726ee14aa27cc555202101c601d80710bba49d227bc68b0fc21ada279c25f280d13c60dc89a289c74a9c11544db9082240c4b884d5848a4f5402484d484370804716402180423bda07cc0f9043513563ef83b7326e13d40b8871b0b92379c2f686f5127e20043fe88570ea225b4346870e899b615c5e544bd967665e225dc1cf30a614c4a1144a39df63c3478a836d1df904be06683cd019204ba24cc23d2999103e26584f7081d120e8a38f5d227244ec61196d288cb2e2c4688b8688c75b149e993cf2b120f3429487bf093221bcc19441b994a3304a118cb887232ff460c9423182106561c8819487e3321c65d8b5d15c6330405c81fd26e6162a1b3c9db1a550a2634b86c6848f16f41da41b98bbe191a0a7c46925d504e66328acf08d231ba04eccc913b9016612380590139049e724810d894a26aa071c03f181d00beba38127021a06e401786970dd500be0dc814f024e043409c80e32f5a1a14321802f139601fc01f843e83a74b9443a94a518564a22093c127037303fc33d80830b2a18a4aab8629293206e48c441278272) (ReplayFast.packedGroup 6 0x19cc0058031010e006c35e803b0a6a020c03e843b2b96101499f825913ba02741ed835b049501f600d867324e9016e90d82231b2200cc7f74031806201f4cad805b06de178c59d843b081e021c12c809f001643544ee83db2059027e00d8272812b027c4eb405b80fa020c04396f900b501f60658083012a006ca528607010e015ca7286770002038c33a866925322eac03e86e681c71a5c01880cb01061bac00d80953266181cb8894a5010e015ca7286730cce05f45d595f12566033ca6495bd072e0d8c1084005810609440328004812b0254065c2c7094a1a5c33b80310a16021cc9980cb25ca0dbc12d85e3167610ec73694251992079c1e6832f01360cec56a40cb80620a1c06594cd09fa102c43a832d0e46532417b817c814b03ec9b4859b17f1027e33c88dc806307a439180ff01c6015c0f4808700023aec37580a50c0e5294cad809f32664a24965843b29ca3aa401840e383d209d2052c1e904d9027e04f8061010e5394163409f8c0e19cc3338afd02f901f613682b7256501ae893913314924492009c0010bc6004c0a587a10876049c009814b0876178c03583ff04ea189c8f7406b8026052c3d0843b0cd601ac03e86d70026052c3d0843b04ea47bc934935880fb132c2f180010a0e1172035c01302960fec341843b0f4200042f1806b135605ec22d88710e0e123463d406b8dae178c0008013029619ac3d0843b08be01ac3418ca080d7181c9358bd72949004e2f1807d0d0a151c035807d0bc610ec083801307b6027c59d84d7099630dc320409f80fa004c1ed858107f6178cb3298f72f5a041c21d8001271a16442c781d703b61efc04f886f2aaa546404d857f1372127426e84d105ae409c18791a1234a3f64209919e80fb004c1fd807d01c6029414040e380fa178c1a086291cea04e203ec06b0bc60f6c083843b01c60004224866f00fa17641a0926914ba026c83891291f820cec0d890ec80fb0d0428485ad22460cec92b406bab1e10ec07180132b1e00042f1818d020e046a009c43b0002178cb34925907fe01a400780132b1e117c035807d021a553208dc21d068207b2086d58f0d3e39ec8f7826b05de093a03ec66f2b1e0004437845b03ce01f4758978b32121ba4296850480fb149c0ae406b8026563cb348069020e10ec2f197ad31de59949c594c300fa26b418082a0802759a4034810708760f6c0098e1300d613ec9dd8c372b9901ae009966900d2041cc168e1307b609bc0ca40138bc659a403496a1020e0f6c2f1843b2cd249641ff8069031619bc009800106220e540868eb11a7a4b8403584fb2d5a125c5d5813880d7178cb34831106ea01a41ff81070ca260b408d8e5d04de30345808b2900d62c1208dc26f120d0436b34843b00d20f6c37782ef0c81041e083810d2cd23a92086c323020f10ec00085e32f5a041c1fd810d2b1e0a9cb6293d304122cec26587bf036e061400090d5013655542d6410d825e21ba083d8f71332178cc7797ad087659a492c83cd001e004c43784632b1d01f621d85e3053e01f434297ad0002563c4378437019a3d341e6407d853e000403e958f1332178c21d810c80fb178c21d829f1332046c08398f72f5a085c1fd958f0aaa642428684e1081a5c7c13a807c842f0a7c2f198ef2f5a10ec10b82dd298626c210bd667007e27fc13a91ee820f000402081072612563a0b2c2c90399046e2f180690876089c59d966902ca00040208217026204dc3158247097a54644dc811b3235091e1ba843b0002178c328958f0f4219eca8989d7271a1bac08789d9076a4eec8fd89ad2845059603485e3010e59a459d8164814723d40514069861a01a4043824707b600bcad6803b0822555c142424780d2021c12381e9050207a433d8664848f0c1c3cb8069010e178cad6803b0822135caab843b0016027476e95d121aa2abc72e8bbf1ae6391498f409d810e50a41e6809c80d30c1c123827f00d1091e049862880d359dc21d82a309a2135c13880010bc6266412383fb00d2005213fc35d0546135c017843b0546135c13880010bc60fec3378b2304fe038c52589e9002909fe21d82a309a209fc148424787b65b142c881d7048d0a8e18387971c26178c1ff827f0c520c1c13883ad07420e542f183ff04fe1e5c21d86f32aae0bb415184fb1f661ec2176d1ef177e45d2151c2a31afa3972151cad3159a2b445588acb15b22a843ac817f0a9d09fe049827484e3178c13883ff01d909c626b816591ea10ec051c0ed001604742f180ed007e0594041963f014508a604b84a6842f0c24ad58306842b2ae45818b1d039e2c520f6d30d23dd07ae01d830c80fb01f44ff91ee800b56b400241dd8f7e35ea0dfc17703a9067ebf38525225d067638e839e8333131424a41698df24c1a0b3d2870b11053639d8c708253021c6b780871bae0d0c5d74125872e4c4a091d4cd2c15042e3f48123195d03f687c947b03d903de2ef861c81eb09d463840a98082134cc0b980e811751242f8407f879622cc4b8902080e7022ca50827e80d3327c982404f818a059a026c22d037d012e4cf8b9c806354b429d4009886a4782002c43b0bc6012c1b283ff2ca21274026804f000a023400480330062175c03990270452216446488f30af6416c82b905d0da214c423e842109d2112c034904e80e7012c004803106ca)) (q (ReplayFast.packedGroup 6 0x27e6ad871b1d8611846ab409d94760ef4b85874d0196026c04e8097013e126c1a1868b0fc234fc13c86b1015e1d7c6ae93e11146227c44083b113421c6c11694cb1ab5027e6b18da91a0a07046a8409d97162e740e08b86812f2fcc001827a812b2c6c6828e71182d02062d682c500fa492c040809b018608e413583df29ca026c04a8311297a5274ba5803b0cc5025604d80cb012a5d2c1628a2b0a8e177cbfa8a952955025604d823902920204b8e932b04a202542a394bd293a52a440c8097093a198c7dd803b22fe3b64110829b0ab20a7c1d782b72556068c91940978a5214445484095ae96026a040c09b018608e4711407d9476026c11c85810196030c035d4cd0029018e01386c28037018c04d85ad249601f41758097068601ac7d8836b08ce009c00d8081172501ae04b809b00fa5d8c1a18b970e3616b4175834d00d628ec0318d37010e12ac5ce97c52e16031404a9317174210ac6144097813616b403e82eb069a018cbb1953b00d6492c04b8087095636a4aa7970b018a4c5cbcc84290d36367c6d686590af1025e175950329ee009c00d80818d2e55e41b49935065901f60358a3b00c6492c2d6809b00fa0d0c6a88081006a540a040c0872a9e025c6cf94ff197e554c1e18dad01c2305c43c8081115d025e0629865078a1f343e087c701565ae44be94151b5a4a4c60b82e311a101f603580631a6e2e7c5c38097010e01f4be28ba12aa602ac1e298a0812f018c2d6803506d501ae031924b0b5a026c0618fb108d6601ca5e885280c70edc04d80630b5a01ac1a187e51742025c554809f170e0dec3aa92a1115e227406b8b6d265602745cb82e30e3611941ac880d168609dc34393d30f7e04d206bd2df013602e40658b9d0d160b44178822d0e36532c5cb40cb806a16b204fc06b068616b404f80351739027e04d85ad00c601ac04b834315525d8c175809d14762e5c38d8ba10fca0edc234868b17265ab45cc875305e222bca1f98b1168649e4b85409d84720ca419581d90f7e164a04ac2c5070a1a2c04a409786862e842d6809b010e08340618b9d14761a2c03e8b872ec60bac2558b972e161c6c1c280950b765eac3de951d0806609204ac7e506860edc1e788af05e21d4c2bb8b9880fb0d0c0438b9d013616b40618a3b0d161f941bd98fb2e160f0c2dd8b43079e234445782e3101a4a4c2a8406b80c636b40358b1b013616b40618a3b010e36a43ef8b9f03f601f40708c17079e22dc45788ad0102354417584ab2e16196425d85771b3d02060438da90d161f7c468880d05c61c5cbb5832c80fb026c2d680c31476021c6d4820d07860494b8598fb1aa101ae0318dad00d60dd4070837b04124c4c6a8406b8b5a2e7c06980631b5a1f7c0fd809b079e22bc44e806b2a325ab46cf875300fa4f4c98087bf0f825eac6a893e102fe09dc3cf8135017228ea03ecd9f1b5a1f7c0fd83cf115e0edc60b919302f2156c06b8fc702aa1e4a035c89d25be034c6d685ad0136009c00d80e50fe650a40ef806b0d821afc51d8c172e16535c6ef94330a7209dc6a8819306e60dc2035c02700364bca031c5ad00c650347d8406381a6000404d814b2ad60764223866b0cfa4ca201ac02705cd00c638880310cd6078c3418797011e1e2c3c88027006a05ec03183c10d4a009c005808104b604e2031c5290a5a20a42c9808903b21b8c9bb4035a81a61d2018c9210f2e000c3c880270ca200d460a80311826305c6068c0b143a1464344986903de0f64c0240358f2e023c335878b004e1e4449086830062018c01a84391052026c0cf40639242009c97b958f2a5a484c8e781a51ff100d6490802709fe0052018c68302f613fc477402780d607a40058e6d004e00c434b993300c608a4774867b0d8e1fb420c9425010e194421489ad042a03747e8402780d665e403581e9001619ec01880870ca21e8446e94f713ae00bc4dc89d9012a1bcc01a94dd2a76129c013924b035e144c1c5403580fa0944043800b0cf601ac0f494f713721bcc3d0802f012a27644eb87d900621a9c3288367066e0f2c45889550f061d4c3aa91fb13c24eec21d803480fb19ec07f806b8cf601f4005809f0a16021c0358083012e032c1ed87f505120272065c36f006219dc339857f16f6037c06584490d2e5434230819b00b2120c0f0837281bf021c00087f31ae6037c4fb8dce8197002c043838b11ba275c4ee89d9287e22dc49689b5162e029c9be4097a852027c035808300fa00c404380970f4a13a43ad406b80fa027c065825100621a9c04b80359f82449401a806a819701f433980870002032c3f9942f03ae038c5bd80df0a964b24247852881c7032ca1781d7013e10fc20c80e51c221fcc018995d0cee01f41ed857f010e35dc10a80172de60dbc5bd8ad706e639f2065c0cb0ce600c4083821901c654840ec8572820f1bac071c09f04a201f401886770a16038cbb980310d4e041a071c677006210fc12886a701c6041e4d6810681bb15fc06e8391014e106a083d1551fa2463c522916081c719dc005808708520e2c1b388dd13ae2764a7b8267066e5d3458b80a7265d032e03e8e6c813f002c018843b1dd219cc59d800500fa021c04f821904ea027403483db285e1bbc0ec90d52e6a026a04fc07d001600c421d8ee9000a021cc988275013b555c4ee407d8cee) (q (ReplayFast.packedGroup 6 0x846d5808f23f20032010c07900421d7c220407980420d446ca837500f236acbaf814b173a05146b08da901865f8c28b817107a61f4c37988b3022e5ed4272407986ea003603c808f00420d440068d94811f0f6c010404b80f200841a88d9528fe06246d596d906ea0b2c006cda90fb22e740fc8a7114ea3584061990d001a22cc45c806f09b5008603c80d3002a012c6d580791b46023c5388a7504264ef460a80211a9d012e02587671ac1012e03c8da3011e012c6d440978c4632f203ccb1901ae358403c8dab281a025a03ccb19173a002c0118a731ad201e204bc00b1b461224a8f8d6100360444623408f81a60cc203dc00b00f307ec3ef876f078e47e41e788b7109624b460a807b012e362c0478078812f158c0b9408f982a01ec70283c70ede35040fd87df23f20f3c457889d116625c44498903108222e45388a75093a0d446ca8da90936003426a95630a2e01bc23a80d12ade2234ab48d4e80f707ec3ef876f078e47e41e788b7115a305403d8d9d0a7e12ec043c4190ca2110a03dc08703f61f7c3b783c723f20f3c03d8d7f011e2c6406d8da9182a1dbc1e391f92e6600346c583511b29023e2978581115e4b7c45b88e51166240c069802301d6474423980b30a82340c6d488e908ea1a44a2a93870ffa2324ab195dd256e114a043c1fb0fbe1dbc1e391f9079e22dc4968079182901ee03d808680f301e46d1408783f61f7c3b783c723f20f3c45b884b182a3504b568da30ac206b49de8d4e80f711240fd87df0ede0f1c8fc83cf116e22b460a807b1b4611b4b5688e91b3a232429f95ef097501ee0fd87df0ede0f1c8fc83cf116e24b460a8079951636a2034c11702a6025a02dd195232e1de48c7404f8daa1b64178403f88ca2d0a011c08304a2008c034800b053e047401f805b009e44d48998fc120e244dc3578033079244c2027c03f009e016e04193fd010e10ec00280a32ccd013e08e808304a2008c034800b053e013c8419087210a1cec35781010d5e4f8c840404f804604742e38fe100d20efc1ba808304a22714005829f01a6013c02d8fd7233223546fd8c210d5e21748b2816317462534cad873f0c62197cc0a85650251016e0278023023a171c01f808304a201a4005829f01a61cec112885f10ba216c49e894d1002016c7ea88d52322068416d903b0152460a02dc6af2b71013e011811d0b8e00fc041825100d20a7c0699195232e3f4c46a929510be217449e894d231e4eac3bc89b30152168cb3d9180807f01a414f808304a2500408e80231776020c128806900160a7c0699263007e455c83a8fc50e76016c0e1894710ba43c42cf894d00f6578c8ac403f81060944034800b053e047406980c115f20fcc8418f9b117e1cec887880120c2186403d8de4804701a414f803f01060944a008069077e5dac005808f00460c0404d832d25260772011c00b009e008cbfd87bf041a20b404180ef27fa01e405f80c51f6a026a062c0690106094401f829f2801013e01f8069053e020c128940101060944c0a803f018a5a5c034800b053e006c766987a807f002c01f88a911ea008c06285e5293e56acad1811d010658fcb6b976b1fc201e4027842d0856490c40e8b53294a23f2034c0dd01060f6c04a825100d10376041825101be01a6034912520e2037457c40df81be547c04a40df8016008c06280df2eaa023c04a857f094e448cbb183b481bf002c0478065012a037412e8b5d194a32fc5288cbb1982324c0fe966f089e1df460f408f8416023a034c0650106094403480d78416002c047c3db0ed501a60348095023a002c04395ab226644dc047912f000a44d435780dd1979023e39c80dd197d01a608e8e95012a04740058087011e01a406b8ec71979035e04a80dc80d300fc0348dbf24a5023e04a808f0016035c06ed49300f6195206bc095204e2d746528cbf179613340068cb701ae04743b58fe1302a656c46640d7841a3f045288cbb034259ba047d02706ea035c03c808f040a3f046aa929e81af0dd40de98be811f0dd4047803f010606d42bf8bf3215655b43b083712b463b62009c027002502f620e852c810b021c01a808481575264922409fa622110a04ec0270d89025e06a81b702ea075204ac081013616b412b8a3b2e16030c3458095013e02bc001809d012e02ac00d83430b7623045c38b430e7e36dcc2f8fb1281a492a055c31317162ff40f88d3f04f205dc05582e306ae2284451890311020b34a2a822d07ca532c27a8d5a815709e4949834d1ab6051405e8d5701ae02e458180ab11de529420a86030655035e1de82ce817b0ef405e97ff11021e7204ec09f015e0274040809b05d61a6c1cc97d7052e51a204fc0c301025c2c04a87e114761a2c1de809d01361dbc3588659013e34fcbb182eb2f56356c5fe857f0e36035c6ae87530ab64d241d840d783263014bcc854c813f030c32c8081012a28ec358809b00360d0c1c293e7170e5eac5a140959476030c3458d63173e006c0fd8095055a02ba04acb9f1ac607ec06597e30036030c04d8003182e0254b6d88b7125a503492597411dc2142ca9d952d294e0e6a04ec08101361f143a687c714765c2c04e976305d61d841b4832d065602bc0f3822d0186196404f8d63173e006c0fd83850925030e0659806813f1f6432c809f00360e14c8581c50925) (ReplayFast.packedGroup 6 0x19f400280270f2e15f41f386e5002a1a8c0bd8d390bd1007e0138629003e003400581c10c2244cc1a281c2803f009c31480050006057463881531f820d2c7e9873f1f1e2de2002c07b003e001402c80270c52096c0ae814927010166135826d018e024c1884005803e052403d839500b209ac1368005018e024c05e830c80b30e841d68395075e0dd400f814900f6142c013862904b605746388129084e2904627839d0665007e0a48059029201ec01386810d060d0406381e3024e18143008607047a034c18883071f66007c15c82fd2ade246c21787f881a7078c093823d0c02009c340834100aa1a0c3378149072a0e843fc8e7d1c16005421480d283c7009c340834100aa01ec0638683029216cc12786e7056e4e2400a414980f605240f18241024e0bbc54141e3804e18a40e9c0832aae06f60ae800a829325fc03d410f84da043caf84129804e18a403d850b05e9034e22f81e53212116c5d595f081574e0c1a7407b80f602ac01380150d0200bc094860b1c92188425084a5037a12640f38aff1e0a129c06989eb2e56372417c4129804e00bc340807b04a202ac14f809b225e54b424e8341038a325a03dc0ab004e18a4041802f263e35d48998f5b2a5a52640a4861100f501660138875002a543402c411d8d465f6a055c6810155043e1368295294902ae08780270cde04a4017811d027602ac1d481e28157074c12d80aa83c709b4120926b0dc6049a087c027005e043c00a800d053e1944598950d225e492c12b8a3b30f6004c877411d804e176c31085470bfa1bdc0f3800b01c715a408640d381a200bc0138629012618842fe85470942176c08e80e304d62eacb5c8343036e02cc2738ee701a5077e6f7876901fd07761de80b90f1907565d08c7300de03aa03cc2d31fed00762ba801d09f1011e03c8046804301e4010401380f2004a0e2c0790501070e03c836a80d701e403541c180f2540a08ac0790229000600084b6837f01e41f8413b80f204ea0dec00111f904e603c8138818f01e4063401580f200520ddc0010d3906ce03c81b282f701e40bd41b780f2107a099c0790265014e03c8052836b01e43ad41b1800216fa0d7c079271506960008f4c834701e44ec41a180f229520cfc0790dad065603c83aa821f01e4087419380f22aca0c6c0012651062e03c8dd4830b01e46b3417d80f2279a0b9c0791559058e0008c0682bb01e48f74155800234ca0a9c0791a91054603c8614829301e4500413580f2469a097c001167d04a60008a94824f0004758412580f2394208ec0791549046e000955482270004bf7411180f25bca086c0792b1d041e0008988820301e455840ff8002170a07ec079156903be03c8ada81db01e458140eb80f22c72072c079159d038e03c8aa881c301e457140df80f22bd206ec079162d035e03c8ad081a701e458240d180f22c6a000c0790001031615284e307c5030e892907504be3d7a060c03b051502fe1dc81be8047008c68640b380465392058c1a1103d02a601a800c81471abc006409787ba4cecbca408f8b3e37aa03fc20903120eb40dd405d9b5a02c45d0404b867e4d82010caa90a2e2c4a006cda9009635843f28021182a00346c58b9d01865d3c0908cc70fa6409c6ca81431a5a5d8c9498d4f30de0bfc181837908de01048ce84bf2351012e1ed804b004230546d4800d1b16368c2af81f70566249c4238b9d02420cf4696820f1a9e05dc9a593451b560df43f8982b1979012e1ed8da9001a362c6d18519302500866d4800d1b162e740018dab0df20084061833d1a5a0e8c73f820f25fe32f46a794db1b4500866d4800d1b162e74ba780031b561be489785290a5a012c97f8d6103f638e4010871d06f634b4bb18d4e809700345ce974f225e14b429480031b5636a41ba802107b63582010c20909d200346c586f9173a29cc1e581fb0e8e38e403f88af1162182c3d68d2d25be2554238929302a2532c2ab822d1b3a50640c496ad00ba35fc8e28fdb270e044c681844d01fa08e41fe80830f49003604b807b32da012c0518cbd011e30546d583890042368c3ee8097001a01ec6ce93a7110e558458c404b80962e72051c08f182a02a46a780b31b560e0405140b3ae8e01ea054c07b27d2340c04b820f1a5a02a46d583d5077a00346ce808f182a00846d1807b04162c645ce80b90286012c93740a98e22260a051c097001a0084047923f2289025e03c8b19001a023c010923f012e221c7e84097874201ea047c08f000636aa047ca730b82023c65e80211b462e740fe800d1b3a154c3a9807b040e2c6409b83a32a3a5c5c6a782b506fe2494a6c889d0de60c2a047c3a700f701ec0108da31ac200346ce8dab0aa6023c04b97192669025e1ba9840811f00846d1800d1b3a36ac2a98d61040630548fc81cf010e508a03dc00300f22c640108da31ac21fac0068d9d182a48fc0bc8e73012d01e601180ec80975c5c010c04b1b561fbc9cb8b190b1e36a40108c1507b6358402580c30f9e22cc4b88903108222bc5ce81f5001a36740bc97e3076e127428585231b2a05140b8824527aa11e4c9b879300ce02eca60404b87b63584010807b1739008653980210b822c62010cda907b635845ce80c328fe36ac5388a750042365429196c4804307ec71b88b312e2240c42088b927aa01bc26a400d8096)))) (q (q (ReplayFast.packedGroup 6 0xa600b802700420ac49be89871d161bcc1a5813318de196437e82ff2501009eae58446802b002c01085cf1d1608ac42d880110ba253422395cb002a1abc9f180f113fe023a00ac447001600842e78e8b0456218441195cb008200543798f6d231e3f4c02d961d0052065c254980f2301005624e84d9099e009c00a82a90042173c1fa8e5711860ac4248893d179a3f3200ac0210de645548a887790da200548924027899e136424e802101060944a05915522a21de448580331f89008601a919900423dbc013802b0076008a01ac0211ede020c1289085006a46540db9159281612fc8c840358c1600847b78023004d00ae0108f6f231600d48ac802b033e458a015c0211ede462c01a9159036e465401591990e72009c8c884b5006e460c2698d8c806f10040108f6f004e11d401b80530a0500de8c584eb00423dbc01a9159036e465401591990e72365a015d18b006a00ac8ac4035806a12cc8c84035802e44d401a9199210a00847b780370bba48bc129861b21c100de84291952ab65b8a01ac4b9210a00847b785f32815008601a913500420194aac8027047e56ac01c403580ca008413a955918e100aead58026804344d4010915909e64212010c0272b96462c8c895cb001620c42c180dd09e2008406840278056462c81d80271ede44d40b0908504be00d401b919504ea4aec03d885f22c6226c972887506260d1c1e38080806f009c7b7825f2076058401d91992aea01d425880450092460cad89162806b42147b790e104aa13bc14f899301823962015c02720763dbc89a802b22b24a3c842402b8056458c013903b1ede44d40b081b9232a099413a8b4e805740ec0138f6f226a05840158049210a583412f8b350b36165c2e28e591ca645640af881123061ff426895b509d259acb1a4027a076020c013918b006a465401b819f22c617b489a8063210900de81d80272316456404182511d32421201ac251036e421474c9158804f009c0db8034804f020c128903b232a421401b9605038a009a042c3130135018e01b873f28a100e6842940722b100d601388c710c640ec8428035007646642f98430806b421481d9195257644d2013d159207600e494891990076465471f83f2802f018c042801704b2009c0a48edb0196036a013c035013a021400b836f04b252640d08027053e42ecaa295cb1db2027a00bc09d006a009c089829f130e42ec09285470bfa03dc701824d0f96005c0d9829a824b0684013923b0caa021401a9557029a552207bc113004e03dc01a8085053e172c85d809d087a5d8c295411382263b6c06581a900c5044e04280350226049429b81ac824b00d40898e4b284a049419c8194822700d404285cb0a1602740d887f525a2044c0da812503b2656c3969801033906c601a8085019606b661e9557035303dc86541a1806a020c03183770bf217f401d809d006a009c1fc82591db60b0ca4c8301065635d20cecf5f1e5e3da422a8e5681b70dbc12c83ed02ca00d407280db1f81052601a8c3c813b018c3f981490bde1a5404e419b80760c4206dc0db001506568748f5a82cb44947ad800b010605940db8195226505063bc8140832b1abc054417b836e07120b2c0d3226905062618028816f36ecba087b30e9101ce2b092f1124e25544238925113a24c423587dd07723bc4ab48177035a1d5445380a10f0a1b4c0a081dd0f2602dc03940e98a3603a2067c027019d058e1ca81de80370f1c00d410b8d4e042a0a9c3430489052601384468193009c064413b804e4e3a097c01f19ad02f62d480bc8257005c1ef4129804e176208ec0272fa5044e013927a821f009c4cc41038c520652074c1f70351033e0818000819b098416f40c981d2000205ec5b9037501ee13182368053174c94a8029279101661dd819c80631e2c33e8709036200c2017c14b0001007e1ed8000802b46bc83a915b1ebe1c0cad391f0800b49340e5821a8003007c0028027271e009c00581c1000a009c0008059003e63dcbef80cf005e115c0ed81e1104e005413687210e5a01ec43e87f915de074400581af01a65a4406494f90bd2094417f81650b3101ee0178059000a009c00f98f700025f7c0678015090e031c2f185e104da5a4412880c929f2002c1d28a670a86044c0d7402f80b20014013801f31ee0004bef80cf002a116401787f9021e178409d40598002001400f807b04da656c05e80cd0bc20162089d21519c212540e640cd804e1a14bd68e30817b001400f80d3004e63dc000807b04da5a44a528999017a031c5b785e11d925994af881d1025502f613a807b804e074a02cc02702750056013800125ca096c0de4001800a007c01380150016066c00081af0d0a17840e6921529261cec0e0401f803e001401380590faa1294c118093002a118406681a1004e087402cc027002a01eca86801f04da19ac33e80590f1e1e5435280bd08c204bc0f081db0e4102f602c801f04da1e5403d8027002a19f405e802f25a20764089852a81a7004c00540bd804e0054a86867d000a025405e97f1094d02f604a8113094d0166013801500f6543400f826d00b219ac33e8003000a2aeccb6846103c25df49e5931517e6451c891914b10ee451203dc66b0cfa007c13694a502c60164013801500f6210c03081a104ea007a03dc26d00c252945d5811c80b3) (q (ReplayFast.packedGroup 6 0x3db2039c1770fb611ac2b0807281cf1f9c053846b000901c609c8b4f18ca01c407240d981461d5a069c5ab0291033e38d850f08ed03260c4944503b2504408340bb8e5e0bc2024c1ff07a222cc4b889031082145c0a293d5326e05c40a995632c7a0124036860d080e0afc946406781761a243f481ff076e22dc45788b5105e23944ad814f08a264ec03385ed0cae194ca5686170e9e24fc17887fd0e3e1022039c07302323d2a05fc68b1106257c4c281730d6d01ce9788927108e0804039811f269502e607b913280630174081402f81721a0c02e956b03b202e433e80310cd6007c017810304a2063405793928173052c22340b794c62e0c5db40af80ba2e5204fc14100bb017404f829f027639d40af409f8042017401586590019017602e89870732017414f809f21750246003807d836e177c09a406b82ba068a02ec03101a600042c0876f00ba634c0359027224a44dc8988fc10ada62a4948405d80021fbc03e866303ae3b7c14f809100ba524a048d6710222032203ec29f018e01ac067949280d70a7c02ec00107b60252015cba1005601ac057402b80ba369c1ed805d1b4e004c0068d650fd202440758c1900fa00ac6c18e4102b6629203ecc19016e01f4075800d1aca309c45792df076e07e402e8da72d5a36840bc80bf1a0e02e4168813d0f2502fea51827c816f01f466080b7148e448a03ec05d1b4e01f400980d880fb03ac0068d65184e22bc96f88b701ce07e41d683951832354c03e8d0701720b4405f813d845a050c0a28d312996366203ec3951aa60dd4075800d184e22bc44e88b3112622dc0fc807d1c8202fc6c194cd0d4645bc11686b91a621eb419040d9983203ac66080a71f8102de02e80131b4d024607581f9001a024405b8d5301b235943f48c271e9222cc6cc884111225d8c69840d9816e354c02e91e51b4d02de04880eb03f201746d3800d225e05940358d650fd2309c0b78f4901e222dc6cc802b115a148c6c796ad098212bcbc08da0812302440358d64812302dc075806714fa29e400687e9184e22cc48189711b5a036409e8d9902e2054c0a280912ac664dc3688e41298104f606c8d8f1b5a003405b868b01d6309c45792df130a08b4459897111261fa405c83bd00da07e402e8da706a2532c6d08d312042050cb5f8a250fa61e4c2e48179030103666d6800d016e1a2c0758c27115e4b7c4c2822d116625c444994f30fd202e40fc8a7d198e3664a658d312042050cb5f823109be1bec3e9831b0c76223a05bc1d501d6341c0358d65016e00ac06c845f08523684075800d184e22bc3f483b703f201746d3807d0fa61e4c08b817502f205fc60c8d53072e0faa05bcdad001a01ac6b28cd10c160754032827480fb04f40a181451a62366439696fa80d701741ed8da680bb1604035805d00f901ae6d68d3100d60cf45d0406b9a6236b400680eb08d6160405b8d0700d608b4ba18ba0816f36b42c080b700bb142c02e40b7801a1a2c38e83bb0fce03ac235820114fa29e447180b71b7243bc49489250c1a183c4b882f10e8a18c4367929a80fb03ac006846b1b5a238c49888b9124a4b7c100807d258602dc6b2860b0c2231cca5f8d0701725de4168407d81d600346d6807d02ae2e8203ec0eb001a11ac6d688e31256256c49292df18e601f405c82d102e613da03ecd07297e01f2009c003002636b20b9c60b2ef1004ebdd80031aca004c00540f183f60f4445988412ee24ec2009c00301d6000c0be83430026039e04181d51eb5004e001817d001a5b1428580e703f60d0c1e888b312e2224c0cb80f11a62050cb648a25204258f47fe8013224903c6001817d001a29e453e80f101ce07ec1a183d1115e4b7c0cb916f1a0e024405c82d1093e3662078c00301ce05f4104800d01d600ac0fd834307a222d44ad88af25be22dc472882f1166224c48183b7032e29f453c80f11b06094405d92eb05f64e6c7e4993b034e01b403384010c1e183431982ab00d20234a2a81732e5a36640c8954b027e34c4bae963c82fb000c5d041738686145c0a281712ac64cb4b1e412d8412004409684330f82198a077c14101de11ac64540e3aaae038c0afc0d300020f6c04a8a7681c709d4aab829f00020f6c00580d32196006c62e4017802e038a0aec0170a2902d600b80b4801b005c006406b802e01aa09cc0170271053600b8c6e8293005c1a04141802e32f2073c01701cd04d600b991a824b005c0d74113802e21fa081c0170205043600b8e48820b005c42a40f7802e419a07ac017031503c600b817c81bb005c0ae40db802e04d2065c0170a41030600b810c8147005c3fc409d802e33ca047c01716e501ee00b8d1680eb005c6734063802e344a02dc01717c9011600b8a2e8083005c5164037a29a41da01ac59115ca163a015c01702e5001e0e2802b006e010401a91970ca23f4c003918f028240e2020c0172aae09d46378013001500de4dc80368027004c01cc6af004100ae00b800b0056420a01bd55701e900d60698020806702e40fc88448057004c05180208053005c3144015802e0872003c029002a00a4010802b000e49c47b895cb232e04140054007802e00ecaab827518de00840058007045d00ae0148e8b0042174c7808fd700764df491a8861118a59544bd8fc480530084158802726fa00a491d96551031) (ReplayFast.packedGroup 6 0x1c4c850952d016e090c4f580f913c5012e0009847057a0b0c1ca811100aa0174b0585af1c2e0744295849d2a7649b2024c2bd114a179c18682e90d66087c193808a808317cc03294070036059200bc5f30062005c02e826900fa06142a3810d0092000401784a5023a34f4056831310b22194020404980fa111a020c05d1a32634cac640178076010402585dd0be600c4134800b009e532c1f4804900d602f437b81e7002d013e005803b0082012c2f9803101ea0126024800a809717cc02e807d224a0c7cac640498126017466b8124808317cc018805d04d201941ed802f0076044c24e8e570a9200d604d8164806300241ed80dd001500260728009017201041048c71169e03ac0a695cf116a256c4588955116e239441788b3108222bc1a181fb0fd20edc01889f118e649e46298035027201c463286891f925a8c0a780f7101a023403680690e661c6c0c8813f02d900d605c92791b7a31cc638814d2d5a31ac0b4832318cd00265e0800918e22d3c07580352e66319a01ac03100550026018802b008231c45a780eb029a573c459897106861fa4004964b326e319463496ad0a4600d46354009829a2d3c07581fb008231c4ae788b7115a012432b865313ea27c4472882f068616043f483b70d5e1aa40258c6b00125ab4078861f00e2319406a80a11015012e4588955115e0edc3a980bb26810126075838701b612ec18c404180620104636814d01ca11ac0c7404180ba01240208c42809303740758b4f133e31c2018c003169e05340248c710a3e00c40809927126222e4ae7804a806301240279747169e31c428f814d01d600c41f786231246035a027cb4f18e20d0c025d74701d501260178b4f178a0174621862318ea0484024974711d50126017879b020900e62359927125a02fa002c05907b633ac0028b6c806b073c20c8034800b001402c802f1a0d00160028d0103f600e43a98049070e156c0e78087284d01260258bdf0646042201cc04b00b6037c3f483b7009e019c1a195cf116622bc45a897112b6018c01c871b02e20124c9b838f3275018e02e8c8906462f8a027ccff01be016ca1f804b1a0a0d0c4598971115e0e1c3f483b72d5a00e438d8171326e0e3c70f8cf88097016c06f81fb009633ec031943f2e6603b445a8a31146634444ad96ad1a1211a4027406399f6018c67f8bdf00fe0422033c05d191a2f9c03f8d1080c734142ab81fb0686147437c8cc7090a38e4672871d00c62f84bb18bda80c7017493c8c8680b30014680403986a233f2002c0050071013e03380f6808b082486f82e0800b011402c80df000a013c5ba8cf50fe24be4c158be700de323467d80a701d1013e0028045005e0004027806316d60ebc28f90cd225e2f74c758cfb0242040a002c003008a037c0398cfb000a01ec5ba8cf517ce04843f8982b0abe039c646400580e6051c67d8003008a016406f87e3009e02740318bdd16d60be42af8121069205ac0028ce302b203541dc96fc80e70114027862300c501be022802f000263b467a4045878e01cc5ba804500062f9c03a82f9069233a4824806e80eb01cc02283af00b200bc00094fb31d6051a039c00300b2267c59e80df00b2267c08380730c46051a039c99f020e023cc2f83ef06f22d9c1a48b6880df188c67d405981be012c624846b015100e601c802a809f04bcba3803900ba323a01cc03901bd01060009816807300e40c18040808b017464640418b0201145b881470a16010467a807b007208040648d110aa61d4c1728323191901160208cf500f600e40258c4907de19c417c837b070a33a464682eb1d1e51e41a681a48083012c62480a900b20114031846b00b201145b5970f124a24a447f851f145200e410087dd0ede012c14f83ad185a337c1918cfb19da15743a081670c1e183432986a91d4a045c26484c715f2013c671965700820bac844404f87da0ee4406804f0e6a025c245404588d600e4022899f19f60c8c083406380ba321202dc04b0152312202cc183007300e45ef4045876e11ac10087dd0a321be4ba9855d29f619c40b38741124a1cd43ba86a905e100e60258c49015200e4cb28cea80834bc449289131252240c67a892d08d608043ee876f19f633b428c81670e821dd4354805919be5d8cbe68cef019e33c201cc581000200e466b805b00824ea45aa8a07140a320c1c0807280830104022808f00ea147c0f94039871a083c097803900b701ec9d48c8c807301742c080ef00722d52025c25100962db4624806f01bd012e084804b0742046408480630096020c02d8de91e3a012c1ea81d907ae1efc0418f5b0b02008c7b4814716e253b468f8e191ed5016e624805b01fa2cf40ab8be682334c3c025406380c60e84025406380964bfc0318c491a2a184401481c882130174643404b81be03ac6248b6d0106012a083c05d16a9041689781038046409a07bc68924bd03b6a1f88b7115a212c1c385630ea604240d584b1038d00fe18682e306225c4c1ca803e818f2d945ae40398f523202013c1251d21008e0138023018e009caab8275029a00e400540c7804e008c013918f00ba420caab80c72caa2be48ab40c7800e465c9569156804f009c2ed80c70269038e02e92630ef246c201cc60b01c600e205cc05d0b5a00a405c40eb81d63174076806f171503ae04181050052))) (q (ReplayFast.packedGroup 6 0x16099800a8007002c182800f0012004c005802300660dd412882ff0742009400b86d30e7a000c8d6800d0009000e00980170e7a000c0038037006a17b425c84ec8013002c18280130012002c011803305fe00941358017062a014c39e83291a5d003e00783050015003e007800b004600cc0098027096a181ca52806100220bfc1ca83a1252617a400b82d5258a04c464e400f80160bfc1d0801700be026a005c251053e006c03e800b0076024ca00803906020b0a005c2d9003601f4128803d002a2a640168035001e005c00c800b02c201da01ed1ad00fa00b401a8009002e004c94888bd10ca111c2528003010a08d200dc275002e00dc0168251038a061408880350a86478c097809b062651e4024819900260744180802501f6006c1d98032803700b4294849d00020292006c00d01a2358c00d831c806339d40184039805a00cc01288bb00690016040800480030004c5c40378002420a01ac00120e900ce000907e805b0004807402780024202012c00120dd00760009072803300047974017800241c2009c001210d003e0008f9a8013000482f4003a0ee000600b80012aae01f401f40018062005c13a826b0bfa000c00083770611000600b827500fa0024009830500ba0004128801701550026001802303d5000600c8009001e024c0018309000200bc2ed812900fa00b4128805d004a088a004c0210012007400b805d04a2501c0708eeb0015007600e801700060c2405a800e804b218440b801704d600b412880030bd22a44a00847b006d00761d78013060a002412880e3005500660118013802e000c079830c8007004c02080910005004e001800980fa003a001c03f0062004c0018035002e09ac11e823900320c0c37285dd012603fc0048e9f31f20c5c51e80ae8033000c00b826b047208f40098035003a0064000802f021e121c004921c8033004c01a8311003a0064001801704d608ec02e8a99044a21844628025132a0554bc98fcf2dc2454a012c003002e09ac11c803501a6487200ec035008e0b0a00cc0230335004e018800f802e09d2004c2f301fe02241498ac3288d000e0048035002e000c00785cb00460062007c0170062555c9709347302d000e0048035002e000c0078303003a00940098209004e239c0c3921d021e1c12013c009004a00d400b875d2d720112012c009001e007409b802300ba0944000874b1da9007600b8275008e605a007c01704ea00d402e83110076031c00b8275006a0c4404985dd04d617f4021800f00a2026415d400f864e0c9408d828f0319002602e8035002e003c00483db008200c41888259007a008c1248ba716ad002601a800f003a008c18180170b960174004833532e200f200ec00f006a00660208310801f00d400b827504d617f401385dd147a005c013830304ea00ec13585fd0dca177407f809300ba00d400e824f0706003c00c8025051a031a00ec05d04a2005c0138303003a088c42e894d04ea09ac2fe86e50bba03fc316803b01260b8c1758033179600845b285d316b62d6446886608067005c013826b0dca012a013c035002e09d402e8027003e00e40978032807300d41888023004e007ccb683db000a083c161805d14a2013c8a14027806a0c4400b827504d617f4013824f0f6e1274023825100ba00d40264027806a0c44011801704ea094402e80051de6011c54c822510c22314161809f004e00bc3768f5d2272450caa1914a804f0174085802714a2054401c8802808f005c00a4033a5fe182c00282e300aa0e4c019827725fe182c0a080470d164bf496f895702823304092925e806743f4b2081411796011c54b868b2c92325466c8b6319a605e40194055821a4872028c24f02c60064c7c404f8282005c0c9828317a5012e12082eb006a049c1609603088900d617f83010069010600b80312aae4b849ce403f80ba576c01ec017018500d601f803d00ba44948158161006900fe02e95da807b005c7af403596ba0e841d7803e802f005c1ed8034802f05ec01e805d002e008c528805d0be661ea01ec0170be600c40888041009600f2026d40b0042456c1578d9a8097008c1d69279025a587a01ec017016601547f085f3008262342a38053022200f403287b7093a502c0b2804b0bb6032c04d404b82ca623404d86b502560d8417f829d057500d600b80b30222008c2f98031007a0194b6287b7093a502c2c787bf023600d2020c5f3002e02cc0188001302e1edc24e940b00ae014402a803d0016030408a804108c21f04892982b0135009e5288026808304440cf80bd0245005e020801703890126b0f974b31f101062f98041009201941ed9407012a0592020cea50092623400b804106220c1c372802f053e17cc03280311fc20b0c76e8127093a0904ac680348083002c1ca85f3002e0124c46829f005e00c47f08543088e19bc15b868100960034a0390cb006e20640158041046634fc8ab902b0d5603345fe83550161012ea528bab2565012600b81c50092005c2f9804b00ba04940188fe12e960132025c04900960004010805d0ede17cc00b84ad10ba25340008e890cc218b42a180c50222294414c90f721e261d4c69940a8097012402e812500ca29440df404980020b0c1ca9817308e04bc15e80170be600c40c28111038a3f8445280a300920364025823900f2) (q (ReplayFast.packedGroup 2 0x17400380328007000c5e5400780062942002c017012a000e00180290061000e001802f0016008c00295ab1bd20a7c3888303219629a43b297e6800b203c001c00300160044002802b0012001c3824009803e18842ed8015002e026c2fe80ca800f000c002802b00fa007412880930226008424e877f1f75) (ReplayFast.packedGroup 0 0x41ed80048003001c002805d0306000c0118000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37501 : (runProg 6 (evenMask 217) (s37501,get4 s37501 0) p37501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R (R Z7023 u70 70) u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z4248 u124 124),(R Z7804 u110 110),(R u15 Z767 15)⟩,⟨Z1765,Z5141,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6006,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3540,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R Z190 u100 100)⟩,⟨Z1048,Z4630,Z1048,Z1048⟩,⟨Z2108,Z5314,Z2108,Z2108⟩,⟨(R u102 Z2798 102),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3716,(R Z7429 u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1321 90),Z4842,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2236,(R (R Z5469 u36 36) u100 100),Z2236,Z2236⟩,⟨(R Z2989 u26 26),(R (R (R Z6717 u24 24) u70 70) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z643,Z3875,(R (R Z7554 u24 24) u88 88),Z643⟩,⟨Z1510,(R Z4988 u76 76),Z1510,Z1510⟩,⟨Z2454,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2454,Z2454⟩,⟨Z3198,(R (R Z6865 u104 104) u110 110),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,(R (R Z7054 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4302,(R Z7839 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z5174,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6071 u70 70),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z249,Z3593,(R Z7255 u82 82),Z249⟩,⟨Z1081,(R Z4734 u76 76),Z1081,Z1081⟩,⟨Z2138,Z5360,Z2138,Z2138⟩,⟨(R u127 Z2850 127),(R (R Z6384 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,Z3749,(R (R Z7500 u24 24) u88 88),Z472⟩,⟨Z1366,Z4879,Z1366,Z1366⟩,⟨(R Z2263 u36 36),Z5605,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3031 63),Z6739,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z689,(R (R Z4010 u36 36) u100 100),(R Z7637 u92 92),Z689⟩,⟨(R u90 Z1537 90),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2515 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3228 u110 110),(R (R Z6906 u70 70) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R (R Z7111 u92 92) u104 104),(R u65 Z70 65)⟩,⟨Z952,Z4458,Z952,Z952⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z5203,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u113 Z2731 113),Z6147,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3635,(R Z7282 u82 82),(R u79 Z331 79)⟩,⟨(R (R Z1127 u70 70) u82 82),Z4764,(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2154,(R (R Z5381 u36 36) u100 100),Z2154,Z2154⟩,⟨(R Z2907 u88 88),Z6551,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z517 15),Z3794,(R (R Z7516 u24 24) u88 88),(R u15 Z517 15)⟩,⟨Z1412,(R Z4910 u76 76),Z1412,Z1412⟩,⟨Z2321,Z5655,Z2321,Z2321⟩,⟨Z3092,(R (R Z6760 u82 82) u110 110),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R Z7674 u92 92) u110 110),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5063 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z5843,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z985,Z4538,Z985,Z985⟩,⟨(R Z2028 u104 104),Z5264,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2778 u38 38),(R (R Z6206 u82 82) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z376 u24 24),Z3680,(R (R Z7318 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1181,Z4788,Z1181,Z1181⟩,⟨(R Z2184 u110 110),(R Z5441 u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2943 113),(R Z6630 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,Z3832,(R (R (R Z7535 u24 24) u88 88) u110 110),Z579⟩,⟨Z1480,(R Z4946 u76 76),Z1480,Z1480⟩,⟨Z2364,(R (R Z5714 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4174,(R Z7755 u110 110),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z5954 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),(R (R Z6977 u70 70) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R (R Z7033 u70 70) u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4262,(R Z7814 u110 110),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),Z5147,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,(R Z6014 u110 110),Z2645,Z2645⟩⟩,⟨⟨Z194,Z3555,(R Z7216 u82 82),Z194⟩,⟨Z1053,Z4678,Z1053,Z1053⟩,⟨Z2115,Z5322,Z2115,Z2115⟩,⟨(R u63 Z2814 63),(R (R Z6363 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R Z7440 u110 110),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4855,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2241,(R Z5486 u124 124),Z2241,Z2241⟩,⟨(R u90 Z2998 90),(R Z6723 u70 70),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z648 79),Z3882,(R (R Z7558 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1520,(R (R Z5000 u76 76) u124 124),Z1520,Z1520⟩,⟨Z2478,(R (R Z5770 u36 36) u100 100),Z2478,Z2478⟩,⟨Z3203,(R (R Z6884 u70 70) u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R (R Z7084 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),Z4325,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1899 102),Z5183,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6091 u70 70),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R Z269 u38 38),Z3598,(R (R Z7261 u82 82) u110 110),(R Z269 u38 38)⟩,⟨Z1085,(R (R (R Z4741 u36 36) u76 76) u100 100),Z1085,Z1085⟩,⟨Z2142,Z5366,Z2142,Z2142⟩,⟨Z2860,(R (R Z6391 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z484 u26 26),Z3760,(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z484 u26 26)⟩,⟨(R Z1388 u92 92),Z4888,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5612 u36 36) u100 100),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3061 127),(R Z6744 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,Z4030,(R Z7642 u92 92),Z693⟩,⟨Z1541,(R (R Z5045 u76 76) u124 124),Z1541,Z1541⟩,⟨(R u113 Z2526 113),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,Z7132,(R u1 Z92 1)⟩,⟨Z965,(R (R Z4474 u36 36) u100 100),Z965,Z965⟩,⟨Z1977,(R (R Z5212 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6159,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3642,(R Z7291 u82 82),(R u79 Z341 79)⟩,⟨Z1142,Z4768,Z1142,Z1142⟩,⟨Z2162,Z5399,Z2162,Z2162⟩,⟨(R (R Z2911 u88 88) u104 104),Z6571,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3810,(R (R Z7520 u24 24) u88 88),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),(R (R Z4919 u76 76) u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2343 u110 110),Z5662,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3096,(R (R Z6765 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z731 15),(R Z4106 u76 76),(R (R Z7683 u92 92) u110 110),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z5072,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z5853,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z147,Z3501,(R Z7196 u82 82),Z147⟩,⟨Z1006,Z4550,Z1006,Z1006⟩,⟨Z2040,(R (R Z5271 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2783,(R Z6215 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3689,(R Z7378 u104 104),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1260 u26 26),Z4793,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2189,(R Z5452 u124 124),Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R Z6659 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z586,Z3848,(R (R Z7541 u24 24) u88 88),Z586⟩,⟨Z1491,(R Z4954 u76 76),Z1491,Z1491⟩,⟨(R Z2372 u38 38),(R Z5730 u124 124),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3165 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4190,Z7762,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5116,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z5963 u82 82),Z2594,Z2594⟩,⟨(R u63 Z3273 63),(R (R Z6985 u70 70) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7043 u82 82),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R (R Z4274 u36 36) u100 100),(R Z7822 u104 104),(R Z810 u76 76)⟩,⟨(R Z1813 u100 100),(R (R Z5152 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6023,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z211 1),Z3572,(R (R Z7232 u82 82) u92 92),(R u1 Z211 1)⟩,⟨Z1063,Z4698,Z1063,Z1063⟩,⟨Z2122,Z5341,Z2122,Z2122⟩,⟨(R u63 Z2826 63),(R (R Z6371 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3729,(R Z7483 u110 110),(R u65 Z450 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z4861 u36 36) u100 100),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2246,(R Z5501 u124 124),Z2246,Z2246⟩,⟨(R u90 Z3010 90),(R Z6728 u70 70),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z659 79),Z3911,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u79 Z659 79)⟩,⟨Z1529,(R Z5011 u76 76),Z1529,Z1529⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z5774 u36 36) u100 100),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3214,(R Z6893 u70 70),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z935,(R Z4361 u124 124),Z935,Z935⟩,⟨(R u102 Z1906 102),(R Z5188 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2705 49),(R (R Z6113 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3615,(R Z7269 u82 82),(R Z273 u38 38)⟩,⟨Z1095,Z4751,Z1095,Z1095⟩,⟨Z2146,Z5372,Z2146,Z2146⟩,⟨(R Z2881 u24 24),(R (R Z6399 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u90 Z495 90),Z3764,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u90 Z495 90)⟩,⟨Z1393,(R Z4896 u124 124),Z1393,Z1393⟩,⟨Z2300,(R (R Z5616 u36 36) u100 100),Z2300,Z2300⟩,⟨Z3075,(R Z6751 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z697,(R Z4054 u76 76),(R (R Z7660 u92 92) u104 104),Z697⟩,⟨(R u90 Z1545 90),(R (R Z5052 u76 76) u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2530 113),Z5820,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R (R Z6920 u70 70) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7149,(R u65 Z115 65)⟩,⟨Z970,Z4494,Z970,Z970⟩,⟨Z2002,Z5247,Z2002,Z2002⟩,⟨Z2753,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z349,Z3649,(R (R Z7309 u24 24) u88 88),Z349⟩,⟨(R Z1154 u24 24),Z4777,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2170,(R Z5406 u124 124),Z2170,Z2170⟩,⟨(R u49 Z2920 49),Z6591,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3816,(R (R Z7525 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1464,(R Z4930 u76 76),Z1464,Z1464⟩,⟨Z2349,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2349,Z2349⟩,⟨(R u63 Z3126 63),Z6782,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4122,(R (R Z7714 u104 104) u110 110),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),Z5083,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2547 49),(R Z5864 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z162,Z3510,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z162⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4577 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5275 u36 36) u100 100) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2790,(R Z6227 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3696,(R (R Z7401 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R Z4797 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2211,Z5459,Z2211,Z2211⟩,⟨Z2961,(R Z6675 u110 110),Z2961,Z2961⟩⟩,⟨⟨Z590,Z3860,(R (R (R Z7546 u24 24) u88 88) u104 104),Z590⟩,⟨Z1497,(R Z4962 u76 76),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5748 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,(R (R Z6805 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4213 u36 36) u100 100),Z7768,(R u15 Z759 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5127,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2608 49),Z5978,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3294 127),(R Z7010 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R Z7047 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4290,(R (R Z7829 u104 104) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R Z5156 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2672 u36 36),(R Z6043 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3582,(R (R Z7236 u82 82) u92 92),(R u65 Z237 65)⟩,⟨Z1072,Z4718,Z1072,Z1072⟩,⟨Z2134,Z5352,Z2134,Z2134⟩,⟨(R u127 Z2841 127),(R (R Z6379 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z460,Z3742,(R (R Z7495 u24 24) u88 88),Z460⟩,⟨Z1355,(R (R Z4865 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2254,Z5587,Z2254,Z2254⟩,⟨(R u63 Z3019 63),Z6733,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z676,Z3986,(R (R Z7566 u24 24) u88 88),Z676⟩,⟨(R u90 Z1533 90),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2510 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3224 u110 110),(R Z6898 u70 70),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R (R Z7092 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z948,(R (R Z4430 u36 36) u100 100),Z948,Z948⟩,⟨Z1923,Z5196,Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z6130,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3619,(R (R (R Z7274 u82 82) u104 104) u110 110),(R u15 Z308 15)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z4758 u36 36) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2150,(R (R Z5377 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2885 u24 24),Z6527,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u90 Z505 90),Z3771,(R (R Z7512 u24 24) u88 88),(R u90 Z505 90)⟩,⟨Z1402,Z4902,Z1402,Z1402⟩,⟨Z2312,Z5649,Z2312,Z2312⟩,⟨Z3085,(R Z6755 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z720 u110 110),(R Z4070 u76 76),(R (R Z7668 u92 92) u104 104),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5057,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z5827,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3245 63),(R (R Z6942 u70 70) u110 110),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7158,(R u65 Z126 65)⟩,⟨Z978,Z4510,Z978,Z978⟩,⟨Z2022,(R Z5256 u124 124),Z2022,Z2022⟩,⟨Z2768,(R Z6195 u82 82),Z2768,Z2768⟩⟩,⟨⟨Z360,Z3665,(R (R Z7314 u24 24) u88 88),Z360⟩,⟨(R Z1176 u88 88),Z4783,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2177,(R Z5413 u124 124),Z2177,Z2177⟩,⟨(R u49 Z2929 49),Z6611,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z573,Z3827,(R (R Z7529 u24 24) u88 88),Z573⟩,⟨Z1469,(R Z4940 u76 76),Z1469,Z1469⟩,⟨Z2355,(R (R Z5710 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4146,Z7726,(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5087,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),Z5870,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3265 63),(R (R Z6971 u70 70) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z173,Z3527,(R (R (R Z7207 u24 24) u82 82) u88 88),Z173⟩,⟨Z1025,(R (R Z4585 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2095,Z5297,Z2095,Z2095⟩,⟨Z2794,(R Z6322 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z411 1),Z3703,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u1 Z411 1)⟩,⟨Z1277,Z4827,Z1277,Z1277⟩,⟨Z2218,(R (R Z5465 u36 36) u100 100),Z2218,Z2218⟩,⟨Z2977,Z6703,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z622 15),Z3866,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u15 Z622 15)⟩,⟨Z1503,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5762 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,(R Z6852 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z763 15),Z4234,Z7782,(R u15 Z763 15)⟩,⟨(R u102 Z1755 102),Z5135,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2622 113),Z5995,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R Z3316 u124 124),(R (R Z7017 u70 70) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R Z7024 u70 70),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4250,Z7805,(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),Z5144,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z6010,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3542,(R (R (R Z7212 u24 24) u82 82) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1049,Z4634,Z1049,Z1049⟩,⟨Z2110,Z5315,Z2110,Z2110⟩,⟨(R u102 Z2799 102),(R (R Z6358 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R (R Z7430 u92 92) u110 110),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R (R Z4849 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2237,(R (R Z5470 u36 36) u100 100),Z2237,Z2237⟩,⟨(R Z2990 u26 26),(R (R Z6719 u70 70) u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),Z3879,(R (R Z7555 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1514,(R Z4990 u76 76),Z1514,Z1514⟩,⟨Z2465,(R (R Z5767 u36 36) u100 100),Z2465,Z2465⟩,⟨Z3199,(R Z6870 u110 110),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R (R Z7068 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R Z885 u26 26),(R Z4306 u124 124),Z7841,(R Z885 u26 26)⟩,⟨(R Z1894 u38 38),(R Z5176 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2695 u124 124),(R Z6079 u70 70),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z250,Z3594,(R Z7256 u82 82),Z250⟩,⟨Z1082,(R Z4735 u76 76),Z1082,Z1082⟩,⟨Z2139,Z5362,Z2139,Z2139⟩,⟨(R u127 Z2852 127),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z481,Z3756,(R (R (R Z7501 u24 24) u88 88) u92 92),Z481⟩,⟨Z1367,Z4882,Z1367,Z1367⟩,⟨Z2269,Z5607,Z2269,Z2269⟩,⟨(R u63 Z3036 63),Z6740,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z690,Z4018,(R Z7638 u92 92),Z690⟩,⟨(R u90 Z1538 90),(R Z5030 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2518 49),(R (R Z5783 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u110 110),(R (R Z6909 u70 70) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3437,(R (R Z7114 u92 92) u110 110),(R (R Z87 u70 70) u82 82)⟩,⟨Z960,(R Z4462 u124 124),Z960,Z960⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),Z5204,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2732 113),Z6150,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3637,(R (R Z7287 u82 82) u110 110),(R u79 Z334 79)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z4765,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2155,Z5393,Z2155,Z2155⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6555 u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3795,(R (R Z7517 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1413,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1413,Z1413⟩,⟨Z2338,Z5659,Z2338,Z2338⟩,⟨Z3093,(R Z6761 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z727 15),(R Z4090 u76 76),(R Z7677 u92 92),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5066,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z5846,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z139,Z3496,(R (R Z7190 u82 82) u92 92),Z139⟩,⟨Z986,Z4542,Z986,Z986⟩,⟨Z2029,Z5267,Z2029,Z2029⟩,⟨(R Z2779 u38 38),(R Z6209 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z377 u24 24),Z3684,(R (R Z7319 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1235,(R (R Z4789 u36 36) u100 100),Z1235,Z1235⟩,⟨(R Z2185 u110 110),Z5443,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u113 Z2946 113),(R Z6635 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z580,Z3842,(R (R Z7537 u24 24) u88 88),Z580⟩,⟨Z1481,(R Z4948 u76 76),Z1481,Z1481⟩,⟨Z2367,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2367,Z2367⟩,⟨(R u127 Z3162 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4178,Z7758,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5097,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z5958,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z6978 u70 70) u92 92) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z7035 u70 70),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4266,Z7816,(R u79 Z792 79)⟩,⟨Z1808,(R (R Z5149 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2647,(R Z6015 u110 110),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3559,(R (R Z7229 u82 82) u92 92),(R u1 Z200 1)⟩,⟨Z1057,Z4682,Z1057,Z1057⟩,⟨Z2116,Z5323,Z2116,Z2116⟩,⟨(R u63 Z2815 63),(R (R Z6366 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3725,(R Z7469 u104 104),(R u65 Z446 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4857 u124 124),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2242,(R Z5492 u124 124),Z2242,Z2242⟩,⟨(R u90 Z3001 90),(R (R Z6724 u70 70) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z656 79),Z3885,(R (R Z7559 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R Z1525 u26 26),(R (R (R Z5002 u36 36) u76 76) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2479,(R (R Z5771 u36 36) u100 100),Z2479,Z2479⟩,⟨Z3208,(R (R (R Z6887 u24 24) u70 70) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3394,(R (R Z7085 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R Z889 u26 26),(R (R Z4330 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1900 102),(R Z5185 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6095 u70 70),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R Z270 u38 38),Z3602,(R (R Z7265 u82 82) u104 104),(R Z270 u38 38)⟩,⟨Z1086,(R Z4745 u76 76),Z1086,Z1086⟩,⟨Z2143,Z5369,Z2143,Z2143⟩,⟨Z2865,(R (R Z6394 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R Z485 u26 26),Z3761,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R Z485 u26 26)⟩,⟨(R Z1389 u92 92),Z4890,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5613 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3062 127),Z6746,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,Z4034,(R Z7646 u92 92),Z694⟩,⟨Z1542,(R Z5047 u76 76),Z1542,Z1542⟩,⟨(R u113 Z2527 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,Z7134,(R u1 Z101 1)⟩,⟨Z966,Z4482,Z966,Z966⟩,⟨Z1978,Z5235,Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z6163,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3644,(R Z7292 u82 82),(R u79 Z343 79)⟩,⟨(R Z1150 u24 24),Z4772,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2164,(R Z5401 u124 124),Z2164,Z2164⟩,⟨Z2912,(R Z6574 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z551 79),Z3811,(R (R Z7521 u24 24) u88 88),(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),(R Z4920 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2344 u110 110),(R (R Z5664 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3097,Z6768,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4114 u76 76) u124 124),(R (R Z7684 u92 92) u110 110),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R (R Z5078 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),(R Z5855 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z149,Z3503,(R (R Z7198 u82 82) u110 110),Z149⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4558 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2050,(R (R Z5272 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u102 Z2787 102),(R (R Z6218 u82 82) u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3690,(R (R Z7398 u24 24) u88 88),(R (R Z401 u70 70) u104 104)⟩,⟨(R u90 Z1262 90),Z4794,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2191,(R (R Z5454 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z6663,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z587,Z3849,(R (R (R Z7542 u24 24) u88 88) u110 110),Z587⟩,⟨Z1494,(R Z4955 u76 76),Z1494,Z1494⟩,⟨(R Z2373 u38 38),Z5737,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3166 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4206,(R Z7765 u110 110),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z5970,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3274 63),(R Z6987 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z7044 u82 82),(R u65 Z21 65)⟩,⟨Z811,(R (R Z4275 u36 36) u100 100),(R (R Z7823 u104 104) u110 110),Z811⟩,⟨(R Z1814 u100 100),(R (R Z5153 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,Z6026,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z212 1),Z3575,(R (R Z7233 u82 82) u92 92),(R u1 Z212 1)⟩,⟨Z1064,(R Z4702 u124 124),Z1064,Z1064⟩,⟨Z2125,(R (R Z5342 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u127 Z2834 127),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z4862 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2248,Z5503,Z2248,Z2248⟩,⟨(R u90 Z3011 90),(R Z6729 u70 70),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z3974 u76 76),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u79 Z660 79)⟩,⟨Z1530,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1530,Z1530⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z5775 u36 36) u100 100),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3216,(R (R Z6894 u70 70) u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R (R Z7089 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z940,(R Z4363 u124 124),Z940,Z940⟩,⟨(R u102 Z1907 102),Z5189,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2706 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3616,(R Z7271 u82 82),Z300⟩,⟨Z1096,Z4752,Z1096,Z1096⟩,⟨Z2147,(R (R Z5374 u36 36) u100 100),Z2147,Z2147⟩,⟨(R Z2882 u24 24),Z6439,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u90 Z502 90),Z3765,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u90 Z502 90)⟩,⟨Z1399,Z4897,Z1399,Z1399⟩,⟨Z2301,(R Z5630 u124 124),Z2301,Z2301⟩,⟨Z3079,(R (R Z6752 u82 82) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z703,(R Z4056 u76 76),(R Z7661 u92 92),Z703⟩,⟨Z1546,(R Z5053 u76 76),Z1546,Z1546⟩,⟨(R u113 Z2531 113),Z5823,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R Z7153 u104 104),(R u65 Z116 65)⟩,⟨Z972,Z4498,Z972,Z972⟩,⟨Z2003,(R (R Z5248 u36 36) u100 100),Z2003,Z2003⟩,⟨Z2755,(R Z6182 u82 82),Z2755,Z2755⟩⟩,⟨⟨Z353,Z3651,(R (R Z7310 u24 24) u88 88),Z353⟩,⟨Z1167,Z4779,Z1167,Z1167⟩,⟨Z2171,Z5408,Z2171,Z2171⟩,⟨(R u49 Z2921 49),Z6595,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z567,Z3817,(R (R Z7526 u24 24) u88 88),Z567⟩,⟨Z1465,(R Z4933 u76 76),Z1465,Z1465⟩,⟨Z2351,(R (R Z5671 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6785,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4126,(R Z7723 u110 110),(R u15 Z739 15)⟩,⟨Z1648,Z5084,Z1648,Z1648⟩,⟨(R u49 Z2548 49),Z5865,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3517,(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z164 u36 36)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4578 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5276 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z3697,(R (R Z7403 u24 24) u88 88),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z4798,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2212,Z5461,Z2212,Z2212⟩,⟨Z2965,Z6679,Z2965,Z2965⟩⟩,⟨⟨Z591,Z3861,(R (R (R Z7547 u24 24) u88 88) u104 104),Z591⟩,⟨Z1499,(R Z4963 u76 76),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5750 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3185,(R Z6818 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4214 u36 36) u100 100),Z7770,(R u15 Z760 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5128 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),(R Z5982 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3298 127),(R (R Z7012 u70 70) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z7049 u82 82) u110 110),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4294,(R Z7833 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z5168,Z1885,Z1885⟩,⟨(R Z2673 u36 36),(R (R (R Z6046 u24 24) u70 70) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3585,(R Z7243 u82 82),(R u65 Z238 65)⟩,⟨Z1074,(R Z4722 u124 124),Z1074,Z1074⟩,⟨Z2135,(R (R Z5353 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u127 Z2846 127),(R (R Z6381 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z463,Z3745,(R (R Z7496 u24 24) u88 88),Z463⟩,⟨Z1356,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1356,Z1356⟩,⟨Z2255,(R Z5596 u124 124),Z2255,Z2255⟩,⟨(R u63 Z3024 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z680,Z3998,(R Z7613 u104 104),Z680⟩,⟨Z1534,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1534,Z1534⟩,⟨(R u49 Z2511 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3225,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R (R Z7093 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z949,Z4438,Z949,Z949⟩,⟨(R u102 Z1956 102),Z5197,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2718 49),Z6131,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3620,(R (R Z7276 u82 82) u104 104),(R u15 Z309 15)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4760,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2151,(R (R Z5378 u36 36) u100 100),Z2151,Z2151⟩,⟨Z2886,Z6535,Z2886,Z2886⟩⟩,⟨⟨(R Z507 u76 76),Z3773,(R (R Z7513 u24 24) u88 88),(R Z507 u76 76)⟩,⟨Z1403,(R Z4903 u124 124),Z1403,Z1403⟩,⟨Z2314,(R Z5650 u124 124),Z2314,Z2314⟩,⟨Z3086,(R Z6756 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4074 u76 76),(R (R (R Z7669 u92 92) u104 104) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5060,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z5828,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),(R Z6944 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7160,(R u65 Z127 65)⟩,⟨Z979,(R (R Z4514 u36 36) u100 100),Z979,Z979⟩,⟨(R Z2024 u104 104),Z5257,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2774 u38 38),(R Z6198 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z366,Z3666,(R (R Z7315 u24 24) u88 88),Z366⟩,⟨(R Z1177 u88 88),Z4784,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2178,Z5414,Z2178,Z2178⟩,⟨(R u49 Z2930 49),(R Z6615 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z574,Z3829,(R (R Z7530 u24 24) u88 88),Z574⟩,⟨Z1470,(R Z4941 u76 76),Z1470,Z1470⟩,⟨Z2358,(R (R Z5711 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4150 u36 36) u100 100),Z7731,(R u79 Z744 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5089,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2568 113),(R Z5871 u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),(R (R Z6972 u70 70) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z179,Z3531,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z179⟩,⟨Z1027,(R (R Z4586 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2099,(R Z5308 u124 124),Z2099,Z2099⟩,⟨(R u102 Z2795 102),(R Z6335 u110 110),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3704,(R (R Z7408 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1280,(R (R Z4828 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2223,(R (R Z5466 u36 36) u100 100),Z2223,Z2223⟩,⟨Z2979,(R Z6713 u70 70),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z630 15),Z3868,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u15 Z630 15)⟩,⟨Z1504,(R Z4983 u76 76),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5763 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,Z6857,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z764 15),Z4238,(R Z7787 u110 110),(R u15 Z764 15)⟩,⟨(R u102 Z1756 102),Z5137,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2623 113),Z5998,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,(R (R (R Z7018 u70 70) u104 104) u110 110),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7026 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4253,Z7807,(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),Z5145,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z6011,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3543,(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1051,Z4638,Z1051,Z1051⟩,⟨Z2112,Z5316,Z2112,Z2112⟩,⟨Z2801,(R (R Z6359 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z437 65),Z3721,(R Z7431 u92 92),(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),Z4852,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2238,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2238,Z2238⟩,⟨(R Z2991 u26 26),(R Z6720 u70 70),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),Z3880,(R (R Z7556 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1515,(R Z4991 u76 76),Z1515,Z1515⟩,⟨Z2476,(R (R Z5768 u36 36) u100 100),Z2476,Z2476⟩,⟨Z3200,Z6872,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R (R Z7082 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z886 u26 26),(R Z4308 u124 124),(R Z7845 u110 110),(R Z886 u26 26)⟩,⟨(R Z1896 u38 38),Z5177,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2696 u100 100),(R Z6083 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z258,Z3595,(R Z7257 u82 82),Z258⟩,⟨Z1083,(R Z4738 u76 76),Z1083,Z1083⟩,⟨Z2140,(R (R Z5363 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2855,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R Z482 u26 26),Z3758,(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z482 u26 26)⟩,⟨Z1381,Z4885,Z1381,Z1381⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5609 u36 36) u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u127 Z3056 127),(R Z6741 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,Z4022,(R (R Z7639 u92 92) u110 110),Z691⟩,⟨(R u90 Z1539 90),(R Z5042 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2524 49),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3445,(R Z7121 u104 104),Z88⟩,⟨Z961,Z4466,Z961,Z961⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5206 u124 124),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2733 113),Z6151,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3639,(R (R Z7289 u82 82) u110 110),(R u79 Z335 79)⟩,⟨Z1129,(R Z4766 u124 124),Z1129,Z1129⟩,⟨Z2156,Z5394,Z2156,Z2156⟩,⟨(R (R Z2909 u88 88) u104 104),Z6559,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3799,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u15 Z519 15)⟩,⟨Z1414,(R Z4916 u76 76),Z1414,Z1414⟩,⟨Z2340,Z5660,Z2340,Z2340⟩,⟨Z3094,(R Z6762 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z728 15),(R Z4098 u76 76),(R Z7679 u92 92),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5069,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z5847,Z2541,Z2541⟩,⟨(R u127 Z3253 127),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z141,Z3498,(R Z7191 u82 82),Z141⟩,⟨Z990,(R Z4546 u124 124),Z990,Z990⟩,⟨Z2038,(R (R Z5269 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2781,(R Z6210 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z378 u24 24),Z3686,(R (R Z7336 u92 92) u104 104),(R Z378 u24 24)⟩,⟨(R Z1257 u26 26),Z4791,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2187 u110 110),(R (R Z5444 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u113 Z2947 113),(R (R Z6638 u104 104) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z581,Z3843,(R (R Z7538 u24 24) u88 88),Z581⟩,⟨Z1482,(R (R Z4950 u76 76) u124 124),Z1482,Z1482⟩,⟨(R Z2369 u38 38),(R (R Z5716 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3163 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4182 u124 124),(R Z7759 u110 110),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5099,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z5959,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),(R (R Z6979 u70 70) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R Z7038 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z4270,(R Z7818 u104 104),(R u79 Z793 79)⟩,⟨Z1809,(R (R Z5150 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2652,Z6019,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z201 1),Z3560,(R (R Z7230 u82 82) u92 92),(R u1 Z201 1)⟩,⟨Z1058,(R Z4686 u124 124),Z1058,Z1058⟩,⟨Z2119,(R Z5325 u124 124),Z2119,Z2119⟩,⟨(R u63 Z2820 63),(R (R Z6367 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3726,(R (R Z7470 u104 104) u110 110),(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4858,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2243,Z5495,Z2243,Z2243⟩,⟨Z3008,(R Z6725 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z657 79),Z3886,(R (R Z7560 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R u90 Z1527 90),(R Z5007 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2499,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2499,Z2499⟩,⟨Z3210,(R (R Z6889 u70 70) u92 92),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R (R Z7086 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z917,Z4357,Z917,Z917⟩,⟨(R u102 Z1901 102),Z5186,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2700,(R Z6102 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R Z271 u38 38),Z3613,(R Z7266 u82 82),(R Z271 u38 38)⟩,⟨Z1093,(R Z4747 u76 76),Z1093,Z1093⟩,⟨Z2144,Z5370,Z2144,Z2144⟩,⟨Z2870,(R (R Z6395 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z491 90),Z3762,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u90 Z491 90)⟩,⟨(R Z1390 u92 92),(R Z4892 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5614 u36 36) u100 100),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3063 127),(R Z6748 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,Z4038,(R Z7647 u92 92),Z695⟩,⟨(R u90 Z1543 90),(R Z5050 u76 76),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2528 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7137,(R u1 Z103 1)⟩,⟨Z967,Z4486,Z967,Z967⟩,⟨Z1984,(R (R Z5237 u36 36) u100 100),Z1984,Z1984⟩,⟨(R u113 Z2744 113),Z6166,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3645,(R (R Z7293 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1151 u24 24),Z4773,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2165,Z5402,Z2165,Z2165⟩,⟨(R u49 Z2914 49),Z6579,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3813,(R (R Z7522 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1447,(R Z4921 u76 76),Z1447,Z1447⟩,⟨(R Z2345 u110 110),(R (R Z5668 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3124,(R (R Z6779 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4116 u76 76) u124 124),(R Z7685 u92 92),(R u15 Z734 15)⟩,⟨Z1629,Z5080,Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z5856,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z152,Z3505,(R Z7200 u82 82),Z152⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z4570 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5273 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2788,(R (R Z6219 u82 82) u110 110),Z2788,Z2788⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3691,(R (R (R Z7399 u24 24) u88 88) u92 92),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z4795,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2197,Z5457,Z2197,Z2197⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z588,Z3854,(R (R Z7544 u24 24) u88 88),Z588⟩,⟨Z1495,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1495,Z1495⟩,⟨(R Z2374 u38 38),Z5738,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3175,(R (R Z6803 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z757 79),Z4210,Z7766,(R u79 Z757 79)⟩,⟨Z1712,Z5123,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R (R Z6988 u70 70) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R Z7045 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4276 u36 36) u100 100),(R Z7824 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z5154 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2670 u36 36),(R Z6031 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,(R (R (R Z7234 u82 82) u92 92) u110 110),(R u1 Z213 1)⟩,⟨Z1070,Z4706,Z1070,Z1070⟩,⟨Z2130,Z5348,Z2130,Z2130⟩,⟨(R u127 Z2837 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z455,Z3735,(R (R Z7490 u24 24) u88 88),Z455⟩,⟨Z1343,(R (R Z4863 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2249,(R Z5504 u124 124),Z2249,Z2249⟩,⟨(R Z3012 u124 124),(R Z6730 u70 70),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z669,Z3978,(R (R Z7564 u24 24) u88 88),Z669⟩,⟨(R u90 Z1531 90),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2505 u104 104),(R (R Z5776 u36 36) u100 100),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3218,(R Z6895 u70 70),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R (R Z7090 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z941,Z4422,Z941,Z941⟩,⟨Z1911,(R Z5192 u124 124),Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3617,(R (R Z7272 u82 82) u104 104),(R u15 Z302 15)⟩,⟨(R Z1100 u24 24),Z4753,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2148,(R (R Z5375 u36 36) u100 100),Z2148,Z2148⟩,⟨(R Z2883 u24 24),Z6443,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z503,Z3767,(R (R (R Z7510 u24 24) u88 88) u92 92),Z503⟩,⟨Z1400,(R Z4899 u124 124),Z1400,Z1400⟩,⟨Z2303,Z5643,Z2303,Z2303⟩,⟨Z3080,(R Z6753 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R Z718 u70 70),(R Z4058 u76 76),(R (R Z7663 u92 92) u110 110),(R Z718 u70 70)⟩,⟨Z1550,(R (R Z5054 u76 76) u124 124),Z1550,Z1550⟩,⟨(R u113 Z2532 113),Z5825,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3242 63),(R Z6935 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R (R Z7154 u104 104) u110 110),(R u65 Z117 65)⟩,⟨Z973,Z4502,Z973,Z973⟩,⟨Z2015,Z5251,Z2015,Z2015⟩,⟨Z2762,(R (R Z6186 u82 82) u92 92),Z2762,Z2762⟩⟩,⟨⟨Z354,Z3661,(R (R Z7311 u24 24) u88 88),Z354⟩,⟨Z1168,Z4780,Z1168,Z1168⟩,⟨Z2172,Z5411,Z2172,Z2172⟩,⟨(R u49 Z2926 49),(R Z6602 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z568,Z3823,(R (R (R Z7527 u24 24) u88 88) u110 110),Z568⟩,⟨Z1467,(R Z4937 u76 76),Z1467,Z1467⟩,⟨Z2352,Z5693,Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6787,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4138,Z7724,(R u15 Z741 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5085,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),(R Z5868 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3521,(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z165 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4579 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2083,Z5294,Z2083,Z2083⟩,⟨Z2792,(R (R Z6294 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z406,Z3699,(R (R (R Z7404 u24 24) u88 88) u104 104),Z406⟩,⟨(R u90 Z1271 90),(R (R Z4803 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2214,(R Z5462 u124 124),Z2214,Z2214⟩,⟨Z2966,Z6683,Z2966,Z2966⟩⟩,⟨⟨Z618,Z3863,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z618⟩,⟨Z1500,(R (R Z4964 u76 76) u124 124),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5752 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3186,(R (R Z6825 u92 92) u110 110),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4215 u36 36) u100 100),Z7771,(R u15 Z761 15)⟩,⟨(R Z1736 u36 36),Z5130,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z5990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),(R Z7015 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R Z7050 u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4298,Z7836,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z5169,Z1886,Z1886⟩,⟨Z2680,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R (R Z7244 u82 82) u110 110),(R u65 Z239 65)⟩,⟨Z1075,Z4726,Z1075,Z1075⟩,⟨Z2136,Z5355,Z2136,Z2136⟩,⟨(R u127 Z2847 127),(R (R Z6382 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z466,Z3746,(R (R (R Z7497 u24 24) u88 88) u110 110),Z466⟩,⟨Z1361,(R (R Z4867 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2258,(R (R Z5598 u36 36) u100 100),Z2258,Z2258⟩,⟨(R u63 Z3025 63),Z6737,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z682,Z4002,(R Z7633 u92 92),Z682⟩,⟨Z1535,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1535,Z1535⟩,⟨(R u49 Z2512 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3226 u110 110),(R (R Z6904 u70 70) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,(R (R Z7094 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z950,Z4446,Z950,Z950⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z5198 u36 36) u100 100),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u49 Z2719 49),Z6139,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3632,(R (R Z7279 u82 82) u110 110),(R u15 Z320 15)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z4761,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2152,(R (R Z5379 u36 36) u100 100),Z2152,Z2152⟩,⟨Z2896,Z6539,Z2896,Z2896⟩⟩,⟨⟨Z512,Z3774,(R (R Z7514 u24 24) u88 88),Z512⟩,⟨Z1404,(R Z4906 u76 76),Z1404,Z1404⟩,⟨Z2318,(R Z5652 u124 124),Z2318,Z2318⟩,⟨Z3087,(R (R Z6757 u82 82) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4078 u76 76),(R (R Z7670 u92 92) u104 104),(R (R Z722 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5061,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z5834,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3248 127),(R Z6945 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R Z7167 u110 110),(R u65 Z128 65)⟩,⟨Z980,Z4522,Z980,Z980⟩,⟨(R Z2025 u104 104),(R (R Z5258 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2776 u38 38),(R Z6199 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z368,Z3668,(R (R (R Z7316 u24 24) u88 88) u110 110),Z368⟩,⟨(R Z1179 u88 88),Z4786,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2182,(R Z5417 u124 124),Z2182,Z2182⟩,⟨(R u49 Z2932 49),Z6619,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z576,Z3830,(R (R (R Z7532 u24 24) u88 88) u104 104),Z576⟩,⟨Z1471,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1471,Z1471⟩,⟨Z2360,(R (R Z5712 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u127 Z3152 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4158,(R Z7749 u104 104),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z5872 u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6975 u70 70) u92 92) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3536,(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z1038,(R (R Z4587 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2104,Z5309,Z2104,Z2104⟩,⟨(R u102 Z2796 102),Z6339,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3708,(R (R Z7409 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1287,(R Z4836 u124 124),Z1287,Z1287⟩,⟨Z2224,(R (R Z5467 u36 36) u100 100),Z2224,Z2224⟩,⟨(R Z2987 u26 26),(R (R Z6714 u70 70) u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z631 15),Z3873,(R (R Z7552 u24 24) u88 88),(R u15 Z631 15)⟩,⟨Z1508,(R Z4986 u76 76),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5764 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,(R Z6859 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z765 15),Z4242,(R Z7798 u104 104),(R u15 Z765 15)⟩,⟨(R u102 Z1757 102),(R (R Z5138 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2624 113),Z5999,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,(R (R Z7020 u70 70) u104 104),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R (R Z7031 u70 70) u110 110),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z4255,(R Z7812 u110 110),(R u79 Z787 79)⟩,⟨(R Z1788 u36 36),(R Z5146 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6013 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3553,(R (R (R Z7214 u24 24) u82 82) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1052,Z4646,Z1052,Z1052⟩,⟨Z2113,(R (R Z5317 u36 36) u100 100),Z2113,Z2113⟩,⟨Z2806,(R (R Z6362 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),Z3722,Z7439,(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4854,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2240,(R (R Z5472 u36 36) u100 100),Z2240,Z2240⟩,⟨Z2997,(R Z6722 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z647 79),Z3881,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u79 Z647 79)⟩,⟨Z1516,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1516,Z1516⟩,⟨Z2477,(R (R Z5769 u36 36) u100 100),Z2477,Z2477⟩,⟨Z3201,(R Z6879 u110 110),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R (R (R Z7083 u24 24) u88 88) u92 92),Z35⟩,⟨Z887,Z4310,(R Z7850 u110 110),Z887⟩,⟨Z1897,Z5178,Z1897,Z1897⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6087 u70 70) u110 110),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z261,Z3596,(R Z7259 u82 82),Z261⟩,⟨Z1084,(R Z4740 u76 76),Z1084,Z1084⟩,⟨Z2141,Z5365,Z2141,Z2141⟩,⟨Z2859,(R (R Z6390 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z483 u26 26),Z3759,(R (R (R Z7503 u24 24) u88 88) u92 92),(R Z483 u26 26)⟩,⟨Z1382,Z4886,Z1382,Z1382⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5610 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3057 127),Z6742,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z692,Z4026,(R Z7640 u92 92),Z692⟩,⟨Z1540,(R Z5043 u76 76),Z1540,Z1540⟩,⟨(R u113 Z2525 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R (R Z6911 u70 70) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z7131,(R u1 Z91 1)⟩,⟨Z964,Z4470,Z964,Z964⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),Z5207,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2738 113),(R Z6155 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3641,(R Z7290 u82 82),(R u79 Z340 79)⟩,⟨Z1141,Z4767,Z1141,Z1141⟩,⟨Z2159,Z5398,Z2159,Z2159⟩,⟨(R (R Z2910 u88 88) u104 104),Z6563,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3800,(R (R Z7519 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R Z1415 u26 26),(R Z4917 u76 76),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2342 u110 110),(R Z5661 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3095,(R Z6763 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z730 15),(R Z4100 u76 76),(R Z7680 u92 92),(R u15 Z730 15)⟩,⟨Z1606,(R Z5071 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z5849,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z146,Z3500,(R (R Z7195 u82 82) u104 104),Z146⟩,⟨(R Z995 u24 24),(R Z4548 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2039,(R (R Z5270 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u102 Z2782 102),(R Z6211 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z379 u24 24),Z3688,Z7348,(R Z379 u24 24)⟩,⟨(R Z1259 u26 26),Z4792,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2188 u110 110),Z5451,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u113 Z2952 113),Z6655,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z585,Z3847,(R (R (R Z7539 u24 24) u88 88) u104 104),Z585⟩,⟨Z1490,(R Z4953 u76 76),Z1490,Z1490⟩,⟨(R Z2370 u38 38),Z5726,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3164 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4186,Z7760,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5100 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),(R Z5962 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3272 63),(R (R Z6981 u70 70) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R (R Z4273 u36 36) u100 100),(R (R Z7819 u104 104) u110 110),(R u79 Z794 79)⟩,⟨(R Z1812 u100 100),(R (R Z5151 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2658,Z6022,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z207 1),Z3561,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u1 Z207 1)⟩,⟨Z1059,Z4694,Z1059,Z1059⟩,⟨Z2121,Z5326,Z2121,Z2121⟩,⟨(R u63 Z2824 63),(R (R Z6370 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3727,(R Z7472 u104 104),(R u65 Z449 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z4860 u36 36) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2245,(R Z5497 u124 124),Z2245,Z2245⟩,⟨(R u90 Z3009 90),(R (R Z6727 u70 70) u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z658 79),Z3907,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u79 Z658 79)⟩,⟨Z1528,(R Z5008 u76 76),Z1528,Z1528⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z5773 u36 36) u100 100),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3212,(R Z6891 u70 70),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,(R (R Z7087 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z922,Z4359,Z922,Z922⟩,⟨(R u102 Z1905 102),Z5187,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2701 49),(R Z6103 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3614,(R (R Z7268 u82 82) u110 110),(R Z272 u38 38)⟩,⟨Z1094,(R (R Z4749 u76 76) u124 124),Z1094,Z1094⟩,⟨Z2145,(R Z5371 u124 124),Z2145,Z2145⟩,⟨Z2871,(R (R Z6398 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z492,Z3763,(R (R (R Z7507 u24 24) u88 88) u92 92),Z492⟩,⟨(R Z1392 u92 92),Z4894,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2295,Z2295⟩,⟨Z3073,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z696,Z4046,(R Z7651 u92 92),Z696⟩,⟨(R u90 Z1544 90),(R Z5051 u76 76),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2529 113),Z5819,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7142,(R u1 Z104 1)⟩,⟨Z969,Z4490,Z969,Z969⟩,⟨Z2001,Z5243,Z2001,Z2001⟩,⟨(R u113 Z2745 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3647,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u79 Z346 79)⟩,⟨(R Z1153 u24 24),(R (R Z4774 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2166,Z5404,Z2166,Z2166⟩,⟨(R u49 Z2917 49),(R Z6587 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3814,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1452,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1452,Z1452⟩,⟨Z2347,(R (R Z5669 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u63 Z3125 63),Z6780,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4118 u76 76),(R Z7713 u104 104),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),Z5081,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),(R Z5858 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z158,Z3506,(R (R (R Z7202 u24 24) u82 82) u88 88),Z158⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4574 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5274 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2789 102),(R Z6223 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3692,(R (R Z7400 u24 24) u88 88),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z4796,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2198,Z5458,Z2198,Z2198⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z589,Z3858,(R (R Z7545 u24 24) u88 88),Z589⟩,⟨Z1496,(R Z4959 u76 76),Z1496,Z1496⟩,⟨Z2401,Z5747,Z2401,Z2401⟩,⟨Z3177,(R (R Z6804 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z758,Z4212,Z7767,Z758⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5125 u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),(R Z6998 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z7046 u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4282,(R (R Z7827 u104 104) u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1817,Z1817⟩,⟨(R Z2671 u36 36),(R Z6042 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,(R (R Z7235 u82 82) u92 92),(R u65 Z232 65)⟩,⟨Z1071,(R Z4714 u124 124),Z1071,Z1071⟩,⟨Z2133,(R Z5350 u124 124),Z2133,Z2133⟩,⟨(R u127 Z2840 127),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z459,Z3739,(R (R (R Z7494 u24 24) u88 88) u104 104),Z459⟩,⟨Z1345,(R (R Z4864 u36 36) u100 100),Z1345,Z1345⟩,⟨Z2252,(R Z5506 u124 124),Z2252,Z2252⟩,⟨Z3018,(R Z6731 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z671,Z3982,(R (R Z7565 u24 24) u88 88),Z671⟩,⟨(R u90 Z1532 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2509 49),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,(R (R Z6897 u70 70) u110 110),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,(R (R (R Z7091 u24 24) u88 88) u110 110),(R u1 Z43 1)⟩,⟨Z943,Z4426,Z943,Z943⟩,⟨Z1913,Z5195,Z1913,Z1913⟩,⟨(R u49 Z2712 49),(R Z6122 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3618,(R (R Z7273 u82 82) u104 104),(R u15 Z305 15)⟩,⟨Z1111,Z4757,Z1111,Z1111⟩,⟨Z2149,(R (R Z5376 u36 36) u100 100),Z2149,Z2149⟩,⟨(R Z2884 u24 24),Z6523,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u90 Z504 90),Z3769,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u90 Z504 90)⟩,⟨Z1401,Z4900,Z1401,Z1401⟩,⟨Z2304,(R Z5648 u124 124),Z2304,Z2304⟩,⟨Z3084,(R Z6754 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4060 u76 76),(R (R Z7667 u92 92) u104 104),(R (R Z719 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5056 u76 76) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5826 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),(R (R Z6939 u70 70) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R Z7155 u104 104),(R u65 Z118 65)⟩,⟨Z974,(R Z4506 u124 124),Z974,Z974⟩,⟨Z2016,Z5254,Z2016,Z2016⟩,⟨Z2764,(R Z6194 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z357,Z3663,(R (R (R Z7313 u24 24) u88 88) u104 104),Z357⟩,⟨Z1171,(R Z4782 u124 124),Z1171,Z1171⟩,⟨Z2176,Z5412,Z2176,Z2176⟩,⟨(R u49 Z2927 49),Z6607,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z569,Z3826,(R (R Z7528 u24 24) u88 88),Z569⟩,⟨Z1468,(R Z4939 u76 76),Z1468,Z1468⟩,⟨Z2354,(R (R Z5709 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u63 Z3136 63),(R Z6789 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4142,Z7725,(R u79 Z742 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5086 u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2550 49),(R Z5869 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3264,(R (R (R Z6958 u24 24) u70 70) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3524,(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z167 u36 36)⟩,⟨Z1023,(R (R (R Z4582 u36 36) u100 100) u124 124),Z1023,Z1023⟩,⟨Z2084,Z5295,Z2084,Z2084⟩,⟨(R u102 Z2793 102),Z6314,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3701,(R (R Z7406 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1274,Z4809,Z1274,Z1274⟩,⟨Z2217,Z5463,Z2217,Z2217⟩,⟨Z2976,(R Z6691 u110 110),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z621 15),Z3864,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1502,(R Z4979 u76 76),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5761 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3189,(R Z6835 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z762 15),Z4230,(R Z7777 u104 104),(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),Z5134,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2621 113),Z5991,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),(R (R Z7016 u70 70) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z7052 u82 82),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4300,(R Z7837 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5173,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2686,(R Z6059 u70 70),Z2686,Z2686⟩⟩,⟨⟨(R Z244 u70 70),Z3591,(R Z7254 u82 82),(R Z244 u70 70)⟩,⟨Z1076,(R Z4733 u76 76),Z1076,Z1076⟩,⟨Z2137,Z5359,Z2137,Z2137⟩,⟨(R u127 Z2849 127),(R (R Z6383 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z470,Z3747,(R (R Z7499 u24 24) u88 88),Z470⟩,⟨Z1364,Z4876,Z1364,Z1364⟩,⟨Z2261,Z5603,Z2261,Z2261⟩,⟨(R u63 Z3030 63),Z6738,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z688,Z4006,(R Z7635 u92 92),Z688⟩,⟨Z1536,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3227 u110 110),(R (R (R Z6905 u70 70) u82 82) u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3432,(R Z7107 u92 92),(R u65 Z65 65)⟩,⟨Z951,Z4450,Z951,Z951⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),Z5201,(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2727 113),(R Z6142 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3633,(R Z7280 u82 82),(R u79 Z328 79)⟩,⟨(R (R Z1126 u70 70) u88 88),Z4763,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2153,(R (R (R Z5380 u36 36) u100 100) u124 124),Z2153,Z2153⟩,⟨(R Z2906 u104 104),Z6547,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3793,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u15 Z513 15)⟩,⟨Z1411,(R Z4908 u76 76),Z1411,Z1411⟩,⟨Z2319,(R (R Z5653 u36 36) u100 100),Z2319,Z2319⟩,⟨Z3091,(R Z6758 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4080 u76 76),(R (R Z7671 u92 92) u104 104),(R (R Z723 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5062,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z5836,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z984,Z4534,Z984,Z984⟩,⟨(R Z2027 u104 104),Z5261,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2777 u38 38),(R Z6203 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3670,(R (R Z7317 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R Z1180 u88 88),Z4787,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2183 u110 110),Z5432,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2940 113),Z6623,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z577,Z3831,(R (R Z7534 u24 24) u88 88),Z577⟩,⟨Z1478,(R Z4945 u76 76),Z1478,Z1478⟩,⟨Z2361,(R (R Z5713 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3153 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4170,Z7754,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5092 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z5899 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3268 63),(R (R Z6976 u70 70) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3538,(R (R (R Z7210 u24 24) u82 82) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,Z4626,Z1046,Z1046⟩,⟨Z2107,(R Z5310 u124 124),Z2107,Z2107⟩,⟨Z2797,Z6343,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z424 1),Z3710,(R (R Z7410 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1320 90),(R (R Z4839 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2235,(R (R Z5468 u36 36) u100 100),Z2235,Z2235⟩,⟨(R Z2988 u26 26),(R Z6716 u70 70),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),Z3874,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u15 Z634 15)⟩,⟨Z1509,(R Z4987 u76 76),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5765 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,(R Z6864 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z766 15),(R Z4246 u124 124),(R (R Z7799 u104 104) u110 110),(R u15 Z766 15)⟩,⟨(R Z1762 u100 100),Z5140,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6002 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,(R (R Z7021 u70 70) u104 104),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37501 ok37501)
