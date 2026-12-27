import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 1098976173398310960) (lf 57349)) (node (lf 88859811120685952419553314) (lf 1117012565295038554) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369674949) (lf 8855220876281263800364) (lf 15369674949) (lf 15369674949)) (node (lf 136904835899561) (lf 846753701934104588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3227973) (lf 7748461271151486107698) (lf 13624254603)) (node (lf 33538124898341) (lf 116557896908816) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 131955757547606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 9002839851673342902292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3252619) (lf 9003074058645175894072) (lf 5570453523)) (node (lf 11289920815357025861650) (lf 1135001672419213336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 972894631594852500) (lf 81370236452884) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577880247) (lf 111055640854564) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 981891931620196380) (lf 1098987168514932806) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 8855274910680699322396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17181638816) (lf 127550328922204) (lf 17181638816) (lf 17181638816)) (node (lf 114852675792889672121417788) (lf 828753594659766310) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597575) (lf 3440925) (lf 945859281344233520) (lf 1597575)) (node (lf 26940786663461) (lf 1080943082922508304) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973270597) (lf 9150449846254446313516) (lf 5973270597) (lf 5973270597)) (node (lf 15906726091) (lf 945832893736435724) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940491) (lf 3440975) (lf 1098976173398655026) (lf 9731940491)) (node (lf 90673421238059478307651596) (lf 7896071233846752313360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102158438020456222141603906) (lf 7822347331036307374138) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 9002893894868871446548) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 972880879511273532) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 16643981336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108004270019068102) (lf 93464864358442) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643749955257345633878072) (lf 945857082320945188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 846763051944411276) (lf 13087801408) (lf 1044953867785797712) (lf 846763051944411276)) (node (lf 11658900736126696767532) (lf 9298239962830412316700) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1990891) (lf 765688905285795852) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 7969885243834116915238) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 972886377069330480) (lf 4630683653)) (node (lf 7046832169) (lf 6346436645261274316816) (lf 7046832169) (lf 7046832169)) (node (lf 729169) (lf 7822284274044454305838) (lf 729169) (lf 729169)) (node (lf 13429788193594314358828) (lf 1062930883167944724) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3154255887) (lf 3211609) (lf 882806688208945208) (lf 3154255887)) (node (lf 131403384971407) (lf 9150548910053085855760) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 9150666030031676768320) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007157) (lf 972858889547218964) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 954870333050617872) (lf 9002902928456405270596) (lf 5838921751)) (node (lf 35737953558569) (lf 963883575726948376) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900403601495457816) (lf 1062954528037240892) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136904835801273) (lf 891820483057057828) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237135) (lf 963870386754863158) (lf 1098997064119582808) (lf 1237135)) (node (lf 1135012671898615964) (lf 100066832859176) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 6778560549) (lf 6789167508031340363788) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 1062942977795948586) (lf 1958079) (lf 1958079)))) (node (node (node (lf 891803995751956615) (lf 3277113) (lf 115454895603760) (lf 891803995751956615)) (node (lf 129204361732267) (lf 8855211853688846254096) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 136351925076026) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 972858889278455828) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 3244397) (lf 1062950674377605176) (lf 3288473613)) (node (lf 35737416605737) (lf 11274616856) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327672045637) (lf 9298239990318203011150) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 93461709930532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107389979) (lf 113262784528408) (lf 1044942872669552708) (lf 6107389979)) (node (lf 136902151184553) (lf 7895963154052764991516) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605909) (lf 1044946171204460618) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 6174670884) (lf 16846315739) (lf 16846315739))) (node (node (lf 1335331) (lf 954876383787122766) (lf 1335331) (lf 1335331)) (node (lf 141300197728441) (lf 8855301938875533361192) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 1062926485121531916) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 8707755008982864412714) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 90119) (lf 3490065) (lf 909828284765110320) (lf 90119)) (node (lf 96218610196615) (lf 1135043458626453624) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 102266124582956) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 8560172032700990390284) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624500363) (lf 3162439) (lf 9002857882564526833714) (lf 13624500363)) (node (lf 59927477723179) (lf 136349106503696) (lf 59927477723179) (lf 59927477723179)) (node (lf 130855776895174) (lf 138554572243056) (lf 130855776895174) (lf 130855776895174)) (node (lf 62129454063665) (lf 846758099175309332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 3473785) (lf 882808887232200764) (lf 14161191059)) (node (lf 133603213598867) (lf 864786790262095896) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098997070629994644) (lf 1098959680724262932) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9150697582724241866934) (lf 6174408740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 819749701120606252) (lf 1044946171204337738) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 9150449837458353291292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1099005860212703295) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 91264834207782) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1062952873400696880) (lf 1335443)) (node (lf 57727649128487) (lf 6420169578360718196752) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047094343) (lf 8855392013067104190508) (lf 7047094343) (lf 7047094343)) (node (lf 16846250187) (lf 1098955282677727244) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 3162451) (lf 7453331383668640809016) (lf 86321394720901)) (node (lf 130304812884109) (lf 9298023783451228373008) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438020456222074355730) (lf 9298276008120105762874) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 8707773011286746021908) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 107212047581200) (lf 1098981670956695612) (lf 10182981046451145187332)) (node (lf 135802102669491) (lf 1080963973643681816) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108003719927611542) (lf 111057050353712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775456473) (lf 1062950674377408548) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221199) (lf 14362894422) (lf 129749620588624) (lf 221199)) (node (lf 139101174472891) (lf 6715389554328785485864) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 882782497342259212) (lf 1990819) (lf 1990819)) (node (lf 974943) (lf 1044926379995037734) (lf 974943) (lf 974943)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 1098987168514752560) (lf 13221666949)) (node (lf 127555698237606) (lf 7600815242275805528080) (lf 127555698237606) (lf 127555698237606)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 765693303735009300) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956871) (lf 3244381) (lf 891813886658396216) (lf 9731956871)) (node (lf 1071961176664260750) (lf 9298239956233342550032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 8043735292514105196622) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681444) (lf 1098959680724238356) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 1135014318145765392) (lf 945863679390908484) (lf 14429642887)) (node (lf 66524279136297) (lf 963886874261880856) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 945863680263340100) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 107758314094628) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214830105) (lf 1135014320695902262) (lf 1099008059235991644) (lf 2214830105)) (node (lf 516143) (lf 117659019165736) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 8560054939110678544396) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 828755795293700138) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 204817) (lf 3391803) (lf 118753430536240) (lf 204817)) (node (lf 129205167055019) (lf 6715398548333900709904) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906463885) (lf 117660629778496) (lf 15906463885) (lf 15906463885)) (node (lf 16175194319) (lf 1098959680723877908) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 8560235107285029503032) (lf 82209907429036952849072140)) (node (lf 62126769446957) (lf 954855485616750616) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 9298239993616737894484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 891806189405683748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698127515) (lf 119859854393368) (lf 9003056050843736145988) (lf 14698127515)) (node (lf 1116998273120780456) (lf 94568469331996) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1567320846287716436) (lf 118753631862864) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16846119099) (lf 115454895603748) (lf 16846119099) (lf 16846119099))) (node (node (lf 417827) (lf 1135020368882270286) (lf 417827) (lf 417827)) (node (lf 1153027620231151776) (lf 8855364989270316662824) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 6936804511016068513804) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 1044928579018293290) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 101161244229680) (lf 1106053)) (node (lf 100617059360903) (lf 783705503086870544) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 131952938975276) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 8707754992490189996044) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 3490121) (lf 9002902918560800620594) (lf 24740957921293)) (node (lf 59926672416805) (lf 7896026197850478526480) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071970524325265550) (lf 8855301946572114755638) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225898279995991998988336) (lf 8560136008302017871892) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161240211) (lf 3219847) (lf 891816085681651772) (lf 14161240211)) (node (lf 1089973376418857106) (lf 1135002771930857496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215052822) (lf 6375997476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 846774590507466788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88521223348365) (lf 981879287706239020) (lf 9002956974950468698186) (lf 88521223348365)) (node (lf 68723839311931) (lf 9150512887853136592924) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 666609713886167052) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975724) (lf 6936777503711955402790) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 106501) (lf 3227941) (lf 945863679390810160) (lf 106501)) (node (lf 31339370061861) (lf 7084252365015470014480) (lf 31339370061861) (lf 31339370061861)) (node (lf 860231) (lf 9150666019036560490540) (lf 860231) (lf 860231)) (node (lf 1941613) (lf 81367081975828) (lf 1941613) (lf 1941613))) (node (node (lf 10537279629) (lf 3293523) (lf 846777891189915704) (lf 10537279629)) (node (lf 1062952877763674252) (lf 9150512881256066826256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361361107) (lf 9150512907644345892928) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 81370035126292) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 878297594512916496) (lf 1062952873400959036) (lf 954848892909928580)) (node (lf 135801968418983) (lf 1080966172666970136) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603545) (lf 882803389875388466) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956283609) (lf 909830483788398628) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 86441664369572614215221262) (lf 16644333688) (lf 1099008059235991632) (lf 86441664369572614215221262)) (node (lf 139101174472877) (lf 8043555127638289121320) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852597349) (lf 972854491231846412) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 846770192460939306) (lf 2105591) (lf 2105591)))) (node (node (node (lf 581639) (lf 3244337) (lf 1098989367538040880) (lf 581639)) (node (lf 15570763945) (lf 9297915697060171284496) (lf 15570763945) (lf 15570763945)) (node (lf 12175328513094792527882) (lf 113261912113206) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091565) (lf 9002776801278559600660) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892706443) (lf 3318163) (lf 8707755016679445807160) (lf 13892706443)) (node (lf 26941189365777) (lf 819740897712504856) (lf 26941189365777) (lf 26941189365777)) (node (lf 46734814781461) (lf 8043744299713359953998) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 765703198936973348) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3825410069) (lf 1335320) (lf 1062957271447371844) (lf 3825410069)) (node (lf 66524816023577) (lf 981902372551442456) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 1062957271447494724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 108857020432420) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346521) (lf 963872585778118714) (lf 4362346521) (lf 4362346521)) (node (lf 1564847) (lf 138549740404776) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 846753699786522636) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 846770193803214890) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1138699) (lf 3375425) (lf 127550328897584) (lf 1138699)) (node (lf 8633859947400709554314) (lf 7895990169053459496976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129755929673868) (lf 138551351017536) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040911055) (lf 7305739396888977145876) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170764) (lf 3482023) (lf 8560262128882793775160) (lf 87970662170764)) (node (lf 62125695639569) (lf 1134999473395925016) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319301) (lf 12818571356) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 1044928579017981988) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 774708756574732316) (lf 108857825820742) (lf 14698111115)) (node (lf 67623924949035) (lf 102265050841116) (lf 67623924949035) (lf 67623924949035)) (node (lf 1567320846287667228) (lf 129749620613200) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 68727732019293) (lf 1062968266563715108) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10773096719422698307588) (lf 1117009268907638868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 614467) (lf 9150548923247225389096) (lf 614467) (lf 614467)) (node (lf 7584161833) (lf 7969822179145682452492) (lf 7584161833) (lf 7584161833)) (node (lf 3285391) (lf 8707908131370195288106) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 882808885621522480) (lf 1597573)) (node (lf 8486285992611741450374) (lf 864770297587499024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 8855256905078282829868) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 76971988615180) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 1044932977064804402) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 7084387473004291375120) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965201) (lf 9150539923744552026166) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 7748515297854340235284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46730922074131) (lf 3359103) (lf 8707755018878469062716) (lf 46730922074131)) (node (lf 30239992635415) (lf 14227767320) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 882796792805621798) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943288) (lf 882806686598234148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6936696433977169445004) (lf 13087653934) (lf 1044950569250865232) (lf 6936696433977169445004)) (node (lf 35738221912093) (lf 8043744272225569259548) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 7748299120674179547148) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703804) (lf 7969822193439333613606) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 1062957271447273520) (lf 1409392645)) (node (lf 57728185999397) (lf 8043483056850111528976) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047159877) (lf 131953073193006) (lf 7047159877) (lf 7047159877)) (node (lf 110016824881924623630630956) (lf 81369229459476) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11610988677) (lf 3408215) (lf 7305793459875714990136) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 9150539902853831098384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 9150539929242110165056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 7969939277134040809492) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558702747780) (lf 837759150552727568) (lf 7969885260326791331908) (lf 116558702747780)) (node (lf 9076653869361651925142) (lf 1080969471201902616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 101160438980664) (lf 8120901717) (lf 8120901717)) (node (lf 136905641107641) (lf 103360267517988) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1564833) (lf 837769597188259894) (lf 1062964968028864594) (lf 1564833)) (node (lf 1135012671898730668) (lf 7084333443002902364200) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315693637) (lf 1098955282677268492) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 93463857463338) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 127550328799280) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 6862963493724590800912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 136351656640566) (lf 15772278987) (lf 15772278987)) (node (lf 16980484269) (lf 891794094777827348) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 945857082321141816) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 1116978477548142616) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076821) (lf 8855419053356566134862) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028069) (lf 882796790993436708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107210772) (lf 102265520603160) (lf 8560235113882099269700) (lf 84628054252200188107210772)) (node (lf 11511308769138242289688) (lf 1135043453861691416) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 120410617757850) (lf 108858027245638) (lf 120410617757850) (lf 120410617757850)) (node (lf 16980599027) (lf 111056043720740) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319069) (lf 1116994973108994106) (lf 1319069) (lf 1319069)) (node (lf 96718788228421268288241696) (lf 9297978760649094119464) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 945832893065068556) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 882798990822244394) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033517067) (lf 3506497) (lf 1099005860212703280) (lf 5033517067)) (node (lf 26941055131685) (lf 100065222246416) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 136353267253326) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7969822183543728963604) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3228021) (lf 1062950674377703480) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 864785690750451736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 1044912086343999500) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 101158828245028) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 878304192388087836) (lf 9002956972751445442630) (lf 15944730714125)) (node (lf 103916399648923) (lf 136349911810076) (lf 103916399648923) (lf 103916399648923)) (node (lf 2097368) (lf 1098993765584724050) (lf 2097368) (lf 2097368)) (node (lf 68727329235005) (lf 1062977062656868388) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10773348923200854310916) (lf 1117010368419266646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 95669054717996) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 7231970430594467725324) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293449) (lf 97861903990832) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 846777889042399280) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1135026965952036954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295801989) (lf 9150368781461153497132) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803241) (lf 8560136003903971360780) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3260741) (lf 7969822200036403380274) (lf 11476787339)) (node (lf 24741897609229) (lf 117657408552976) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 131956025983066) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 7231970434992514236436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 3375481) (lf 7305793462074738245692) (lf 10134659219)) (node (lf 102816619585683) (lf 11677319192) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098997070630109332) (lf 945837291984273428) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781975) (lf 5369102372) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569869) (lf 1080953531236483100) (lf 8707908146763358076998) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 9150422815860589019164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 129749620613212) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 846767993437683750) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1204363) (lf 3490077) (lf 972880879511109680) (lf 1204363)) (node (lf 2751782949) (lf 1116971880478343184) (lf 2751782949) (lf 2751782949)) (node (lf 7047012421) (lf 9298023798844391161900) (lf 7047012421) (lf 7047012421)) (node (lf 15906726059) (lf 8707809035685718540300) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 3490127) (lf 9003056040948131495986) (lf 95118293049483)) (node (lf 103915460059277) (lf 8043645186436697161744) (lf 103915460059277) (lf 103915460059277)) (node (lf 102157552558725185994768402) (lf 7896134307331279798330) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663525096) (lf 891794095449096212) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10182981046451145187346) (lf 3539327) (lf 103360267681852) (lf 10182981046451145187346)) (node (lf 93696104730988573316399126) (lf 16912449560) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 972895731106496662) (lf 1044928579018416170) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775554793) (lf 972878680487821348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 846764701413179532) (lf 13825761358) (lf 1062968266563715152) (lf 846764701413179532)) (node (lf 11658900734477227884572) (lf 9298275991627431346204) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925315) (lf 76969035464716) (lf 1925315) (lf 1925315)) (node (lf 1007727) (lf 945847186716491814) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 108857825738800) (lf 4630814725)) (node (lf 7046897705) (lf 6420223621556246741008) (lf 7046897705) (lf 7046897705)) (node (lf 860241) (lf 7896071250339426730030) (lf 860241) (lf 860241)) (node (lf 139104396091627) (lf 1098959680723779604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 3391835) (lf 8560172056890246201400) (lf 5301739535)) (node (lf 131403384938639) (lf 9298122862643030704144) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 9298239982621621616704) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867109) (lf 8707836061681529323540) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159251) (lf 963877532305375248) (lf 909834882237677636) (lf 12282159251)) (node (lf 35737953558553) (lf 981897974504865816) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384981) (lf 891820484734795844) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 107757508788260) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1564823) (lf 981884785264377910) (lf 8707908156658962727000) (lf 1564823)) (node (lf 532543) (lf 102265856147496) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 6936741460621285212172) (lf 15906709733) (lf 15906709733)) (node (lf 1153058960071049406) (lf 1098971775351783466) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 2751602695) (lf 3309881) (lf 1044950569250865200) (lf 2751602695)) (node (lf 102815948431499) (lf 9150359758868735950864) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634058124478159274122) (lf 138550948364346) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 81370034864148) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 3260781) (lf 1098979471933440056) (lf 5435957261)) (node (lf 26941055115281) (lf 819747494782369816) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132995510293) (lf 9298276019115222040654) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 828755793682972708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537361555) (lf 116561319460888) (lf 1062957271447470148) (lf 10537361555)) (node (lf 105565532897448) (lf 8855193845887406506012) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 1098989367538212938) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 127550328799268) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 963883580894396494) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 9150449844055423057960) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 1098955282677366796) (lf 16040911015) (lf 16040911015)) (node (lf 2105537) (lf 909820588586516522) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 155655) (lf 3522833) (lf 101160438923312) (lf 155655)) (node (lf 127005338443943) (lf 702640708586242064) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839118407) (lf 105564659515436) (lf 5839118407) (lf 5839118407)) (node (lf 1117020816129425576) (lf 8707745985290935238668) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 882803388868755506) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 138548129792016) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813011087502) (lf 138555109113976) (lf 113813011087502) (lf 113813011087502)) (node (lf 70926083956785) (lf 7748479269057321205780) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12013723795) (lf 3506553) (lf 8560172059089269456956) (lf 12013723795)) (node (lf 837769598262853778) (lf 954858784151683096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 12818186276) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 127550328537124) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 837764099630121004) (lf 1062960569982255178) (lf 86322065875085)) (node (lf 1548349) (lf 9298023790048298139676) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1099005860212703327) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 1044926379994775590) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3522847) (lf 1098981670956531760) (lf 1597587)) (node (lf 3825541159) (lf 85771570872336) (lf 3825541159) (lf 3825541159)) (node (lf 663623) (lf 9150539918246993887276) (lf 663623) (lf 663623)) (node (lf 16846250155) (lf 8707908114877520871436) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 3195219) (lf 846777890384609336) (lf 95117487743109)) (node (lf 103365704237196) (lf 7822347307946563190800) (lf 103365704237196) (lf 103365704237196)) (node (lf 120410953392339) (lf 7822347334334842257472) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 9002920916466635718676) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670547) (lf 734172510832263184) (lf 8707809062073997606972) (lf 117108525670547)) (node (lf 101717107859607) (lf 1116992771199516696) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 6375997488) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 1098979471933243428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778267) (lf 14631067738) (lf 134148203970640) (lf 778267)) (node (lf 103916399599773) (lf 6862963506918730334248) (lf 103916399599773) (lf 103916399599773)) (node (lf 8929278100447367282850) (lf 891789696731217932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 909407) (lf 1062940778772955174) (lf 909407) (lf 909407)))) (node (node (node (lf 107762072780933) (lf 3506479) (lf 111056043720752) (lf 107762072780933)) (node (lf 15570641062) (lf 7822176171160722800656) (lf 15570641062) (lf 15570641062)) (node (lf 58829979639883) (lf 8855401021365870575662) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 6936741465019331723284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745239183) (lf 3277149) (lf 7969885253729721565240) (lf 11745239183)) (node (lf 1071961176664227982) (lf 9298275985030361579536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 8855392031758801862734) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 8707908119275567382548) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429905047) (lf 94568939094040) (lf 972885277557784644) (lf 14429905047)) (node (lf 66524279136281) (lf 981901273039798296) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006221012) (lf 972885278027612228) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302006923448) (lf 1044942872669356068) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 2214830097) (lf 864793393975787578) (lf 2214830097) (lf 2214830097)) (node (lf 1581247) (lf 119858042454056) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 8707628891700623392780) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 7969822195638356869162) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 335889) (lf 3506491) (lf 1044953867785797680) (lf 335889)) (node (lf 129205167022219) (lf 7084333429808762830864) (lf 129205167022219) (lf 129205167022219)) (node (lf 15906414733) (lf 119859653066816) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 9002812830075578630164) (lf 16175194287) (lf 16175194287))) (node (node (lf 87970662170764) (lf 3375473) (lf 8707809059874974351416) (lf 87970662170764)) (node (lf 62125695672337) (lf 963862685005709336) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 8855419057754612645974) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748884) (lf 93463857414180) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550627475) (lf 131952334995480) (lf 9003074065242245660740) (lf 12550627475)) (node (lf 136352328261800) (lf 7822194192156302082076) (lf 136352328261800) (lf 136352328261800)) (node (lf 1567303803656110108) (lf 12818546768) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9298289549712696230074) (lf 1062964968028782628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119008) (lf 7896161319033439420456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266164902) (lf 7231952416195958210572) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 1062942977796210730) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1044936275599491120) (lf 1138821)) (node (lf 127005875364007) (lf 9663873040) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173319) (lf 136350985551916) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449976939) (lf 909804095912099852) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887580933094851559428) (lf 3539273) (lf 9002920932959310135346) (lf 9887580933094851559428)) (node (lf 33538393350157) (lf 8855256889685120040976) (lf 33538393350157) (lf 33538393350157)) (node (lf 7583965263) (lf 9150449851752004452406) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 8707709960891962720276) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161436819) (lf 3391869) (lf 7969885255928744820796) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 12214255640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 127550328922148) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 97861903990820) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914654638229) (lf 1080958479508570156) (lf 1098989367538188362) (lf 103914654638229)) (node (lf 33539064438813) (lf 9298086840443081441308) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 6789068428839538032652) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131196) (lf 801731998506172454) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 172037) (lf 3260709) (lf 972885277557686320) (lf 172037)) (node (lf 3288670245) (lf 7600761199080276983824) (lf 3288670245) (lf 3288670245)) (node (lf 5973352517) (lf 9298239971626505338924) (lf 5973352517) (lf 5973352517)) (node (lf 68727060930667) (lf 828743699055018004) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11611021453) (lf 3342675) (lf 8560136028093227171896) (lf 11611021453)) (node (lf 129754989961356) (lf 9298086833846011674640) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605361377491) (lf 9298086860234290741312) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 1044916484390387732) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558702747794) (lf 10939924496) (lf 8707908141265799938108) (lf 116558702747794)) (node (lf 135801968320663) (lf 1116994970222805016) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 97862910869554) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283577) (lf 103359462211620) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319067) (lf 16644595832) (lf 972892974407680082) (lf 1319067)) (node (lf 139101174472861) (lf 8855211866882985787432) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 76971988254732) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 882798990016774186) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 115454224498736) (lf 2617368583)) (node (lf 1400875) (lf 6420241635954756255760) (lf 1400875) (lf 1400875)) (node (lf 12175328519691862294538) (lf 116560447045686) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177901) (lf 828743699055116308) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222791) (lf 3514795) (lf 9002902921859335503928) (lf 11745222791)) (node (lf 62125695688749) (lf 837755296490422296) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135158293) (lf 8855401038958056620110) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 91262686642212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5972893717) (lf 1597464) (lf 1098986069003206724) (lf 5972893717)) (node (lf 66524279021593) (lf 1117010363385823256) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855819) (lf 1098986069003329604) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 972886377069330468) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346513) (lf 981886984287633466) (lf 4362346513) (lf 4362346513)) (node (lf 1581121) (lf 7084369471799921393704) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 882782497342357516) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 8560136020396645777450) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1006739467) (lf 3408193) (lf 129749620588592) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 8855220860888101011472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15839346828) (lf 116562057658446) (lf 15839346828) (lf 15839346828)) (node (lf 16040911023) (lf 7453313349478921994260) (lf 16040911023) (lf 16040911023))) (node (node (lf 10738606222) (lf 3506545) (lf 8707836081472738623544) (lf 10738606222)) (node (lf 62126769446929) (lf 783720896249823256) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 105012756086796) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1062942977795899428) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 10940022812) (lf 1044943972181082182) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 105563585773596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 134148203995216) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 127550328897572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10773348923201055662114) (lf 1135023667417153620) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 680003) (lf 8855419032465845207080) (lf 680003) (lf 680003)) (node (lf 8121032745) (lf 828739303424589836) (lf 8121032745) (lf 8121032745)) (node (lf 3318163) (lf 828760191729549360) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 891816085010481200) (lf 1138823)) (node (lf 8486322021408760414342) (lf 927820693310210064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 9150404810258172526636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 1044912086343876620) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605188) (lf 3293515) (lf 1062947375842721842) (lf 9887652997286160605188)) (node (lf 59927477723173) (lf 9297996761853464100880) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513271052884099088) (lf 9150666024534118629430) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011731837160) (lf 7969876226739257507860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46731190509587) (lf 3383707) (lf 909830484191166524) (lf 46731190509587)) (node (lf 65424633258023) (lf 14362001432) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 91265841102886) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 891813885987192868) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 720662262378037388) (lf 954870335063883822) (lf 1062964968028782672) (lf 720662262378037388)) (node (lf 68723839311917) (lf 8855401011470265925660) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 666609716838957068) (lf 1925351) (lf 1925351)) (node (lf 1153060609204256956) (lf 8560118003799113007142) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 1098986069003108400) (lf 2483134469)) (node (lf 7046766629) (lf 8855139796094808195088) (lf 7046766629) (lf 7046766629)) (node (lf 729157) (lf 136351119769646) (lf 729157) (lf 729157)) (node (lf 13429734148749317144620) (lf 945837291111481364) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611119757) (lf 3424599) (lf 882806687403638840) (lf 11611119757)) (node (lf 91277957943850287122137102) (lf 9298113855443775946768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 9298113881832055013440) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 945837291782946836) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 864780748316999696) (lf 891820484533469252) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1116998268757737496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 101161445752888) (lf 5973385241) (lf 5973385241)) (node (lf 141303956185305) (lf 1044938474622779428) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269911) (lf 878307492667850806) (lf 1098993765584699474) (lf 1269911)) (node (lf 1135012671898730652) (lf 7600842277067709333544) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693605) (lf 6936723446222775697420) (lf 7315693605) (lf 7315693605)) (node (lf 2056383) (lf 972870983906361386) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 129749620490288) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 7084324422609508073488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893197963) (lf 105565599039546) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 909808493555744788) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187857) (lf 3342691) (lf 972878680488017976) (lf 1187857)) (node (lf 35737416622097) (lf 1134992876326060056) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610181) (lf 9150566958536455831630) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 91264834125860) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 107214866432024) (lf 9002956971651933814852) (lf 1269787)) (node (lf 106115288719529) (lf 92369446043676) (lf 106115288719529) (lf 106115288719529)) (node (lf 137453652033690) (lf 1044943972181205062) (lf 137453652033690) (lf 137453652033690)) (node (lf 16980599019) (lf 1062960569982205988) (lf 16980599019) (lf 16980599019))) (node (node (lf 12953329809) (lf 1135014320964337722) (lf 12953329809) (lf 12953329809)) (node (lf 96718788228421268288176160) (lf 7084387486198430908456) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577798375) (lf 972854491231944716) (lf 16577798375) (lf 16577798375)) (node (lf 2105593) (lf 8560172049193664806954) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9597722763) (lf 3522881) (lf 1099008059235991600) (lf 9597722763)) (node (lf 33538393350187) (lf 102264245534736) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523139655) (lf 117661971955796) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946281) (lf 828743701471100948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812111379) (lf 3277173) (lf 1098979471933538360) (lf 1812111379)) (node (lf 91882494649641645356941328) (lf 954857684640038936) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134704738771093) (lf 1098955282677751820) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130775) (lf 103358119936036) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129505521677) (lf 864780749122306076) (lf 8560262136579375169606) (lf 51129505521677)) (node (lf 138001394393267) (lf 138548935098396) (lf 138001394393267) (lf 138001394393267)) (node (lf 1769632) (lf 118753631895640) (lf 1769632) (lf 1769632)) (node (lf 68726792364093) (lf 1099005860212703268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 6715398563727063498796) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 7305757406889440149516) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178765) (lf 972875381952888880) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 882806686598234160) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1117024659922944112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 9297942734051098345516) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621465828) (lf 8707709956493916209164) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3293509) (lf 9002839868166017318962) (lf 13624270987)) (node (lf 59926403964965) (lf 119856431841296) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 136354072559706) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186161) (lf 7305757411287486660628) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10403094675) (lf 3424633) (lf 882808886426894396) (lf 10403094675)) (node (lf 133603213631667) (lf 819750793317302296) (lf 133603213631667) (lf 133603213631667)) (node (lf 9002984002601856041108) (lf 1044916484390510612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 115454224236580) (lf 16577781943) (lf 16577781943))) (node (node (lf 85835946946058649289785356) (lf 1135014318951071772) (lf 9003056051943247773766) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 7822284264148849655836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 134148203995228) (lf 876645) (lf 876645)) (node (lf 139105067245757) (lf 882796790993518630) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335435) (lf 3522845) (lf 103360267518000) (lf 1335435)) (node (lf 31339370061863) (lf 1134986279256260624) (lf 31339370061863) (lf 31339370061863)) (node (lf 581701) (lf 8043708252224643252268) (lf 581701) (lf 581701)) (node (lf 16040943819) (lf 9002956940865608237068) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3211601) (lf 9003074055346641010738) (lf 10537246859)) (node (lf 130304812884139) (lf 8855301925681393827856) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438002440724053245970) (lf 8043744288718243676218) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 7748524305053594992660) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 10939293720) (lf 1044938474622943292) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 864791188308672536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068054) (lf 105015708942384) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775554777) (lf 101161244229668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 778273) (lf 13826023502) (lf 1098997064119550032) (lf 778273)) (node (lf 106115557187757) (lf 6420241649148895789096) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925283) (lf 828739301008506892) (lf 1925283) (lf 1925283)) (node (lf 1007711) (lf 972868784883367974) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 1044943972181000240) (lf 10000375941)) (node (lf 128105521160359) (lf 92368640737296) (lf 128105521160359) (lf 128105521160359)) (node (lf 860249) (lf 8855301942174068244526) (lf 860249) (lf 860249)) (node (lf 16175177963) (lf 6789149498030877360148) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301985295) (lf 3178845) (lf 8707746009480191049784) (lf 5301985295)) (node (lf 855780147877691534) (lf 9298140877041540218896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610195) (lf 9298276011418640646208) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 9002983966861419020308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 1116982327450206224) (lf 909834883042984004) (lf 14429642899)) (node (lf 66524816023607) (lf 1117005965339246616) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762043093) (lf 909834883244310596) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445854497302812360888) (lf 945863679390810148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564815) (lf 981891933365026870) (lf 9003056061838852423768) (lf 1564815)) (node (lf 516155) (lf 105564391079976) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 7305676342096147333132) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 6936777505910978658346) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2751668231) (lf 3326265) (lf 1062964968028782640) (lf 2751668231)) (node (lf 129205167038635) (lf 9297933711458680799248) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906463941) (lf 113262583201856) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 1044916484390125588) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398541) (lf 3309933) (lf 7969939296925250109496) (lf 44533509398541)) (node (lf 62125695672361) (lf 864783491727163416) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327672045589) (lf 9150548947436481200212) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863572) (lf 846770192460890148) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537361547) (lf 117658683621400) (lf 1098986069003305028) (lf 10537361547)) (node (lf 136352328261814) (lf 9297915703657241051164) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605853) (lf 115454224498751) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 129749620490276) (lf 16846250203) (lf 16846250203))) (node (node (lf 319523) (lf 963883583041880142) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 9298023796645367906344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 801717704855011340) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 972870983906623530) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 945857082320945200) (lf 155659)) (node (lf 100616656707719) (lf 756683904919994384) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 113261241024556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465768) (lf 891789697402585100) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1155085) (lf 3375433) (lf 7748515314347014651954) (lf 1155085)) (node (lf 33538393350181) (lf 7084369458605781860368) (lf 33538393350181) (lf 33538393350181)) (node (lf 130855776895118) (lf 7600923349557583544374) (lf 130855776895118) (lf 130855776895118)) (node (lf 111225898279995991999184976) (lf 7969840197942238478356) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161207443) (lf 3539321) (lf 8707746011679214305340) (lf 14161207443)) (node (lf 1089973376620322978) (lf 963865983540641816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587207) (lf 105015977410596) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122665) (lf 129749620228132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 103914386186389) (lf 864785697394393132) (lf 1098989367538090058) (lf 103914386186389)) (node (lf 35738222026797) (lf 7896134290838605381660) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 1099008059235991647) (lf 942187) (lf 942187)) (node (lf 141304224653501) (lf 1062940778772693030) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 891820483057057840) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 6715317483540607893520) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047159879) (lf 9298113870836938735660) (lf 7047159879) (lf 7047159879)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940485) (lf 3227987) (lf 7748479288848530505784) (lf 9731940485)) (node (lf 129754989961386) (lf 7896134284241535614992) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605092925651) (lf 7896134310629814681664) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 945837291111841812) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 774708755769425936) (lf 8560262131081817030716) (lf 117108525670533)) (node (lf 135802102669479) (lf 1135007169977434136) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 6376095792) (lf 5973401685) (lf 5973401685)) (node (lf 136905775325369) (lf 882808885621522468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 188431) (lf 16107462768) (lf 1062977062656868432) (lf 188431)) (node (lf 139100906021037) (lf 7084324435803647606824) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 76971182948364) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 1098969576328790054) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3522863) (lf 111056849027120) (lf 1105927)) (node (lf 127555698237606) (lf 8855193839290336739344) (lf 127555698237606) (lf 127555698237606)) (node (lf 12175328519692063694914) (lf 9150666020136072118318) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 7305676346494193844244) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892722831) (lf 3293533) (lf 891813887463702584) (lf 13892722831)) (node (lf 26941189365801) (lf 783712100156669976) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995624981) (lf 9150539936938691559502) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 9003056024455457079316) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 963870385950048390) (lf 95668450738200) (lf 107758314192964) (lf 963870385950048390)) (node (lf 35737953443865) (lf 1117009263874179096) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 107758515617860) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 1062957271447273508) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4362346525) (lf 927848738104918074) (lf 4362346525) (lf 4362346525)) (node (lf 1564859) (lf 131952670539816) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 801717702841729036) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 8707691958588081111082) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 335897) (lf 3277117) (lf 1062968266563715120) (lf 335897)) (node (lf 6862972516324592599178) (lf 7600842263873569800208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15839346884) (lf 131954281152576) (lf 15839346884) (lf 15839346884)) (node (lf 16040943823) (lf 6936804515414115024916) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 3441009) (lf 9002956965054864048184) (lf 87970662170764)) (node (lf 35737416572945) (lf 1080956277062172696) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704738771155) (lf 9150566962934502342742) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 945849385739436068) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 136352529055768) (lf 945864778902536262) (lf 14698111123)) (node (lf 1531963) (lf 95667980976156) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716380) (lf 6376095824) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2072701) (lf 1098993765584617508) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 981901280086278228) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8855392010868080934952) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 7305739392490930634764) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 1098971775352045610) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 1062950674377408560) (lf 1204357)) (node (lf 6715398561535624495238) (lf 819734300642705424) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575865442498) (lf 138550008840236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255283307) (lf 945832893065330700) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652990688889487364) (lf 3162443) (lf 945853783786258482) (lf 9887652990688889487364)) (node (lf 59927477755949) (lf 9150404794865009737744) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465169) (lf 9298023804341949300790) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 9002857866071852417044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 891816086486958140) (lf 7748434236364146507923)) (node (lf 1499191) (lf 12885426200) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 129755190755364) (lf 135804250415315) (lf 135804250415315)) (node (lf 66527500640313) (lf 1098976173398310948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638221) (lf 1116987276527599660) (lf 972892974139195472) (lf 103914654638221)) (node (lf 68723570860077) (lf 8855392004271011168284) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 6936642381429482881036) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975676) (lf 9002812839971183280166) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 303109) (lf 3309861) (lf 107758314094640) (lf 303109)) (node (lf 57727649128485) (lf 7822122127965194256400) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047094341) (lf 105564793733166) (lf 7047094341) (lf 7047094341)) (node (lf 68727060930605) (lf 846758097832935444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 3391829) (lf 8707709980683172020280) (lf 95118293049477)) (node (lf 1433647) (lf 8043735258429244735504) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 8043735284817523802176) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 1062930883168305172) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558232961156) (lf 13087408144) (lf 9003074060844199149628) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 1135009369000722456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 1044932977064927282) (lf 5973401625) (lf 5973401625)) (node (lf 136905641238745) (lf 945859281344233508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319063) (lf 16912769148) (lf 9002984000946279481426) (lf 1319063)) (node (lf 139100905906333) (lf 9150359772062875484200) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258149) (lf 1044912086343516172) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 891806189405732906) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 118753162035248) (lf 4765048839)) (node (lf 32438747504683) (lf 94567664025616) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 117659958689846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 846758097833033748) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706439) (lf 3162467) (lf 909828285167910968) (lf 13892706439)) (node (lf 35737416622121) (lf 864776894657298456) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076869) (lf 9150548944137946316878) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641320661) (lf 828753594659684388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 48932092846101) (lf 100066497314840) (lf 7969939303522319876164) (lf 48932092846101)) (node (lf 11511056563710617518104) (lf 1117024657037197336) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 138003407855771) (lf 108858027147334) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 1044943972181000228) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805813393) (lf 981891933633462330) (lf 10805813393) (lf 10805813393)) (node (lf 35738222010417) (lf 7822239234749645635624) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274535) (lf 891789696731316236) (lf 7047274535) (lf 7047274535)) (node (lf 2105597) (lf 8707709972986590625834) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2885787659) (lf 3440961) (lf 134148203970608) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 9150368766067990708240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129755929673868) (lf 117661569302606) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040714415) (lf 828743700665794580) (lf 16040714415) (lf 16040714415))) (node (node (lf 10738606220) (lf 3539313) (lf 9002983986652628320312) (lf 10738606220)) (node (lf 91880723694654925561987088) (lf 11543085080) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134704470319253) (lf 882782499154460684) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 1098971775351734308) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 13087506460) (lf 1062958370958999622) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 116558702215196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 115455097012306) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 129749620588580) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274378863047984037892) (lf 981902379597906006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9150666016837537234984) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 8707691942095406694412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 846774590507466800) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 909830483788398640) (lf 1204359)) (node (lf 8486322024707295297670) (lf 954842291477086224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 7822284272944942678060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1062926485121794060) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3342667) (lf 1098976173398556722) (lf 86321394720907)) (node (lf 59926403915789) (lf 7600923328666862616592) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 8855301948771138011194) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 882786896999645204) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190542357) (lf 3408255) (lf 8707773033276978577468) (lf 46731190542357)) (node (lf 65424633159703) (lf 14630469656) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 105014769352746) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 909828284765110308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 846764701413228692) (lf 1135014320159031342) (lf 1098993765584617552) (lf 846764701413228692)) (node (lf 68723839311901) (lf 9298140883638609985564) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 846767994779959334) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 108857020432432) (lf 4630618117)) (node (lf 3825606697) (lf 9150287701274697891856) (lf 3825606697) (lf 3825606697)) (node (lf 860229) (lf 138550143057966) (lf 860229) (lf 860229)) (node (lf 13429788193594314407980) (lf 972858889278357524) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6346382602072256233604) (lf 3490135) (lf 7748515317645549535288) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 8043744265628499492880) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 8043744292016778559552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 8707809040083765051412) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 878307490117713936) (lf 8560181070686570725444) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1135012667535654936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 882808887433527356) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956185273) (lf 1062952873400696868) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269903) (lf 927848737836482614) (lf 9003056058540317540434) (lf 1269903)) (node (lf 9298023808194401632412) (lf 7822203205952626606120) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852564549) (lf 747674509326467084) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 93464662769706) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 134148203872304) (lf 13355901063)) (node (lf 102816082665643) (lf 7600833256674315042832) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772377291) (lf 116560715481146) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 81369229557780) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3211625) (lf 101161244426296) (lf 1140973581)) (node (lf 62126769446959) (lf 774711497837576216) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 9298140911126400680014) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641205973) (lf 1044926379994693668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959660571) (lf 107215269134360) (lf 8560262135479863541828) (lf 3959660571)) (node (lf 136902151184567) (lf 7084306414808068325404) (lf 136902151184567) (lf 136902151184567)) (node (lf 137453651968154) (lf 1098987168514957382) (lf 137453651968154) (lf 137453651968154)) (node (lf 16980599003) (lf 115454224498724) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319057) (lf 1080969474624847936) (lf 1319057) (lf 1319057)) (node (lf 96718788228421268019740704) (lf 7600923341861002149928) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257863) (lf 76971988353036) (lf 15638257863) (lf 15638257863)) (node (lf 17249018049) (lf 891806190077001770) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10403029131) (lf 3547567) (lf 7231952437086679138354) (lf 10403029131)) (node (lf 26941055131661) (lf 105562780467216) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 131955623329876) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856716849) (lf 8560117993903508357140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 3309941) (lf 8707908139066776682552) (lf 3422724115)) (node (lf 1466419) (lf 1080958476085461016) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 882786897200971796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 107756703318052) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537050976269) (lf 927848736091652124) (lf 8707836089169320017990) (lf 33537050976269)) (node (lf 103916399583387) (lf 7084369465202851627036) (lf 103916399583387) (lf 103916399583387)) (node (lf 17181638816) (lf 1044953867785855064) (lf 17181638816) (lf 17181638816)) (node (lf 114852675792889672658419772) (lf 1099008059235991588) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 56628540203047) (lf 1080983768276009050) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 6862972516317008347180) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 7453331359479384997900) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195149) (lf 1044932977064558640) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3375377) (lf 891813885987192880) (lf 286725)) (node (lf 100617059377319) (lf 1135039060579942512) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 100067101294636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9150666052579048063144) (lf 882782498147827724) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3342661) (lf 8707709977384637136946) (lf 11476885643)) (node (lf 33538124898317) (lf 131951059927056) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 136355548954736) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 7453331363877431509012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 3449251) (lf 7969876248729490063420) (lf 12013707411)) (node (lf 133602945163411) (lf 837765192095219736) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 1098983322371915796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 118753161773092) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 11544059948) (lf 972888576092667978) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8855301932278463594524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 1062977062656868447) (lf 942181) (lf 942181)) (node (lf 139105067180221) (lf 891803990382477350) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597579) (lf 3359007) (lf 1044938474622779440) (lf 1597579)) (node (lf 3288670247) (lf 6198808649475800924176) (lf 3288670247) (lf 3288670247)) (node (lf 5973352519) (lf 8043735273822407524396) (lf 5973352519) (lf 5973352519)) (node (lf 16040943787) (lf 8707836057283482812428) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3293521) (lf 7305757431078695960632) (lf 11610988683)) (node (lf 130303739125901) (lf 9150449830861283524624) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020455122562727954) (lf 9298239979323086733370) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 9002902902068126203924) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 89619861536784) (lf 1062952873400860732) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 954863182198259736) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270018969750) (lf 103360468844592) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775554745) (lf 1044936275599491108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221207) (lf 14228676692) (lf 127550328897616) (lf 221207)) (node (lf 106115557187741) (lf 94569274638376) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 846753699786424332) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 91265639776294) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 1062958370958917680) (lf 13221601413)) (node (lf 12349415590) (lf 7084306408210998558736) (lf 12349415590) (lf 12349415590)) (node (lf 12101532535098593296452) (lf 9150449847353957941294) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16980484331) (lf 9002758786880050085908) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956875) (lf 3195229) (lf 9002893914660080746552) (lf 9731956875)) (node (lf 1071961176664260774) (lf 9150666003643397701648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 7896161339924160348238) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389332) (lf 1062930883168403476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 1116999919636250640) (lf 9002920942854914785348) (lf 12282159239)) (node (lf 31339772715033) (lf 1135020364117164056) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885015) (lf 107758515519556) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 972885277557686308) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 855771900466610318) (lf 1080963977066709046) (lf 1099005860212703324) (lf 855771900466610318)) (node (lf 516151) (lf 116559507521576) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 765688907835981836) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 6936804527508742930474) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2751668241) (lf 3359035) (lf 1098993765584617520) (lf 2751668241)) (node (lf 102816082649227) (lf 95667175669776) (lf 102816082649227) (lf 102816082649227)) (node (lf 13624713357) (lf 116561118134336) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 1062930883168043028) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 3342701) (lf 945857082992246840) (lf 5436219409)) (node (lf 35737416605713) (lf 927833887449874456) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 8855419056655101018196) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 882798990016725028) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550643867) (lf 117660831105048) (lf 8707908145663846449220) (lf 12550643867)) (node (lf 136351858475176) (lf 6420241642551826022428) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 115455096930384) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 134148203872292) (lf 16846250171) (lf 16846250171))) (node (node (lf 352291) (lf 981897981551394894) (lf 352291) (lf 352291)) (node (lf 9445602264933595545760) (lf 7822347321140702724136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 9002812825677532119052) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 93464663031850) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 972878680487821360) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 774698303697911824) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 116559775957036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621449384) (lf 8560181039900245147660) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 15944059559947) (lf 3457353) (lf 9002893911361545863218) (lf 15944059559947)) (node (lf 26941055082509) (lf 7822239221555506102288) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776862350) (lf 7822284278442500816950) (lf 130855776862350) (lf 130855776862350)) (node (lf 111225898279995991999184944) (lf 846758099980615700) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013756563) (lf 3187075) (lf 9002893916859104002108) (lf 12013756563)) (node (lf 1089971177395601554) (lf 1080959575597105176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215151126) (lf 107758515421220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 134148203610148) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186381) (lf 963864889196724268) (lf 945866978596896842) (lf 103914386186381)) (node (lf 35738222026781) (lf 8043708243428550230044) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 666609713080860684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 1098969576328527910) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3195173) (lf 107757508788272) (lf 1089541)) (node (lf 7046766631) (lf 6862891436130552741904) (lf 7046766631) (lf 7046766631)) (node (lf 729159) (lf 8043744281021662281772) (lf 729159) (lf 729159)) (node (lf 9224444023324234301610) (lf 765693303332306964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 3277139) (lf 7969840217733447778360) (lf 95118293082253)) (node (lf 129753983303820) (lf 8043708236831480463376) (lf 129753983303820) (lf 129753983303820)) (node (lf 118211795902611) (lf 8043708263219759530048) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 972858889278717972) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771907383428) (lf 783715955024183312) (lf 8707836083671761879100) (lf 85771907383428)) (node (lf 100617327796375) (lf 864793387331960856) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 129749620613168) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 891816085010481188) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778263) (lf 16107724912) (lf 1099005860212703312) (lf 778263)) (node (lf 106115557073053) (lf 7822194198753371848744) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315726437) (lf 945832893064970252) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 828755793683021866) (lf 2105595) (lf 2105595)))) (node (node (node (lf 319495) (lf 3211569) (lf 1044946171204288560) (lf 319495)) (node (lf 127555698237606) (lf 9150341744470226436112) (lf 127555698237606) (lf 127555698237606)) (node (lf 12175256455500754599946) (lf 105565330604086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 8707628896098669903892) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222795) (lf 3342685) (lf 8560181064089500958776) (lf 11745222795)) (node (lf 35737416622125) (lf 10469212184) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158341) (lf 9298113889528636407886) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 9003074038853966594068) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2214797333) (lf 107214061027352) (lf 1044942872669454404) (lf 2214797333)) (node (lf 66524816023593) (lf 1135023662652096536) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278219) (lf 1044942872669577284) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1098986069003108388) (lf 2056315) (lf 2056315))) (node (node (lf 2214797329) (lf 954870335869190202) (lf 2214797329) (lf 2214797329)) (node (lf 1564855) (lf 136350717116456) (lf 1564855) (lf 1564855)) (node (lf 1099008067021611204) (lf 828739301008605196) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969217) (lf 7231970447087142141994) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740061028098951397380) (lf 3350935) (lf 1098997064119550000) (lf 9740061028098951397380)) (node (lf 8633913991695816810658) (lf 7822203192758487072784) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13557596300) (lf 136352327729216) (lf 13557596300) (lf 13557596300)) (node (lf 16040943791) (lf 7231952420594004721684) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731948684) (lf 3457393) (lf 972878680756518968) (lf 9731948684)) (node (lf 62126769446953) (lf 1116985074618007576) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530389) (lf 9298140915524447191126) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 972870983906312228) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 138551552344088) (lf 972886377069412422) (lf 12550627467)) (node (lf 33539064487979) (lf 100066027552796) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492372788973043740) (lf 127550328922192) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732084845) (lf 1044953867785797668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1466531) (lf 1080980471888609364) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9150539916047970631720) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 828739302619283468) (lf 8121098345) (lf 8121098345)) (node (lf 3260675) (lf 8707836073776157229098) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1098979471933243440) (lf 1335429)) (node (lf 8486322024707362447522) (lf 837748699420622864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963883583311200390) (lf 7084369473998944649260) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 972854491232206860) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997286160605194) (lf 3244363) (lf 97862709542962) (lf 9887652997286160605194)) (node (lf 59926672416781) (lf 9297978747454954586128) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434513) (lf 7896134305132256542774) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 882786896194338836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 3539325) (lf 8560181066288524214332) (lf 1220629)) (node (lf 31339772796967) (lf 13825064984) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 134148203995172) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943320) (lf 846777889042399268) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914386137229) (lf 11678277678) (lf 115454895603792) (lf 103914386137229)) (node (lf 68723570860061) (lf 9298113862040845713436) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 666609716033650700) (lf 1876163) (lf 1876163)) (node (lf 1153060609606910140) (lf 828753596270444582) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 565253) (lf 3326245) (lf 1044942872669356080) (lf 565253)) (node (lf 3825541157) (lf 7895909104260166680592) (lf 3825541157) (lf 3825541157)) (node (lf 663621) (lf 116559910174766) (lf 663621) (lf 663621)) (node (lf 13429788193594314408036) (lf 882786895388770324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3359063) (lf 9002857885863061717048) (lf 10537246853)) (node (lf 26941189349415) (lf 8855391997673941401616) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 8855392024062220468288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 1098959680724140052) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 819744752043212816) (lf 891820483728162884) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 927847081589604376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 1098983324385181746) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238713) (lf 972880879511109668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319055) (lf 16913031292) (lf 1044950569250947154) (lf 1319055)) (node (lf 864795044787617948) (lf 95668786282536) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852630117) (lf 1062926485121433612) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 909820588183650346) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 6174670896) (lf 11208351879)) (node (lf 58827831894059) (lf 6715389541134645952528) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698537163) (lf 131953610063926) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 882786895388868628) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892968591) (lf 3228003) (lf 7969903268128231079992) (lf 13892968591)) (node (lf 26941189333009) (lf 1080949679992307736) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672078421) (lf 9298122896727891165262) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664576213) (lf 846767993437601828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155865) (lf 107214597963800) (lf 945863680062013508) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 1135039055815114776) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 137453652033738) (lf 972886377539240006) (lf 137453652033738) (lf 137453652033738)) (node (lf 8255135803) (lf 1062958370958917668) (lf 8255135803) (lf 8255135803))) (node (node (lf 12953329821) (lf 1080966176089964602) (lf 12953329821) (lf 12953329821)) (node (lf 96716463925156082222497824) (lf 9150404808059149271080) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6912794663) (lf 76971183046668) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 7305793452179133595690) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 5033271307) (lf 3473729) (lf 1062977062656868400) (lf 5033271307)) (node (lf 1417261) (lf 9297942718657935556624) (lf 1417261) (lf 1417261)) (node (lf 15839297676) (lf 131955220676686) (lf 15839297676) (lf 15839297676)) (node (lf 8855513644349823500462) (lf 7748461254658811691028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3178869) (lf 1044936275599786040) (lf 1204243)) (node (lf 91882494649641645491191848) (lf 819749693805658136) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134704738771141) (lf 76972189941772) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130803) (lf 97859890708516) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 837759151358033948) (lf 1098987168514834502) (lf 1286173)) (node (lf 103916399648939) (lf 131951865233436) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1044950569250971730) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 134148203970596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773348921001831055364) (lf 1080981569252753494) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630403) (lf 9298239969427482083368) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 9002839847275296391180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211529) (lf 882803388063301680) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 103359462211632) (lf 1335431)) (node (lf 1384489) (lf 963849490866044944) (lf 1384489) (lf 1384489)) (node (lf 5436399685) (lf 8855301941074556616748) (lf 5436399685) (lf 5436399685)) (node (lf 16846266603) (lf 1098955282677628940) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 3359055) (lf 9002983983354093436978) (lf 95117487743115)) (node (lf 59927477723149) (lf 7822284257551779889168) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 9150449853951027707962) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 8560172037099036901396) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 945859281344397372) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 16107044888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 882798991828877354) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 101160438923300) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 846764701413228684) (lf 12886237248) (lf 118753430536272) (lf 846764701413228684)) (node (lf 68723570745373) (lf 9150666010240467468316) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 9002677717688710758412) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 882796791798988838) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 945864778902454320) (lf 2483200005)) (node (lf 57728186064937) (lf 9297861653864642740240) (lf 57728186064937) (lf 57728186064937)) (node (lf 7047159889) (lf 7084369475098456277038) (lf 7047159889) (lf 7047159889)) (node (lf 13429788191944845590572) (lf 81370034765844) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3539287) (lf 7969876246530466807864) (lf 1171471)) (node (lf 131403384971431) (lf 8855401004873196158992) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 8855401031261475225664) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 9002956945263654748180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 927848735286345744) (lf 8707755023276515573828) (lf 5838675991)) (node (lf 1515577) (lf 954876376337989656) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 103360469008444) (lf 8120901657) (lf 8120901657)) (node (lf 141303956054201) (lf 1098981670956531748) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1564827) (lf 954870335600754742) (lf 9003074072938827055186) (lf 1564827)) (node (lf 1135011022429847708) (lf 8855220874082240544808) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564517) (lf 765688905688498188) (lf 7852564517) (lf 7852564517)) (node (lf 2023615) (lf 1044928579018031146) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3211577) (lf 972892974139195440) (lf 13356032135)) (node (lf 96218878664843) (lf 7822194185559232315408) (lf 96218878664843) (lf 96218878664843)) (node (lf 14698504331) (lf 131953878499386) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 945837291111579668) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 3178861) (lf 1044936275599687736) (lf 2214731789)) (node (lf 62125695688721) (lf 783718697226534936) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610133) (lf 9150666037728258162766) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 1062940778772611108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 113260637044760) (lf 9002983993249698086980) (lf 6107144219)) (node (lf 136901614297257) (lf 7600815248872875294748) (lf 136901614297257) (lf 136901614297257)) (node (lf 1126020317460381850) (lf 111057050402890) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980598971) (lf 118753162035236) (lf 16980598971) (lf 16980598971))) (node (node (lf 1581217) (lf 1135012670153392192) (lf 1581217) (lf 1581217)) (node (lf 106115557171361) (lf 7822284270745919422504) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257831) (lf 1044912086343614476) (lf 15638257831) (lf 15638257831)) (node (lf 2105585) (lf 8560181056392919564330) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11476770955) (lf 3178821) (lf 828760193340211250) (lf 11476770955)) (node (lf 59926672416811) (lf 113259361976336) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 138552693194836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186217) (lf 8707691946493453205524) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 3342709) (lf 9003056044246666379320) (lf 5570207763)) (node (lf 11289920813158002606098) (lf 1116987273641295896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098997070630109380) (lf 891794096455729172) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880279) (lf 108856349163556) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 9002983994349209714758) (lf 51129237020685)) (node (lf 138001394393259) (lf 9150404801462079504412) (lf 138001394393259) (lf 138001394393259)) (node (lf 2097312) (lf 1098997064119607384) (lf 2097312) (lf 2097312)) (node (lf 114852675792889672658288700) (lf 765703201487142950) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88858040197222780681601030) (lf 1080983770423492698) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940565910645915652) (lf 7084333445201925619756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 846753701128798220) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244301) (lf 1062947375842476080) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p37149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16aa482c90712092b8e5928bd315ca0d145714bd386a20d2c5e94b2586a60d241a78b24a5f7177c303515f9d42457c263915aa5f33b248b284d123752f5e3d887b70f2112e635e84b896572f5c59552f782ca028c0cc52f5a07639a426890668973044c25c4c9387f218b42d54385879a0e125ebcc93069a0d0c5eb4c9397c60d1c6494b2b96562bbc1a08b3aa5e7042425d52f18bce178c3e152ef84ba0e0a17fc1e905fd4bb616f8c46a5d70a5414f8da2a5d30fec08484b8a5cf1d7c1c252e5a5ca38ec2648e3ea5cb138c2688f68a4971f4c92552e387f612e23fcc8d10ff14b861fb85dd08314b7e8a0914708f6454a96ec1eb0bbe085a475c693109323ac42452db81820aea1c3c3cd070d4b661e6875f070d4b5e0b3819ea5ab18b40448272a5a7075405780f085970f4416552d18796075c1f152cf858e4b36339866f0b554b2e965915d086244e2965c43d084a45ea1f5c7e307d54b2607380e31b9d4b1e7298153201d316696392c9189e0d4462c52c986860d2c63752c796422c4c1a28b14a58b1edc3d7874aa587079c03c825aa58316e41ff488591a2221295fc0ff007e134c918922b0249204e4688812a57b17243c786e2902b21bc40a52bb83b24ae63d7857ea3ef17a48fb52b78b86177c94152b5819a12321f3c3cb0fc6077c1f352b38fc615fa958c7e303be0fa2957c66107920b7c06082b8a55b032c07843b387664aae3eb83e8a5531f241ec52a783b60fa2470c5b7006a2382952c07524c1482e2db920aa54720fc41652a18b863d3294fcefd0d0e3d0a94ec0f510194a6e94187d10f854a660ee927ea52f1f8c8b552958e561cf43e1485380f2096207ac90f10a503be07a81b701dd4a4e16c82ef14d545ae0ef85809e9f3d3c2df85bb22d53d3e7a685b71e9d3b6611982271db13e1677e82231f094a4694891510b7a46c2948c5b70b72454a947c11309790c7e1e3831ea51b0fdc02c80d708394a2e19291f6860f00b48fe830706714a268ff802d02c6071a943c91b1091207e48a881ea50b23ac44f52838eb61d642d5528183b649fe06580f2a4fb3c0c1118f88a4f7189433b421983d608628fbc1eb23ed49e61e587dd06ba0faa93bc3cb07d549d63ae8796907b035c41e44b18ec212c42ad5273819603ba938c1db01e549be1d88792a4db0114909802ca4d71d5c0b08372a4bf0f343b3924b8cca1f0a924c3cd0ed21f0a923c6bd02260c3a922c0cb03b603aa0d1c6ad0b561be437341a1834206cc0d152438b1e497c31f52418b6a07da91cc82f0fef24443fb47f38cd61a7a3f6c5ad0fda43c42e38f23217e078c02187f303f21fb48788f230b86492a470c1e3053607e23f9c8350fe622143f690f10b8e42fc1f68f230086171487a85ad24811fb6791823b24d6490c86b85ad248a172c8798617249207d441887ed11c2491c91c8638a48f49142e590f3248e43d43ba90ee8e9b01140cb812e8e931d343d88748a4d700d479152698fa61e42921d24721ea16b492190bf0b963c8c879823b08ce43bc6f890db0eea0a74340926783ea18f4932d24f1061498e3ba863ea4c300c40718094a4bf237c48788d4a4bb1a0c31d525b8eea1394367523f83c600ec91f52598c2e18ea92bc0bd031606440e3525586fa071a929c63f24a32204927c90111c149360c781c6a49743cc924c291201d491e2e69245a17e490e21a90da8fe31fc447d86cea4830ffc27090eea47f0a740fc523d8e0e052c19c523b81c2403a91cc683201d225644a890f105948de2de804109ce0ffa91ac6970d2a1f0a919c4d301fe049a918c5bf03f148be383814b0a4948b6093922b906620464748810a453225448787faa44f1c8c39787c2a44b05fc04d5223903a234c485522189f604ca90fc6690d3d48760db81b505961ef419d521b8cd60b2a90cc3c7027a1bcc190871f10b2246c48141398eba156a099c139002a04ca90bc07f01791a8e394873b0f8519062ef82450656016c10d463d8c82161431e469d8d3a1ecc35152158c2e18fa909c1050206071a908c5c70b963de241ec67509191e6e1e882c88f331e643d7879a8feb1fd441e520f8f5a1a4c48c88eb923623aa444c90f11291f9e3f38888a41b11ac7b2483f921e20fa003c0070006186412c520b8eee18fa46ec0bd004604ba432c7f510c922be3f888ae8fd71fac46e489b912e240445648439136210a904c895121e237a41dc9111075481e2e285c71e9d0b161e882c491371fcc44d484190762444420520589f2101a901cda90b8e36d241cc90f1071101e1fa8406a40304242778136a3ff05140a4802ca3fb051c0a1802c87d30f2c1f451fb82d2156a8fcc69f0b861a828fbc05f043547d622b848c87b70f0c1ed51f3820e0c3a375c7b50f66097c16446e58dd6165437251f19b9636fc14e8fc09b970a4414782791b9547be6d18f0d05163b828f6cf711e0e0a5c6d851eb9efa3c3c14b8db8a3d30a741488de2a1fb1a2434390fca3cf06d40dd819e804307ac010859f043947960db81bd033d478e1928364a3c310fc88541f583c607d28efc1eb0b3a0c1410e51dd8f6a1ebc0b38384a3b7476c3438681204d476e8148689226547663da91d780ae016c0e351d585ba0bcc53a51d3808a04da8e8c4c309aa3aea8e7c033006200d46c751cd853e0a541448dbea3970a2414a829b1dc1) (ReplayFast.packedGroup 6 0x487c34f87f318f2197461d80c526a231bc3e481cd26ca2a2416d937307b6023423f444988924de41e044499916245c5bc838b26f231bc1dd936d15120bcc99988791122415c2b28c850ed205cc9b4855d18f2112432f9326a6f7030c24084310d254db63e381dd016603c405f80cb019a30ec63c866105ba4db4999863108ff21e4448847f089211ca9bcc7e3267d4dde6d68dc704f2375a9bac015061d4dce16d80c1265f0f6c99780e8a6df1d8c9b75371819203ca9b7c16b06120e229b6c66105ba4baa9a3c25d0f354bae99988f50d21245e48b8a89268e321c3ef92eb0ca64d029b5c49518f14d1e48b9346a6d3115c9b3c1730ab9245e48b9357190d4d9605980ee922f07749b180b325660f02412c825122d4d8e07880cd092631e29b0c1dd019a03ca9afc29d1b8d4d760b0875706e94d6e13a82aea6b3032c96953578fbe207a9aac5df04314bae24a92eaa6a7177424453518fbe4cfa9a7c1690ab94d36318847681db06f4076534b8b760a7491f9349a4ca18fa9a3c49915114d1606680b101e14d0e0e78b20a6830f0499fc1df0afd4cf622b933b82e61da42ae5339823a061a99bc7bd0a4d4cd61ba82530f354cce0e693318f9e0f6a997c80910f14cb6065879aa65705fc732532981964b3a993c0c308fd4c762e2860aa5df23bc34952eba43e31e247ac87b11e94b965e780671641207e0ee857e9033207c40c52db83b215fa967c66b0f354b0633a879aa57f22bc44145518ea2154295bc22f1e154aa62e18606a54b06c446d480b81d21a4440588f4a527170c97d43eb87960faa931c6690d31496e77e85bd1e1d495e2678e56a497194c3f952418cd60b1a918c1130d7a0c42912c04524ad0c1e1e78306859307ac164515f87a24b3a7c2ce9b22bd3b6676c8f84a43b00e49125219869648628aac5b724b52cae2db926295c7075c98e492385c24552490c57325c9247e3ad924a923b0a6c975491b87924b6a48ac3d125dd244e5718b2a92230bc4949490f83d64ada483c3c3255124060f192be87db0fb496048538c36214a478c28b2549234e3f0869e91a306e490e48a3807e48c243ec1e3248107c60f181f087bb0f0c1ee42b987920ae212dc1e704b509660f3825888ab0fc422a4321878e0c82102c1e5040908060f282008407079410141ff83ca07fa15dc3c9057511461f8845086470f1c19141f783c607da0f9c1e303e507e60f181f8860307a418043d987860f621ebc3c307ad0ffe1f683fe894b0fcc252440d87de1032250c3f3094112a61f984a889470fcc251447f8aee11fa413c87d104d21ee43e887a909b21f4426480b90fa202a0d8c8d30361208e46988229123234c451480991a62022437c8d311212076469881c906f21bc41b480590de201242bc86f10ad233646888cc914f2344453480391a2200a458c8d1116123be47888ee911f23c4447484791e2211a45dc907117523ee48a89129187245446148b5922a22d2434c91510d1235e48d88d68fdf246c3f748b7923622da44fc91b113d219e48d886690b3246c42c48e991d223ea465c8e9119521b6474886c90c323a443048c99202232244bc901112d214648088508fff24043ff48c192222302452c9111149217e488885e909f2444427482b921e20aa3f2c90f0fc922a648788a88f5b248c3d64919923a1eb246dc9210f59236648f87ac91af24643d6458f91b2163a46ac8d70b1d20ae46a858e9053236c2c741b1905206c2413c82b03611fbe41381b0801f1fbc00747e98fd2003a3f2c7e5001d0dce1e2837286eb0f141ba45518ae61542287c5750a1d14462ba8510890715dc24144818aee1202227c3f1089d114e1f88452889b0fc422644a787e6129a8e8c4dd23a13d261e68f4887d7077c1f54c9383da324a973c3cd25cd4bce1fd92f2a543171c950528b8bd24a2a961c61b25854a3e35e928ea46f0fb491b523f8b7648fa992c1d90af949ae1e2926aa4370f4490d53238b8e4812163c3d1058d09b60f6826c84e307b4138426f83da09ba231c3f908c547ce0f791f2866f0f3c19b433b879e0cea19ec3cf067912d61fd84b487130f341c44383879a0e0a1c0c3cd0701086e0f5821a842f07ac10b421d83d60872139c1ed04e50c2e0f7830a861f07bc18744bd87f612f225bc3fb096d08560f5821488370fdc20d4335879e0cd219cc3cf06711bae06786ea862707bc189430d83de0c32188c1ef062109d60f68274883b0fdc20e441987ee106220ac3f70829105e1fb841689770fec25d43e587960f921f1c3cb07c547d633491f4a6130fdc98452d583da4b521d9c1d70765491e0f79246a47b0f3c91e464183d61902990c5c50dc54c7e33586a0a63b02c4956531b81e6015c10c481b920e206a164c2150436178c1645319821204da98bc59d0dc54c5642e88bd91a622f242dc90710b54c4698886cca62719ac34d5311910a23f2987c1d707d14c3640988fca617190c32585aaa613017c2f4841ca60f034c067802ca60b398c812817d1bb9455617182e515493a6e74d84c509be136c74c4e9ba2aa134c2678e9aa2ab3ae4273915489730fec25c530387a2032c90d530189a6455a97fc5c30c15209643e8824a5fb4bf452082e914994bf617382f317654b960b08757093e15427a4c75f07053d169728f451c6e13347a44bd38bbe182a592c6670cca)) (q (ReplayFast.packedGroup 6 0x50419053ff83b64fde1b093f6a7fb04fc378850ea7f73cf41199028a7f308dc78553f78fba49da9fad3f51e4e08cc80953f5848208ec77c526d80fe07b493653f38a6e48629f8c34b027a1bcc19053efa7de0a7414b8f0aa7df377c1488db4a7db4fb46e782911b494fb614e82971df14fae6fa828f1e5147b67bc9077051e38aa713d1ed1c4e0a741488dda9c4f41b41478e26a7d3052c29453e78de21c6a9f2c111021a071a9f1c2971ee94f861e68167038d337e0b3838695632ac424a849919bd2ac65638493156126ce138866d13654f7e33a80d7091d342e1418d0aa7bb3bec6e882831f614b4e0a092d2a7b70e3412a935ca7b3064c90953d786ea21a64348872908f01fc422c62304e10a8612a838d05422114423928710ee0ae43cf83daa7ab0ed432c80bb05654f3e35986e68c1f074c95787cf250e21c41ee460d8c1a164430753cd81a6084416553ad895614920b6d3ad02da0c2a9e5c04f04094b6633a92d8a75b491c9d6830ca79318ac13953b78ea21e029d6c6bb0ab54e8e05d83ab25ad058e0b1812b2746067405d83b8a747058c095819aa743041c18553998296149a9c0c4bd0a0d4dae2129046a68b0b2c104821106cd4c9e98382caa5cb0fec1fc8558817f197405f52d981ae0b2a969c6f5063d117e41e92d501d105c622f81710ab94b0600e812e9033115c960418590320612450d38111414b063d787b30aba06f4246524b86b649dc3d887b3182547d64128188990f086419d4c85904a1dfa63cc045017931be12f879a987706f42ae4b21840e0b1c16287bd1641304e10382cb1643070419d4a898bd2017c20d49b1874a4e62224c25d01d3035c96040af96422a240ee8b21151211240578c87254e31bc07489b101664b4a4d8cb21151211240578c87254e31bc07480f101964e8461d82cf182502be5908a8901d202bc9e48c6f05d2304c0ee932681d303a49c489b081d3321c0748a89190a31e44d88c8b83aa4d12642c493015d2de61e693b693632de49e48c6f136207742bf87d519160e743ef8c870f66112481280af0aca32142498c7908ae4ad2571c1bd01e526ce316848c93632b8c5448449136626c40748c870fa6193c3cb87990f721a642e292830bf24b925e7c6510d3d2b8e6458a8916f24f24637839d01d2321c3ef857f036e2b8c0578565190a47d49b54ae388924092074c499015f03a45e781d515c64f24637924b015e4b4e60982cf24fe30ea925cae3179e4f2463780e903aa11249568c3b05ba0b3c9d18c8698c313f42034ae381d22f3c0ea8449203e4b4c6098ae318de0e6c1c68c8b18c2059c96c80ef013a492c93f8270a6db041c09a4ae3a5a6304c224901f01d22f3c0ea92ab254e0fa46458c870f5e0e5431a8c6120b6059c1c3862301622b8c13880c701e14b4e0748bcf089202bc8f292d2979f03a42248b7926da4f349558c6f275a304c1cc82cf05c20ba461d8bcf190e032c33587d324361a84103824527954eb607480b308924eb49b653cda79a4f3c60953d38b26168437353d184e209b43169366a79f4db45bc80e908924aac80f839918dd4f3607480b316f211249ced01f1bae060c82b536d99162de40748449273a4db460992b1103e31bc3ef82e9190d4db69e48c6f073a112407480b327424db464353cb98b242aa9cecb7908924f2c1ce939ca797112480f53c7850a3f429a1ce1922460a647b052c3904621e2074c0e9279231bc544844918260b9c80f839916f20e6c9bf8c8aa497188c405d05b05363c0a403d01f1bae0a6478140e9a79231bc54480e9100e02ec17993c7190d201e05d8c6f26fe0764224901f19160e4496b8c6081d34f246378a8901d20bcc16d8c871876112e3ef924a81d32de413b93c918de2a249a18449203e0e741c78c8b18c24f2c0468807187609747dc92d9037a05cc0b7879b190a1974335866f0cea321c2318c790f9e412c061844b258603a4405883f1012237c479863f0b5e1a4a403ca8916f24f246378449203e0e74645838f18c24f2c046875f0faa201c64386510f2d4f2e22493aca793112495853c788924e829ccd39f04ba0fa40d981b727314d1e3dc9346a54f1f84953528981524a229cbc15d272d4f160b1816500594e5e1cb9396a78702cc15952ab83b64aaa9e0c163025606729dfc7b10f6e1e5a9dec80511cd4eee3ea875f0f2d4ee637f87c2a76f1d8c1c293b58d6e1f0a9d9c1d727631f841f453af8fd620ba9d6c65905654eae3d982caa7531f9441681f8a74f0e743e483da900f11249588c6f05e61f3c0e580c10cc24dcc9d2880b0732201c3188c13250e4abc12982aca74b030416d80e8a747304c9d0c65305654e7e12e87af0f660e1c0de9346a73b4ac4637539b84ba0ab29ccd3470f720e1a9cbc75306e94e563ef857ea727188c13753918b9a101a9c7c28f1b8d4e363e49386a7171f8435053898fbe4b6a9c3c3db270b1e0447dc8fb10e54e0e103833b0382486a9c0c8bb0a214dfe3ea92da889311245908a8926fb02c407741a983b24aca05fc0bf03524cd2975c7cf25d54d8e16282cb0cde09ca99fc7d5267d4c9e059936288934c9c22493698faa207a9a8d1fd06754d060628480a64f2a24590c0691641245e3b4855e81570aa4077409f8156027c016447f8ca61a72224cc8b16f2245c2248c870fbe4d043ef838b0ca6) (q (ReplayFast.packedGroup 6 0x376ead080e301ce376aad0d05501c2385aacfd5a92b4210c4acf55a9ab42567cad08443226d23ae30c88eaab3f567c8a755a1886e5682ad3d5a70846107c8d755a7a30a10d48bb55a581fa48b2ad1c5d50405568621e842522e5567e221842b227956769da8310ab3703340e3559983a205624b3c1eb07ee17a4941496592ca259c2d55597839a074c0e88a0aab2b15bcac9c8c9115956465b98c67023a2c52ac7c49f0ac63aea9bdc65f10f221dc44888ef26f5563633685aaab17115cac4c8190afe06cc0db855d0f721232ac3c0c3092e197c240558580fe09caac1c7b30f721e42ac0c7d10e8503c60ee80f0a66b056c0de9334aaff1aa417f54d181fe5342abec19700fe0a8c63c557b8d661b8a916c03f245a07daabcc8b7120554762a7951d29754a8e0f188a32546214aabbd22b2ad955d60cb8c78aae7134c3665571803a0c3aab7d43103ed55b601f8124aad708e40fb548d84765232ab4c07f04e1080615a8200a913079c2d79488aacf02ec8e9556583060262ab1c7750d8d55861da8132826f008c09b555f8d4e1b32aaec3250429556e32783c0aab3041c0975557807616d4147823503e955562da81f4aaa7188c1395551802a101a007c3f12a920404007554f809255362e58406aa97188c32d47ff8ffe024aaa4c54f29dd551e3599545820e0c4238bc71711b3241446c55438d4e4c34919400f915e003aaa0c6170a9e1132a9fc5cd09ee50baa9ec7f1110554ee2ce830ea97b0a2ca5e5505aa0a221aa9cc0890c5a118aa9bc6b3062154d600d80bcaa6723a4363477d91f61df2a98c01b08c5530e02194c2aa5f0cf41b2552d809213e409a530da61a1b3a977c3dd25de21da947c3fb251d54ae3ea9324aa531bc409f87cd06a20f74a93c8751176241428884310e3d2cbe1ce8397165d4e1e3e48751270d549630b94c98b72532294ec0fd0d52049494e830081db06cc07655238fb6207a458c8131162049429b84a4aa430154101483b8bbe20eaa8fc29d114554762c684a6a8ef01dc30b9476aa37049ca8cc8111001545e45688c90ad5545614c81f8aa27167410d551184e2166c10c550f81c6026aa86c0770129542e0b4855e90770c9410d47e990761fa2a84c325061d541e285854aaa0b20540925503894a1b3428595018e16152a9f4c70727d153fe95f83fea9fb20d444294fb808617041ff54f987b2536c38d54f78b7e1aa40fb82ff29eb03d441654e78b82010ca7354ef820253baa79c5c1008607e2a78c5c128e3010ca3854ef8d56129aa76c5c90dd153ae0388274a9d3003418054e784ee51c6a3881f8a9cb186431f54e38722302aa70c7390dcd537e39c86e4a9bb1d0430254db90f62432a6cc7cd07b9535e093881111060ffaa6ac59329a7168437054d18a9e129aa67c7e510195316a6288e50c7d533641c8202a997186431d54c180865302a64c3ff24a218eaa63c22303ed53164429236a98751c40fa54c183ee51c6a388834a97f0a740fa54bd8c322caaa5dc0770a9e114aa5cc1f324ca18ea475c075105a20d4418883f1006493c12c809524c218ec31f866101c21f1c475891aa96f0b441738c44a96b1fec4448450a9670b7c1798b08a9631ac497154af8b8a13dc20347b58f6a06e42bf54ad89fa04d2a55c34314ad52a639a8604a94f170ca52c70b0c09528e15982ab0c4609d2a50c34b06a2305aa4fca5517f20b6c605547b879a0f3c1e8826f28f609b2a4ecba505b62eb2911d22302b1526e17982df188132661a08c98a933220c35488e90d9950b6a168bc0a92f168437153af8022007409a45f5a75e17d2a4ac30d0616167400e821ca92701fc13a549180ea0252a47c62d011209d2a46c03510f9522ea189154a913186441554878c361142a42c82d03ed520e50a8345143152064588834a8ff0f3c1e8947d8bd2017c10e5449807e0544a24547b8b36006c10e54798b7607e49329214a8ef20b441a88311112200c9278451012a125c31d547580ee51baa39c0790c36114aa38c88507fd51be41a8803013151b6419946b91d21b22a34c6b10dc1519e08986bd06254c8e02493228c73493c31c546583e2518ea298094992333041a58c90a8c30f341e89446983730841a18c1aa8bf0f341e89392a8bb049498686cca8b731b416d8c38a4bb16bc92e54598d660c32a2bc38f18c5515603a8098a8a71ffc4184c6180923182a28c73906c9513e2e38406a89b1714373544b96e62dc41c88b7aa88f01fc13647eb905e1fac418924f0b6a0a443419446a8930494915887ca88f18ec2c485f4a88b03fc2df9443807e049491581f6a883144c974543f8a2650f62ee841aa8771aaca1cc101094950de084813498c31734630543583f250ce366943191d220caa17c049080d500635486cca62b1bd40a09401262a1442a16d42d06820d1c58a542d95c20d0c5e253fd8a6e4ff2a15c3c50ea6235aa14c85910e14cbe3e781d305e64cbaa13c1ed03d60b1aa12c7d90c061a6a9dac6bb276931be016930718dd508e01f81f0a8431b5c36f92cca83f1e6c1658261041616aaa0ec7b10a4d506e0ee87df0b01506605881d5033d505e91c81f6a82b05cc3b4855aa8271f4436d8746a8231f6c3a3540f818e0324016540d8fb64c92a05c7d50afd50263ea8659075a1e5aa03c705067950163ed857ca8070ebc1f454018dea) (ReplayFast.packedGroup 6 0x4954946563f85c20b3462255f5abea248c526528d8cea1f0420e928d003658fab23c68322a13b2e7659646ac971ee43d9865d14f2284c0578a7f0de61f2c2f7853f09261c7c48488ef0d1a18d43c88a8aac93468434191a2ab5719d4ad552558cea1f0428d95ad0036034c92a4ecb8d121a1c76556479d6a1a0c75956438de604f4952563981ce3d9ab0bc0e11b5954d60089534a8533044b0b83eb012e58e43009619285158e65d382ef18153c6e78d8f18ac6f063c05e4ba5974a0b641788a52ac0b0114b025617812e026cb1c83df2c6e0914b0b964296cf2d9c95056178b261644b0b5643ac8658f2b22c2df00d22bcab21c6870b8e58c4b0696418f8219d4970801b01a658fe02e9255a6c64954162563da54258ee21b8f64ab5756b420a801b01a656ac9b1837d05892106420820286570cac10d4ba594820b7c5d2561f80d2587ab1cd61514b158de3068741253d58ceac183c0a53f171cafe8687253d580eb19842f08763d0294fd29f08763d7aafed6032541025eafe80971ef157f634195fcac6b150c20a5367a6ce3de25fdcbfb05be295ab19cf47084a3d4ab18d29f2c5f10947a854299e521a1c78f53f1a7e250a41ec4f1b884a3c6ab16c34515ed58560ee85930b224a64b0a4cdf8f96337ab15c1dd0b0158a61be808726c5589e50782f115b9589603f82c4ac4706dc0ca92170589588657c82f3141d587e0368a40ac3b587416e82ef174958765d682d917fd586e2f98bb2ac3302bc605835115e9585e940961581e6033433b5613886210f489f561185e6298a601ca6305be300ab07c0e11c3958365fc82df14a958160cb88dcabc7008c05e5207a40e0b7c16e8a5aa40f2ffc1798a5297e70bcc5324a5998160bcc52a409b97e6296404d85c51e760a54608809b0b8a025a04dc7b90f661e4caf18295013630cc3bb8f7b240e10dc7b3409b8f721ecc3c995e32c0a1ddc04d56098de61c7a04dc2951829025e3438f628007026c0018096ac0b1a1c7b355e3abc63ceaafac2e705c62f82af1c5c726eb3cb4987c4371e6549169228a5b05de2902922c2f105e62eb2602c437224929665f985930f721ecc79e8c050f2629641f28f2907aa302c13d92fd1de601fc138867518ca57d42498f64a4230d4c57c4c058b8a3de252ccf3d0b2a164c3dc87b30f26484452c827b25fa3bcc03f9585248a301417495f4a48b1ee43d983e9261e0d6c0d981db017a4dd41c24c059e7a1eccafa8f3d25fa0bacb044b67884a3d5a46cc8d90e3d29666088bf31e7a1ee43d9879324223de42ca95e31816091416e82f314b22d9c9228c1496cf164c2c8867704e2294c60280cd00fe0e7407581d516cd337e379868d0e3e2ff648288ec94b3296466f960516ce0e746024a5994b25834602839117f9583606582c494b329941c88a58abc71ee43d983e9261e0d6c0d981db2bc60e1c1c2830f002a485c6db960b81c22952b04cc71073e2dcc0588a7ca48b0e7452a924501622da2b02c387037a0b12908cbf324223d34b028f78ac0f23bc34656058c1a1d04b01c43b1ee1580663680af06a22c7aaffc2db180157f63448f64abf70afc33b55f1abe22ecaafcc0cb03aa03ca007c077001d533ea678126abc7578c79e5245a48a032c60580eb073a07545b455e3982a30241c8839718164c3c5b44bf38b2a164c3dc87b32bc61a245f995fb2bf24bf414a827f1dca01fc1388675086a3cb42e6840108ce1e4c79f8f391e621dd46748ce109ae1394265847b1e6e38d479a94411e5d57ee2f685931e7a57e413d92fd1de601fc13882bf04952fceaf195fb17e60a54afcc68918212fce2c995f92bfa4bf42338bf2abf31a24afc55fd886a3cb2afdc6891e7a57e413d8ef31dae3b7c1148bccabf309045d955f78d5203f418055f599120e6c1cf8b77261e31b2aefc6752b594d9e2188f56a5fb4bf414a82931b6d4bf66d382971e793b5e2c985912bbd2fce3dc87b30f2e3ce479e868304fe3b9403f958504e20afc76b822925fa2fdc5b1856526ce2fcaaf9cbe5073e2d72af8c5ef176957be21e8f4cabdb049caf5c00d013157a60ea80eaabcf03f4abf55e585da307aaf1cf332bc60a547b255e39eca1a0c60855e1887a454aaefc2bf0432577600d8270abb7021c13855d99eca0a5479952fd81624bf49878be1148e0bac5d6537b89324dea007c1e9001d550e2699542a97316eca5c55d78a925012637d42718dd507e966941e85430b3c150534581a64d12183c5a7060d558e2db9562aa5314cca94550f8062543a3f5c2350fd551261219448a3db4fbc8f6537383a64dcaad7c5d92b5d52fe01d94beabab00fc0fb54d1899a5342a8fc1e32a3d574e01e83fe8c1f0bcc30753a583a64e92ad0c1472b4151062779440a8131d7ca0453a7839a4e9a959c1db2565214e0f388529147078c4514847854e211aae8c5492819573e7f482b71f51573614682791fa1572e1dc95c98782059c1c454718b82138ca3853998e0e4e62a01c5d90bb61f0a0ebc1d72805571e03f807b0f35571625591faab8711ac07755c183b215eaadfc7bd0f721afc59255bd88c611b2addc59f0b2e1812adcc05d082d56de21b842b227156d60dd81b5033556ce259855aab63189423155af8c3a170c2d555ad8bc21062ad5c7c10f7a052429395a980b2071aad0c20d06754fe611e824327f1)))) (q (q (ReplayFast.packedGroup 6 0x15fab46d5a722a5599629f813f2cc95a061198f4aacf309041198f62accb102cb30c6f10a21592e09e8158830b07240c28158ac6359e440b561d8496081c1b28250835b06b424055ff8bde481e29f969698034a349038a612bfe307a5d9cbb31ede587460f82d51801585621e84311e81583e7a1843d1ec52bce57c8af305ba2bf2a1cd43905a60ba4584543996720b3c5875417a82e01ba8bac04307fd38ae379834b0e3d371608781c69b6f0b745fc476f8ef61ddc87d468bad02092a342c76f11ad026eb0a809a8b17175c206409b813659846db858b0d1619d4b26868498070adc7d5468b813659846db85930b2219dc34582911b960a3cb464bfb82960cea52ec5470e9523ae6e284311b911a2e04d96611b6e1a16608858b8b160bac169963111d60fac34286010b8a162c175964b11d51a16b32858b8b5a087c342803503ea20c4428882d0d1623ac5fd868707a6087c2c985910cee0ad417a80e1056a171c703843b1c2e162c1238209084a56b4706458b8b8e381c2e28e1f115220e410f85950b220d6c1228dbd009e080c2c585d71c1a4b8420a801d0a16144c1878e151bca133ca1c468b8b5a1a142e38035043e07d4418885111d60f4c3458a5d17f719d4b06468b8b261644b07915105ea109415a91750cee1214238468591d60f4c10f85ad0d161a1c342868303e620c44288e1b18060ad407082f48d17092c0fd88eb04a20d841ad96950d121a2c52e8e2b0cea03845fd569591d609441b09694ad2f1f2c90c5695ac1e46b42f78a62ad27010c0fb54cda99a20b2437c86f11e523ae47582911b960a3c946968d857e092c2e38e0b086e3872b22c5390d8a1c82475c8eb0b8e11da475c5ad240e19d452e96450d06092c0fd82bf043e386c7f4803511d652fab22c21f1c3a5a34b0796749b6f4de46db4c0384a2092c1ad836103f659145fdcbfb180659f450756918c3218fcb47c7752299592e19f835b2c955a3612582bf1fd61a247f8568ba2ce10948c15689a35a10c48ba46398c7220c2003c8df11ce20fc41b800703e936deb4294b72d0a4a3404d827905220a34b3082e905d619d454e84930b22449c7f582bf0496171c6db9687a2a210948ba55218bae5482b42ca5918215a0e0da8580ad03081c1b24a5d8932124c52e567fa17610948644fdd9fb210947ee567d8a7e4862b3dc42f22e559e642c8320909f213c41781f4acef07341ce890690e7230c4394bb39ede58745d9567580764edca4856738076000c9dbd45303e947d60af91f5276d5986b3096718f66207ab37d369078159b63a0860c912b2254229566b807e07d2b34c7410b01595eb2b9658accf150c992566585220a3c8f686891c39598e0d38186acc35964b2b965905ca0bc452a5659abca2f32b2bcc1105c62a1aaf2cba705d629125d2d5f5174a2ecc53082d71801491649192451766579453055df8832034c16253679366017caef4ed79dae0bac9b35653a96e593e174964185d629f2b1fc2e905d62a7ab1bc2e905d62a9aafec27f1dc550a662682d1158d3b5e0578a13069629e204dc09b07d63b5a9b3c0af18ae0d2c58f4ed7813650a4b1b824704a2171c2c98ed726ce57f49465367857e10dc9b3528da51a0ba417582d314d543f687e90e10d06437ab1ec05b043558dea149615124557beaf78f78969314cc29c8b4897d359845f45367a6ce3d32b19cf4d2c4b0a5c6d45623852e3d5aafad64f05d60b4c1728a42924757d449182e905d6291ab01cf65052e36b2afec5c70b2603bcab4965f2c7a10dc9b3c27f1dcd3d1e7a3844108763d0a7a3cf5f086e3d1a7b7cf6f05d20b4c1728bb8a4ab10c46d5520382e60e2204dd61501353dbeb1f8be1059e2efa4d9c05f04310cae02d832a813750a404d89b31edd36de33a965324a926ce6db89b326ce091494b85c70bda164494686752bfa580c14b92e124aa0044b118e270876480a9b3c5c71b6e26cc2c895f52c9e0f7c306960306ba47dc92a4f6f813650a46db89b32c664d9cb1b8361158e2884b12853f08863dbab1bc09b28524d9c1258db7251a19d4b2b5633813650a49b380e72c4b164c76b824aa6cf36dc4d992972be94a7e7b8827f1ddd36de4d9929f012d2fa6779827d1b6d2d9e0679624936758cc1ef8b670b2626cc2e387410c1a09145f48c770cea593263bca87092a31da5f4cf652cbe0a5c6d695692c8258ba4d9d63307be164c2c887c117d20d6c12596590cee0874008801b00b6015c02f89b3038e4d9cb1b9661852e09fc6d04ed79eca597c14b82bf2ad236b25f4d63307be2d9cb2786751dae2a1c171849517d13b5e2c88f632cbe10c476b92551ea14fc63e681d127e1597e7b2827f1dd558ce5b3928d2bea1eccb2c85c52c664b6ca0583c0acbb0744b2dd65b07b158beb178f42acb7536c38f56598cea092cb2bc209057e56b4b2ad36704fe3bc42218eea96cf59541ef80970e820b4c175860d048a2d9cb18c67514cd2d9e04b85c70b26164433b96412c621a1c5b35631ac623d92b2ac0970b8e0b9416982eb05d2291c53582450cea2a742498f65052e58c46d696412ca74b840089622ac670764b195629837a58a4162565180d22c7ab27d64f149a0b34539564f85a20b8c5df564d950e0b4461c451b80ba146c20d55ab8836567aa5bcc6d05ce2a1a946d4b7154a0b3c5395255ab56) (q (ReplayFast.packedGroup 6 0x102c0d685109dbf189c1384ed1844e3b7c13f8ed09fc3595413c82911fe210c47f055cd810e071a8b5d2f104392b8e0d98ae2988f4ff424e9414954713fc084812e8a0b23442824a6d805600a49b78b2492635734799827b1dd524be1a59420818b59c406248bf86a2549a0c2c3512e0d031606296bf030a20969bc84e9a2d60b441738b08818b061462393792d7e026c3dc87b3251a29d43348667125e0f2416882cf153a2aa449e893b018a1f14592938914620e7c0e488bf153e04742b386c5104a2a8c2bf81b30ab612cc24e84e9154122fe0e48a9d0aee1ecc3de96b90afe2a840d99665027e12c445f882702be2a8a497d6bf251a29d404d96f3126229ac4978a77164a07441a8969f10ea22ec9c48a2914da29bcb83c53d02b129b6946866914da199c3de96b92cca29c2b79d7072d7d311e0c296bf267e311cb79970785ce30d2b79cc47030a299ab6cc3d910ea241432796d70d3a1b0429f85ed0e39311eb5f8185267e4a3404d82d1059e24ec49e8b25188e4e245184c47adb205dc33387bd0f82247c33487b90f66193c2bc95830f2e502c2a586b30d620edc0d981b507125bcc2944a75ae0e29d41738c46ae0f0b441678aa6ae0b01a4534570387f650545015701836a0ce2b7eca6f05c62ef2717ce2f04fe3902a5bc54b0af1061694c866b2dfa0614a5b96beadff1bc409f9223a4461c7ab7ec7b3103e5afc17582e914fa06163d9881f030a19ac58f81852d7e0bac5094185815e1ecc40f866b030a5b7e0348a86a8431f14a104d9d85220a3c6ce4c559c860a4476741858f66207c0c24c518a7e3144b5b8c54a843072429e811d0d8a5b7a0c2c7b325b65bf41f5833f25620e2cb5f82eb0cea1974b7f83a9126a29e453f8933145629ec09e853f0926337c0ae8631052e50840c2811d15015bfeb7e83eb067e5afc17586750cba29e453f8a8b0a7e124c31a8cdeadfb5afc33586f52cad5bee08e8bc6adf309fc77253eba7da4faab7bc7b90f661e52b2cc29104f2393a4ddc95d069626eab2bd65905ca595ab7ac7bd2b4248f40a595ad11a214a2b79d5dd08315bc63c786e8addf224443c56ed84663b6ab46c5d90c11286e50d968cadd711acacf56e983d6091ab5fd6bf15e95b9e3d992daadcb21ec0e883d8adc716742d08676adc31f34b5b5527827e1bc429f81d10f9a0e74a938906904706d42bf481b8296152a0acc11d03a20e742b3890710ea21e440d882302b15afe3d9881f2d7d5b7e09e86f31dad5b765b4838f1811051e19c8337028e0862aedc3832bb60e12b6dc16f04e15b6636b96d78f721eccb6856d5838203cab66c7b90f7a0c14b66833cada706cc1f456d18c9e1e42b67c54727315b360dd8388ad971b5c3c856c98bde1c7ab31c045025d246630e865a917307ac0f78336916b189cab44159acc60562274c53d27fa13a445a88b89187230c48c56c78bb2181ab62c5d90c0936de6db8c0aab1b19c4ac656b98a865ae238dc7c50d8a1c6ab61c1df27ed5086a109582ad6f5adcb3256c195ea5afe0348a54828324140a086c127cd5af61af8246ad77081c12556b9895a5286292852102921062925c3fb07ee148260dd4a1183523460f783fb0d7a16aa37ac35b2496081c468450f868a58220a0c6f502821ee43de88bb10b6143a7aacf55084a3d2ab5bc6f1116e240c38f4481892a030c240561b8bde586ab55d6ab15e94b4e8ff85268a1f143c969849d05fa1afa390c6b10dcd1c76390879d0e39597e18286bea53f4a7cb2f56b5986a0b4453e56978a4e5a5c29056b3810609c2b58d1a12296108c8b7529f85225ac27f7cfef253d12060a08480904b1d440af877f030f20940c356b19fd609e47b256a78d8a2f1ab4fc39b06a2241a240c40b0dea12027f7c27905223fba864d0df2192108c85d55a781fe48b250dd5a722d210a48a0409b94364d5c04d56278482089c1198edc9437026c50d8dcb8bfe2ff25f4cdcb17d1527636f9582a2d728441678a189daf488c38d4bff86ee09ba5fec64d0d39294e5fe8bff14a60b841668a6a94a7296c16a8a5297ff2ff45208a43059e291a5fecbfd05c60bb416b8bfe97fb527417382d117712fe67f4843d1fb12e9e0a5833c9437026c50d866b14b1286e04d866b1435296652c82e3059a299a52cca4505a22eda50dca55174e0b5c5fc42d3a35e08d47b3409b97fa2c7c3d9881f2d620bac169809b0b92170c52c96272d3e1ecc5fe86310cba288c50886752d4e286c76b8a15092645aab58cbfd15e945ae66f852b22d55abe0a0850eac4f2ff4b1382e505d659c4506562797fa59c4b13536396ce4d8ab56cb77023a31f2b55cb69023a303ab54c2d305d6299ab53c35b2d4b081c12456a38f661ef4b50c35d0e892dbe5b7811d18a52ff6b388bfd2ca3594454356999c361c4470f4dc1ad32369413c8dc0ad330a3c13e8ee299bf17bc66f561f882a567aaf2ce1b087a381a5fed6712d32587c17295e48d1b1a345fe8720ad3f1ecc3de83610e895a7616982eb14e95a6e24c849314fd5a6652c809b0b8609441b080af14b259c404d85c3049607ec128835b2bfe301c1758a78ac8306cc2ad48a1ac822ce2240c8a1090159061738a2099370d441a18c9a9b630a341498db094b32964b209671296d59066088a59ac8259c41748a58ac8359c4b208a58ad2f051425d56958f66) (ReplayFast.packedGroup 6 0x266416d89a0a3ab5c1c5098b052e0e050449e894723a949be534840708ed475654880af145629ec53e838f0f9a5b62582c0c5127a050432883ad160905069bc81409897145c0a641418282312c58182db1629372ea6d871c98975c1c5098141a6f20504b838a2b16e60b6c5b6414180d20502582c0c5003e0aca54bc0e11bdd0506057893d003e5c1c5828b0b14fa24fc4a380c5152e0eec49a81410ca65c2254bc0c5126a2a5c586c1ed05552a5e33286670cd2061453f85770392241c43885ab02821f1433486670cba1ef45408a7b2d7250ac3788a82828307244838875030a1f1433386650b56241445d86690f7a2a04b5c8a830a6e050454b830514f12c2e6e5893c960b5c1c545493f927e29f202ac055040924f6b73893c9583076496b4a9986b60faa518c567267128be5178a31072e2a6254bc53727fa4f9c24e86c12b7d29a6a4e96cb1649007e534801f08fe0312517c391073a28ba534c0c5017624f60628a69127a516c8ea4a6ba93629ac65b4a9183a207245184a69a6f229a2546c33f07d529a6a2d8a6894d70b6c6244a69ae0e02bc8ea83eb06b64a5c2958a13018a4ac41d2865d07d60cfc543926f0bde4a5c2a18b0c929f253c54f4a1fa1be1c3c871495da1b6469438891a0929f2adc16e8a6e927b0ec49584927883214a2010c6590f2d007e00f83eb00410c1e0839662804324f43de801f004256842ff8927018a253c183806912b90c1e3de88b9060d253e3de88b9129e0c1a49ed45b124f007c3de80212b4217642f6970723aa17fc58589470cd21ef445c80c5124e24f4183cb251172029c05c8306942b044c25d494d884a431a4a3c0af14fa0d445094945a2a610948bb40218f6600842958578924f19a43de89450a7e24a44938a1f1649251633487bd1446251c4a285350a762c9456096b91571008653486690bfe1a5406287b90f6600842bc857f0f2206cc05380b9295e11b4ad881390d6224de27686e6804324dc010894380d22c5249bc021015e29a400f93890bfe17b450a894c80435c1c53e970714d202bc2ff801f0bb217b40109389127e565c49b894294d3007c2f69707161e31340348a69154a312c5354a69a90629a24a7c2db00d2253a4a6c5d90bda0b6c0e9894d159a2c14588839d145b1bcc1a2965a942b5c1c16d94832e09250e50c8a952e6e285249bca8d0a7e19a43de9483126e2a5c5168b252a4e0e7454896b91285520e3e6967d284307ec12340218042091a2c5c0550b152c2e2ec85ff0cca19a4b7a4a6994d22a4a54aca9529062a361a8834b15192a565538a2306862a5200fd379018a02ec00f493f95160e74515401f961652cc062893f0a86508415186690cca17fc34a82450bb21ef41b296fd02960fdc20c952f003e4f3c59295832e5d250e4a187cd03a25cacb2d88750de624145479645152d508649f8b0b0cca17fc34a80c5055a17643de971d07ee5bf24a1ca8d15522a7ca108a30927f2c2c2ff869529660914062854b12860ab4b70973d127e2c92b9ec7b30f7a07bc411952eadc35b2cb9749438d2a5cf449fc3f907ea11b249ec943127e24f44a396e112515cfe0d9857eae7b17fcb8e56fd86ca052c9f488d12a5d58263e687cb154929a616e8a689617031405d93790bda52ccb7e97131616516ea2d82f305be30d2585c52b067e5c1c062865d23aa0d6c9588b0b074a02bc5868543142649be53c8a2b150250845454b0d815e2a1c3e59609120629e45418a8b14f61bcc2ba942a96171ee43d9926e929b19a43de894f129a2c9429c853316165ae458652a3856e4a8ab9dc3f52b6d287e29c8533143a5ae450f54b38f6615e2976cc4d0a7e2c3a8ead707197f299c5438c4b85ba29f2621c6952df929c662191d514e1310e62182df05b632fa621cc4305e6312a8eacaa105ba2afa626d4b323aa330416d8c4ca3ab475497654b3ae762b1a587cb0f2966286416e8a10ac131c7cb0486f115212c3e59c8a2105b62c3ab9dd1d5154d3d4e2158f52ae730ab41f4807f0366326ab9bc6f32cb55cd608484feae6748c4aa38500ae3b0d943d987c10f72500c3de81ed0c4e01fcb8e85ab060a326c0dd952eae6306d419d5715ae2a436ab97c3bb2d9a0d92b65c7b90f665b2a568cad5068a2b424abc9bb068a255a6e2c10b1b89098e131808aae5b021cb8e572b8f9a0f62346c5ef0f961a32b94c6e70f2110762f0841cae4f449c3419124ae4b0c9412557238d660c3ab90c0cd0915317e62f8c6cacb71f34b2d40618192018264dc7b905460e14b8e4b2996520d1459c4c9199363242b2ec7cd2cb93e86028804f1f415c6e2578524ac935c6c221842b22f5470eb2486890d0e470ab8fc17f2ce554be122952e99cb111421d910a96a744b421e910696932d2429a853f0a7633925a4cb49169a14b45a9571d8c4e09d2adbd5b7229610948b7571ba34210c48b75719a29610f48d05717a3c6092ab8ac1511d5d5c4e2e296c4ae23171cb62570f80264d6ab86c5e108295bce2c896f2993b330c5c3839719395c2ead08306a5a7492c96956d5836a5b52282c6b30a095c260f682aeae0f4d9406256fd8b865b12b79c5930ced5a7e644839d16ed317e5bb838f18bd45ae3e087b90f6645aa03ec389077501ee03e807b038d59c602380bcacab5bf41688a4a9fe3043c1bc830a8a23016420c41ad8de2))) (q (ReplayFast.packedGroup 6 0x26eabdfc6692f7b1f7c3505661827e14dcb3057bb8fa21e42349c7a70d255b2e28f805d08352f8637d8526977f011ca274a6bad9641ac21e90329487290c5df8a4d05b62f824a7ca6b129d5b2e22296caaf73188423157b7882a5c34bdac5e50f855ecea018604ac0f164c2d09606ae5358fc306545b8bbe091a0ebc7e303ad434e239954d08dd25364a690d2997f109481d4bb9a8b632fa521cbb905e60b745214bb997720b7c52341ad8a6606b2b4dca89059619d4b8651bd899213848de56078eb65ca25f1cbe3149e0bcc5fa522b8bde2f3263bd69b18ed23ce0e983da9093074c3e7937b07b50aee33082bb109223b63e59606835b197c3e585ef0d2623b447988bb0359047e01f81f72456047a516c5ef14595ec62ce86e6af5f1714302859d2899224645e81ad912206b2a69c5c929a6196abd6c3f907ea168c2cb865b08d95eae02c8488af531ac425a57a7a05e415c2718e5cac7f091c2ef860498534dfc3724a5f94be58fc17982e71851297e52f8a9eaf4b2b1c1738c30af47319c607838d18b9297e55b82e914bd58fe60e963f196d5e86610963719815e7e2ce8510aedb5db481a907509ce398abcec4e320615e6e2c8859b0cb54cbe24b932e8903197c24054e3882a016620d80590919302660494e31829216e81a906109a2398a18fc61f0cb5050643a887110b6219c0a0831eaf331ee43d7869aaf2f02ec0d042b1811a0ac2bcad1db203d5e4ebc7869aaf231ee43d7869eaf1f17f42fb9282af1b17e42ff9282af17180c91cc7d90d4104a6070828f247201ba091c129000a048abc4c5dd0c115e1e2e1859b0c3e4a543035785848a59b2bc1c233297d471630b829124b945fe8e2843122fd423607f80fd21195e062ec94a8aeff05fc0c18e54a6574cac6ef576187ee5d825edcb5d17ca0e5c5ed50c987222e825bfd0c916fe430c20f90ceaed3089411f8fa8a3df2fa48f755fb8c4e57eababc5c12ead5b8631896e09523073c54857638eba15729a0c663268152fe2dd94be97f71c1c5fd49b38bd226ca458c0ff11614d9e2f19366ae831a54ba04b4d869a0d3c5a657618bc216aa8f8d4830e261c5483c51efa3de5d8c8f882831bc14d7e9af97691c3a0a0c7b251cda39a5d846d382851b855d8614e9760aefb5df489b842d229d5df621c842122e5441e8968435220d5dee2108439086645cabbcc5d90ced5dde7c28e9b09ba130c75f57759e76380c1418fd2aee74b5423757718f721ef4294976f8376156a440c56911922202ba6c2831fa14bd60bf8127001a024a92bd74d24ae4bd2bb6d76d1cd2138472b576d89ca138c81d4c4985aa0bbc624576ba33210c48b65769a6be3faabb3c34517a9589e2f182168d1f1a3c4dd4f8bac4e3e2a7bbcf77137557ee2f195faa6bf5d9c142935eaecf36b41458eeaaecb2eb456e835117695d8e8f7828523e15d86145829f1dc95d7e86d844321e123d66728b528d1f23d434755299eee4cc2a43c4e107fd46ee0e895289eef23d4a4e4f6980f2521a77ac4c709b246ea75dc4df09ae131475d4eed9dea3b9c2678eec9c7f3da471f84d31eed5d765de8bdf05ba2fb291cd23903e15d6e7378e81099e39dabacc5bf20f53b767cd8243045608dc76e4f9b9f363b541178f269f3708ec1118f9aaeaf16e42d98f78aeab16d42dd85c122cd5d4e2f18218aea341ec2738e66a4b7496c2df85c120755d3eba784e709a243b2ba7d0c709a642f295bc6a90d9d3eee7dd828520d93e2e7c592b71da53e2e11d82231f155d3697a84d309ce40c2ba5c8e92e931a9c36756dbadb65d2481756dbadb65d26215843720595d1e220843b205d5c3eb879054ae8b416c1428fb8ae874104218906aae831764b9ec5c30c1140de81b9737a0b25cbe21e902ea06f110c21b9036ab375b5457180f32b361442b96cf5f04463e929fed3fd045608dc76d53fd9f2e088c78f510ba17610f486f4e9f886e3a7a5fccbf908864ff2602cc05088610f48824c05980a442ab8ec2bf1dbd5c3e21b90329c7b38f40a88f22a4f7121493d4f8780a2013c7c35709853a4d22b83c6a70d915c166d484251b55285635e8a14a88b134ca2256fd80ea0a0ca3256f58b7607dab70c5b91e9d5b6e212903cadb340142129006a6d74dac81c5603ac060a4470e828f2c055916781829d1bad3f067e09644ad9710ec81b56759e163efc1429076a9373ecc1428efc9f6b3bfc1428fb4a397472ca4d9037083e41128e5d02f207a108c82c4fc1a3963f041408f0cac8b3ec481482851df5306e60d8af8ac5b306cb168afe96ff432421a842921712b465688b7e9b971f346e583dc95a30d4456856078bde1a4aadfc7bd0bc25284b8655a19d76133c74e552f8b6a49ba4ddc7cf07b9255e4ab83511375549e07e94f6a93b1f3c3485257a4ae397aa4dc429086a40b2a41d00f20d61c4483753fd886e3f6a347c7cf0d1d4ce63e7868f11ea4cc2937c2832ce947567a496db25cd1e0612e816707560e1a0c3c1870f012dfe5bf834315b132a605980f09747042435f4b8397460e441ce8b8297472e8c1c78ca896171dd4b0349998b9255ea49ec0e11bed19465178aa8834f1f0431382752e5a020c0e34141834e0dca00fc93d271224f400f80c5028219444cc8b0587620aca4ccc01f127a0504062865123aa1994582970f16160314328970924de) (q (ReplayFast.packedGroup 6 0x5cfcbb147618ec21d942d54b3f8a8e150c2bb9485167e562c6664b3f888614ac2a1937913c6521499d87a90aee0694ac58cab167e32841a8965b00d20e445559369199d33c6334848c996716fc26587792e91278e2218405114a15dc2ba8b1d08ae32cc4f18cf119aa15246828cc699e3110c4f18d81163a115c2ba8cb30aee4de4656852b114a33c46638d8b1aee13ac68bc4371a9d278e2bb857519662c7422b844313c6345c66a9379195a14ac20288a50f5206946358cd716820d44b2d84370eee35342328d829a2f15d42bb9523168201a455649e38aea15dc58e84571966278c1fc8443080a229468b85490fb6548c66392db155a2e3424c856719a6335cb6b8d849a2f15d42bb9379195a14ac3d481a519aa31ac5a08cd706a21de4b2d4cf18aea15dc2728b4106a2488a659cb1d08ae10144528577196633c42a1854718d63334681d7e119c533c66598b1d08ae110c20288a51b0233c42bb85471a0a3332659cb1d088610144528cb31b0233c46828d8b1ab533c622184bf0956362c6bb4cb38e162c7422b845d07f214ac2218405114a1ea42bb81a50a864de4635895f199e32ac59f83512cb610ac0348779155633c46ac81dd0bba566a4afc4050e1631ac9bc8443114a15dc362895f19660d44911842b1a2d31aea0587d50eba06e4b6897b292bf15dc5a3895f28161f543ae8d4503721f0cb6b97b2963b14ac2b98c8b1a06521458e9379015e110c45285730856345c911835118d5488e3d481a5035e1e849114d1789ca134c68b8d58a90b150c2b98d51169601a49b08ab49ab735dc289842b1ab536366ad841f1a9d362e22188a5116633d46c388af08ca11a44418d4f19f216f4ae94d038a8e322a67fd3231a0610ac2898cfe9a0b360427084e51a9e50bc6824d858fb2193cbc98790991715cc2ba8c8b19d64d5c6bfcabd00d22d426bcd7df0969322e2ba857326f232f42bb8cd10a56110c3d481a51af233b424c8b51157a0d449b4965b19de0e746458b989af315cc2ba952309322af26bac3e71979358eb6286050bba123a6aec7bd090a14a26a9c6692d8935462bb85730a8633226a4c017005204c209bc013026d35162ed86ff0b5534f666d86c519b934c602484f3080d344e2148d429133011c20348578fb615e222ac5770ae601e430d84548fcf1f54b154405914a215c2e385cb080a110c6c344058b8e110c202840d888235f2202c5c70886344c2e585950b2616b42bb85750802101444c846719f2360414e803b11661dd46bb8d31105a20d441887e7100623349278cfb0c7e18f427285890932341404a9441001210346ad4d31aa3e50dc68248999ac2113444c88891196237c6988d771b0211cc3ba8cfb242a139413b82851a0a348c979933b2b0934c64598d809a3f185c22692090c6d3466226980b19f5345e6ba85131af5343e37d87429a13121c2884cfd8536482a183c197060d215e42b88a4889f15dc2b9844e99f715cc4554cf58ae615d435384a090af10dc42b84431a9d215e21b885711ef10ac6a148b38ae615d435384cb1166564c25048b38ae61dd4265856890af170c21b8d5119f63524353885719fa134cc0888a911ee45546a64857886e33ec6a485c31aa2343c2d68035116633d442b805f1a32088ca4286a70ae615d445484a109963532459c0350d4e15cc2ba80e3053a48fc41688351152200c254800d0129215e01a86a70b5a0114684882d11c234f40cb96630d4e15cc2ba80f7020e12a469888b3115a215c44b81f90602113413b828506da351496a8d1e9a1316642cb85730aea2224454844d0952351407b8081005933ee2e184371aa2343c67d84411a9533ee2ca85ad0b2215cca20851319fa106c544803f003a34649718223097e07dc6a688350eea23342b448ab8eea15a2226c5770ae6185c226444f80ee113a452c8a5086e354a452d8051a12110c21584411b1635746bf85c70bba603c0088047083633ec28980e31af22294c0884cd1b092296c028d090b8e603c68b804719f615dc45988ab115a20dc4528897093619e4304821f297e3634aea84650b0a3614a5d8d62b01f15cc203980f097e13acc0a8cfab01f603c6c685770ae6101c23384bf09d6358c6bc8617089a226cc0858159b0a35e4a8bc17f2a2e6042c09c17f0ad560462b9857501fe128ac07c5770ae6172c235840719f6119425f8d851ac605fc03b856b301b113cc05c889118960262478cd0b00f1f7c2bc5805888610dc2208d8b1aa64c8c6bf58038d560bfac00c7d707c95ffe30b8452affb1b4c36c958caff70f3c37e87c2aff314fc71557f180be5fc2bfbc5fd0bee16aabfac7df0cd215fc0db848eac2b0b341678bc49fb7475c10e4fd79fae10c47ed4f55ac2a3d52bf9ca4500d22b82bf8c5e908315fbe036806b14255fb63818526a7930dfc9e457eb8cd6486cbedd7db058d5fa62cd85930c155f9e9da830ca86b16fca1a57e5936e5f844d357e3858e1e6c069821aafc31b1405757df8d721ad43e157dd8dfe1f0c35c8528afb7033c139484fa5c21774288805f24350bde42782f6afb3177c10d57d78d5e1ab43e157d5848a2f4abe9c75f07115f463ec87f2af9f170c30257cd8df21bdc2d546918cbe125c34857cb87164ac2be4d0e521ea133c85f57c78de214dc38f57c583ba1f8c93b57c38df615143a157c185e6) (ReplayFast.packedGroup 6 0x2bc4d29665135130ee0809802985f0404a7a98029853180c34e4c1b8bf618042d54b998f6e0e125c7c46f2f7211da5a8c29f1b4921064208c1a96971774be74b43a17e43942688e78957b166c2c98606955f166c2c98604955b0f443ef866b0f8523ee37e83388fd32c9434d42038fd2080a47bc0e1012922b60118013025d22963ec869e90830f4cb1648198e6a4c723d5c7e10c191ea6bbf8d91030237420f3c1e700ea1f923d2c5bf2ade5d223d0c6db2b011df607f84d3094f1a9c25345838efa16142c1884104b11df60fa8719105a162441f82588e3353340fa440d9366035cbf844058df614821eec6dd0daa16aa0d7c3d10ce61f0a0d5cb250d4106962ba87a1035e06942b985770f52101436081ab07ba1c646688d510a8e2d0c66d877d171e10341a89379195d1df62bb8719035615cc1ee857519a2151c2a18c2908091c663be87a507ba151c38c88a48f4b0f743be85470e3210143ae940b036656cc09c85130dce51342e68aac8efb06ac2bb857518e91c661ee81ab080a150c27b88f7115a11362ee841487bb101464583dd171a17342bd857903661f6c226855f8d6213c437043dd8aee06ac2b99297195e101436087a5034a1e842bd95c10af207745a18b8f0fb61f7c3ea8aaf19b6336466e82f306a20e741ee87190ef911362ad87af0af1103608e853d1dad06ae2068819035510360d587b1080a157c20687e30f5623ec2268b4b191523ee2a1844c8f5706ac3ea855f0e16229222bc1db07c510362af81ab0f5615cc0d285750fbe1f8c2068cbd19d61c6424c85ef157a1a3c06682e9195230ba206c1ab0faa1f7c2af870b08ae1ec420288fb0dc2150c5a58c97081a103c3024b4b8a8613c461d48fb990a101238cc4050d821ea40d287a10d021a1c38c455f83561f6c057445783561f543ed84050abe1b0435984570fc614ac47d85430dc923ee3d48573034a1e842ba8cef197a33b447d844d29f1157e0d587df0fb6115c2af8b4a91f715cc2ba838b073a0e445cc91dd19491dfe3bf88fb2e552d2e2ba85730b2a16745a885750ae633ac67686050a7e17bc6be455f8356101435887b11875115e20286b103561ecc3d784570912157c24641ab835615cc2bc881f195a150c5a5958b15692d2e65685790a8606ac2b9958b00d22d2a656c81f0ae615d4ac58d7e889b15cc2ba8cbd06a22d420d5c1ab089a1c2c25f94b68357562c22685730aea33b45a881ab2c5601a455e41ab8ae611342ba8b51080a1b043d281ab034a1e8439c8735195a2af496d9369173233bc2ac838b073a35d2656c44d080a1b043d28573035606943d08575093233ac96d86690d322e643278cef0ca615641cf8c2e889b1134651c1b70afd23de21b88f6990b17342e288ac8e330f74a6d8718914b1b9420245598ace3214518444d963a156425f8405089a2294246848b0cda19a41fb8ca31957173420380170b55328e20285472e2622b62218d16914b101425f844d163a22944564b918b8a1b8258ec671081e123a556cd8d086a344a456c559097e11342a384050886513468b444d915a11324afc7b52fad22b620286b10f6a5f5c4118d5c889b156441e848d0cd210142ca9781080a1ac435986a5088615cc2ba8d611a6a35dc08084a9115a225c2268455089e361c691884719f11566202958b0ab21ef44af86b12d0614924afc7bd0cda12fc20296971916173420380172ec1156625f8405091a123c2ac840f191622961fc85cd080e005c4af4559afae1ac435681c30a4910362068d4b087e353a206c435086635f2202c5590af210142ac8b1d155a1ec45c88cab0fbe22942bb857b03ba328c6658499155510162ac8b1d155a1ec45c88cab080a101c008857b036a149c206841897232e449d64aad8ab215dc2ba8cab0af215ec3ef81dd19a612645564cabab162c72651cca309b6135c6a64ca39a9613846bd4ca189661bfca50440d8ab2110c2ee840c992f325c6a5841f1aad325e21384331a85322e22084371a95157e0de84870abd31ae9c283d8987714945c8c1b50af52e363ea8578963b156420285770ae615d458e85790af61ecc3ed87df036a2e3430285dd2fda60225c6c559088610325a0c1dd0af52c762ac89e3836e15ea4afc4590b55245e244848b0f7a070429447658912122c3dc8c3a82e705cc48b455993c615dc2ba876512be152458e8b410ab2562c6634b41967e15dc2ba958b19ad15664af87db163a4b6c2a4876513c614ac2218405114a15dc2ba8b91036606d40db81df0aba156468287b70f7212e43a0848d06722d045c68cad192e0d0c0ac4b9192be2d163ed857e967f1f54650495f8eca322c4f1958913c64cec9bc87650a56110c3d48577034a15d466a8ca3195a2d041a8965b072201a466b936915591d964f1852b0886101445285770a86151c59f8c6b195634146968d290eca56ec302859b12be340a3b2c8a50a8e2cfc20284430a56278c2a18c6b195634146968d290aee4e243ef857f03664b942ae85590eca1274289895f168a2e44671811d0ace33fc6a6841f1ab134b62468489036e103c2bf87df0c0932ae45284050886278c2a18547167e32ac6824d298aee15cc69e4cabad8a310c2ec86790cd6182c00f8d291a5e16dc68f87751a5931ae9b4940b1a0a06dc6358cab1aa61232655c5770ae62abc0348b429943))))) (q (q (q (ReplayFast.packedGroup 6 0x590c0dd87b70e9e27a44a48a070a5215dc32f84970f9627ec44888da8ab30e5c05780270f8a1d4c0ae84ff0ab2254a461c8c31241370627f81cf0a965cea4dbc4ff00d225024d7c51d0e11269605784ff07ee0fec4d249659c0e259470a402787ea0fe4237802708d926a624f96ae934b1bc4379965a8b470fdc1fd86f10de6168a4b2c4cf1c3d009e013801926fe4da432c80bc921722a4a1d44ff89fe0fd41fb93692d9256ecacf48b787ee0fec378896489ff13fc4db481d9b82474240bcfaf1df20a1480a44ff92a6268405783510f8a073cb9d85a70b2e1b8c2a189a909fe205c40e88b71216269469789a7135d13fe0e783f507f613fc2838543022e26a409f9598a3a33ebc77c82831b9d3a769c4865a93eb15d42b989f493f34d5c4fc4ced87ee0fe4b9049f987ea0fe423780b32f5927c61a8967692b70fe41fd895a937b1f7c34f497f87ee0fec4de93e913c925b61fb83fb027e04f4b8d49658de65c6a2d1c9f527d227120e7c52b07ee0fec0e78523036a492c3d8857c8a5b197c67641cf8a56169c2cb85a30b3e14b44b2896d2a5650340e789f90a7a27aa4b6c52b00560fd400c83fb2d5a14b44bf85a30b3e165c2d3896500560fd400c83fb13d604c408e91d11d3a130474c452d8a5625b4b69852c92db14acbd0952b039e27c44b1852f12d927c629889f0af4314aca064d859b0a136c26190eca27b10fc89e452d8a6a14b44b14d3d807634f27f7c6fd0e8d27c629b89f09f773fbc7dd8f06a9ff010c2e094ff2a915a4e2e09692af271bf419b577f8e9202baba5d74b11c556ce0b38380a2f75ac420f843522f54ea60f1803b00ee4ea2a61c5c12985515ead9945689ff0fd41fd84feaeef1f741f2573b87ee5ceabb1c5c103e95d6e3db87af0e8d01562eb8054aeaf3b1426891b4aeab1d143db8792ae4f1094706571b93924fa44fd56ef8a565ddab21d3572d91269e1fb83f92d0515660e489b72fca15644d34969865a086a4adc96902e6256a504c32d0f85073e2d3859707ea0fec37184fe82c3281c4ed89e9140628244b789c90cbe1f2c1e281610aee030c3ab81cf2c8526869bc89a0ada700ac1fa801907f65ab2b68c7d707525b4c97356c9a712009c1fa801907f211b4237865301795ab60978500ad4f19d41fb83f901ae1242b41c669091105a60b492e4accb02ecbd6565b937e4fa44f556478faa1e52b1bd5372462043c09c562d86ba1bf419c81b524f158462c8859d0bee1fa238ec5431a9912d635c84b48d1b17bc0e883510e3a1a34486877b10f6241a6d8cdb11e6d57368fb92d8a66b0e443a99334ab670e74a255457a8ae512aac9c653262556263e185532ac955be15283c0aacb5f7c25d4475a91e11d2a8ac69f0d42177497f426382de098a757d14b234a139c75754f98c560dfc13a54e9a9d22f12a7ac1dd280953a65e682dd176d536e30e861f0f85525ea4b8bb2a99b2f1452282db176d311662283e8a92f49140628d5897c7525c5f15223a4460bc41778a18a96f1ac43744be398da2f8c5435497a92e29f41788bc4a92f0bbc1798a44a63b195c32485aa99872b241768cc2953f0bbc54f50c9a59a16ac311879a994f5ab458f4c9da63a2bb25c0cc9d21922e041ce8ca6a1930e3c8644483adde120aa42c593292d51769e483e10f854f5e2bd8579036e1ecc3cd538584be4cce05382aea65f315c58f834318d94c7651082ed1671488e5068ae505e62bb2909c6b1097547d637d971aa3bb1ef43d9874aa1cb5d54bab8f4d0b5e3d2a7c0c6d30db216aa660c3af25a11a2666086892c8d33068a7868722cd2f8e1768bcc958f2f8c56382f105de2a9a563cac705da330276bd7a12f4a58dcb084cb7956e2fb41768cb69b1b0bc41798bde9b17476cb934d87828a14926c2d0bd098a431a6c1c62d08d9096613f82b70c32568c00482589b03166c2314c498df61492620cc4918820b6465b4a6f94de0b5c16a8a9e94df31041768a6e9ac30b2c90d8aa581362462539c6231ac124464888aa514e531160db82ca954b0b5c16a8aa494e729cc1768c449aff3e6415b8fca9afb1aa41804d7b8fa61a826bbc66b003d35d6159807f05592e660828b9891631ec43de86a086df131c458425b86de53a412d4d61aaa609bc04182ca9ab748c491e441d8cd210726acc0cb059533c60668cf09aaf193c34f4d538c460a9cac24d518c9e1f4c989491d8716247414692fc923b247478682991bc1353e6a78a4100da283a6a7c06b00d22b725d3c707174d35363ea857c9a9717f4be64d458b3a16543024d4384364b7402b879a84070adc1014d3d8d4e50d269ac207059534be37885332d91337e1a5853f19bd06260ae8397031134b62b291f49a53164c2d086e89a470bcc5404d179a2e29441798be49a2f0bbc1788aa89a2713f40994d0580ee5592681c4e12ba533fe2ce85950c1533e63ef86530d3d33be25f81332ed933b617984972a5132a60658ca899d7052c383923d067a081c1b54ce38d4e03fca2e4cdda42604d266dc5bf2a292d566488b548d271f2c43a8877120a23bc349871e904f0f1c09e882699b3030c9974cd786d60cea66ac38f266605749eb4cd38fc20f92668c3b13001331ebcd92a8997b16442ce86e8995f09b4656c0832b99329611b8f80992f1bf43a54c8bae9e5d6a642d6a717a131d650a93e8934b) (q (ReplayFast.packedGroup 6 0xe3c1c98765131924be0f781ed059e3d2495889cb0eca2502434c5bb24850dc61b889628ecb1d94167482f8726217a167c025002e20bc13b892f1276254c49d895b125e26d441792b112224d5ca91886904aa272c4bb89d713b20b3c0e686610c6a17bc99c48698b32169441782770cb624ec4ad892f136a4ac40f68ee51faa0a4431a89d7130627749cb8869274d24ee497882f12ae2444417896d04aa07b449792b11f62244416782d1127525b641782770b32169474e882f12224ac44ad89cb059e07b47e0495b83de07b41c081b325720e0a497c9b5105e09dc95881ef03da0e6c1cf892f2b6625ea404c06912d50ac643b88ef10f2202448881ed293a0ac49d2431d90e24a1c43c83c90182074c48d831d036120be4c3895b136a2c3405d87c903da0ab4586808d12da25cc0e6882f135602cc329958b126626b466c89a292db0e744b94963922207bc0f581ed1f8a3fd415b8f9092c3069469f495ba562267a4abc0b110bd0ac631882b092a702f442f494986e20c6418d92a492735f4c1db492b927624e41c7892a87eb074c3e783f4928325044b8838f131525061c6839912ed24d65d3854a925f26344ef8395139524a62a48578924357441b5452d83a614b248bc1b72d2924464cb88dba84e1ecc0f681eb19460b12461d74d1bfd22f6b7c8f3c90bf07b442f8891116f369c13e8ee4912309e41478dc290bf07b49ee482f83da0ab41558631011a34b23d4cc291aed1dc63ae87948ecb07b432c82ac8e37152428147178a262a2236ec385070218acab446c5af8e55e4b3046638e4a1cc43e1465f89c6134487345a78f7a1ecc3a145a39d363e14b7797568b2f165cadb459f80321d8c3b397f68b2f10bc220843b226d15663d4930489ff0e5c638449f9bfe448c0bf8e88892f2444521447d996e363454f8a4a8847565c1eb43fb8f9e4bba1fcd22319390fde00c86d50dba507a1fad37b2f810f6615193c8878b404c2189006803300644a941cf8fb2180cac94173844632920b4c85f105d030e21e8fde803301a449a9523003100ae37e833a804f077c93b4019804e00644b789f900d2252200cc02b01860f642b38169039e590c0b983c50032030c05783f707f627fc6e0865f27d2256c66f89c4839f02bc2d3859709fe1b8400c802b0d8a15848d5417387b200ac2b087710ace02bc36287c5078a15dc2d3859709fe1b8406181cf2c8656ec0b485a313fe197c2f78d890e2d05a61fc83fb02e605a44bc43d9805602bc36280190b4e165c27f86e123550f161fb83f907f60f1448b8dc0878b00ac00c85a70b2e13fc37080c3015e0fd42cf83f707f20fec4f489cd0d8a05cc8ce8a1b13ce127c30289e52712125a015c019018602bc27f83f907f626944e789f302e61f144f685730ea200ac1e289e12d4e33b44d3899b128227bc16f86610bde483a1e2c01909fe0fe42d385970dc20f14bf2918c878b0f1400c80af09fe27cc3e283fb07f2030c4e7817313da1d441fb83d922da153c8b843d989fe00ac1fd83f90186273c0b989ed0ae6269405781cf07ee11f4211840b11ae27ac48193e90e3e26fc1a58962878b13fc1fc85a70b2e1b841fa83f707b24b7a015c3c31341006627f801907ee0fe41fd802b122e278427f8493092a27bc9ab8940805713fc00c83f707f200ac4f089a72e4227bc24c8940805713fc249849513de25042a5941a8033169c2cb84ff0dc215641e286630e36107c26884ff005600641fb81311d4d1c6e2ac83f70cc6169c2cb84ff0dc20fec20f91788cc70f142ac84ff005600641fb83fb099e139c20f81311d490f162ac83c50b4e165c27f86e107ee0fe41fd83d903b24e242bf87b30912198c23d917909924602331c0c3139a4e8cbd645598ab20f142d3859709fe1b841fa83f707f20fec0b483d922ca4b7c8ad854f13ce11bc4d396648ab30f142d3859709fe1b8405783f507ee0fe41fd85590cc61c6c36289852e06158c8ab913b093e11ec4fd891713d11c6e1fa83fb22ca456c2a789810ace5c0a331c5a70b2e13fc37080c3015e0fd44ed89d50d8a15848b245598b4e165c27f86e1018602bc1fa83f707f20fec0b9876513b6273436292de892f0fdc1fc83fb0a16245c4bf89e912fa24bc4b043c58b4e165c27f86e107ea0fe41e297e5228d0f162d3859709fe1b841fd83f907b2464426483c487b313fcbf243c587ea0fe41fd9145231e133c8c941618f6e1e52061c02709fe27e406189b712c5030e01380c313f20fdc1fd8dc127d205a4057816113421d4c1e9839112ae0f140e981d112510f1636287c5039e0f643bf88750ac224142d1871a8187030c4ba416187ee0fec0b093e91b81058605783c5004e13fc4f980c3130a125c4e48169140615641b6938913f205844a445598ae622dc0e783f707f20fecb5389a7133a281c2ac87cb11b622f44d4891713f51566331866113d2269c503449787f20fec3a787572a16280a061c0af004e156424b80c30f96224224bc3f907f61d3c3ab85571405030e05783c5004e156427f89f3092e22dc1fb83f907f6030c4f496a7134e562c4ce8a07122e27d45018661118627ea061c0270ab2030c448d643140d030e0138559018627e44a440c38aee02bc0138559116e0f1432f815d0396030c952896d12dd125e45b81cf07ee0fe41fd856314064b942ab958b13f2) (ReplayFast.packedGroup 6 0x27f61518195242d27ee0a88ce293f303fc26884a493ef16f427087752a7a0fb24a8c5c50e6e55ea499c93300d225424fac75d0f2127ce37d874687f712641fd45518aca15424f7c7db091a12240db85810a8e106a4f6c13908c527aea72920928e51ea632987a919f127a64a586e893cf4b2c70484211c1d27962e496f093c3171437449df8b86196a02ec05d2b5127764d4819a81130224316827093b703540164873816a028c4bc455182be1544439967693b326cc4ebc83d2fe10006000800b02490186030802c93ab1ef43d98744923f16ac48f860493a7150c2be81b527592746024810909e604d24e7c6b109e24b8a4e6c5df03d617144e5c72f244e5f5c4e4c62b0b55271e2f097b4938b20e4ad187e5056a53aa00cc0192191270e00c8f809383006498e49bf803258424dcc019264d26de00c8d4a936b006460d43dd80320f724d6c01919551d8600c87608fd300643f441ab803206aa4d5c019251126a600c93c4934f0064bc649a580325e3a4d1c0192f99268600c9350933f0064bfe499d80325fda4cdc01914d1265e00c958c932b0064ad74991803231ba4c7c019281d262e00c941e93130064936498780324b3204fc019013d261600c930a9307006459249818032457a487c019121d25fe00c929a834700640d1497d80324a0a4bdc01923f925e600c91fe805b006401645ab803216aa4bbd69d285125d64ba8279271d25d6775827d1b5925be4b791ea92e71dd431e4971851e0a44705496f851e0a44716496d807e25ae354943492c7156c5c7495b8f721a820dfc1bf0f8514162ca850487eb0bcc1fa484985e621224acc4c929fd255e1e9945692ab1f2c69749538b3a328237fc5b52ad516a62e29780859f01fc16742b18b520ac212ac6ff04a9001e142800692971f6c494494980865d8a4a0c54523e924ee01d8cda926f16f4681492f83a65f021ecc07f07b106960d28d00925b0694695492b834a351a492c1a51add246e0d28d6c91e7069468d48d7834a34ca43dc1a51a7521a60d28d2090bf0694688484b834a33da417c1a51ae120260d28d5e8fdf06946b3479f834a35ca3b2c1a51aa91d5e0d28d688eab006415a8911260d143e01c92f48a0b167428243d78a6a5ada1e4c33f23e10dc601d96fc868b0f4c568431d839228c2167cc9b11690ae61a8965c85631c04b8542a184ee595a12ac59d2d71001e2dd800683fb137c77a41e18c9e11da0adc34327e105063e6850e827f05cc769822b1df10306ba28f02812316e431b40259b7e0a046d1402180424dfc167402192e61d9401081ef03da0b3c7a48025002e4ac4048892d1256254a048d369059d0086958892f01b607bc0f682cf1e92009400b8765017a056c3b28021105e24bc048815f0ae6244416d81cb018207bc0f682cf1e920f2409f87ef03620504438884b10d6262447983d724d61e7c18b891a827f07bc0f581e113122e9c4c7813f1295078609e894a8123036c012801704ee02f40484021804220bc49780db004a005c3b280bd059e078404889910c9e095a048c1cb122203040f68091239a0a820f0c2cf03de07b47a4815b90be262a0a0c91105b603041e481ef03d61fbc0d88871109623cc1eb879f0f9a0cfc15c979313b209544ca4021922220bc16d892f0396030416781ef03da3d241e481eb00422e9c0a0815b13ae27dc0ae857503fa1fbc43881e083fb07bc0f58ba713ee04fc4b5415b83de07ac5d3891105b6072c06082cf0faa07b47a483c90b5200a43e7933110ea21c40fe8905250e4abc15887ef02b605744e9875d02721e5497184ed17190ac6488866103de07ac5d381ed059e3d241e4813b066a0cf419f86ed0dfa235c1b889d903de07b41678f49056105060f781eb00422e9c488882f05b624bc0e580c1059e07b47a483c90ae6057c0a086610f9e4cc443a887910e224140d8813b066a0cf419f86ed0dfa235c3ab89d9056334bc4e8414192220b6c0f781eb0282078647983d70f9a0cfcbc98a04828307bc0f682cf1e92275c488887110ce4f6c3b289928043244441782db125e072c06081ef03da0b3c7a483c903d60784010857302be0ac44eb89c7140a1d5c3e683450de623cc43c814103620c647c142b182be15cc48882db039603040f781ed059e3d241e4933110f206c415889b9027a2562158c91105b619849988871250e246c95788670f9e15cc06083c927b649ac4a4898909320ac2010c1e1105e24bc40481fd1222072c49782db266221c494392af0f9e198416787d503de07b47a483c9063a28044e989c30de6095446b89910e9e008218ec2cf0faa16a42cc875d0f2a2e342bf81b3126e04e20f0c1e10c62244441782db125e0c74330849925d50c7606d8755125e0c723aac025002e1d9405e431d859e196442f899283c320bc167825703c21d544fe41e1905e0c740ae892f03fa07823aac31d02ba15cc0f089ac863b0b3c12b81ef03da3d244eb89d30ae6057c0f042578faa49d20fec91105b6349a0f0c1cb125e244416d933110f203041e481b11276244416d8661039624bc9988871250e246c06082b910f61f3c0f781ed059e3d243b683c903c225644aa892504aa095c18e81fd12921eb478890870eaa21a249dc2cf027a04fc4e08547171920be06d876503de07b41678f491396009400b80bd105e2632497d2b1125e))) (q (ReplayFast.packedGroup 6 0x36e69588db888af09dc311826f108a008cafa84572a9536e60178279051a000413b8a53180209144528891912232c623580f11f9d229634a88450c4629cc04380da805f2294148828d005e211c646d127088644ca017c8a5052209e4146802f1fa92296146828f1c06110c6ff44918d4e5344a408f8488af0d841ad80c507961f5c6e096d086ab0c94a3e4001a412091c13b83551b72115c000849088af0d5400082911b72115c452824704ee211c64648a584ee55a42c9807f1149115e1aa8db9108e32c422b82510d3a3dba6dcc0ef1961369e34a80da996309dc1aa80011f8e09441238cb1166e4bf4248cf33086e10ac79684911e5d32c613b8b3705220a3c7028277166e323689384370856443488c8491808e017c2484b378bbe008442286230b86006c043826f0b56477c3b1838492ef4e24600486389c65302412cdfd1bf611ec6ff4491aad201fc2cd922304d90d5600083551dca09fc13e8f3d1b4e11ac9ba43e588563cba1aac00104f20a444488fd508d63f3c21b8fd081e310dc498402f9fa611ac7e7843512610006149827b051a00046d082951de63bac23584371dcd000613b802f00022114041884701e100be7e3802f06aa180c12843559f8e00bc13b80010c4609bc4228087018a094406dc0210bf2170c34b8b790b5500be0008623108e0a4c1468ee304ee4a341f298010fba196c4bb85c30b9236d43888db88003482413b891d00fe09b4ab4862b0b3622d4771828d052a08f404483d5241e209406d8457048e1244008802f008a011c10e8e411e9a0c540a8835510c6204c3fc806f00a2000421d8f5709a23dc438b8f6a89230a541468f5b123a0f5413b92230192083402f84911eae3d9423d8cb1191a0d2c59b5223804200b410e816b06061b72412c8251dc60f54b5a482584ee247403f8295051a3b8c9688c791c820544412520fa84a483cbbb928ca41f509414a828d1a2a3b8c22b82510d463dc40ab9438a4133b8c11e92091f8f09dc5298cd32be93b8e7e3828d04f60a541498ee31e52211c6d2520b820e00b2904cbb708ae58527e3cf1704f20a441478fc7216a211c6f451ff8eea1dec81551fd8b9a13c4a5b51f59502284c08e8a2a9807300c82d51f183aa059c0cd51eba3521a0c82b51e98fa247464be87909b6f36dc60851cd8ec215528c9d1a31ebe0a4482a426b860609ac01651919e1e47a483d518faaee508a8c0d6032c8a416a8bcd0e7106936ce6d993e31e1145d63c39402a2cb5e6c302515f8bf228028abc3eb18b1451e3b08556a28b1ec43de869e93d73d847ac8f5d1dd63d9c2a789eaa1cf00e440988032bd943262a29087821605327efcc4d0a6629c2648d46f03e12d5682b904b1b1a375a594cc9116522d526e1c0fd1b853f163bd87792361073e54581cf18e13ef616b82ed18693ed67da90469f633c247de828520e53e46b5f82cb137a30027c1d3eb1f053e162df95d49f074fb480a4f81a64613ac73b4f118ad223344724e9d851e3a72704c27723de382496a4ea5851e3a9274ecea50b0a3a7277ad26512e53b4e2dd85bf1d9d3afe3ba87a48947222445497ff001a128a752c0e500764edc71e4e9d81ca01dca5a8e3c9d3711ec2a78c249d331a1c4b94bff8c462ffa71ec03b2a1938b637d94a09a430f7469048958c2e2252707d0690eea41ba452c271114a5fa2705c94b0c19337e3328cde914b21141388edf0b36229430440c1a53e03024bad377011a25d478182831f713826a0a95389b8700e4a8d80029b834ed418745558c52118a0dfc555037d36fe7b28f610ef63cca6d1ca1b12fd27ae2db877513d5363603b817f00720264a8c81228abb1d842ae4b258b6e1dd4ba5897291ab0f342cf87c2901b03fc0bf8039194a203409348af8d4e534244bcf0f1e023c347698f091e0a07942c7c5b70c2e0fc42a786a711aa163c44b88af164905be0b7802c9b1305bc0b5802c9ae719a4b4648f7806223da6b8c57b0af206d4a0e4d6faefa5ac26b6d59b2db535a60a1811499f3198416f88ec839f0bb417982e717a2322460a81cf1aee33e20e7c2f305b60b9c6448c3d039e30521c1d5c90705359e1af8b2092a710544a995389abf170cbc44d5586ee48c26a5c1130d7a54224fcc6a713f1351ea038143097934fe69f8d471d7e138474c4d478992132c7504d3fab423b2269dc75f07521e52699c9b328fa0d7c91e4d2f8dfa5a825ffc2a517fd243e2e1890f063d27261e5962d2ff64ed44e44d2b9c7a055c0a98e329a4f16ec0f94d2193461d1a68dc05d083134463438c6e9a1f003400280949a0707ac3c187890c8e4bc42d541798fb6151c68740fb81f605e40934d018b3a16543044cf78bae20aa676c5950c0d080e1f881e500f2080a66fc6450d3d336e3a097d4979f17245e74cb781c659ca41dc245107532ae00892c0994b2224454951c994300d411b87a4993b0a14a724c9b862e30ea64cc0b101763002637c291046652e2614c5df0c11306e1928366973b153c5ce4bcf8c461e3c152865a965f00eca1a4b25affe00342534b0d8b7e4ada569c61924852b4614d81f3106620c4474924f0d9e16349054a9fa46e0104a824a69a9fa5a4a521c34f193128c62de931122e9286e36d8bd6940f12ec35887590f2928163e98bce94072cbc569839115a92806322864d0b5527fe32386551345) (q (ReplayFast.packedGroup 6 0x58e0de81b7033902de3db87af0e8900be149846b01b6000465885c30bbe00bc34b89d726ea1a5c000866b07a2177c0108a012fae5f7c149864f2b8e170c23580db04ee09ec55f93b3169602dc0de81b700ae0af40168b791dda058cbd14abf8526000433595c701b609dc63c8f450a0e2afc45b824519a500be65885df0b860a4c23580db00020f4413b802f121e18143518f469a1b583c21b84431e9532c6149846b00022f76234883d2fe2567a5b2c0db1ee20a5479b48bd81b6350445e4b4b8cd6008496780191aa6059c5bc49d78042032c4eb8018916f22dc1cd8399172d2afe06d8f450a0e2a041718bc693af19ac9948ae316f2354a45bccbb073e2e12133c07f04ce31e2017c0210136031430e802e861300849b182cb0f72026c1c28309130d12463de87b30136031430e891913861d12149c29324e6000222bd5f307320e6c5b242938922275c14980db25fa00046d68abf1b52115c2158cb11b55115e06d89d7052600042488dad25fa170c45b8623004209dc5ee865b08ae091c2158b8d0e822d2c6d54abf81b6275c14984371b59124606d8490952707ec5268abf04a2081c19f93151525275e06d92fd13ae170c0008d1525b222dc311802104ee3ccc21b8441085634347968db11e5e196c97085dd0faa00444be94af0f29345606d88b725fa0004010827713ae2f74686c0db25fa0004799843708563cb47978cb188ca323641e884e97bb170c3118d0c93af036c79d80db19610a362e1873d0d2e4bea06dc00104ee0a3414880db13ae32340658bdd26060b2c04d80c52d1a091c3a0912f0882449a5eec291051a036c1478e0500022f74886912708ce10ac41e97f1223132364eb8291051a09e406d8fd5051e381413b93fb17ba44342e38dfc97bb10dc89349d7851a036c1488c8c87cb119c4eb426780fe48940c8805b131103c60a681c681b7000407883e501b6345434b8267104b328c90d42678d2e170c6a9866b0c4600842ef85ab2e7e2de206dc00107ca19ac0788623051e0a3401082771b724c0cbf5921b25b236ec13381bd036e08849d88d150b861a5c06d8b790b56176c2ee92492f72209452482e717b936e6000828d051e37fc21b842b1bf237ec23289d69a2b00041f284a38cd65ef21f2c0f10c460004010827707ca032c59b84a30b863436498865a966f008459b44a3851a128c2358c0492630f4415f85df1261128e000927307c910d618485aa87cb03c4311828d000209dc1f2846b086a128c6024cf1836e502a622d111084a441259bcd610596195406289870da65bda21ac0f10c4600041e8802104ee0afc21a85c30bbe196c498c6051123268c4bf443587ca11ac1468c0487cb03c4311800104ee0f9421a84a38b86196c22b824728162e340db8741018a0b2a22bd74112461f5c622443587ca09dc958824b24890f960788623051e0a3400083d1004209dc15f83e51c06170c48785df0cb6181494a86a3134627343e8874687cb0a3c1468001087a37e42328dff107a5fc42148dfa84ff1e24beb40f1851a09e4448402f9232178c4e196f6800309dc000802f08ae03c41e592a727621f849d981b304fe4bf41f288b52ad201fc136921724be1b7400a83291b810f9613f802f1a8209fc01788bc84ff115c07893b1036e10d401782770d2a09fc0448847108a123400d92e107ca0a4c6d6842b1b550f961f28f3284ff00bc68a40f188ae10d4017827701e24bf413f827b052a3bcc044956900fe3d6c2cd862b094633c4b1d8f4d008e02c49068cdf1eea4f443e9842b08823d5c7b884152646144ca578e411ed624c47be44a384fe0a54078802f25fa09dc13d8ef308ae58ec59b8f4c84ff00bc07892fd08ae19e421a82771e7a09fc77280892ad23cc4308859b0b263434678930f1e5a011c2038f391e6612fc21584411e5e3cdc20a94af09d6142c79f8f350b6e1dd42a786370946237a686c02f01e24bf413b8f3d04fe3b9422b930f1e5a2cde02388a5a712485a078c02f114a11ac42380f0914b115c21a802f04ee22dc59b88a501de294a22bc435005e000468685c31dc6115c68ac8b708d603c60788db888af09dc22b92ab2a95343621a802f000209dc97e8d0d04f60a547798d151ddd343601792fd086a000413b8d0d1e7a09fc7728eef916a55a42cd85930c564a543024ee3886a000401785c31f9e09ec771884708d636e4212843b1dd23f1c7774fcf886a170c000802f1dc6211c2358db9084a10ec7978f371f8f1774a6e4ee384ee03bc6004435805e10d477182951dcf3de42218f649dc700bc6d0ccb11e75350613d82951de52e762158ee8926306043bc8b9c916f22dc13d82931b4110d60178d41108e11ac4988db9086a3cec13d8ef09b733cb413d8ee69a8300bc248c49119620a4c2218dac9963110c79944919e760a4c6da402f800209dc146827905220a3c0178db919623f546a08e05116a55a42cd85930c564a543058605043e0a34148827704f23f540448cf1051e3814ab4859b223a449c21b842b0882443488c912f008e10549918513295e44c4749912b092244d2658c28d1b7203bc4238279196136e6017828f052209e4146800104ee36e47ea8d411c0a22d4ab4859b0b2618ac94a860b043e164c6fed127088210dc897910d2646011c2038e93242e52bc25f84eb02ee44d489585bf2b4d) (ReplayFast.packedGroup 6 0x55c420c40c3854205d49468f6f15c6092c12880c313ce0c9410787b5000209dc1968fe12fa6566c0ea83b6865b09dc128824b00020f643ea832c93cf000413b89e681871ed40f5817504ee51f4061804708d63f84ab488b50b36164c2038da306c9030e0ba8f5518f209e442380c2854309dc0ba82a10001279e3c3878d065923ae9788fda865b1ed4196835f018a1f0a150cc99078109f6a3d81b72d66166c7ed4175854203a4774817504ee0a846258bdd0fae000407483d10f0e34bc552867313ce0f7c47596291a365bac13e48eb82ea0a846258bdd0fae00043c38d2f154a4d9c4754bdd97ba3582625cc4b17bb0a849208e0301d25fc4475cbdd08d609f6475828f1b7610c413e4ee99c060b1c16286730a223f82701c2a11c05312e9bc8c4a9a5f1f5c15083d1000209dc3c3878f1a5e0314163879b0f8606dc19692769bdb09a43e14a21800209dc51087d70f0e2a961e882c70f36015c6d54a21af362a94bf142eb80ae086a172c2eb05c60b945104db18bde02ba150d3791ac20a843ef93129ac309dc0ba924526d2312a4f3c67313cd312e13b81751bda4912248c04924090cae289970c85430004150878f0f0e1e3413b8db10c4605d415a891107a2193c32a832b0752554c00d8023019e35843de80c50922261c2d396a307be0c2c0e38c4b0d7d358615a891107a21f0c16582690bce086a195c2a102ea09dc327936924890a86251832b02ea0a82175ca0d05d62bb2195cee904ee032c6b082bf271609dc0658d61000236c41e88ee903b6071c0ba979b06560faa796c2bd06793bce33582b512220f443ec89a30f853ba60008277078205d425195f924892f661a18bd89b574bc410d48638b82218a13ecdab04fa3ba26fecdfd23913bbe2718d3e9ddb34fc27392f891d723ac13c92551b753b0e30f8d518ec616aa0bac1751aa24de47614703a7721c0c2d54ec39d8605d2773ca7d14263b961a18a78914322849f54ec3800209dc6dcd389078136761bf83b89b1f29f40578a7902b6284a256c6bf27ca12b40a64a93afbe141a4f3c2b51222031433789c313a926be3b385aa8aaf155c27184e5218d155e86084e721f514762708e7a8767271c20c42698e0a1c042d541759d860fac76192971d860d8413b80c5268a00041ef8d9d13ce0ad4488817504d20ecc7738d8f09f2066c20189a884d3092c4f3817523da14ac76183611b3a087c0c78431015e36e42f780691525063e2a18ee482eb092c10582771d860d8406286f513ce0004ae38175031e0e9c4d78e0282eb09dc7618361018a571c0008d9d04964d144f380bd002a011c5ee820b07be0d841f086f507a20f6415e945d02ea1c244af826882eb145428e81c706fa05d496a85569dcf1b940c9896e9dcb36a409982969b7336e450949af87be0f4415e945d2b0a071c2d089ae9c5f596471742698b9e2f5c13483be8c5318a43e14ee39c4e14fc13d4ec39b3a594a702c2772cde00024b8c9712c653676940824b13ce380c15f825101960f4400082772c3a36748f695e9088a0f041db8e270ebe34526cec0b107b236741e04e0381d25fc47f04d9d8fa20f4415f87330f21363e8f6843d12e25894af74c799eaa0a4463c4269856a24441e8826906fa16ac0e393b902990a5e6ce8d8f052e3902399c7270e661f0a6fec4e709ca458a6fdcdef051e3c7a6f6c2771bda00024f3d37904960824128961d13ce11ac077965293cf279cb294bdd81d25fc46fd49e79bfa0f44000827701962f74af483c10f0e1e344f34dfd857e19d4ad68dfb9eaa09e406149e79a2a1f0c37d8a891eaa4b2c147844513cd29ce53982c69bf3188c2d54dedabf20f026ddcef104fa36d26dcc2eb163d064e0c98a8105d631f20c9d7e119120bac54540f1a7b2064c0c680f09b630df404395529b5347d41758ca69b431e1c3c687c29a830d9468ac72d0e7e1f0a622cc45085610dc8814cf19bd610946f641c5837207140794cb181e60714acd40d981060362646d30d024d31e6b09968a81873f5c21280c296972d2c88b842b22492d2e2218b4a987f42cc22190aa96cb268c3a24b4b8862444259cd6991bdd2cde0db93aa93af39fc0a990f292d303846ff48bd80fe1b7413644918ce61242450c295284a31621f2c6fd0e890c262f3896885d3224432d4295ac9e4cba13dc27b05d22282149c15702a23b0a13dca1905d62ce206dca9506a20d2c1688c3e80c31ed49da833129b616aa017c7b5038e25ec7ed400180c209ec00083e5005e036c95889230496091c1498295086e10ac2208f2d1e5e2d942e38fc6852700bc06d8437085611049508f571f8e2d92030c02f01b65762000c00104f64b64149802f117a01fc06d802104ee032c98196d515c64d8c16583090f72026c0628987070a1af44eb968d048e1d047a395bf008e01824ebcf8b0496025c5e6427b84f60f96017869d0526036c00089d7052a3ccc21b842b1e5a0f9479749d78d3a3d9421b842b1e9a3d5c1f2c467191909ee01780010526036c13d89d7052a3ccc21b842b1e5a0f9479749d78bbe3d9421b842b08823d349508f571ee2011c20386050a8a2a2213dc02f01b63b9c14a8da0805f0004017827b13ae1a5c41249d784f6170c017829308d6036c00082771e8e275c1638919157f16a4b7b49d78b86552c6788b3684f70a4c23580db1a19)))) (q (q (ReplayFast.packedGroup 6 0x552c4d18f6e852301ecaba40cf819e552a147c0610186026c0008277051e0f2cb618f38851f01847ea427b826e55d2067d39307523002062d3b5133901869bc80cf0136030c34a86970b863814499800104ee031413d92cf248206dc0e080d30bbe2f4cbec80612cd223ea062c0c3019e026c34b80c5048a2092062c001018638140678603018a0e2c12381fb040e31646fd92c91b1d09ee311827b0f0e367213dc3d10d2e170c779940325fd064e044846e819f1ed40678e0504ee294c061809b0d2a1a5c499800103264ed49c4857f1f9a06cc1c4864f0779064e702827714a6030c13d809a81b7208c19a40cf9c0a09dc52980c309d2180c53a853f0bf2026c34a86970b8624cc2f680010716517c31193932d66296404485ab1aa212349dc86ed0e020ae406d864f00d22a8454e8aa90f8a0f5a062d379019e064c061809b0d2e170c000828f25fe2f4c2ed80c5035d0a3e13b80c30136381434a819307a2601c00086970b8624cc39493891e99033e13b80011c0a026c061819307a21a5c9c4857f019e193cab7427b9266457a0c9d3790f6a09dc70280c314a6026c34b8001108e15fc067c5f90d2a1a5c49981b3032a3f343278a01077a4ed41c440c587b2490204dd379018a0f4404d80cf1c0a24cc061800104ee49140c9866b04f617f42fb87d9051e389c394897f1e750a3e70280cf00da01a429d894b1495031604d80cf051e03140678e0504ee030c52982911c4e1d041f54291819e3814036853b12965952147ce05051e0b8c1668a108137033c70280c3000209dc14a829701361d04b0282911f7638bc149835d02a60b94967924101a65f62149c0cf052a0a5c13b8e052fa24912148c0011c0a030c3a083d107b24a5433592971245026e14b83d1052a09dc06180cf1c0a000414987dd24ee0b4417282c92aea0a44797872907b2026c3e142c9819e381400080c3052a0a5c14987dd24ee0b4417281b707a2006c03f8b671e5e0b24183962c8523033c702800101860a5414b82930fba49dc16882e504ee55d414842d1836e1f7449985fd0bee19ac967921b139227f400897d885270a5c1e8829504ee030c0678e05000249140c9866b2b8e55d414882931e5d0a5e14a82770186033c702800114a60a5c39587412c0a0d7445a8e2f25ba3eec7688153051d0a5e0678e0504ee0fac52942958186033c7aa860c818b38140678277018a2e94469827a851f381456f82d1141909ee70280cf04ee03144de92448327064c17382e315c9064e7028a1905c22832067c0cf1eea38140c983612ca5064e1f5829503264fac06180cf0bf63dd4702827b074e151c20a828f02a24c8c14b43a7819e030c14a872903262f7470286751826228214ac3eb0326389c9f58f751c0a055c13d419387d6064a13cc9cd0e8d064e5ee82770002030c0678e0507a2091c1038f7504f6064c79b829504f1064e13b80010186033c7028bdd0c0217ec49982912aea065cae381370f6619bc690418f896656c2067cfd70fc6030c5ee83d1000209dc0c98be9018a0fac12282cb019e4f24a01945d0dea31547ba8e05155e5ecc1398595074e063c3844c55a52e064c13b8f751c0a3b8c76b41939fae1f8c0618bdd07a2000413b80c507d6091416383d92806571ca2e86f51c0a3dd47019575155e5eccac285950b8a0e9c1d487090a8636a40c98c549faf3dd47eace052ca5380e13b80011c0a03145ee95c72aea3dd40618fd5048a0b2c96c80d3252e381413b8ed704f6030c970853f1c053f5670283eb052209ea5eecf751c0a2f7254fc4e7153d2a4ebeb8a929fa7059c1dc4fcf80224b827e6c5ff0bf21edc4d38d5107793f1e79e82469eeb030c3018f5584ee03144de478d8b86331c97d878d292e0f2c7aa4f7183aa0ef27aacf55198d3b461198ed0916b0f2c03f88b49edf1e1cba087c29eaf170c53648b5916a51727aad1752551026e04d968c9e9b17dc46a897f07793d2e3e5871e9c0b4acc7024f458b7a1704b708f7c9e7f17143c297b2935f0e243b189ae9e7b177c7ed4f3b9aa20ee279cc5c32f9e5e6c3c687872f653cde1ec807f2e3a1a8a4ebc3d101d219d4149c3d90d450a4669582910526275a79ad56901813cc615f82469e5f09e40a88e2e9dd31ef43d987469c0b4df470247678ec61d9c4da4d51879a1f0c92f8d508a4f1efc0e185269c23280476193b89c07464c7a98291085645f26ddc7630711368e21d8441217525c685f843721b50a3e4b88425051e25c42129705052238426b0d0c5084a43426adc9a30e8534be73a90d91bde435440690dc954b48dc95f89f894db536c32d49ab813a26aa52cc62b15491da63b4920284f329647e682791e51296614895fc81b713a406d8a748b4b1724a42865a8b331954323826882eb16942cc865a8187030c0ba869c8fc31f7c34d41758fc229b40ba8a58993348f454447e18186326413b87e0954b0dfc13747e18fc21a8455280c49a375f7c9714c998186193c000827707824e240614a6d81de02c4061869d01de030c32780c3193205d4423800104ee0efc0ed8bfd014202b4571895b271603cc1c48a6d019207bc0164c998002030c13b955a98f31f4c1e0495b8f5e256a625cd5b245d2f76b54964c954b0d8412840c3a6f2030a4f3c05d0835030e0ba928d018603ba147c28f2c450cb6a9d84188543) (q (ReplayFast.packedGroup 6 0x34fc2728eeea4131f6c3ea86e4992f1f6c64b474386d60d8c3ed86fd0e850b6616c94e8a40b1f2c1eb4c398b92536c3c1865a976f0abc5db82b2986b395c2648e5e8be702bc2f9922a85df5f8460a42d998720bbc16c8c34a407196415782b3075a523a8f8c6b30dd1464e04483a5291d4646b7197d68c5318943144c8f84ee323a8c1c6b329d945f62aa95b12ff545ee76186be987331b416a8c38a2eb2c347f94be997d2458e5708bc522bf0d44057515b8f0a44aa6d5d7fb1b552ede12e83ba85e30e7c1cc8c7085af0b5c5e68a4505be2eda16bd15b05ae0bc461c515b950e0b6453341a7891612249ef81b70382069a89fcf71062144f631586270e6544e65c68cc6a26b0f3c37e94da9def496c77b4c55a66e31523d1c7a3271944ce3e88b649bdb0f3c6f65131a24638640be8eb0965b0d341a08b2c975357349ef4af195e22f6257bcaf717512be62cd85930c112bde57b8c17068e2be2620cc412eb93bde7eb94f107fe3c3ca4c8ef6a25b3974272905ca2571edc3d7874299db1ef43dc86bf132d323e04491ee97ab16746764b2797aa2c9c6478347163144763ed85492c552e963e88ba48187030c6d08024a233165432d43c98792520c809870f202d445e4cb848ea227261c165510ba79a2642881d00d1b9e4024808880d1ca5431613489a09f6f03f4862484390a6210ca394099a8aa026403b8fb6833306d40cc49538b3a254a133d47b04cd434601a94c691ab1f6446a426b83da09aa4b7c96f23213ec60008fb09f6b00047da4d038caa340a450c4d311410fde46d83f68033236c00c4129846604a2866c0012ce92dc65b896dc84fb0af413e4cf9893233e27e0d0cd22bd03ee01c80fa993b16ec64e49b9a84e26e20d6c493035934ee0008fc08a0b16842824b67800249724c5c8db1315260646d898085eb000417a42fb80020bea17cc00105f11aee35d8b66851b091414647d78fae34ea500d0cd140125060a28940a19b4d5c499468d8a7e1a32862c3f127510f2e1e5945c99c7134c67142f780020bda094c0350251430e25f8ca68c3b1874bc350b3ae8e5c3a823c4ed28d140b607e8ef69c9338c472482831b2139de00096be954f0d4c5534aff9dfa40e414e8dd284cb2bfcbb2416b82d60992521ce771cde131c85e43499486323c1a48cb89fc30a8c2384e778986137473b4bbd94de2ef45ef4fd7a0763fdc77e896d1cad2ef652582db17793f5685d8e7509ce438a167c2cf00fa0ab27e6c339117225ea7cec2af1ee209d2777c4cd1dde456a7bac2331e3d3dc6157837705653dbe5f78bdf06a22ba2062c7d903de1a540624f5593065fea3bfc7c50efd268645c89a09ea710bc85c4f4da18210948664f41a17e3cee21290ca9e6f2fbcbb38bde98d70eb413a4be593861d1a132c02104ca0e1a5eacbd515d12c9e1a68341164d2f665f28b3c95e32f645784435839a1f24635426584ca10d41c244ff89fe316a4dfd47d04951a6e4bc85248b4f1f4c4df869b0cca270c2d34087810e09d2776d2f91dda4c0469f4bdb92ae2f6a797c2331ee53bce8a6843d234d261632587d3130a25f49dc4ed5a17651c473a4e2fa6e24b82381c7030f85380e60a8e03181505ce0b98ef9044e3b526adc66b2c4d05ce1198172974b268c6ad87830f852d9e1bd830c85272e945b38292815338bc807409d813a02a40164ee3a03e3f4488d8f9d1e6644a49518e889da30decace49ab829226aa717c2331e452bde1a6834115ed3816beb944c9c070e745b44dfd8f721e5a6fdd12d088644826facdf5088210ac8894df5a24236a62179110927324e41e04c2188563d0257fcda918420d3457f4da9869e48425d4cbad15ba0d0c5d44769a82a12e43b44d9d8f6a4bc26c7cba713664fa26b7d1f10771347634c92632b61342e1828362992b09a466b480d899a2032045c1bb011625ea5bdcb7307362dea1c9c39316e52fe66028d0d05022fe25b8c38d07322dc25f2cbe5068e3252214c42920e12f565ef834317a933ce9fc93f4995f5f5c37044298862410a213cd6f084e45ec89c842922b9109ebbd842722793156bee97ed0b552fa60578353069e2c524acd005201240447f9900d12b23be25eec9a311a92e9681e902f084241525b3c433084e40b2550c035282d29d62718dfc9443442c4fec443086e430a4fdc4f70dc927261bb8f71195d267670e8f650532449a491cdad053637fa48ec5910b3a1b8245ad6890856110c8c148a1806627ea3c6c78d1ea210bc7af48259fd60a0489342899dd60a247994817885644fa14ac0010529201e970841500221514203478d88823d4a384c62b04dd1bd63548f668bfb18ac3e144e9853237d2259c29b053a37a21d3d0031df20a6c80a4295852a40e2173d23d18b10b965018ada85c710dc77e42e1a0b60b462159046859b3bfc2128efc85930004403402580020b240128299050e3b82012c0010049030e13b945f01850b2600093dc852f000448e8efb1ba20a7481442958002526a149d033083e4102147c001102d030e0008d1d1a1633ca04dc0411c6101862dd9758800309dc00080c31c0a026c030828f2bea248c3c68293052a0d74ba08a20852b0a4c1478e0500c209dc00080c301361e3449195f50fba49dc0db97410f350a4e1478e0500c209dc00080c301361e3449187dd2bea0f442e189330c46) (ReplayFast.packedGroup 6 0x45663bc87a493b745643e140d181a2276a8c1c057091d458eaf091ae82c31ec40b051618a8e0daa8accd9d0ced3dde7a182231f3d2e165ca8b8503a63dda89cd14f2332133c8d75119a8064aa2885c97d0f2940a64bd833c99d3144c6bc4ccf8eba12d265dc69313752aee65d8ce9199e14b455d4fbba37a456426591689f23471c8b084cf236d3cde3d88f369ee7465c8d584cf22993dbe26591489e6f1edc3de87029b0b068496b9544807b00f46d647bf8f6e1ef43df8702990b271c2d54b17815e2c5c1a88c6498432f0c5ad838f17892fae2c6863696fb3214057434986923cda5b2c01b2aa5297685d84cf21b125a64be879288af039c4b4439f9ba2038c80f43478c7a49946934335802a578a172c43718410b3e1728653059d0cae37d8a5c859f0b949c4864f07d60f045f582e50c9a4d5c49982cf0fbe19145b2894b0c9e0cac8c1979286570b9416783eb0c9e4e24195824f15ee0cd4602839b073e115c56a834716f92fae167824f17060caa5eed23b1be1293e5c28cb50aca32ea1e7ca35156a159455d432b859e2882048c4e10eea0242172c69d059f091c16782e5079e0fac34a9357126619144db832a879f2e0c172c2cf079e0fac2e186950fbe4d5c49993890c9e194c3228bdd14e60ef452982e4879f0b3c3ef86952a2a4d5c32996d90002353a195c60306820f3cbc9802b02863612167c13f059e180c2fb980710324e24be883eb26ae5334195434f869e293a167c2cf07d6091cc038f6f027e0fac3ef87f326ae53345f54f6f92262fec2a54bf597ea1a7a7a9c9a724d13bd628a958893372b747a042cf848e1f7c2bf81b7036a06cc23b846d0102601c2a19389027e0fac9ab893322c6451434f9791243e1fcc19d899b2e1a56c42ad96d9248e00041678f909c4f12fc9718c8a9b231e143314d879b0e283a3b7c76f22021de487c4d87a956296a6c2c7d926ae24cc46a959c8657180cc0387d90d3e487cb6d95ad2e1a0cac655854524ae04fc5e34bdba05640a43ba902485cb400c5ed806d05c93496a3588e2998f410c2129034997310f46ef409181220fb2618cd9101c639725fad21f2b61155e5238a27073a294228ec5571cde1474740418fa6ae24cc0c789828bfb51842fe958497df4b64a9c4beba00a10dc8054345868a2dca5ecc6192991022e0e0808a976b1d7c1db405d8256062c02e802c812349440484b8387d62fa25a6c6d70dbe16aa59ac31328ce361a52cd7930681283652c8a0c965b252c2034b259b0a5f22553cbeb15d214dc5f74a239ede2d3458c835319710d3e1a7834d154d0d3e50c834f14452bc62e38bd295db19ac8854add88763d4a52ccae505b62b7a501c0b9009527262e3942e903b16ec77a81f48fcf185ca5c4341868250b202cc059089918e62658b24872f18e40fa42e594060b9459e838f166909965c18396817b099405e881c84cb1f9c67980bd176a0fac1328add0a7e3dca2f8c5f118611f9e05e87e70c1a2076a7a8d4e8fcf02f427ed3571a9d0f26802843b201d0e9e0a98e7486ff324c5bc92d482d30d640b481f6817b215c05e433597b22cb4578428fa58e055c88c40bd866a000405e828f07d629ac9358be910390cd6c03860c851f4974c039138817b02f414791ed088a389a147c0bd00020fac69283a70c1a5fa43ef828f0b8e47bc5e9860b28060dfcbf58a58851f000485940bd80020e9c27e828f09fa2bb4679804700fe0fac69280bd07920774b6a962b0fce2b8c94c891313920cd48ec951095db13f45354581ab820f0227ec3eb0c1a1f7c27e8580851f33cc7dd90cd198e0a3a27ec1d9171a0f0205ec07f01790f2634e900f20264054805868117ea2bb41e4853d258e13f45f640bdab8202f2935cb8d0b96601caa5525d88d629aa921d7f124850e9eae08b8d07ce0e9c679800108ae409c8119003198f1c540ab8aee874f0e9c66386970af10e9e1f38be9074d495620d969b2bb9272e0f689caa233403c0a88e60815302a411e91189087153c42141739e0608dc805413f827e08f40b94a97a5922a5c805524da80616aa925c5c725f54926134833aa4872fec20a95b90bca0cea8aed719088610dc8ae4a4f941a293c1a88a469a87177c6a14b8984d20cda5a8c5c718511b460a392dc8c0f171430344e98c4e18ac91344b389662e242748f2889672e242598b50830f057c0c346cb8da2161c36546918d224a14ac351e190c20d624ddc1d11375475e86f823b1e3d280637c8a008683475c58a83411625475e1a68347189d446611b8f06a20f475c9aa49e18e5e1c8c4bf97d713c1179e91791f70a42148c2f3963c9ee7353c5da93572c3618348784f178002403a662c5c72f11280637b8a00993f032cb59410f821e0e1a1d3c001074d2e266f48f17053a42d2575c99709110e5e5c48c9f072e33124cec5a12231248e8b094f11ee510ce883843323c123e60bf90e6919314f4575429f933a248c14e829f1e651bd637a8f1286f3232447c4327864e0de40e35241983a0e745b55237820200eca7b4b8997062e227ebc7890f0637b20ccc1bb03313bde7eb8ef729e2026a915c021032e3522912d357176639dc6ac52238d02399a0cac195249948461e480aea41f164498b510f86225b8cace510d9b8a00b2777d10d221e1dd48844d25879e244c6924eeda48a486c5294d3f9dda))) (q (ReplayFast.packedGroup 6 0x151c0db84070022026463b8a4f891a122c338841a81332ee404c465d8576021c0b78457054a19643ed846505520e2c2e58631067e03a44c0894b25b615e42bf840707761d042a381b7002a1e6c99d84b70cba31dc934976b149e132c5ca48a38d7a044c5554099a382415c72e905d1bae3c0c0bf809928a6228a24fcb9509ca132c7564457857605bc043865908ca1f6c23581a10af21d042a482ab08ae15645b68dd1127e12645bb445783422ad422b849f23ea38d46ca8e911d0e08cc2da8ea49fe3082c1254fb7857e4d52783c35f04960afc8b54b6d96da407a6e8c39f145520366e88e55203a40944069020996f46ac38791a6972f13fc5a548eba25a415a35dc6bb1fe223aa15dc2bb06d52db672e905d20ae0e242728b9696ab20f44d991b6946731dc1face5d20ae412c6eb880d20a50aee1fa82a51466021c2e582bb043e11ac232816f04ee092c3028c430bba122463b8e5d20ba415c6eb8f031f7244b45aa85bf00d249ba1faca330576087c32c808708d611940b785cb04ee0cfcbcb85590496181462185dd09120fd2558d0270886407a555c0d1132e1232519c2bb14660a9494d824a946705bc04397970cb211ac23289330b9628cc30282ab0b3a17745758ab5073e127c53f8493150d127e24f8a2a94670aec12546c3956e124c55543f587ea1b0c1cf901b203e407423d8a328d870e2455889dd0ef21b0c6ee8cb71e1127762159048871341743bc90568577087c3248659010e11ac232816f1266172c13b81fb048a2db4837836523c60c541348207041e0aec1c48f07160610a47db89dd09ca100c95f43899382196438b83890d7e4aec1dd4b6d810e11ac0b7833f2f2e0aac129906f0ab20d941038b6d14562ddc3078b72a0df0d947fdc20717713c1e81e80511e0d3ede83c843120913c1e82c8e5d20ba412c6eb8f031ff216c47db4551893a1542581ce650862396215dd1cf177202bc783853f088a284c5818b1f1bbe110406e82ba9e0f41bc7308f072a4e3fea963c0332a4d47068e09275807200fc6d651c19c7200ec6cb4d178faa442a5cecb9d1dd5330e93a849e97ef345c6618bf6a3672e548cb84d31d6145ee0718ddc9d83418473184d320e92e5675b919d099a46aa490cec12382134c8d9416fa58e05bc490808702de01242e58b9522f61cac1b1812f2ab2040c614833ca2f705bc04392c709f21d0a5cac16f06d50e268bd89c0801f2e14007416f8c921964043816f00924c8c49985cb172a0a94ae08245025e55641dd810307124dbc4da4b95810e172c0b78649285e274432c8049264657041228933025e5564655810307121cac4da89410bf61afca1e8ec309fe37d21c4c365280e18120b7c08700922e540b78107025e0eacb9293a082df2e540438049258e13e4ae082a50cb224cc09783bb049604141c4816ea59740f42189058a58f553c0434b95810e11ac2e58b94a4bb082492e4b9584960124a1784f92b822e52953c20913212e56097802310ae15e41b287af040e083c953400f9e0640f482b8ff92096375c829803500a2003a5c2d05d20ae132c8294b378af22cdc2bd4abba33e46942659194956b13fc12e8bb8926b24d41b24a4f956a2aec1e78a4f0aca2e545c252c186520dec3e14b9f81a2123a5cdd2b106c90dc670c8f6106e23f9a5c3cad717362e1c8dd8b9ea57f2a0495cc49918f94ade78494c320690f361e6830a8eab097c3aa4137826e4c6434d52a9a8da07ca953c16b2945021e9b28086997f32fc8244cb99972374a952c24b06d54a8e16e8c3692af00d4037468b930251f2043c68b010e5b6c85985dd0e825f3a043c68b12ae021c15292a30e820d842cb898117714a8e9bc868b010e0a9494dd29b17714a8658f8a1305be2c0a94fc24518514a6e2e18c432faa0b1a345c087054a567c4c0903705ae021c152959f130240dc4df8bb8810f1a2c043874110ad021e34585c30c0a1774b6d92b117721a2c2e186050b3a19645578957010e4ac42ee8c4518860914163825d09fd255e4ab860c87eb0fd451f468ba5621a2c5dc9036a51b1f6c96d5163a2c645a621b9168930303a44c0468ba562567c5c5928d2512151c958868aa51b4584944d69b01a6035c20b52878d160daa759ce97087a3aca4c0c9812fe21644aef528599d60d928f2c0e324dd021e05d81d9055647944c580869f1f3c3c1118f8ea507150c9c0405d832201721cfc457073d069ea4781a6a4eb06040c18d96a4e71e0c3c497b2a4db5cd4284526b9fb6092a934ceb123da47d23aac7550589497615f8990845f3e241179058a47726044d949bf86b626fa8f6d05701c238624eec2a505520d940b7820d03b22772043c19f25ae021a5cac2f317294766818903b099640d28e3c85b099a5e726a3c59d251e351a691cc7d1a46319a886c7b503da0af4104825f2219028e05180b5816a00b28deca89245e51f28dbc48b09120354ba9512b8a2612e2673c5132611260607497f113025e7c1624cc984960d7c7ed4cb5898240c255accc9156a32d42968ce682df0d94192820d041e0eec32b89c1135e4dbc0b74389a2560e225d1c2c713020b143de87b90eaa041c5d1515dacf23c0c11d905897431d543cd4b939e1208ec8384b8ba2ba1114220843b229d0fd65d08b8b07ea2e4a8b4c44322d1255e3a08d5f0b2d13fe4ab84ff2895) (q (ReplayFast.packedGroup 6 0x18744ef4a5994b22fa296ecee92d8d4b5e152954a97cb1f444ff864717c94aa62df92a8a59b16fc2e090c6a50339dc174527b89ce29a2938c5bf03e649b641988e90d9a50043539094a39f4014a618ef89e6b3cd48c05185a00a3be4808901723071384a615171a076530c7874dfd8f6637f2448c5c311225f3a8b2c4c929f5274e25589d30afa1edcb20512d8f860ca4bf3502b807607d2133c2bd04cd3ef673b90369dc751f48c1821c9beb1f5432a910a981b11146064c45aea240e2504d2d90cea2822606c42f230926360a98e6486b70d6c6068c45131a1d0407780b108d6598c9368132988b03bc60693ff06b6011405980b1025e04cc65589411f7a1e647018c450e8250f46fa4c4584962a245a54c0d931a03bc1ad96d5256601140589559048a0d9419e87b1103d2e6e9bc8364932710f481c498d81de4acc05880b306b64da409983c11c062d0427c8c04875f0ebc15948bd8c5609c21f4c42522e10d6e1ad83e90e8253d21f4c35b07d203bc05993570b864da48b243e981de0d6c4c680ad278609140ee92b101e649fc5718365117a4da495880b11c060774079927f26c24d5c5578e2f2d6631149ab80b11c06119c1f48ee2931b4acc077936917350b764c682dd13252e6e05886bba6ca0f021adc35b01dd0fa6608849318190d6e058835a870f11ac3cc435ba6d22e6c35d80b32056076c1ad83e9250249c41258ae30f5e525413e8386a057092c5cd902b06be02cc35d93572532473c1aa979b225940aeb8b8b9a8d772e6c05983c104960c940ed92810d753fd665b919e97374d5c93d8b9b06b602cc7018315043e5aec5a18ff51caa40ac9638efaa57f380c6024b9ba4f6548c5cd527b81660f041f0881ea39f077494c91ce82eb5e6c2e581752a9626ba2f0c5e124f54aee221842b230946ce8d7843122ed127e24f91b2a5473d9c8d8829d1c3d4a6e8d48e19053a3d82935c4311c1923b6218903c90df17bc476886f088d49a62a18a148d770f8435d52418eea5d2280ec4452039482e34182f8a3ff1de48ff907aa3db41cc3bb9074a0df41bc72b4af380024d5c57951e38b6e16bc83c42058baa081247ace0311e9475e4fa85550f21475639a97aea39f2b8c93544c18982135c8ce4db7844e5bb25a1c0011b6d290e5218b42a04716ecb8494bea0371ec4b154d8b9b165e52210d01b2032108481147938ebe1f543c951b7938e106a8bdd5c3010d411630c9044a2d710dc847516798ce4a8c63e4c7598ea48f27e3cfc704a117c62f89012917b008469d898f117a0c0ca234f4f886e459a7a2cf451e9d3d267a48e02a26307ac02f802c9e933d241c9512d96961e6470150c1a182197c73d4bb58f222ed43cc51138b225ec2868c8c315362da2751c4251d4541be21e8e64a08b16dca625027971650f42cb4a6b852650f45355021a6d6331c3ba8cbe9efb35844a687751e9936066c084149ef7245caa54e0385e2380a2f8d5f12c3617c250dca1b282530e63db87af18713cbe1208f2e9ef33df47bc85b71ef53df62da85b10b5e3df280ec42f20891a4e2f786928ae305fc2b84fbd87820edc3af97ba9f7723f4409956c9bd3027c07546858cf61a126e8cde91ba13e6e12096809d5b2674a764dc1a05e3ab482a44af804612bc34d4581971a4a5c2c04d359cee34d46004b7b840e4b62178c2f116f50f4673b8c0107a21f0a1e6c3cd1b813e46000949e990b536c6424f7589c21324833418d831a04ba20ec41d0d413cfe2e48cae9da3565c56a4ead89ba3972553c4cd2179242e285890a82e705cc11e8f748a5f14bc5534e6d9c3e038482e4e498ca6021a714c9c3134606ba710c045026905ae011816b04e928e62b08a389bf314c40574de99f7a53326e8ca4514fa0b545334dc781c2365a6cdd1ed1adb039c8bd4d3da0c2133c83a4cc38ca60262648c28f1631036615e80d898673eec7c84243a3ae090c11b8f62985b2f0c5e8839117892bfe0008e4895a3000457f42598eee2b42114c22904b10b96172962e91b7236c8894b818f5e2e02611c5bf21a10cae3ed832a84fb06f413e42c18c4e0b02605c035006236b25f9c1ef24152fc60f68df8932724cc9ab8992895b070425649c583ca27120e2c1c51ad924c60f58930900f17744034b958f163cfa067c2a5019d00be0f5802e8b1f132c2c74ad18b6e2b425c0c7b91da10ac6158820f138105c699d875d02e2554a5b5cc2317e630ca45bc08b249110d66168b6b184e307445b8565086922de45b924096e313bc8954b6d945e060c0c08d9295df366c71484d31c410d1642083450002156255ac03b192126a64d4819e82cb05940cf4aab825a04ac016410f861e043c1864a9b998644c252ec0012c1a3042517ce6d216205fc6f44a1f9cee29cc60049178c4647549c948c99cee0b1c60048c39192245c461439396e2316c1c98c0a8ee31f543b8495d80025a12160c2c12d65245e14c82811b8d23266d68eeb050e3cca380c59d0e02051a3dfca5d21c508469e682110f7a268238ac7b10f7d19767b091ab1c3234f48cb422f9f365da4117453192ba14c450f465199e64bec09f45318e261c548d7452f8a5e2fc42988aee8a5f14bc4644457970212643288a2f15360e3c51f42bb888237ea0b7c489122e122a04cc0870b9609dc0b782bb08ae0aa415284650fb619742bc857f0a92) (ReplayFast.packedGroup 6 0x601c2a186970afe06e40d993792712180c2fc85c30d2a4d5c49997d716f2345c27f9025083e11ac70080af01ca2a2c5418a1314fa22fc515441f8bf22a4c8848cab083e106c88a44b18ca64d5c49986030d2e15fc0dc84fd0f6e417c84898070a8606dc0d99379271217e42e186951c0619147e082691b4e5f7c2588d4118b242b4699900300023a6c1bf92cf1f213a6e02c848d21523a6c853509198c6591a82fd3792712194caad4d6bb00e150c34b857f037206dc0d993792712170c34a9357126618842d584b1276a193c1de8dbb011254e492a93de901b11ac02e8a9289fb1a5c2bf81b926f24e242fc85c30d2a4d5c49994db1aa21f0c2d589a71ad62a4c27e86970afe06e434a97df26ae24cc4d39379271213fc329846b08ca0e7c52a8001101935ae2e19357126617e434b857f03721a543e198070a864e249918cab115a106cbfa91cd0ca601742374d338776316427f90aa89fb194c1de40db83422da2052d35720ae000432980a508d6366c52a40a5b00e036c3a086950d2e4534052951507d1029682b80011ad61a5434b8fc1014a5f7cbeb8f7281b7194c82b800126ae353c27e90571ad61a5434b935707d634cc06d93b51f8134ce1038f9089fb437482b80010d2a13f4bc583eb108113f682b800109f902960528f6091bb172402f85e90836146420c947f03d61cc4a6d85ab0d5e1acc9dc86751a650ce627d813326fe537a175c1c106720baa02ec04500ba2372052d4f1229901763da819112660294022805d032e4f0427c84ef2ba24b6c9bf93890f5e1ecc8fd8b9f2b3e2abc0c695bc97b72f6c8ff91ec996b417c65a9032a0bf132426a905ea11f4bec55e8b88a1131f643a35085a77e37f44bf50018f621edc3de81a29fdf133ca61476f8ede42dc8588775216936ce0008db31bba0a748394f9589f204ca7abcdd126ae53a279bc53b02b139860c084e300830104a6b4c638b9209fc9394c5b89ee2efa604d5e71fe506362e1979b031a181245ed7130b8a1ac44c147c18f821ecc3de86951ead0e561ca84e309ba41a21cace6109aa398a1c6c39518e230541c68c62872b1db460483950736316a041c083058222f494a4f27a5124f7a245c4890582122a0c6c73b0e523d5a082c10503193c5612680bc9dc742ac892871122512a8e551850899c7054c671428380760a0ca484e6b9e4e1a0478f4de780760a74a3194be9b575bec5ad43298f620ca41e647dd8fba0d747f74915a68e24526a1c6a72ae5304eb5296c5182534de96291dd1b5531e654493df1dc5148679b8520936f1a5c2e19357126648d4a0189b70c152d96bec8b651a8527e639989f8941333cc2ef813e93af173427b889892f309145a848f982961a2a3fec5dd0fef1714a5447c5862a0d5a399c6a701fe20444749749024a1b343e281510d89103627792e8879718345e982ce847300ec11c92fd0b1a4d2a184c04909f24db2110c5bf006a08dc0fb41958f1e169208cc5c9063e246439985a48127427404984432145024e84e916b213e42748b590a11cd60c2484983f1032a3e540278f150446088425f803f213a078c5df8de701c601dc0bf80930ff61ff43f287f70232255a184c1951f2a3c54111909d08ca119c184422184424002184cde7214a428407185bb053a5c7a110c1951f2a3c5400082210612530c84743099cd606547ca8f150442000484e80e70612424c1e58de708d6429430b8d10879738f4401883528450c260ca8f951e2a088400084671bce119485294bf106a119c6f388f921410a361538980832b065498590a2832b40040ca828d1bcd076e151879a832b422469b93092122017cbf881db0c82091418489b323ee10349b3879b032a571c1ec82a307964a545048c790c19076e984909100be177c20d97f12112400400081eb1a6e421491e947d0d16035c03f82a324ce39ac0229575131200b44bc81db021221044eb8c48a4cf054457a5089a11242942359306a113422480080011e2a16ec84e90a10d0e00d4119877b24cd4c2e221909ca60f423c21b909c851b0a340708001260d427e991909f08824272983ca1326ca2bd2146d307214a038478a82330002177c985908f051a39ac0a88153210a427c12292ff8e824bfa146d323213e055c842828d0af14c2e78a85c1298659cc25f811d02ee04cc735530781c23c541198001006a16ecbc19673106a20c40bb87f9100622144288095001201bc9839085048a4c2c15a82f90cf25e145a8909f0876423a983cf15006a05447358133097e0fb40ab9307211d4c2e4d99091261310ac84e5307939213e484f530596b60e745e251e7a4622e9a0d1c7c30cc64f4c0d14873963202bc1a88c668333008443981988fcf1a043f3496980421f442fd860112d10e5e2dd8396a3b3166c2c993d323a13dd63da878527a6276a69ed1d91eea34f24d5c0211356479a981c03b28ea40aa003c00719394c0610f974119e54bf62df946d03ed4be639c93cea5eb51549de94e4a4fb00942ac8b6891eb0f0447a52118e924842926c251017909fe3e985c50f06190c34a827f249932be2e287c3134e32ba0b6d247282a05b26dbcdb724f94bc604c831e991b0bcc349892e94031aa407e8c8c8d331d14500869899770d4465d52ef87564d6a975c4ef286d4b9602280eea5bf021c1d748b991720cdc35985aa8c3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d221b7c83311d220d401f86a706de350a067c9e3019d2e0693f931a81cb16ec0724b63809252b2257c015095d2d869128eec93131ed44c44b5f8faa27d24e9c7df243d0ca63de832881b3150c4e9405780ae03623ddc7bb170112b666482508387070c2564b5d9e0e09424f0c5c513c1194610f8650826f352409b49bf937e0942513cef51a35149e2938c548187030c8f749cb868a54524d4c0211351228e0f788a285231ed4148418f8cd2063a02cc5dd00b1245e2e289ca901b17247eb4691a4c619a4702440b93865eea1a2c6a10583029434f4269a03a5d0a127d02906cd003e134800f28be188c32a81ed0e2a1f543c187c3179e31ac2a18547157e4ac43738e77179e1acc406891719d60afc12742698faa1954635862303da09a43dc82c1130e003c71486d70a950b0613482c11cee2afc6358623108e09c4044801b149e57ec007937f13c618c45e792212562092c2ac8f8b16be2d8c5138b5d16c2102c3e7869084d31f5432a8c6b28be188c0f68269108e4e4c044875f0f86268c2a5800f09ee11ba134c00f25122afc3ea865518d6517c31181ed179e1e0c7148fd72562068c62c836509ee2dfa0e5c335171d06be934928e82e307240e581cd1431003e55f87d50caa4dfc635945f13c6188c0f6940b26f206dc1a28795001e44cc4d1854902f234541e88d171a0e0ddc0d7898724aa1afc0b884652395003e55f93790caa188c0f6800f04d235026b5d2bb23653546221842b219d35061b28c5913c6094492285f2801f1f546358abf068a1e549bc945f13c61f0c1e8800f0a96345c1bb8d07057e33ac1b2824f98b2093c2f9c5f32025341e311884704e21ede0448d06801f278c9bc87d518d62afc1a283d128be1e54a0581b726fe188c2a183b706ee1edc4238271011211bc00d84eb149e0ecc63b800e8f6f1e541bb945f0f8619540f689870cea1afcbdb84eb2b3d0d169bc865526fe278c31181ed0f6e1ee43af878712fa09bc6a992d52aa62de468b883d0036252c2a184f909d6105c2f5820b042649141b4834522052bbe5778d41012613347124d41899613946cc4d339c7e34cc72184cd1ed934ce26584e51c752afe3ea865518d6517c55f85470a865ecc3af8d16957f1f5432a937f18d6517c4f1862303da2afc3c787871e72500c39492810a921a8c5f88d1706ee1afc0b88465011219d422696da82e305c425b8015066a434a68bcd5325aa554c683c01321a52afea0581b70faa1954a2f862303da2afc448859d0bba177ca0191170ebe29cc6834c6b971a31aa683d45f0c4607b49c997790ebe500c4484c6b8c46277caa585cb171530ae3a48df8983b0d6c1b149e3a532278a5bccd532ee52db67818a69205d2bee9828bd0952758fc1284a63a3be16ac107830e94b72a6c1648b68945f2db45178df302fa39ea4f1c84701dd26168148364901b2f3c2e4836506d65aecb8b8f7a850f36d477882872ee91796bf882488a47149429185e50831201e23580868e07038c82c45b38b3a1644a7044fd8ce2278c246445b8bde1b1220ed055088641aa209c4131ec616cc7a144138b6a17048a7440f9e3e530c85d4241856631ac157423d8ce24ad441e823d14ba19c424485dd081e104c3ef841c847b19c424492b5107a08f42ee847f05ad08f633884890bd21774125422b83fa2482049ceb7012610dc75040939d6e090475b84fd0126119c6cf80e31d92119476787031a0e171c2158ea7100e1214351845b101a3a041158e431da60a7493796731ca2060c74a94f90a8e4a22049c4fd0b8e1c0c75b842b1d4e024c2ee8609101a3aac11e824685073da49148282847b13f42e3842b1d4e201c23c880d1d0208ac54485451cd2390c5df8e9d1b3d08ae27e85c70126087c115823c8e073adc27e85c701261c0a406c4fd0b8e024c3a087038c0a17742158ea6847b30a472340e580ee52fc44a8617053a4c0c2b29022812739a411e8d9f01c200c400080e51d9e19e472182331da65e0c4168835106203d4401885105f20ad4637926f1a1e02542c686111ca201c413a827106da3dc4180809284831104762423d9c8639a4119800101ca3b4c01a81f51062493c7678679047a4964755423d8e06119c75040e59cd2039410f8227048208f47238ecd1d021dae2ef92ff300d03960728d9f08d61c0c75040e58ca6039427ec4fd1d9903969ab80a51cd23adc00080e514811c0e21b8eb689fb110c75b44b1a4d6386a21ad1970a26467a20fc1a124f90dfe81a8a691e1106e60de81b70335029630185f90b861a5434b98070c624d5c499857f27124de40d981b9014a152c4c28f3f0962194c20f862106fe16ac38197df0e9e1d842328469004a13f460e8afb18560d4421a44fd826634fa20fd3890d2e15fc0da81b70372180cc0380a50a96194c2fc869526ae123420f95351f821064bee441f8d2a1a5c2bf81b7091a4d5c49985c3036617e42ae81b50372180cc0380a50a96261420f85c30c3e3b0c3b597dd1f9e434a258c6970afe06e405286030bf24de49c486530d2a1a5c9ab8933300e152c4c285c31c220ef220fc6450e050296327841f1f8212c430185f90ca60e2c05298070a861a5c2bf81b926f24e2429585c30d2a17b49ab89331ad60ef402c8d510dda20346b684fd0002283e215904289fb298c50782b914b5107e7e084b1014a) (ReplayFast.packedGroup 6 0x1e6c2468bb9026617347448a8118fa319c66c8c7297cf2f9c5f68bdf19b2292a744cc7711d53a1e8f78d4e8be7171c5fe85cd171a4a240bc933f26d258748b08be91d0617ca742c83d08313a0eb0e8be28ac7158c81247b5a0ba397478190530b7e2282348c7b50d2130763da8c1c98d71ed4635491f8f6a247a740c7b5200106363da818c9cd31ed48424c638f6a318a0d1c7b5034504663da81188c3b1ed430e427f8f6a09fa4dbc7b5136d14863da85209a6f1ed469b4caf8f6a32ba4d5c7b513550d6e3da835a91231ed44484e558f6a44b2728c7b5236d0c9e3da83269c971ed47e34e478f6a4b02642c7b51909390e3da911893b71ed44ed4ce98f6a33a2513c7b5144d12b63da84ac9b231ed46c84d798f6a35e2702c7b51c0938fe3da910693c31ed44f04d1b8f6a346a48bc7b5122d13a63da84e89b8b1ed46e24a6d8f6a29b261cc7b5187138ee3da913c9c6b1ed488746298f6a18a2717c7b5232103163da80c49b431ed46d04ba58f6a2e925cac7b51729279e3da89e69c4b1ed479e40f18f6a03c2708c7b51e710ece3da83b29a2b1ed468a42e98f6a0ba24e6c7b51399271e3da89c68cc71ed43314e018f6a536a6fcc7b52ac933763da8cdc8d471ed43514df38f6a56726cac7b52f6501ee3da807a9b1b1ed4bef4d598f6a3f6a681c7b52805332e3da93b4995b1ed49ec4c9f8f6a4f92621c7b5252925fe3da897e98671ed491347c38f6a1f0a0e3c7b5038d2ffe222967a972330cc8b18443087a3dbc7b94ae58f6a1f4c3ae9402948f4eb4255976e93731a743019357137201ac0348ae49373291c0368a18932b1ed415f89cc92eb33fc5c8491580de409480c88631df5134e27184d291e313dc9c848db8f6a32b413a489dafb6236a414c7b51a05203e0ab97148fff261c99647938392592a13cc7b50fb60cac2a3827889bb004c26e476387564e6a063c3ab018d02fe43380be86a30d44b954755920617bcbfc474b9642081c7988d588ab31d2c3008d20816b076497b93c1016a068226ec0230ea90c0e95389b8852f00541818fcc81b70a5c2ac80da895317240f586b3133216ac3c187891b39122e26d84dd012511463da85c30e5e1c8c2fd94db138629b21fad3df0112122a037c3f51d2638d4744806f1d0e185c6888e5480df114474184671b2a38d41fa8e9300de5e0c72a406f906a200c1fa8e931d1223c47258e35053a498400485bb007651dc74380e31a1e543c418924f106623a43fc882d1152114474187631d22171c3c9844100de3a3421581c91d0a177464986a50952004420394af097e13ac74780931d16558c3ba8973094a1f2c65096fe89531d8c748943d287e142c74584a50952158c74747939c6a08cc72a476388863a22114c83f107208a20b5c0210b5609d43b1816a8d6b0b3c24b461b850a532a269c4e101250fd61fa84651d0e3a242358d950b963954221844108563a447468e8509a6101c0088e3525c208cc2e9c4791d39134e4a5854318860162228c4371d110fd674484371d050fc623d82828703125424c8cca859319a402c9682824f0bcc9d340c1a41215fa031cdd71cba415c0bf85bf09a6221cae9902f0182416c2e5846520960fd41f8807700c603dc07e8ff90d7a0194275905502a6363413b82c912ea2fc41bb8bff062619cc1098a7280c700fc0f1922d024e533c40780630ffd03063ba838080cb3c0c72e86c108d655346eb84650022004c00a905711d6412c1fa817f00ee134c44e80650b1a1a94229854d0975019647f83f10b7e1b0401f81e30d9e1b341c4870b203e0304308861b1f720a94139836d06ee3fe407e929d245a0194a6740c18f6a22741f8882908a2114c2e884790a9a106425d80c10d721ad491a8d4489a705fc40a8805106e143c09180671f090e062df86c1247e4d2c419858d11d223ac367427d8d4e134c07f950284db1ed4043811884d726544ea4269875a1e4a066c5450809031e12e8381037a2452060d0590ba640f2041c7b526ae033413b80c1193e032c57c808326ae09dc0608c9f019a2be40e0827d048a031c47d8aae818f032c13b80c1193e031c13e826d019209a2041c24701062aba134c0ad04d5033600080cd1e0607162218f0a819b09dc0608c9f0b26166c06580c704da07b400080cd038206dc0de81c5113214440238269116a263c27c84eb053604541bb8b4a818303046f980c1019a06dc717842b1f6937ce22190cc86ab094412589bf06aa24e26f1c069149536d641988e91a851f96a1785952881023e04787e4952313cc4e4417182e22a4476846d18bbe1b426adc1eb130619ac3808d5a9b4f144ca584d9f97de523a38acde101c6416a34dc7150d351c86278872098071ce44fd48439fd6462c60191a91086466a6ccc3b106d50486af581209a4b03840738e1c878f0f1c37988d8949b1a7452647338e661292386c5b10cfe1c34692863c921b39b407180e71bc5209e0738a608457209c4868e2a83fb08ac0fe84e5099a46d26b6d2390e82601a6a4d0371abe5b6a6a0ceb31d3e110c7594cf7886e3a8a12dc7770b6e1864a7288df107e03d4354825a958b0fbc67b4a3f879e28fc2b18ac4904b20947b24d17806a00cc71c4d0788864ce248fc6b303de171439a891f0dc533ae2218e5c99932f5cac04c6b8b5625f4a6d879698ab08dca214b8f898a)) (q (ReplayFast.packedGroup 6 0x1e14200936912664dfc3ea8b8d09ee068c8ea8273049a3a1a139ce7723de0944b55923b160509c603282030f0a10049b489330faa2e3427b81a304062e34139806508024da499f87d50c4e13dc3c787851266226447885a9002609341388e291a9e2fa47c1427380ca09ccb8e801311e109ce3ea80650f0a13dc20093691266068a101c06508024da4499937f267e1f54101800f277e1e5c6fe875b0ebe25f4384958504e6004c4788c61080e02f450d820b1aae31642598a2f16d1080e200936912664dfc99f87d504060dcc3cb864708d615fc01281b5036e2da4123813f249205e49ce8a4115ee4b221b9c20300ca10049b4893326fe4cfc3dc8c390ebe1d744be82c71a7630045b48247017a282427b8baf17562eb45d8838f0ac5080e032936912664dfc99f87d504061e5c6ce864708ca11ac4148b4d138600944af86b10266586473b910284070194200936912664cfc61c897d0bbe080c024804704a2491406d420388024da4499897d0bbe4934478806483fb3b045f68e5f0996024a0bcce770f363002032c065097e10043ea8407002a05e40fe8659281227d41eb41fd82f2019425f84010faa101c00a937f267e2ed4232864f001e15fc59f81b3140e285449c417980ca12fc20087d502f2101c00a8011177e4dfc099933f26d234cc5778203176a193c007849f01c647d40fe87b90ebe1e1c6f98f4900dd07f625f813315de038c8fa80930b7e07f46ca8d030a8e5cf4728821f085649bc726420380ca12fc0bc87d50802101c0098bbf26d224cc32c879123a21d642ee821323ae11ca0fec92103fa3aec049417984064dfc03284bf026610049b4933f0faa22640bc875f28121e543c88465001e15e42bf8b3f036624e40d78aef093e038c8fa8aff2d8109066f683cc82f309040bc937f00ca12fc0998401080e00541b983d711322bbc9b4849f01c617ca120d37f00ca12fc0998401080e00541b983d704064da4499933f0faa116c32c91d918d212fc44c8407002609047418ec117da33ac995445b8802019425f889904064dfc099933f26d20edc4ae8799001e107a1b9d37f267e2d7c1b9877087af4dfc99f87d51bf2281cac183738cb20eda1aac20b1139084e651911684075b5c6bd406588024da4499937f267e1f5436182031132101c009801500ca1e643c8958323a21d6c3af8df3076e502c0da940704260902032c4010406101c008937f02662264361936912664cfc3ea86590c8e11943278599001e15e42bf81b3036e01941aa8d630a8e293a1aac933070243443c38da1076e5de44c3845b2d9901963278203267e4da432c8a5f08ca4dfc099835502de35ac1c0806486ab1f542bf81b7036a06cc3278203267e4da432c8a5f0802003c36189330b321194203801126fe04cc44c83731d160d521b9c6731d090d5620f8da106aa4d9c66b42038d864da4499933f0faa252c10185990af215fc275854309f206d41b983d71512149e952833a87af1f5432c936912661664327846b08ca4cfc0b783d707a228ca22dcded13b6178cafd8987060a26ba1ebc65926d224cc2cc846b08024dfc99f87b90f0e25f42f5820f14b60dac5f48d5086e71f542bf81b70af213e432c93690c9e11ac99f860d1c22003c69a841e84071b0c200936912661f543c891d10eb63a3c2ee82030a86052c2934203a6fe4da449986c308062f5c3ea87910ebe1d6420091d1267e252cac1875b1d1a083c22d8d571d1e17744d385ed067e087c3cc83b70ba21d3c1c589f50eda0ff46a385030a561b1423380a705462bac81482c705fa0f5c1b9842b1f0e080a1ebcc4d161e29c403486f12c120ae41eb8a9c8d8b4cfc3cc937f0faa1e443af83b713ea0abc2398bef2405116eaa288ad20510fee070921c840709dc18a8467014e0a8c2bc884315d640a416393231c6a345c07b82030b7607d441688311072493c02a94e51efd080e5ce8edb112e080c7ac437387f6594405783730bde1f2c03486c515050dce1b984231612286459d8661093221ba1b9c87110ee219c4778373160e2ccc67c8a1686e705741b943fb970e05c422d8ad9159a282c56a85ef0cc20fea22dc069147a582422d8a369d1f4da4ac187d5080224cc8e8933f0806252c3c88bd70eb61d7c746820f04953a36499836b17d2355c2ef85e904265e6424b83c49aaf431419b80231be51b0e361894b0d86355c200936912664dfc99f87d5113204cc20380131d161e643c891d10e9e1d6c3af83b7055e09041298e8d08fa17ec7f84e8d98ba319c5ba8cd518f93a2e20084070022355c99f87d526d219642328a5f0af215fc2a381b7149e0e04032905c8d871b0c6abc7d52dae355a361d33f06ca316420087d526d21db43288e890d862ee2744cef9202e00d42df87a503ee4034419924711d245d2361c93300022f8c3618251048e177c4be46c38f22365432c961d1a9d19ce339879a87030e043614c69959e01a45154c65950201a458c492183fa248404984cb1d7117ce8fa8a83150a563c515448198ca31b4627848118d1100632a87d50b9a1e443cc840107b217cc2394cd9a6fe04ca5f6cec1099a139483345f38caa1f542e687910f3210041ec933f0ebe4dfc1db89f5240654e42f993de88034cfc32a85cd0f321f543c8875f26fe0edc2e38bfd0716560c2009369055e0234233857f036e) (q (ReplayFast.packedGroup 6 0xece231917d07662abcacf485ba6ae24cc4c1484b856a24444c3484386d6444c643482f8b9a226213fc7830f1209fc72143c79cc23bf20d2c1a5078d202e0d288d8845706941154685834a1a12404c1a5285506c60d281b08f5b06943d647f58f161e143e147ef9cce138c839479f8002202a04dc79f01363bf23cfc043007e395a3b2c6470c9e17744484757a38e30d442d4701841a40a216ec91100020b722fbd0dd21f21a0487b45778cd61c04b1382ce8abf386c3418e1c85d711ac17586531f7a48e2175c7d926ae24cc30185f7300e1a5423587410e5223547008d53018a0b3c175879b0da1128600088f6847717144af85aa844b29940348b00834b089411d84a1034a157c62d892a88ab1774716844c834b06943ab891b10be128422a85dd044a206410f85c50e6a181449680010ac6530c3e984bf0992225a250c1a50eae2494250843d125515d62768da68ae7054407f84cd28851286250823a8ad7144c2a5455f834a1d5a26ac00129e110b60bb8122834b10ec49581a50476246c2bb846b08ce135441788092a82226c3cf41a5834a10ec216892a88ab11543b24149813a24cc0848045275e00b204ec109008a4c64915818b032202744c78149038d150601a822303e9135611285cd0476226427887ee88ab10bc3ab823b08aa128602388f104491156212892a889f241471542df8b921e2432389c70b55036606c87b110dd08ee22781a5047608942b9857508aa20bc26a82df12c21e3c2a0885f0fde53ec43f88a909421a9495e8553929653b216fc4d5123608ec425857303060b7a2a0c4f50d62279226ac91b047613243f784d50eae113c0d282250d625104440445584760ff49a6444f909608ec2b9891b09c605fc16fc8430ad508ee4258225125631842e682df034a24942a08407089e217c00a84310eae08ec3b28da70fde246c266817f0ae611542b58809119e119441b94bf105d15061128573097e13c448d95170fdd113e222892485bf0894495844f08ca1734630884b034a24b448d882f000205fc45985410abe181430685dd0bbe087c3b288f30aa6222c3fa88052a420b7c0014541844a15cc2ba870b0e6a1cdc3ab887b09b205542b585411182231a459c92d000220bc48d82250cf2157c44ec73510ad157e11285cd0ae6157c2b5856d097e13343b68897a8d21fba2afc2250b9a231446588a911c61e7c31e87ef0eda157a227c84b089e2022437c7af148d21a661c89190cc6534a3cfc4cd3021162e290840529a910b663082258f3e0894417891b0b1610b44958cfb1087232c4418842885b10b4425891b0b160894417879f08ce3464404458b844a20bc3cf87750b6e10b442584e109ae13944958757034a4c8c49284671012347c341892c885b08943cf882f1236217c14e842d034a13940bf91792a3d10b643487570eea21bc495858b0fde13cc21687e50ec921a62c587ef09ae33ec46788cb119a20dc47188fd127652f4361896110d2355446b442d8b161fbc3ba886f125613cc44b8757085a27244924897a64610c44924881884a1d922c5c8b31235154e2bb85750b1508e6388823888ab01dc2bb8573301a154a112c22508aa113e4968001089d115622a884a844b089440445538ae6604a112c22508aa1e7c425855308ca24aa2a9c553124a246c49b8887106e217caab892c8aa718842b9888113be601c052892d123626dc000893709c221fc44188a9119633d42b587ef02fe154c0d284ef184d22063b6891b10df15cc49b84e11101089622a892d044a09dc42584651012113e03b844f245223da112c92d10de3924495887b113a24942e188970ca6087c1128c2911e52276437892b1c9221ec496823f112f09dca61885e90df1e7c49584e112351c262a387db13e511563cf870908d211ac43488091256246c22a84e1111221fc421d4fb10bd1c264968001108e0a9c2bb857308d220f4612933b1aa51bfe000823303e91b161a088fb17d11b0e3ba84d716191a469568e248ce7319c62e839118fd17d638885f50dfd192e6388c89187a183c545447d988211f415a84b28c872ef4301894e8be7021c15945eb9a021bdc84445a98c96190c5d245639aee0d12041c08301e514a6807842f200d12ce94c8c3688b710dc802440188022c62205c35b048d10061a18c5287af2c64057815b18a50f3613b91ef07ea38221b9c7d31c0909c63c7802118c501965c687d500ca09c41b9820309ee475432c844b240611ca1b9cc5b0af109c6101940900ca10049b4893326fe4cfc3ea82710db61b4c6308899080e004c00a953706e60cac4e78b8d1d020f34314857f036606dc09c8463133e445c6c8866312ce093476e8a59145e2d6a1e6c65908e50dce03282710e722e32139c5bb269207d2138c06508021c84101865926d224cc3ea85790afe13dc74081b50dce257c4eb88f10a9611cc00885291aba56b2101c7d5040615fc0d980650af213dc327840113ae23c4239801304e21cd4348872127a627b2138c0650faa15e447880130c9e275c239857f036610049b489331af65e6468e86670cca04e4205872084072e3403288f10026004427b82030e72152c4eb8c6108024be49b48933267e1f542d98e810e420d944be87c307a24fa45d383b3090a5c7420f878f08e5080e03287d50406275c2bc420380ca318413882030f1e) (ReplayFast.packedGroup 6 0x6fa14ac21f0082063c0528a7529850106052818f0082180c41790388083180c417818f0bfe180c05285f9043e19e481a8efd0b7600d43b487a9052a52e40fa861910623ecc927863d0ef640641518040852b087c052818f206a3bf401a87690f5216ec2ff86030bf209dc14a829b203207dc020d3572afa395c77e85bb206a24cc33c882d106203d4454924f060218dc3b690472af61d5c8188ff7211a53bc2b280408603395c2c686110b56561435986b106da3fdc84683008f533bf42dd93570cf240ec3ba881d052a0a6c80c957d1cae3e14419883111d2493c5f591548ed3063c3b4477d906616343f841bf821206fa399c6a701fe1cca38ac04313f119ae8a9842b228114568188a691e09010691680411df9063e445818f0bfe180c2fc851525c210540088543080d14564178a0f20ad0e5e2ff860326ae24cc65787d328d10dce301882e831f087c0529323031e0dcc28a83970bfe2264275888b0cd6139436087a901ce466c2538f648cd70dcc3ba80a5072e5e448a2808d0a2a4d5c49986c11ea6063c301806926f24e245568b3d15b62d645a38b110f9a060424a9372872f0dcc28a84e5014a4d5c49986c11ea6063c3358775072e13ac0348b4e872f0dcc052818f0cd611cc4458679072e382431c466b9a4a1c521cbc679043e029428a803306e613940c78397113514560c793230a2a13ac5df86648a2b02941b993230c0619e428a84bf0cd6119c4178e5f1cce396c3ba85b70c2e153c78886368cd7063c99186659862039c6e345158bfe02945df84070022004c28a89bc86e7063c2ff86030cca2efc20380110026243445983728ccb063c27b866b0cca58e4787466b88ce2432332c4eb09ee063c99180a5043e19943d480e723611996052847326ae13dc201818f043e19e433290510c2e52e413b8285114a3f0a332c0e718de185c8c644a7807e1df21b9c51506e50b061c59797127d063e30180a50bf24d5c49984a7031e13dc7a987df243e13dc9ab882f05821dd456593790a862aa451291bb15850b0682e842b2c6a41220c7c7df031e2efc2ff84070022004c16085158c06029433495ad08e656c4bb8854a831f17fc30180a50bf24d5c49984eb177e101c00980150fbe06fc239818f0a95129e99185ff0c0602942fc93571266129c2758bbf080e005445987df037e19943358d7711a211cc6478de11cce41ec7ff817f09ca370a0dfca271a3637e42ae8515037d22ce2ff84eb080e005430185f926ae24cc4e788bd28d21ac428a87d30fea31aa253d3230c06029425388b309ee275c4638de09167180c052821f105e1ea673390650066235a253d323014a087c01888c111aa235c253817f271200043d48b68894f236410f88d70002024c72085bf24de40ac727882d106a22a440180951c7a343c03888b3094e18b42a689d308c5236626584cd0125235e0fe8e6720f61df478648d5a64602949ab84f711aa399c0bf84cd0a4e4dfc51a48d58c06231e6bb837291834c8c8328f6b1d7a00040bf8003100620d40f848b39eb61df4754489b9e0a03846d743979f0a20c4927877d072e0384832829d12e50e5e7c2883311d23764711877522aa163400083968efb3e1441a8813105a22a43d2877d0aca48ca252cf85106623a441a8813105a22a42df80ff0d4e1e942529233117e350a44bcccb227d222e05289d29103401477c901724f6394a43fd05b1e0609dc14d91812c0a407a43dc2771e69158e30187df0ac60294c0389d32fe24c8cb6d486f859a4dac6638cbf29e21dd4650903090bf0174421c33523a520be6bb83458fbe0d123c5c2450bf202948a2891f0f164de4a28478b867a06d49ca4769814a11da303cc2f1a4d17860048aa08a4f180c37242e385c63c0a1b9c3730dc90ece2de948687532ee412e895c8663494464e42038f1e080c3c5881e840701941018476858b05fc72e42038d664dfc30383ad066a0c3c3c5878503de080c16286d91ea90b1610182c50f161acc0f786df13061a7a162c2030d6651345fe86e684074dfc30383ad066a0ea41bb820323a60ecc2f085c5058a03a499e8c01142a1d5c198824b1f162f1a198d37f0c0e0eb419a8377058a03a42f085c50b221acc1879535064a094410c42c58bc21b642e283b326fe181c1d683350406474c359830f07520ddc046878b0f0a0e2c162832506623dd459083d1017a33cc5f3875719ce472a162c6d90b8a0eb419a91d30d660c3c1d48377011a1e2c1c58f8b058a1fd41638e470e0e300412492e30eae2f9a162c5c50f7a5bcc16281c10a4d17861d982030d664dfc30383ad066a0c3c1bb878b0f0a07bc37397fb133e261c236808122fa1784b678768876720bc101c607075a080c1d9445d806a09ca1d9c6df0d664dfc30383ad066a0c3ca9a83a90f161e140f7846d0102210c92283b3169a37b4bb085d923950ece22e84590765210e0f786df0d660c3c3c588430662081c3148a6290871b6c5ca824a8e0b171468186088ce3367410c460780ca4dfc3598311066a0ec41518277004658dc18692312a8e1e2c3c281ef08da2fd442f86710fea39541988705058e091c24b87570c0e3b745f491ce8ce34dfc3598311066a0a8c1d8846d2c6e008c0f7830d10be050c00e87bd0c4a56c424289970ce22d3407485c51086007c8e5485f8f161e14bfd899f22f9)))) (q (q (ReplayFast.packedGroup 6 0x177c45396cb164a22cc35387fb0e1618146a285ad08761b045928f1903e620b445491f3287641f2459c43b21791fee59787fa914f190456e4879812a016c32081c1036a21e44c4899b114b23e45444879812a217410f864110f222866f5843b1be121e60388001100200d40f88835100623da400cf230ff710ec78c409590ba0004020821f0206016c32081c1036a177c0f585c718c2012407989c91a62182c01684bf0e163ba403888a1114a21e46d28f251e42038401880950d4e1fec400888911d21da4ab185851e5252ec2328f1c914b0004795893d1bee00d4a3248a1814e571c52e48798b7e07cc41988e90d9a500435286a721020cbc8f9485d843e19042ef8ef9006a21741e485c718c234c43059017201a1c2c2df901103ee50c43b4485d8a364c8cb6c479d9df24034a2290168097177c157860b24ba171c025409f813e4ab2017c1c1036a06ec00a8023080e0fdc017474b9cee27340bc466b8b8a010402d85df0c0a50f4b65922f0d15162e1f58c0083b749dc1f187b303b50f6e8fa959105e6329a1bac5df10321714020860500b607040f5820713160c8c0a6868b0da61ac42c5417b82f62cac30a8374864717144ca86d510961e6a17ec54728190b161628dd68363166c2c9860a82fb19ac4a2411f963e1d2cb6f411b8d4603ee681860a81f335bc0d040dfa8b6183206dc2b305ba036a06ed7ef2fe5023e0a881e300a20fbc10f95d508562a8441680dd01f2023c06f811e811f00e408d808e81f3054462a80df81fa3fe206ec1510e16087caea883310c20d5c41a8813007205a41e18aa101ba037c12381fb05fa228462a80fb024603e40d8817d10ba21e4191879d07b5228648684e51b351a2ea3e89950d15222ea458f8488f711ec875486b85460b72417c01d25c511ee73f847b2201209e94494928ae31dd446585708fe3459c64847478b8609421e7c3cf147e159c51c460b8c16010430244c18982465c26291aa834f4f7c0d34573952a126459444898e162efc25f846b0e8e1fc42758d17091216dc2b988ff106e5bd478f8e3911423d722b9c5b70d961b343ba86a7232d122690691a921c23ad48cd85bf0ae50346893877522450166244848d00b2250406848238b8e5c449a986048fd71d9c35147abb00e382a31dca89048d18de0008687104d0b4e8b191b1235e0b4c70f803b254655543f586370a7e46948d58835100618ec1fd81771f2a024a31dd1b10b764a8c70f8e6d046659ca31bd2a31c3e0b4c01d91af2aaa20d43fc88031c3e39b447b800912ad0486401881302fe0482309c3d31771174678794f12075127621b90be86eb05740d8886b06e9126e93b92790f5511ee87c84a71e5101ce73a84371cde01cc6c9847b08ce39ca23dc4371cde20bc2e380731b26226421b8e6f105e11ec7c0849a88f701cc6c984371cde20bc23d809318b6126e2208e7888f739ec24e84bf086e39bc41785c700e6364c36086a70a0611ac73f86170b6e1dd423d849b0cf2010431b860b11c61c2ca99449b8a92181223dc82f00e6364c21b8e6f0ba2177c44581e51c8901ce71988231cfa394c21b8e6f046601cc2df85bb012639fc2328e731d3a11e423d8e710bba5fc440c82470907601c66240739ca608cc00080e3006210dc73786ff08563a9441a88311ce6200c4538851249e119473f868724c2543c31d863d05f601cc30981cd073a241c241849a9137177440c488b88ce39ec2c78e72910f1e243e1482f9cfa208e2218e7490331fdc02088188a8316ec2a046a18266024a16ed37905b916a60008c108b3f183467942dd85ba4d5c94c8bb285bb49143ef92451cee1a848fc82dd17a6328c5b042dda48a294c16e8e770fb248e4be898071ada1a8c2cf861f14e62d94062882311f5169e2d485a68cd710dc3354815a3521ddc8d547f1a64631843a347ef80821a7206ac48d01aa27ba3d4c9a50d451e2e23290d68ed3132caaf46038b9634c22ffc231284517e60008e9887f700041fd456b8782107a2b1d37906d5149e020824a88eb57ec1574397880a1ac4b4b437f9b562b821b9c3951cae136481943019c060f046724295888210bc70640418082601a0dfc2b3055e0eac23a418f8d16091a052c67307ae319a020c0410f1606fa020c60306020a54417818f060206fc02085ff014a17e433c809b06e60c040df8041014a087c33c94c3097e1fbc293876d068d0dce7848f0d1c623be42dc84e302a20ffca928bd9110e3c04770881519260494359902c860306fc0c7856306720b3a14ac0a5031e451418080010082087c3ab8a6905290c060df860326ae24cc45e84ed072d06fe0c780a5043e4d5c0df8001060236cc7d88f0920e60a6c812957d2eda0dfa180c18f037e0004020821f086e41742708b6c852b00040c782e2837f19e40528041037e0a541b98f0d1e1e00dc4b9925107650a560df8041086e3d820dfc1bf043e01044a48831249e20d4442818f0c0619e414a94c312e6459441784bf197e15ac83342958c060a544179074852b19e410f8041129220c492781bf0c06530cbf0863c837f029402085ff0c0617e410f8295060241cc76391c91aee06fc7f791b88603087c0208949106a221402183b3060106fe9ab893309de06fa180c295014a01042ff86030bf2087c9ab893320f6024c6bb94c3097e13248df81bf8fbe) (q (ReplayFast.packedGroup 6 0x6d410f93f7040e2ee4075409f803e190402d832f0e12421a017c09f005e016c13585df0436050c9aa80950c1a2bb45788a02805f190402d809504d6007c04f85df0436050c19781eb036a07046f49355097e09dc039870b2c5a03345f1802e819b2bb42018a02813f03340e1820704d6025432081b50276177c0fd809f024e2c4c695851b0c16171c78d4127815e010403985ed0de60c8442c88711206049c58f8f4b0a56010458f83eb1a9a2c54591892f2cee284c9ac8ace824f1bcc0a98f4b02820fac636409f827607ec0f5864100b60254135801f097e03340e18207015e0864379832110b2240c438821f00e600fc13b81f1106a204c02081b50bda0fac1e481450e3a027c0ad812314262c7c59181271629056e09d86f30642216443880412bfe31b4644815b13e20e2c0cc8b768793053407b918f0792320463687cd2f8d0f2637981531e95086610f8073008217b45898c570f960fac6278219210e03ac1798a7926c2314210cc3eb189e06d40a28543013e0a3c1798a788387010410f801f04d6190404a807300b607040da81bb0bbe07ac6ac831502860cbc6f480eb07d62ee2075cff31df24b1c80b40cd808212fc00f826b04ee025402d8641038206d40dd85df03d61c2c9fb80cd1ab203ac0a18de8819b0334300801f04d6025402d8641038206d4103898b0dee070c8648504819b09ac0da93f70c021c2c02084bf003e09dc320809500b607042ef80f301d6081c4c582190d7a421c06688a50806443210cc6f7036a016c32081c383861524bad40eb80e606d40dd8d59065e2ee4017cff31df225b480b401f84d609dc320809500e6016c0e081b50376177c00f802f09e203ac10f80410bfa0c8c9fb8d5901e62ee418a832f079103ae27b93550646022ec03924a805f09ac02d81c1036a06ec017832f1b8a022a017c01f0b8a09ac13b8641012a01cc02d81c1036a06ec2ef802f1ab2086418a814b0286087c02089cf07922efc075860b27ee2ee21e4cff31df240340198c2f03e100be2ef802f06eb171440c8333b00e1822017c01f0b8a09ac2ef860b005e0dd200fc26b00b606d40dd801f02960514045d7d906ea389200fc5c504d6016c0e081b50376177c00f97d91c4a262c357808b1866182a045c05b003e5f6413585c5038206ec0da8e251316177c04586d50c15022e2ef88190c8206d402d801f2fb21ecc93b81bb1c4a053408682b50082025452183c90966348a00fc5c50376177c0f5814301160ccc32081b5065e171404a849b0e6a290c00f8b190f6649dc147847d0082081c3f8447d9ab611f200fc5c509361cd43d986410bbe07ac690832f012a016c32085df0cde189410c850112b21cd400f43338d6212f42d586250ab9022e2e285df01161cbc305408b86661f0c2ef81eb047618ac314814304d6016c294802d014e022a294c26b012a280a135c26b0a3f01049ab80dc84d7016c32081c1036a09ac3a5876927ee03cc28f943d12ba14a228fc74b04d619043358769043e025403987eb201e0a3c3ce842f0a3e401a3f5c1c1036a03cc9fb895c8ed307040da80f30c8209ac2ef86050b8e0f241f5895c8e97190413580bc8cd709ac32081c1036a17f43979277017a19ac079874b0a5117f62e2849b8bbe182a135c5df1032126c4878641012a01cc2ef81eb2e7a5f3c0c6821f0e161a8c3b68e7704d63be480b86a50b7e51b47c2449b8bbe146c320849b05ba2d44b6c449b8bbe146c320849b0c16171c2fe820707d62d0cb6c45fd8bbe126c30585c7043e206404a864103f617b405785170002220228bcaf51822481c603449b843e177c40c8641012a01cc0e081b5037607ac38587290e764fdc24d8e770fd6145c725879b0bfa1a444ae4517840e2d0a24dc05b1df2405c01f806103ee20b441980f511d2350c8068517021a053418a832f1811040e2ef8818812b016c04a93550c82126c08187690896177c32098070a36217224dc64100b6040c04a87690bbe086c0a5849b0c121fb45448adc893706d404a81c10ff60114075864100b6040c3b485df0436146cb6c849b17c51fee320805b020602543b485df26aa07ac01687fb0a3618242e1938510bb0b74b6c47fb83d6040c02d802d0c8202542ef821b065e4d540e081b5017a097c3fd85c326651fee9aa80bd132219bc3d981eb0bbe086c8478d2119b91da69aa85c72646012405e980713222d8c96e40958c8202542ef851b26463c6c0da81c101e621e442e8001043e06d4320805b020601042ef80951032146c991894d0b7e07cc4188851006a1da43fd93f70a8e3fec0a647fb897e146c020821f036a06ecbe7854b1ac2052c72582b52cfe1a1c17c47698c82177c04a851b26461fec678885d0002087c02d8103008220644a685bf03e620cc4748835110a07ec3b48a1d156e0fac4a78207029a2a3c2a395ff15711da62df9323103213bc7a68937217a1e943b494a71ef91fee08187fb1c4121e6320885d0bbe025428d932301ce59fa3fdc1eb0206016c022802d012a029c02e40958c8202543fd887921ea42fc3358f3a90f31fec04a864115ba1904335843b218d1fee04a885d0002087c02d864110f21fec0a588a1a87a2b7243cc6c10c82177c79190bf1e825b2c59294c28ff7016c081814d0a16190442e809503d621e40168045043e228436080010082) (ReplayFast.packedGroup 6 0x16d441695a711520434233905729a2412a0a2c3fd02875cdc0a0c89b2db504ee10f8a68824f0ff4b9b411582e62db2089ccd90dc904462ee851a821b045c162905680db414c82e902f00da40bc2688b6c80db03fc0368a9e81d7177430540df843e2db2047c0df1f123fe419f80fd022e087c0a882511e0601042ef808f205e1704a218dc109ce1fdc82e408f81be3e2419f82510bbe01047818117043e171c075972910321c2c394873b20ba1ed424485bf0e2e375c047903c81d70cfc12885c701be3e242ef80411e0605447fc80fd043e41540758315021a510c26f905d085e40f43459728821b3fe406f8f8903d60cfc12885df20aa171c0208f03006603f410f85bb0b7e416c82e810d106a07c413b84510c0904367818151021903ae7818151006603f410f80eb03ee161c17f8855021b415c40984d92ad903ae2e38041043e20cc43094a506ad037e19f9420819b5c5440783a6818f1e0c44340a98b86182a052cc7513b22fea051c1332d565864039409f8dca5f84049405b958e14fc1fc40598fb634da017c02f047a208c33683dd1dd100c6c038c28803f436c24e900f003e436c233846b21ae43cc30b8d111e4500be02c8822803f436c01790f100b600c4c03973d048e02a48078f231be210dc85f801f21961194bf885d321ad007e00f8fcb1e4637c421b90bf00b62f741f8878a806337c400f8fcb00ea02a48078f171e4600c401790f10bba177c7d08f991afe160a00fc02f21e2016cc03801f0097037cbe7401f805e43c402585fb003d012e025805b054a5ddc4f190af0c4607b45ee8f23013e17042df90bf21ea31844e182c0813f00bc878805b300e012c4f1973d048e0a94bbb900f1e4637c401886ff106623a404f82bf1771027e3f68bf10d4a1c2c857891721ea1b243bc90ee80b73c5c7918df1006200bc87887ed21e616ec00f821f297e20c486d924f23ca51dc2158fcb21ae432c0f6862d0bba16ac3058953090a245c87a900f0bf243ba025c05b009643ca02dcbdd201e00bc87880bd0082087c78b8f231be2016c23290db01de435c53084931d39016e807802f21e202f40208e772dd22f7410f8f231be21fb485f85c1084a49bc86587652a963f2a025d00f005e43c405e804121b603bc31b402f8886436a00fc9712ebe436c21584832195006600f80190b8a00742ef8023002a07ac40c860b0e461a2c96988a11e81007e00c801f0b8a0074bec85df043a00540f5860b080e1cbc39186d5132a13c41ee83231c0218a44c381bd0c5e04543b394588033006400e97d9043e177c017804b0002016c2e3860b1e3e438c039870b002a171c20380f712da463c38d811309d6054c841405b803a01cc02d8f2b10023c6c78c8a89287e142c5528f2080b7177c00e97d9043e0064025800100e64b3402d94c3218d016e00e97d9043e00cc2ef821d056a000407b918f2cd620c442881fb0bda01a417c82f50f9e1294a6190bd022641f44b5967d29ed012e039801d01ee00542f68ef9202e3e142df882d1066510c45488e9051e012c80296d9084a1c54a1f900c805f006400e97d9043e01cc07b80150bbe00bc77c90171f0a16fc419944311d20a3c22d804b8b8e182c203870b09d6350c806402f80320074bec821f0bbe005401785c7165a182a017c00100e600cc2f68da3085610dc85f90c71e3242e4a1f92cd2cd642f4416883311521cca00cc04b003212fc5df851c8033012c01784bf003a5f6402085df043a01cc0fd85ed003218042e185c72e9e02bc02d82bd193e0fac0ec812680b73e0c15785168033016c2ef801d043a012c01784bf2fb201040398015003e101cba78111013e06dc00c898b1f062a5c52a409f838e035c63b8fd480b7012c25f80150b2a101c28e404b803a171425f85df043a005400f81eb0096261c02d88190c161a2c521872f18662f843b08d7880b71714203404b8bbe12fc2e280150d62101c04f402f803a177c10e81eb005e1714025805a813f2064521405b80e6016c04ad0c10cbe2a9a02dc0cb0d6200642d58d830ffd012e2e284bf2aa100be25f801d2fb2087c2ef821d195200bc93f81d5177e12fc039888100025aaa017c0ed03ba1a4200fd6d501d606ec0da8e2504d600bc04f80cd003e025432081c103f6012c00a810d028a371402d93d51982031c05180a480b702bc03985ed194e1f2c02d80a3a89e322a02dcb1918f64fcc629404b80b603acbec821f037606d4712826b005e027c066801f0c82025403981c103f607ac02580a303b604ec5ba95911a460f5c1ce8e88827701cc2f6812782e202bc653959107b61f2ca6c8127202e21d426f890502822c4a093c53d24322dba025c05b01d65f640dd81b51c4a09ac017809f019a02542ef97cf009503ae0758207038503ae0a1814b005e027c066801f012a016c320935524962f5415a8e270966019e58c8a8100ce2f1a066c05b0bbe010410d881b300d027e135805b013e01042259354813f00bc02d80cd1632027c0759354813f049c0a1826b00b607040da81eb013d049e01780cd163206d40dd8e2501d70ad4259806915010336017801f0c820254039805b0e120334bec814d0c02005408684072e9d0336320801f0e1209ac02d81c1036a07ac0a180cd013f37a404f40cd803e02543208d0116a2389a04fc315013e007c320809500e6))) (q (ReplayFast.packedGroup 6 0x9440209379048e300410381db03f617b40008ed703de59f410c403d807a010c01d8e06807b00f47a142c1a5b604ca15fc5fb13c10a3e7b0803b1c310a1e3ec869885031734359885a84d71c943988a6c847b1bf44d0422dad561a820edc00103b6295a10cc0012c422bf2102ce3b138507c60008af483df1f343e58c1e83db483c04541db982e0bcc60c41c380022daa0ddcadf26822b9a0ccc7b32e71056e1778c0e829b35149904143aeea0a1c14082991b91049e6ff8f33224a54bc7e841258002018a081cdb51f09002e07a8839062e08b4abf800b0409023e3ba854d0ad1022e2e2860a80c7018c093406d8d66080c3744063829a01040a1808b20ba040c2e6972900c6414c0368e5d029a050c805808f0116417408184f1142a153435985cd2dd2091c2ef85ab1e06087c391872f1c0218a444c812480c705340a182470bbe402c0368f032dd23974020821f00c641540aa808b20ba131c07f8c55231e16ec13b905b08a202a20a6c06d1cba050c0319055201605540b98ae08287040c045905d0e6e17340319055085e050a045c06321663c0c2df806d1cba1b04031905502a6022c80581732baa1c4c57088330f6a023c43087c5248d022e031905500da3974781844520b2171c0a985bf09be022c6db842f1f0a510c81e836f01ee03f42ee90531ff2182c923923111a20ca439e96bd24be2be2045c06320aa111482c8245029a1c2c045414d80c641540368e5d02a63c0c2df803f09be338c8298d4b1ff203f47dd9400824f4164031844520a901b6031905500da111482c4125a096416c6eb94bf00ee2252036c06320aa04948298127097e130c036405f80be20ea093c12720ad050e075903c824f040c09290531e06018c82a85c7024e601c630905d0d4e00d40a0900b12f236dc82e85bf0f4a07dc3b68389105a119480f888920964b5c2a794731f7105062df871328660882093c12718c24172093c12520a6416c3ba81270cf24d5c43f8638824f04948298f031942402c01a89791b6e1e92092ca910207018c859406d939240ba031c10300c64174036811584a20104086c7350b8a5ca2036c06320ba050c031905d0e7201b406fc5cd0e41018e03680df09d6037c78181152596415c0868e5d09ca018a08ac0df20ae043472e84e51e06040c03687170496018e5df806281bf043472e905709ca037c081410d824a040c020810d20ba1cd42e283392e510436991902f00da13bc82b84e1022a1d042a585132db5040e0368103097e04340a0814d024e4c8c475412780da040c25f810d024e5b6a0a6c735103225d49098ae50c1905060368103097e043400a8109289e5e9a093c5dd0a2650fc20a801d25c6165435c8cff1ae61a8a086c103024a4b2c475806d0aea005447897368207040c72e810d024b5cdc02492eb00d904360818e5d264604540818e5d264601b43a096db19fe5102081c06d021a054480581030e8204942ee8513082a183405489d2824b04340a8900b02061d0403696db09d62efc57880ef1b6e378a081d05911da04947fc806d0a264164086815120163c0c08185b511d25cdc275854b0e161ce4a00905c824b01b428984b909d65cda086c03300da040c408812501fa3fe408690592e6e10c4275912b20790436093806d0066040c408812501fa3fe435e81ef01ee0504086806d09d65b6a0a0c5dd0a265e242d584bd089a118416441278066040c4088f03024a03f47fc806d024e144c25c84eb205e045482b928b1b6e218a093d03d086241642e396da821b2f1c9238db7064a05ca081c83300da3c0c081905d09da1ac40a185cd291a416439a94af0c1a1b8400a881915ca484a081cf03106601b47c2915d1b6e05cc3a08af10e2e5b6a036c06d0206417427b84bf021a45745b6410d80da040c82e84f70281040e03681031e060884805810d09f239747c2821f22ba36dc089c74115e1043608190530d4e5cdc82b8f030442402c81780352d2627dc6db812720b5040e82986a700da12fc41688331152040c27c8e5d20ae5344825846708ca375c2b8905a820720d4442806d097e40bc01b85bd07fd01b6829810320ba3c0c2df810d1cba01b44168833115223a413e406d821a3974781810320ba08847c2900b043e45746db874115e201b2086cf03021a4164a46810d20b220b4b9788a920a6040c086915d1e0600d482e83091ff2415c5c295490f4a412c3ba846520b504367818035020641748299323205e133c0868ff90202044c7c48db7184653dc41683171152402ca1d87412a0d044e081810d1ff2414c82e9323205e133c78186a70bbe05343a0824529e2044c9ab84b325262af415a887a829b40bc2678f0320160884b6d882d12162a22093c5c319b5044e8178f03146253c438580a910fd0436829810320ba4c8c81784cf021a2db410f81730e82306a086d05d264640bc2678db726462db2081c14d2016414c7818173021a397408993230e6a171481793cf1ff25a4c41680f518760c5c0818f888227049c630902e821b04340899052829b043482983391cba044e2669056821b04346db810322b904360868e5d18c25cdc39a8112821b414c07f8033021a402c0a88125102220cc0a69059291a3c0a0a6c141028b1cd440c806512390436829810d20b216cc40c410d828a40bc78187390b9a4f3c7fc86ab291a) (q (ReplayFast.packedGroup 6 0x11f639b814c88c34a5c1b540d181a244a218ec31d0f1a22d412c8b4a88b7130455d444b9772018a191c09d2b810646b968f5f2242467c8d28abb232a062e01a9158813b062c04e81910a961cfc2bf418b831602ec02e418b832e062ca0c409d81760274058805c813b0ce40cb818b032201149b6844b064602740e3835b01964acc6c78c1c889701149b6937f0176065c0c5844b0dba151c9588935071a4e24bc289771561112e0cb92b1008a4db42a39284883f082c05e428793aa0a1a1ccc13323ea01bc53e8a55073228aa1fcd33f17690fc65ca814c874f1c447b34117a51a045a10cc3a704310f9626584a68423004410843df8b76186a1eec1e515890c8e0da832287af13ac3f2414589ee05121e4c0010bfd0ebe01a86fe852f008c14b435183a20d421d3d29915e500a601484ae83c301940f040d98a8603621c4ce2f0b550dd69c18c1286df4a0c28442ab8556107a145c28b25e90d9e33f868482cb0594456432f89323232194c33f14b10c8e0e089aa864300846fa431d981a45fa180c7a32a510bbe9d3839d25860c72041c08301dd0a266858dba84f30684868407f80fe59c210ec82505120a6c9e341ef8b7e16ec8d841db996a418483484c32069005e00b804903b5045e4a5813281e31d0481b4017802e07bc123804503aa00540098f71061644fc1038116802f07bc12882470bbe082c02281d5055e0acc00b801301e21ef43d986271e6219dc977813305de18041ee855909de33b2078c1ef04a2091c2ef821f04ee0fac10e820701e2022c076804918b24612078c1ef048e01140ea82af043a0af4130825d040e0fac128820b0566005c00886011262268c1dd827901e108760f78251048e177c02281d505660abc07680490026004410e94f9247a0bbc3518a6a85df07bc1288011048e177c10e923d287a01140ea82b304ee03b402480130362022c97781332db20bbc53541ef83de33cc09f85df002201140ea82af1f6e00541ba8301112e44fc3d78cff0d4617aa177c4ef05dd0c060f78cf3027e0044bec923d002250f407680492db50bbe69e886e83df07bc17742cd99325e4a0f7c04503aa0abc0768049002a00440f787b30f723edc167860d1a021c1489f82cd0e1250f2166d6d907d629620f7c04503aa0abc0768049002207bcc03860d06021cbc1664301b00e18343848a6a859b29ac14989f30bba245a0f7c04503aa0abc12982b301da012400b8015002207bc3b6937f160a0eb416686a30f521d3c5e68b5b178a33545e142cd84ee183467f8679059e44fcbec923d287a4dac1a382cc83df01140ea80ed0092005400881ef0c1a33fc167913f2fb248f419141ef81da0124008873517a20c040f7943d20410c060768049002e004c0088aab178e4084a1f8d3c83ab0124177830103aa0c8407680110a8e0c8ea1e96da86430124177830101da601c6af82928603005c17785c304165ca412385df0c920c043ed940d1a4204ca180c2ef0b86082cb94873b05fb252c16042ef809203b481b42c98c4e18ac62142c59dfa10f478542c38fb60f92105c04104a108160e08f2c83f70dac09e824a822f16847ce40ed809203b408b81db9c92076a076c3eb01d907be2a2813281db011407780ed17c6045c32981db808a012423b41d58b860f2a076c11701da091c10383eb04a201040dfd365177103b608b8045002206fc0ea81ef048e0fac12885df008208740ed80a901da2eda0f7cb9b03ab07bc08b80491c9206fc0fd824b03de1f6cb6181170092011400b801105660abc5ae87e101da04cc2a481d504162edc102915b0f2107ee0f78117009201140df8041058907be3ed81bf2d86045c02280170022091c12885df0082180410e80ed0266076c2a48bb70c9234820ead47d084d06fe0df83eb0092045c72481bf022e01141d783670266152408b8045056606fc1ef83e10af906fe1b18011009206fc16791f72fb20d040248b7e837f2f8c9b2811681db045c0248045059207ec0f780ed26b207540df80871c960b620fdc0450092045c16482c303f50b2696f8cc08587045c024804505860b1604384768587045c024804504a2091c2ef8207037e4a34be741fb822e2f8c9ac82d883df2f8c00b801300222aac024804503f607bc23b41fb802e004c0088aab022e012402282b30be61d1c12881fb2e5107be08b8049010e0a943a3825103de5ca20fdc7db058107be1288011048e177c10e8117008a0aac0f782c302660bf407841ef8fb6004412882470bbe0874651879a83b7336412882470bbe012402281db015211da0edc1170a92196450d411785ba4de408b804125ca257209ec35b0e6e022c9b4920e822f07bc16e804904a2092c08b929906b60ce427a91bd084d045e9bc811705de0b7208bc1ef025a4de402481170a562e34180411785ba09441af824b03f60cfc00081ef025a2da49bc8049002e045c16282c911ea39dc2d387a103b61bb43c9813d2c610b262a481ee858b08642a4980683df4de40f782c502660b2419082dd1cee5e2c4ae4321a50e25da177d61d1f210b2616e804112b90b160f782dd008a03b494c835b026607549bf8cbd0dca1cdc25641ef858a0b741288041048e4de40248045002203bc600820703de409c2cb868b0e110b1602280ef05ba094412380411cee012402281ef0d46243c23b41ef85ba) (ReplayFast.packedGroup 6 0x4d942a18c7d18ce2a04439832e825b34fc2839365129d032e12280ca800f001c09596db024e091466881be8197157415982ad036209a4a4940078f32049c095821f0eda560c003879b054611da003d3df056a0b9406582bd18ee5a1c0038fdc8257049c306812b04762a22095c12d0256007409385970c1a1ca4b368d01075a0c443688ca90762049c5f196da8257049c2cb9355025a4f7c1d896db028604ac23a41438c1a2be4351875d08ee571cade412d824e165cb3682b32db63344095c0b317c5049e9ab893300820784c0381270f521f4c34f89cb140a11ac16e96da824f601c34a86671032560a08cd3571266269461940f1a4ca07e204ec4e719ed02660998ca700e5006e15d852880271244c03400f801e4e240078653001e193c0098143001e01047de83448027003c0a180411162256c9ab89330b9611ac3ef8345094606ac7008e7726f215e4248856b1dbe09bc009801b080e23c429384eb23be1afa03ecbcf00f9021e2898414810b078c0f48f12805b122c7574025887a374a007c025001e07742bd952326d2050c1ad936509ee534a012c00f02864da4136835a801f003c01280870cb200b494689fb2b8100b600781430b9209c40128807010e19649bc846518c224cc8fe8c0310ae15ec2bc86e52af6483c1b281b3036a06dc3d887b3080635a4917833d29c60834016826307762e5a012c02500ca4cfc007878f26fe050c13885c9171a502c0d9808525f24b9c1c98c04810b30e40a1827112661b5c16f959e804b0464007c00f0b9611ac032846526f2330c978865b2a962464bcd899d010a553c2038011002a026404e84a7036235ac1e0802502b502769bc8419107a30042b54099a51a570496d934f2b6a06e42a587b1097612344934085801e01949bc8cc308d60214007806526f2330c1e08143001e172c03293791986552c32d894b036211ac10f8e0304960e7c5a581271512150c15d408583b2570427c819a801f021c007933f01324a5c0c6808502860d842a587e325b6567c099822d0a26114204cc00f010a1f8c16080850286003c58c8087267e4a5c0c68361035208b4000906f00d247d2007c087013202745c6940b036e003c0bc80f106c9030e1c585710f29027604c836510ae02641b287db010e063496d83c1257d026604380990296030c096812b031a0272095c12d0256030c29580990296050c1af8085010e0cfc31887d526fe195426887710f2a04cc1cc820f280e1d7c2b8806f035e287c65395911a7e108c29683810d263332096c0990e0e050c1af80871c2204b43ea878707a240da096c14306be021c095809902960f040ec83b927c25e6c2888e112b3d04ae061809902860d7c0428087126604acacf85131722297c81b409d980a380c1c681d915824f8404e81628257170c0c684c31a8a1f5410940c38132050c1af939909862e2a04cc14306be0214043854b0b0202140a1835f1692152c0438099171a570411682f116a502660a1835f010a152c0438245072a130c55f88c905250216043893326f2252c04c979b133a058406196050b020d941dc83c108de150c206816703b24b6c095812d282a279c3d787b3173e258ca9c8085064e0e0a0b0c087129602644ce80c3126605849bc979b01524afa0b0c94b26f2050c0ec92db2b8204b404e89a902ca0d943d88d850e01030e4a5808701325e6c054899d0a12150c061958b2c3d030e284854306de0074ad54099a67e026400780c30f0e4cfc04c87d512660d942cc865526fe0edc0328e11281606cc49c8305190a567a061c4bf267e02649bf87712c8e0584b7b875900ca195419082890eb21d7c30f8143043e0d542b880c2851301949bf8335171a01741b740c3980209bc77d90190186530a0a1c2890cb20a240a182dd00ca3522144c143051204642b182890286187416e87db05d61cb453685cb1a910bae94b87428513158c28081430ad24de404c41438ca64e2432787df0ad24de40a1876b12b64c7c338801b2a6a21141e080251a9d050e9ca81b726f2194c9c486450c9e15a490d828904de0ef428281431a9d0a269ca81b7243606d40d987df300e4de432686450ca615a449983690e82152417581ab05121edc4224369992a0da22d3c3e51c29161e7978b928ad34d5c8bd85688ae30e4c3af8e0282872fe42358143118515a6077846b05ba4d5c6a4409f8eda027a075c5c701d502de3ad8759136a02da2aec7d112d25d522acc13323ea01ca29ec06915d108ee2a38856811708ec397808a8a5344942228dfa8337066c7e981a08287110c0a1427b832e09ea116c15b04590e56c0389df0f82187c62181b086e70e541b9903488a3000492b4271808209c444e814c84e3010413886590f1e008422842ef97f60bbc19d854b036a2d12177c6fd0a95057e0af82ee8a3b03842af451ba34e366c8f58a4c8a2f144c417943e847b08f45934199856606644694505b00e1d04020856285930b240d840fb8f0a03ea280c73910ad0b4e7b382d300c508a68d780631f5a08a47f644f58d0616a226cc341003d1346010910a882b105420b859d105d130e2ee80a88983176c05444bd96f63162257c52b0d821c4cbbf44ad8b92203432d44a79a2a215a252c2f300c508a630c8b670452237a24ec7351032483c2ed85d90fe912261ad92b306d5120e12287411309))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c4188851011201a417a82b71fb204a495841bb961e313403484472c12223c4848e2b0e3e1bbc9e5416b80a201c402081af00c605ac74b8153254105ae295805100e242ec0d7808900c6005c94b80cf8a5601049768b0f0a7614d4395873d0c8629c40149667025d01c685d8f4300e2033c044806302a63a5c00b852b006a014407d9153000214ec29f80af12d6422ca069558819f42ec0388f4300c6003c02880fb2522001c1d7883110a226cc7bb915322a210240d7914b2cda19e42f68069088e049c52882fb11261ddc3e496e480e3003c028800713663ddc2f6840900e2452c223966d111a227c4e981ba80e314ac031800713663ddc0d7929714190146044847f229e001c04480630002014415a80cf1c0e01c4344800f2176260411f82a5220a3d0c20983d503e620c442880e105e901c60678051229e018c038821f1c0e0ad47a195571062214407082f8819f022406782a3220a3d0c028825d229e018c003828d0d1201c410f91510b5e0ad401a83af05ee20c4428920b00d22cc41c7839115ae4dfc5ab40cf800e2604028407180e2018a028c051019e26fc0034129a3263f82067c007035e018c4d984971f162f34088868880e32f3411a8f42800f001c0f54051835e112a003c0512b3e010400381af0112018c038808d08e20abc1599193177101c60288f432b3e44dc7038071085e452c086915322a2087c2dd8063000200d40fa8831249e0822038c21f00a245447a185bb00c6000401a81f5106621b4acf8041000e06bc0449105055a35d403890bb01f6454c3bb82c904ea0db430983a080e316ec0318001006a07d4418924f106621b40039137085e0f548a5810d22a61ddc1d0836d2926184467e4051ab3e010489b8051043e001c0d789330112018c007874704e242ec8a98f43048e5ca401a81e70382177c38588351066200c474842f22961cec3948e010b561a9436692fd097e01c470382a9220a1de48a64071801e42ec04480630002038409484a124de59cc09680711fb205dc00b8131019e05aa003c1eb038e3d0c15a913703e242ec7a182b50112018c000825103ce20b441f842f2296001c8a882a708d23f644299142800f42ec7a18251021a454c03181e71062493c42882470382087c15a80890c62001c104910507aa1ddc17a80691645082604482a31fb2018c000969083e3087c89b8063001e45442dd83af105a20e4a9084311f3e09148a741eb835e03720e3c1c7001e11da0e3cf4300c642ec118803d1c0e0ad489b81af0002567c0e381c103ea20b441a883110721fe442895211f3e081c02880e112ae3b9417a41c780c63d0c85d82311c0e06bc0708a44838316ec2df81c6835f4d94044419380c60b7473b83448113022403182dd0426078c8a84111801e0faa069c1ed12b90226069806305ba044412280410b16034c03182dd1e86064c8a885bb048a42ec0f38831249e00040448fd929ca45343ba9153021a2d020c9c11100c60b7406982450bbe01040f5819313be162c0c694f50361064e16e80411cee191c44840898222064c088808908d9044603180011cee034c0f582dd008209142ef90bb040e3d0c0f381c1022244dc217914b021a07c494c847704ce04b40d741f18b86552c31182e910821f5c5bc41e7875e08842dd81c7a2a609c48a841c180c639dc3cd81c1036e3f6406982dd022244dc02883ef25323d0c01a824521760104416883311d210bc8a5810d22a606bc09680ed174203dc08481e72292381c1489105196645320d7c3eb043104460318e77022206dc3cd80d305ba4a6412290bb000206bc09682672c16381a0d7c1f100c50446069806305ba081c12290bb008206bc088914b02ae018c16e821927ee455a0d7c0631cee06bc3cd80d305ba082412290bb008207ac0e3824f08be36241be80ed07c604b410c424fafe2034a0d7c0d300c60b7410480d725c1034e03182dd043e39dc0008f9f049e3d0c0d782b525b20b2c0698247001e03ec948804f006a1c642eb92e1226d06be03182dd049e010452e81af0815093e03182dd04264544116c00f0491084e3188063229e1a7427a420f8af215ec3d89700841b2a24acf41eda6ae4a645a14193908e064a0f1c00f04a1078600f8073098e137c876402d9d5e00b48a984df1d2d06fe16c93571ba106be07d82468357168435786b32bb5050eabd9485028505e62bc857b0f625cc20b3c10d300d058637184ff0d5e0e120a6c6d3109625fa0a2ce312986395a07dc73701f61714305920f22265f54007810d0faa4a5c9dd857d06ca06d4a0380652e6503ee39b83f10e6e1714020836b07c203ec0f64095812a01ca0a1cb8918b104360a182710082051423b846d01021cd40d8810d08c605845ca8256821b050c020810d12661cd46a287fd0b8a084c3ea814c82cb074c0e68a3a82c31cd40a18041029900ce0198e36828705140a1414b892e018a0a1c7350b8a183428283ca821b050c9ab810c8287052c9ab8143001e1cd42e2849d004211dc05680a102c24efc0b292fb049d059601092ab090505869ab847c82974da44a841438e6a13dcbd7412d82a23a5a095c85701d5032e2e180078bbe07ac00385c723d2182a003c0070196260423b82a30f31032e0038a8902560914a3e80cb0e120eb4625852b247a48c466881271a8a55140969257015e) (q (ReplayFast.packedGroup 6 0xa8c6ed82f880a30144385852b00a6318403cc04f0a61014e028870b18c2013c385848900c6003c34e870b0a564a5c94392ec80a314ac42b80ae809f171c24d40098062001c0048051009e11147d4404f888a31842958051009e003c615404f80a2013c031824b05b9013e02891ad18c246bc7b1804f0546386ca5f883311d2014c84c86c3234d014e7b191af235a09dc70d94bf106623a44e89199098a1a9c0298831249e20b441c81071ee20c2c65b831501ca2cac8c485890402523a029d563234d013e031827700a23d8c1578fe92b9e013c01a858300f2119c8c44009800e00c4004808509f2014c0288c612a9e46c403182d3049221ac1144089875e018a029c053010b31848d2405380a213e409983230017003c19c82d28013001c018800b13a2003c36080510092014c042810109f204cc09a8177064632b40048f130dea3d8c76d8f5d1eca3de47b085d507e6132c3ba858f1eb202242a6810526be2b4c7754105807654e2044d59529dd00ee24383f50756069a004c04909f204d407b8133064627440078009233646a484d8e1d099600ec04494f70e160c545cd40098b7e012427c813501ee05dc4e881051f4646646b290951c2a465c354803b297e0a743ba8ab529ee20b4b39881d20460a2c3868009063620e433d86150f5a568c42692ae820b012427c813501ee044c6de81051f4d044e35383f30b7e05dc0428113234e386484b828f25361754a5f882d156a03d44159489001235f43088fe706da2712089c4cb0eea00d43d241058eea132c01d87a48203014c04289d1001e01448d08fa51ebe468c2ea91950d82467c22d87750b1e1e948c3803b08ce385a029c9d1001e0144024810706121eec8d08fa51ebe46548d185b103ca1754082812f0e9a156c8cf81771c2e1dd42c7803b230e0a2c7f283771b3d002e36080070062014400583091855002e36080070062002c0cb80511f2a30aa005c6c1000e00c402889d1185613e4005808521323e4c83f8f131bca42542d887110baa00ec1f986a725fa17d40fb882d2a9e20ac319909a80171b040288c2b09f227441c581e90d52002c69c8f971e3e37bc86f90d90baa16fc01d83f3020207dca7b882d10621244aa7831901ea20ac927859321c235f430c829d06da3f244e2800900a643740bd8ab480171b040288c2b13a204b43888129015e5e4c0898dbd0076002a096cf631f52386c8cc8317246d04a60288711015e5e4c76d8113862e09245e040cf8d06018a005c4f92a9e16fc0fb882d01ea20e40058fa9062e326c02a919907ae45ca005c6a90b7e07dc416871100164bf47d587751f4d02262df926d03ed01462e3805101124c8c05e80cf01de044c991980705ae018a089d323166d033e02481970546344c0318ba307d606fa044c24700a32744991800f01f601447af91a52346465401a845b1d7e467a028c0510112018c4e8807101f60d6c02089332646171c0d88521166e4a5c7ef4089a6461cf42bc407181f60d6c991804901d611541b092d9019d014607d800f13a24c8c03182dd00a21c2c02f8cc5179a101403880890252044c0838307227d04a6217916c822700045e4850d1ea245dc2629270811710bc8bb408980023d7c7d2916f234a468c8ca81ef0a821a9c416883307ba23a4319970680e3340402fd323300d01469918460809b16ec0fc4031843e001c8ae81731b6e171c0898030805b1dd4586400780c6001c0168071056a01442ee808913024a2412e805f22960ccc2d685950b8a170c8a991511e8608cc1d7882d106620e4474808b0c1a1bec09697f108323e7c02681ff062a2cd4094412d805a018c00380510bba01c402f8333011618342e191510b8a454c04481af17524b643ee80cb2d1e2fda045c007005a01442ee807100be0ccc2e189d3109d017e0388089000e260412f9289005a014444d85132292022c5d492d908220c547a1915300c6001c0288089000200d411985bf03ea20b407a816b00be42ec0dd8e97025a24020ddc01717e505ae8a986a72116040417f408b800e01c49448513229202244c0825d04be018c01680510bba0004bf8884f08323e7c6af8d012cda0074108822722a20c4c85d8f4321160c5c303402d80e20ad400380510bba0224031821f008200b485d800f01f609147a1915325223e7c96c83af009e20b441c88a903fe0c54045850b0832260400e825d02d61d042898d4522920c4c0dd908a82d7014401690bb048a01c400385dd01124b6428882cb130209747cf804f056a087c031800f01f64a447a183af105a20e40ff8315106623a48a99151229656fca338129a1161b0c8a6408b80e2014401690bb048a001c96c844c805b001c19f863b00e2022409480e904be098433a800700a2018c19f82471e8607041d7882d115217740d789330a16022c8a9816b226200b40838109211645240ddd43b09964532016c33f048e01c4044812901d2097c003816b226203dc0288f430bba06bc499867504c2022c8a9821f00c6000474b812d1202463c8a48717005905ae044806301da280a094c007067e5fc412340718252018c0d78051000e01c419f816b00822ee20b5c9b30d6904a6546807180a206bc031807100824a8403890bb00c606bc003840900a217b410f8041048a3e7c7a1800f01f64a441d7882d107205ac8a587410376) (ReplayFast.packedGroup 6 0x11ac01781a101564de40848a9b16ee28ac2528b7282134de423581a108ca18c463b883d177204245438a7d127e299cacb86611a0d04260d08631093232246368b7702ca562c3e4839d1906038c696402f8156119400781010212012c01780f981f205bc63b402f87fa00c401780ab0212172c96b893308d609dc080804b0e1603742fd885713821a940898a8b06e215245408567251a28aa089c063238224346cd96170cca1394a1a4109801e094406e40ab805e02ac04e89e3021100be2e5954b08d6044c04e9379005e0aaa089c46b0b96552c18f811326f2572c63b8278822711ac2e5954b1232119441e848d14ba06f40dc8175077e0aaa084c46b0555040600783eb020a1e3c08086531b710416080846b0342193c0078cd326ae11ac081810d022a33cc5228afb073d040e0078653083d040608084f7252e003c08084f7041e119408084f109ee12fc235800f020613641a084411a5d040608095c3020903861e78db10932386c0708702820b172c081878f08ca24cc235800f13ca47f465e91471a0233cc5228bd1178e2f2c2b08d9a8207003c13882508203040432c800f0dca5ddc2e586e90d5e32f49c880112412030442b854712be06cc086811508364c041c28c2d169504060328eac81f31774384894b08360044a2740e58b8e1cecb46811a819f16fc081409d813a03ba059c1dd1961027605992b303d9025e0868f66811702740be4079800e132427084d3233a51040be404b801e012a03bc33f0e922fa203ac3bb09fe01ba038c5dd089a1514305405f86821ef40a385e30651015e00782b080a31bec1cb402f81f20f0200dcb49003d002e73b8062800b002400380490062318400284f92a9a002c042800700620024005800509f23184024954d003611cc14f802f00a246c48d48f651276060c4198ab510da01d41d18feb06da0acc96a4051800a13e4024954d00360a7c005932300a23d8c031869d056613d2028cc61009213e4aa6802f26460b4ca5f883311d220d44668347269616342488595264631849548051019e01c2028c4f926464bcc2a680510bde469a028c1830ad900be9918dad1c3a0d1c2af80628037002c00284f918c2012424885950b5a5534233801b236248348d4918b005e08747f581f3105a20cc44488e928e632cc2a692f3233500be002804909f255348d4920d18c246c4233800b092216542c985ad0f3e07cc41988e9196601448cd401b800a119c02484f92a9a318400584910b2a164c2d6932300363d9c3cf84671eb23d8490a88e311d200bc77580571eba132cba4405788ce13e4028c10925e64cecab39584805f096c1848f1280370a6c69383471062493c31f8617019e4622005c00509f20124aa69323224a3ccc893948d1062493c005801b1bfe119c88d91c500c5006e893829d1b160d1a005c00509f23184024954d01a100160028c610016006c01791231bfe1dd42359126805f02143bc846b1c31006e005800500363184046802f010a1de42e5954f233e43749a18d31097e1c4c32e402f98c2448489184d70eea015c3019126801700146309129235602142358e1f08ca060c8c6807722523d9c14c8ab4800b318402885cb2a9e11ac69884bf08ca002c89491ab1c3e46748c681830a9e15bc46288cf194a20140028d0505323d9a005c0510b961194aa784bf1a6211ac0059121233e385c8ca91870306153c2b788c5119a222447e94bb0b0a5d22005c0510b961194698846b2a9e006c630800b0a6212fc25790ab21ba437c86c8def21aa16c435381830a9e1b1c1bc856e8017014402485cb2a9e12fc698801b18c200bc02f87130016018a017d80708ca00842178063222200bc22a80ea80a3318400d80510f32091c5e8401b80f2006c028824a80e346bc8d38cb32331006e630805100f2025c25f84f30036003c0c8806300e2022c7e28dbf235609648d4408b8f1a00d404582590f4a466a00dd1210036018c0388da8812f272400d811718c22724024809701ca01949b68b49252e57041328131173204da072cc611392025c00787991fea3f1429c853f169d025e00791a51ebe468c14d8777068e470c03140859f8a2052029c7ab289d0146029805100f3215c230405380a615ec0da84f30af21ec42928a8900a209140078c61097e0c72029c11713920144007805300c61a7416e8bcd0566470c23389d91ae214ba029c9c9001e31841ad80630d3a014c159929712b9014e191813280a33184028805280bf3c7c87190d90316437202bcf3321564484894911f0d4e0502028c94b18c200ee02f80ae80170f5436588ff10ca055c1ac4009800e00c4004805118c2002c01d91a500ae12fc279919f232a1a9c02f807908d6468cab188ff106e46948d185b71ebe04940f9407980a246948ca86a71c2e018c0008b2f1ebd017e385807880af318401d800b00a72724615403b93a2018c991800b0076094416e80b301b900ee005932309f23184024954d05a612442d6806300021a7412880ef0a362f3487e851d0abe025c52596730996159c8cc82392335002e024800f13a2014c99184f902661244a9681970b2232b48698d09079a002c077805f0076015a02fd37f001e0abc08b815a80a7014c02f897880a7014463091a5001e468c2db8f5f13a24684031869d23860ebc27a9649106246f44c08851056a))) (q (ReplayFast.packedGroup 6 0x1548c591b1235222bc8cd4009805e064c0048d17006209dc33c8eb11c723ad440e809280db02140684055a4b20f7c7f1404197fe592201ec3fd005e11da006c00d1c3e00f40368e17021a0312006c00d1b5a0104a7e800d1b5a1704044404181ee003201ec03d01f237ba01ec0ef151a010401e8b0f00c50106020806d1c2d010602a8041001a0ff401e92890a8a144c58c80e112c90106031804100ab3834212800c8083010400683fd0c1a5792020d2890a26087c0008dad001a0ff4072810d12ca530a01ec041001a037c1fe80f91bde14fc70b803d0e1657940a88425021a33fc6cb8e0d28822592020c00d01be36b407c8def06a629a201ec03d01f2045201ec0df01f237bc70f87131c2e2ce40068dad0b820ff401e835303ee20b441c834b0e1605446cb80411b7a177c02a80a91c39015631880f48083010400683fd00aa38346a2944112ca29a207cc00f01eb00341fe847681bf037c00683fd01ea37bc0a88d972bca36b46f7800d0b82385c0868e1f044220cc47480f91bca040c5b897268207387c00683fd1c2a2594aaf40f9821a387c110883311d200342e0940101ef138470c40f581be385c0728741015d039600683fd2bc9038608695e481bf00340708e1f01ca37bc07d80de81cb00346d68063000208c429d94c281c336b400684db09aa018a06fc4391c3501b621d800d81c2385c0028d9702a6038470b806d1c3e381c006870b0e1e386c0758294801b003470e80051b2e01b470f80311b5a3e140708e1709be20cc47486cb0eea3862006c0051b2e038470b806d1c3e00c46d68f85106a204c26f956d001a048c41988e9105a22242df8e0724ea18c40078def0e2605a436586cd039a1f241ce858d08ca34b42298e1280db381c0028d9701c2385c0188dad01ca03ec6f7806302aa0f2403680df106612fc26388611c2a1ac42178e0d01d61774385872f135a0d5c66f8af909d20c540c740e59c3603842228e1681c30014072810d0962365c0728e0711e200542ba8e1501fe043470d80e11b5903966d68e1f01ca040c70d40e59c0e387c9918d9701f200146cb8e1f01ee381c0818e1b289e00540188f85105a22a42df883311d209f470a80f50a56039470e81051bca03f4ad286a92bee579c5869401288607248aa81890ee6113c4104105806200146cb8f85105a22a407b88350b7e20cc474827d1c2a38744668a150a9a22ac70c40e58156119450a86bd01c9040e01880051b2e3e1441688a901ee16fc41988e904fa38542f6810502063e1441988e90b7e12e46f29501280104160028d9701f3139470c40f78062381c27585a71c31038670380df0bda12c447880150aea38542668e1880db381c2e6803101fe03f407080f71c2a3794255806d01f2385c08681038a2612c207ccdff02a6111470d80fb1bde018c1ea83c9163220cc29c91e081bf00c407c80df02a6385a07cc125231d037e70392750b9a00c427b810d1c3616d443e9449288620b46f788a925f2379407c854d29de037c70a40f99c0e13dc2e6810d1c3651246f792f91bca1ce4018927510fa20b445488f1002a484c70a9507287503de07f80fd1c2a37942788a1481cf027403140e181ee03fc4e78e1481bf054c0a88e171bde1ce406f40c5805e1a72052c02f0fdd01c6007878f171a01c4aa68c61020a0054359882905de0c3a038c6470042567a035c023039500863c780210f061e241388d03138609fa017c103005e147cacf864f0c9a124428f800f00d609440558281022501ae28f97bc805f00bc02080a4805f0314038806b0c9e003cbf89243059e5534aa78011002a0cb4017407180d6601c07085c300e103863278112818b01acc03800f018a13dcbf882ce818b601c062810d0b9201ac327800f29da32f437291f1083248e400888f10aed0316c03810d014b01ac00785e480d701ac02081e280d719a4bdf864f300e003c2e186970236130c30f80c5059a47dc1678491005d004e03280a500d604a423285cb26f20f04009810880d7029420185cb014a4de44a580e100d6003c549406b801e18340738f8b2fe23544035834e81cf2f3424984991491038605285cb26f204a423584651266252c41e84790c92003c07092d715262d5424b88b70ae63be48048dcf152e0a0c7d740e19296003c5498651092e2f340708499069d03868018a970aad02962e58407002a553c017846501c2267405280e5a6760c42052c0e10b96246418f80e72f364de420380112a9e00bc094846b08ca003c50a80e5107a0354bd58c01152607f488180a50691039648c831f01ce0394bcd9379083203e460081fd070103e6aa5800f27ae063412882dd0851039ea69866310ad03961e792b901ce07f2070c5cb2a9e00bc8f8954f021219249bc954f005e172c094846b08ca003c1dd837b2676039442b8a9301c103962e5812908ca003c072825101f22a4a072d3790b9611ac499800f01c2268c3ed80e50e890386007804b0ca22fa45e68b7d01c243ea094c46b08ca172cae081d9092215fc0dc87b3091a31da014c46b0b964de4ae081d90922066a009c4910092004cae0857b0af231dc655812f036e1ec40148a4e81570194017c02f001e0404055820b0227003c1f587df0ca64b6c1438e0307822fa461f40ab801e0fac0209389272a194c70183c1036a1b1416e9002805f) (q (ReplayFast.packedGroup 6 0x5044054801987d600ea00ac021248e00bc0078015020e010400d92970e8e0944549801904e21c6caa680528037010400e80210436166cbec8215248e0394083800f017a26c41a085e7001e006c02c84a880371d240f085030035014e2d180128083003c085801d002a0084923805b00ee033400684790a46105c12380530081016e00e8023002a0084923862108ca016c32b817b204d0336083800f002a00849238077001a55349fe80cd0a061acc12380bd15ce13f409a405b801e016c05e40779716042c00e8021248e003c03b899b09863124a1e40778042016c94b834080b7003c123403b805e003c1288077003e016c9084021971a003c0108c97133205e45c5800f001a00ea010c00f0b86079437e87db28223804359802113d10796054800f0bbe05e200dc873003501e66868ef300f229a20f1d25b1dfa40ec36794310441077601785c910d1073e00780bd04e2493209bc00d00c5015e007959f0492015ca3e408b8116001a044cecb01123992093c0030c19037e1b5800381be000c093835d0261049e9bc836301bd0396185830d003a544a06fc3eb000604c2059d2b10261000e3ec802f0fe61a74093800326f226e416a82ed01be4a344a580b301ca04dc1a68f36800700bc00193791371000e07887d905b6000c01784950fe6487c5dd41cd9ec60e9c78f41cb886e3bba048d32308ed02269118062806700dc01a8032810b0214048402b8056022201ec02b0079015e0428056829700ac0a5406b805601aa0e3c02b18ed050e0428142838700ac13d41c18056156205bc085016d06fe015885e837b00ac6a741b1810a0e220d7c0850959069e04282be80ff00ac03f41a38056070a06ec02b01b9066e0158456833300ac1ed405b8056016a0c9c02b2af9064601583a8831f00ac112418b805631920c4c0850481060e04282de830300ac32540b5810a02d2033c02b00cd05c6015817082f7021434d405d805601720bac0851cd105ce04281a282df02143b3416b810a2f920b4c08523d1059e04289fe82cb00ac1e8415b80560cd20abc02b079d05560428b4c829f00ac49f414d8056361a0a3c02b1dcd050601581ce827b00ac8fa4137805629ba09ac085138104c60158be2825f02144da412d810a267a094c02b177104960158946823700acb0241158056485a089c08512f504260158a1c820b00ac5404103805629ea07fc02b151503e60158a7c81ef00ac53c40f580562a0a079c02b142503c60158a4481df00ac52a40e7810a16aa072c02b145103860158a6681bf00ac53b40d180562aca064c02b149503160158a7e818300ac54340b380562842058c02b145502b60158a50814300ac564409d80562a12042c93300574df401540839c0615c43cb407b850a03c464e402ba6d200aa027c9670f8500ae95986bb103e1ebc0ee8b452532013c03d802b16820d6c19c813d043e077400780830182300c27690e5013a021203dc0f3019200ac007808315c65b5407393571702557471f859b070a236c1568e0323b63042027c1fb005700ac02785e90165013e03d802b2a460944027809d2db501ee0ee9365168a00ac0ee8ae324fe38fc4d982dd17060f12015c0a100f612fcb6a8bfb00560cec2a5901a814303bca91936501ce028423580c526f2093448989fc81430274a91936503ba4d5c1f582470106244c30685f0812f1544292407ba6ca04fc03d8247018a0774068809680f701ec12697c501de02b405080b1223a207c48987b1134102c611e8a2280f704fc073935700f603bc058824d179a4d9478a80df08d613dc27584f900e611ec2fb86811cd643fc1f290e881bf02c451040d1a6ae024c05e40b180f64d5c5a08247012501ee9b2807b027e091c06281dd012f020c5d7407b812e04fc0ee8f15049a02745d780ef2daa03cc041804500f6032423580b108d248045f98958812f091c04b40c583ba4d5c2e193690cb60634a0281b0812f04fc16e8baf027e2ba403984b326ae31f433081dd01ce0fac0418bdf0c62110c0a7868e8127152430640918fb21fa2044c9330df60cac3848547011217142fd814d0dd21ac4a5040898fb60954aeb81b713160fdc30097c2810b1d5c0a292b7122a14540c080ff2b4e0f1a021c2f309010026021877509c2002202ac0c517990036ae1800c807b0c8c4214031a0ee41e43ba907080271004633400d805e004a004c33107d9000e0048003018a00bc0c987ef26ae018cbc8914502e636dc55685df042e0c940cc8dd08013002428280c4801300bc0319791228a2ab40018cd3005e1fbc7ab4003818a064c13b802f0cf20154006816700063d947b08f67181625cc4728803110a0ecc00483fb00c5000e062805502ce0034017819304ee00f40f78031205620d44018085001205fc0018e6d09ca439a042c055007a00c402a802f0fde4d5c6cd8a4480ab022402a8063005e02148d480c5032609dc01782330876530c8d184e1021a46c2042c0550112010c0c980630546031413b867901220214119843b103a3f940868fec810b19e40424091810a3f9a044c05503260a8c0178f651ec23bac30c802f1eca0ff40628679006e024404b8f4680ab0154c0340858c3231ba02ac031000e064c15180c504ee00bc0868bbf08ce13ac004805513d63d9202ac19304ee00bc33c81ef2cd620b441888a9249e) (ReplayFast.packedGroup 6 0x5ca438580cf20ca13ac2038011287e0b82042d0152072264c83b810d188a3c3411b8a6880fb006c6644079a3ce48ba03bc0a501b901ce0e887510f920e7408e818680e31dd4272802a80cf1a0402ac25119e6015202fc94301f1014600d937f1546005c284404f80ca173a017c02f0036003c3cc402f805e006c3e880b70f2900be032802f0a92000c00d937f19de019a017c01b002a1e6200dc7d10db61b64038804f021a006c0178dfd0f2e05d40d3875d0bba000c0288ccf03b627245df80da805f013c02f86d30db21c8c3fa884b021a00bc03886db26fe0194099807880bf013c07d83ea809f013c94b804f0e720faa027c04f0e4a017c005812d018d017e027873904a233cc03b86d30db21b6c9bf87d100fa1e5c331820310960dfc02f807280fb013c39c825119e601dc36d937f0f0a1d7c610837f00dd013e03b802f00e21b4c36c87d100ca0dcc0018129084e0944125884b0e4e013a03cc12906e501de9bf86db026500be36986d910b6046401740718db6062a017c02f010901ae25f809e80b300bc70840538b8a032a01cc0390241010e2f792048083003c3b1402d9b9a00b46ee402b8b7648fc3be934a805330144eb87988033001c21e913880270444020802b003209dc0098015001e00a42e4810d13f61b9425f8543081e08340a14029808600ac009800b005e00a403184bd025100a6009802f00520064009800b002a003c06b867525b2112441e93df0f363c9c2328717054a150c3df86732155010e020802b0026002c00a800f00864b649ef8a890a862fa43728b7d21c5010e017801302950106015802f001e087c2cf402b8026002c017800f022200ac96c8247029500ae00980150a8e2a24088800b005e4f7c014c12900c5006600a802f0032172413585a4803300bc00a818d133a5e6c009800b001e00a44ea85470586006463c8465045e01e40034029805e00540c680410052458c0178015031a01040148013015e003c01581cd0a56001cacf8a69097e138426784350a9501060178015031a004c00780af26f20102009c00f07d6004a00cc9d501a9004e0218053002a0064086800d2b3e1724017800f0a921f6c46e87251a5232f417e88b914423504010801280a74a34021c019005e483c02d80588033003400a802f00324a3402185c300a60632021c02f00b60034021405bac0212640924059801a003c0548a20803300bc02d800b002a003c318817100b200642a4813300760084039807506860d34035849919122ddc9978bcd2b16159c1ce811f190604a49c3406b802a151c3ed85490016003c07b80f1226a1bf4161958b052e04bc0b784b72cbd00ee63e849902090066017805900b60054007803b22be150c04c84990031016e07c849918d900ee02c803b029e1264b4f4059963e1264079403b815e0d448af8875120a00ec03480c0807712644aa80f48047008c050849519c1008e24c849301a1008686184990279002e005802f038d006609281c08017008c010800b054a0062010c5cb0b8616542c88021001e567c92182a08057003c1214023805e003c1f580d300c5006600c8063001e0fac0178a9302610066005800f07d6008400c838b002a00bc2a48709097200ac01d8491093d00662e4878f00b5002e00580190b96170c02c802f133a5e6c0108023061e007420c959e804700642e585c3001e490cacf401980b200bc00a954b00321244235827880330164017899d00420c7caa5810f001e0054921818d2b3d002e02c802100161d643af83112a8a008caa9827926fe056a005d64700b2008400a802f0d6630e40388183003213dc00580710c8e4dfc3c4802f187217240d7818902da01aa038c02f1872172400a89190cc6266202cc05908d60a9c958802b80c600bc00781291302567c015967e80b700548f885491331016602c8a9b034202c40348ace80b30084007805903aa4db202cc6570222008400a830909f61524029c277005e003c549865117d204c48c240419c060f047714021802a00842e58491015500869bc80210082003c02184c32cfd010e0078a208083003c62c92432b3e02a426085df066d008600a8549031600542a487db0afe076409980ab0042127c043808a804300540108549021a003c39893790afe06d40ec92210202001c02090dd00e6138c0c54041801e1b142f2959e80430054007802104ee04440208f1f00861f5490489fb097e53c40034043801e437400a8f1f0afe076491081011da9010600a810d001e0b9c02087d513f6483cb0f4021805e003c0ca85a507ce4dfc3c4857f03664b9c1c990ab05ce0082020c5c9005e003c32c8649241e1b8c0d886ad18b20dd45f4403b98fa0414639884918cd00ae00a852b005e003c0948131009600ac1238207265e010c0a34021815e034cb008125162e06b40348b1a803301c40ee4015822200bc01080d30032003c00d803b0e1200bca0886f92e7a18ec2e186f717e25d6c0108111002a05aca0681372b96380c210403b803200bc0254021803200bc025801b001e504437b86f90269006600d800f0e92006200dc111039e196401780210b921b8c6a286af0036005400795c10af631640d9807d02c242ac0068432804300bc01082712e7a1eac65e4021801e47743ed895f0aa5006e00a800f041d00560108015061e167400786b72e46)))) (q (q (ReplayFast.packedGroup 6 0x495c01d407180ba12fc2a1943d003a29a481d84bf00c240d4047836e808f03ac4ee8047289e13ac2158e591dfe410c1f2903e808f2774023842b1cb23bfc6ea80712085021603190b30256021a03dc0852166171c42b807a810f11042159040810b022cb6d8087021a001c03180852eda01f424c8108810b150c31d80848117022c043c063000e021c03180070b8e01ec2a48547289e0044a1e842b1cb20544803408b80c610ac2e3807b0a92151c5df944f002250f46ea80e301e5021e21b8e5702a24012011c9d7004501de24295312b5900ee03b803a80b701dc02d402180ee0082042c077012501fe03b81c680fb01dc63e407b80ee5ca2036c0770321019e03b8d6280bb01dc6a2405780ee059202ac07701a5014603b8130809f01dc8b3404b80ee04a2024c07718bd00e603b80c0806b01dc58f402b9e1600ac83580350092008c6ef90790096003c03091e3247e20cc4748b8f20c613cc9b690710d863ff201ac02b20d6008c025800f00c24fbc7858ddf20f239944c6951f09be20d401c907080573c2c0118ddf20f2012c0078061004a399403890708047013c233804b001e01848f1802300a2021c7859079209e41c401580351cca51e42728277219a0f6403f934f02ee550c50090631ffa13ac50a405180c6012c00784430061008e025800f17b60e1c028846700c6011c01180550646058cb73848c80ab003c08a8d3b031d014603b84670096003c5ed8063004620f41c392b1055a094c19f8180809f012c007846700c60144027802380ca008a028c061006210fc707404f8af606dca59848c804701dc011404b809e48440289013009604dc030404ba0f2088441a8813006a16fc318804b1bbe011c233904f006241c403d808b28f23efc7328277022a13940a8842c809741e43188221106a200c409808d0e060094025907080a301dc6798251179a018c006868100c1013e0318f0b001a019c030404ba0f23994272850e807b01dcb3640198762006400d836a8033003c01e801900a6013a00cc03d001e013c025803d006e0ec406f80b9014e0eb413b85c700320daa025c0372ac100f61da803702660eb4025803d001e36643e889f50e1600dc1d880df04ee5eec0b485df00fa151c03284b50eae3bda025c037076a02e46cc84070762037c05383ad04ee04cc00cc70b001e01843b68f4501360d8c37e8113067a48c492b80190a7a032200ccf8f1db20ffc00c88830b1a54ca022c0770c1900f619280e4806f00dc1d882a9054600f42a4806500a100f603b827706d600f43288cf300a604fa01ec07717d20dac3b6813100c23ebc77c861908b900de32c807701661e6436f84bf00ee00bc13b92b106d62fa43288065239d00662dc925307d9002603b8198800b22b407680dd000a001c02b4005800e001401b8d0c800b09dc003803d000a0ce40044005800e0014004c25101b9001600283fd0012001cb3c80450646480400c94c2807b110c0048007006e3d3c34380550672001c00480371e9e1a1c02a832304ee45a401e8775026612fc491403d800e002401b8f4f0d0e09dc31e88e7106e0d1ca798f9a806f02ec7ca4009800e018c030903713ae07140158cf304a2015424c868100ca00c40564007821a4c8c0258007006e0b8a003c04b264611dc0869323009601b410f803d00ba0a8c0038197026632ac2a1943c800f0004172817d000e00248c188170d0e1dd41a34009886e0212003cfdd000e5a1c00483e880bb4ac402e806d80ee049a02ec0770252012c0868799007a0ab4991825d00ba091c191814100ee1e64036819b0395017603b810d0f325e141038141022e31643b7403d80ee0004025810d05ba16a4048805d038600f40df824726fe4b440d18b4300da1dbc1038499029902460258090810b10ac89d404d8cb2004a025c077022e012a01bc063009a10dc81d402d826612fc27d80370ba100ae007802b004a013423380988057003c19c802506463e540424025804a00ac016809f010b021481d409fa646021c83c402d98c2043481b402580c20a7404f802512de54fc65c402580c2027c9f7829d1b660094a46804d106627444748dd9099600b2012c3090049027e0869323009a25ba015c0630886013403180610b6e00d40fc883510064c8c02480370d8241c46ef80312a1e00ac0bb84cb2632418a04cc47301170134991803700c2018c04580990b0e41c43f3904c811709dc0e1808a813301843ba8063009a4c8c01a94790886413a045c29b0116362c02a404d80c2021481a8775006a16dc360807b1f6611dc0c990190f32238414d883311d232cc8188c15008a02ec9004037897e13e4277804d006e0264a73805c813301842db83ff29e2220c14e8db311d249046ec404d80c216dc3609035206200d43ba86a703c61b3c80288ff106e0134568808b8646011413b811b022a34ea030c061010a40e404c906d2646022a042c43700c5018603b808500c240e404f907701f63114786843b20da04ecb36409f93260186786808b1cce01840a9906d00c602143a080eb05a1018683980771cce021407d907b09ca01842e3929f1f1a088c7c283e5288620d483280fd10263ffc091817f1bc2011c23380631146071a042c08520da02662208062810b0214045d077010f110c031408580ee40547868237010a399c08685c720f6) (q (ReplayFast.packedGroup 5 0x34082800f00fe03cc2f7958b013a158400b81a9007a017c092868703a2002a00bc021026601aa007c499000a03fc00681052b824a5c058805f030a03ca006c00501fe1c2c9bc854301b2017c09295c1013a15e42bd80b10f6206d404b400b815e001407f852b0a86372cbf08104800f074c079400383be1f8c93b83610006001a002c7d526fe4cfc0328b8d281606dc014800b08da11dc040800d0a86003c3c89583176a475c1ec8037091e03a454480050a0e013400e943f0495001623b827719560014016943d0589003e5c6800d0a860194005847708da0204014940b03661f5427687850272003c4e38d8108b20552007c065171a0434acf400d80ca002c2368029281606dc0d98b8d267e1f549bf800d0476581c0078017021a1e14acf85130a3204e403b87c2802f581c23b846d01021e44ac18bb523ae1d641ec879b163a039c0278c370b9e014c00b82470089003e9bf813300ca002c23b846d0102502c0db8b8d0faa003cac189f523ae34fc674848e801f2e34006823b26fe0194014933f021a080c0078019250a012c003401982660254289959e801f0cfc173400da6fe04cc032800b171a1f54007800d0f22333c69f400f80ca002c23b8029001e0a8ca0581b7171a4cfc00695830f36013c01d8062802f018403e827702661db419f8019043e051495b9171027a5644018860f208a3bf2007c00b171a4dfc015800d8036152a005c029171a019499f87d526fe002c32c87872b160034099800f02ce151c02b8001002e303a007c659001e011a006c0290cb22e342a48059001900a6a0581b7171a019401780330a8600a40058659007e00040de820d045900a65c6806508ee1e64086802900ca11dc019825708da02043ea87970aaa502c0db8dfd091e1d6c5c685432776209c9bf933f055a020a019c02f171a4cfc3ea937f0266017403780331bfa1e649dd8e0501120122019c02f0caa196406183930ae200cc0d586e680bb4dfc99f8009000d01363ea8b5f2b06141c6c6836e808f0004051403f8b86019a01ec6e52fc24722019c5c9001619d40b940318eea00fc445858d04e50006000800680571f541fc40258a7e1a4a00bc7572f525db2008c1d927825b9c1818011002e02d2011c4dd264a1ec43d993cd058e0b2c10281bb02c60a8c0dc400d801e094402682dd000f001c81b80330046018c00680610886377c07181c5005616ec012901319e639946f381510bc100ae00390370066018c221800d007a00c4015403d80ca300a019c063000e110420e400780f6003c03080fb00c602140038741007a017410f80472db65b84171803303ee20d446680710a2e) (ReplayFast.packedGroup 4 0x2bc01c85ef000a004c2958001001603fc02f8cbb00aa012c003838b07220ab412e8102800f17bc3e382b906a21e9c43b8b0b0d19000606e8011001e001c3f180af0072001407f87c725622a6407b801901c2009c000833f01e603bc0eb83a50162040c3a9815d0bde14fcbfc81a5045602fc4814019815e001c54c80f70de64ac401c800501fe1f1c330800101e603bc1d2810310121d5200bcc4701e90046be58006801f001c00681d701620724079400d800203ba003c0390016001407f805f001a03bc02a863507360c040e88006801b003402f8005016202bc01c800b01fe03cc09289f1001e0d9401280b100960144103800501fe017c0c28105117e03d42a18079273201b44c0400f800a03fc0c281050a7e22fc00f854301e9003602f80af01e6049400680510096003c29f801701ee03cc0e8803900220e2c516401781e600e45bd8207018a008c2a1804301e9003e07981d1015e00e4005800501fe041437297e121c60104081875307221dfa006c12501e6017c0578039001600944dd400b8932002c057807f01e600143ed800301fe4b6c02f894b2b1602c40ab8105013a01cc343815e80171c2c3e58499000a03fc00580f50de201fc2f785332b1602743a8937901e6017c02d91bb078619f4405400b8932001407f870b0026))) (q (ReplayFast.packedGroup 3 0x41443a8871013a241406c80f50a6e1bc4be393e706ce44ba007c00d0002001c94b805f002a001407f9325001e0e6c1c8877b01de040c9cf804b00c1003e00393250f661ebc0ec800d252e049402f8015015e001407f835110e2219c008805500960ab43c086eb04a6040c9ae800f266a027407a855b033e0674ae281488023001c94b8125015e00e40058024801b001cae0800c801f0d4443a890512aa00e2006c0af0002001c94b805f07160d4443a88bb000a03fc05883bb0ace1594082809d01b2005a003c001015e001407f8039000e003405885670aca041404e85432b1603d40628a8d008500360eb800c800f) (q (ReplayFast.packedGroup 2 0x2c4001800d020a04f409985671cc5000e00087db12520004001804b000e00140048133038201d40a3806d1acd001e003800d92960002003c33f0002000c02f80f30fb6001407f81050a76056496d80b0800303cc00080af0072001407f87c7000e005494b805f024a0f0c006800f0162053c2b389f10aca) (ReplayFast.packedGroup 1 0x24de402f40018002000c179800b00c5000e00080690069000606e8003251a0002001c00501fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37149 : (runProg 6 (evenMask 217) (s37149,get4 s37149 0) p37149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h36 h68 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R Z7500 u88 88),(R u1 Z3 1)⟩,⟨Z939,Z4702,Z939,Z939⟩,⟨(R u102 Z1755 102),Z5324,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2688,(R Z6988 u110 110),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7572,(R u65 Z227 65)⟩,⟨Z1081,(R (R Z4819 u26 26) u90 90),Z1081,Z1081⟩,⟨Z2002,(R (R Z5574 u26 26) u90 90),Z2002,Z2002⟩,⟨Z2871,Z7117,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7687,(R u1 Z426 1)⟩,⟨(R Z1260 u26 26),(R Z4951 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2184 u110 110),(R Z6143 u104 104),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3057 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,Z4172,(R Z7793 u110 110),Z690⟩,⟨Z1494,Z5135,Z1494,Z1494⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6691 u110 110),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3201,(R Z7308 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3454,(R Z7516 u88 88),(R u65 Z27 65)⟩,⟨Z971,(R Z4748 u76 76),Z971,Z971⟩,⟨(R u36 Z1820 36),Z5371,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2732 113),(R Z7023 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3683,(R Z7629 u110 110),(R u102 Z277 102)⟩,⟨Z1100,Z4853,Z1100,Z1100⟩,⟨Z2104,Z5680,Z2104,Z2104⟩,⟨(R (R Z2910 u88 88) u104 104),Z7136,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z481,Z3885,(R Z7713 u104 104),Z481⟩,⟨Z1366,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1366,Z1366⟩,⟨(R Z2236 u111 111),(R Z6323 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3097,(R Z7232 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4380 u26 26) u90 90),(R Z7824 u104 104),(R Z722 u110 110)⟩,⟨(R Z1522 u26 26),Z5191,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2534 113),(R Z6902 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),Z7365,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R Z7534 u88 88),(R u1 Z44 1)⟩,⟨(R u4 Z989 4),Z4768,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u36 (R u4 Z1836 4) 36),Z5457,(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨(R Z2779 u38 38),(R Z7051 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3726,(R Z7648 u110 110),(R u15 Z308 15)⟩,⟨Z1171,Z4892,Z1171,Z1171⟩,⟨Z2137,Z5750,Z2137,Z2137⟩,⟨Z2965,(R Z7163 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4024,Z7740,(R u15 Z531 15)⟩,⟨Z1399,(R Z5030 u76 76),Z1399,Z1399⟩,⟨(R Z2265 u48 48),Z6526,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3117,(R Z7248 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z751 79),Z4446,(R Z7845 u110 110),(R u79 Z751 79)⟩,⟨(R Z1552 u90 90),(R (R Z5222 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2551 49),Z6934,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),(R Z7409 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3585,(R (R Z7553 u88 88) u110 110),(R Z139 u68 68)⟩,⟨Z1053,Z4796,Z1053,Z1053⟩,⟨Z1911,(R (R Z5530 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z7090 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u4 Z365 4),Z3813,(R Z7671 u104 104),(R u4 Z365 4)⟩,⟨Z1193,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1193,Z1193⟩,⟨Z2153,Z5836,Z2153,Z2153⟩,⟨Z3012,(R (R Z7188 u82 82) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z634 15),(R Z4092 u76 76),(R Z7763 u110 110),(R u15 Z634 15)⟩,⟨Z1438,Z5067,Z1438,Z1438⟩,⟨Z2354,Z6619,Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z811,Z4624,Z811,Z811⟩,⟨Z1645,Z5265,Z1645,Z1645⟩,⟨(R u113 Z2632 113),(R Z6957 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),Z7459,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3397,(R Z7504 u88 88),(R u1 Z8 1)⟩,⟨Z949,Z4732,Z949,Z949⟩,⟨Z1765,(R (R Z5328 u26 26) u90 90),Z1765,Z1765⟩,⟨(R Z2696 u100 100),Z6998,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,Z7587,(R u65 Z239 65)⟩,⟨Z1085,(R (R Z4824 u26 26) u90 90),Z1085,Z1085⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5585 u26 26) u90 90),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2878,(R Z7121 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),Z3862,(R Z7693 u110 110),(R u65 Z441 65)⟩,⟨Z1280,(R Z4955 u76 76),Z1280,Z1280⟩,⟨(R Z2188 u110 110),Z6167,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3068,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3068,Z3068⟩⟩,⟨⟨Z695,Z4262,(R Z7800 u104 104),Z695⟩,⟨Z1499,Z5146,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6705,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R (R Z7313 u88 88) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R Z7520 u88 88),(R u65 Z31 65)⟩,⟨Z977,Z4753,Z977,Z977⟩,⟨(R u36 Z1824 36),Z5400,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2743 113),(R Z7033 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,Z3697,Z7635,Z284⟩,⟨Z1122,Z4858,Z1122,Z1122⟩,⟨Z2109,Z5707,Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z7150,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),(R Z3976 u76 76),(R Z7717 u104 104),(R Z485 u26 26)⟩,⟨Z1371,(R Z4988 u76 76),Z1371,Z1371⟩,⟨(R Z2241 u111 111),(R Z6371 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3105,(R Z7236 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4400 u26 26) u90 90),(R (R Z7828 u104 104) u110 110),(R u15 Z732 15)⟩,⟨Z1530,Z5195,Z1530,Z1530⟩,⟨(R u113 Z2538 113),(R Z6907 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3242 63),(R Z7380 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R Z7538 u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4776,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R u102 Z2789 102),(R Z7068 u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3745,(R Z7653 u104 104),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),Z4902,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2141,Z5818,Z2141,Z2141⟩,⟨(R Z2987 u26 26),(R Z7169 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4048,(R Z7748 u104 104),(R u79 Z556 79)⟩,⟨Z1403,(R Z5036 u76 76),Z1403,Z1403⟩,⟨(R u112 Z2280 112),Z6547,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,(R (R Z7253 u82 82) u110 110),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z759 15),Z4468,(R Z7851 u110 110),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5229 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6943,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R Z7427 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3591,(R (R Z7557 u88 88) u110 110),(R u36 (R u4 Z159 4) 36)⟩,⟨Z1064,Z4800,Z1064,Z1064⟩,⟨(R u102 Z1960 102),(R (R Z5536 u26 26) u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2840 127),(R Z7094 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z377,Z3823,Z7675,Z377⟩,⟨Z1197,(R Z4930 u76 76),Z1197,Z1197⟩,⟨Z2159,Z5851,Z2159,Z2159⟩,⟨(R Z3016 u90 90),(R Z7193 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4104 u76 76),Z7767,(R u79 Z648 79)⟩,⟨(R Z1445 u76 76),(R (R Z5074 u26 26) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6635 u104 104),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3166 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4648,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1656 u88 88),Z5289,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),Z6971,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R Z7471 u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R Z7508 u88 88) u110 110),(R u65 Z19 65)⟩,⟨Z960,(R Z4736 u76 76),Z960,Z960⟩,⟨Z1809,(R (R Z5337 u26 26) u90 90),Z1809,Z1809⟩,⟨Z2700,Z7007,Z2700,Z2700⟩⟩,⟨⟨Z261,Z3658,Z7604,Z261⟩,⟨Z1089,Z4832,Z1089,Z1089⟩,⟨(R Z2029 u111 111),Z5605,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2883,Z7125,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R Z7698 u104 104),(R u65 Z450 65)⟩,⟨(R Z1286 u90 90),(R Z4965 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2214,(R (R Z6207 u82 82) u104 104),Z2214,Z2214⟩,⟨Z3086,(R Z7216 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z708,Z4294,Z7807,Z708⟩,⟨Z1504,Z5170,Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6887 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3224 u110 110),Z7321,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,(R Z7525 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨Z981,Z4757,Z981,Z981⟩,⟨(R u36 (R u4 Z1828 4) 36),Z5415,(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨Z2753,(R (R Z7039 u82 82) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z288 102),Z3704,(R Z7639 u110 110),(R u102 Z288 102)⟩,⟨(R Z1126 u88 88),Z4881,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2115,Z5730,Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R (R Z7154 u104 104) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3992,(R Z7728 u110 110),(R Z507 u76 76)⟩,⟨Z1382,(R Z4999 u76 76),Z1382,Z1382⟩,⟨Z2246,Z6411,Z2246,Z2246⟩,⟨Z3109,(R Z7240 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4414 u26 26) u90 90),(R Z7832 u104 104),(R u15 Z741 15)⟩,⟨Z1541,Z5203,Z1541,Z1541⟩,⟨(R u49 Z2543 49),(R Z6912 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R Z7400 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,(R Z7545 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4783,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1894 u38 38),(R (R Z5513 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2794,Z7081,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z341 79),Z3756,Z7658,(R u79 Z341 79)⟩,⟨Z1185,(R Z4908 u76 76),Z1185,Z1185⟩,⟨Z2145,Z5823,Z2145,Z2145⟩,⟨(R Z2991 u26 26),(R Z7173 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u4 Z579 4),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z7752 u104 104),(R u4 Z579 4)⟩,⟨Z1413,(R Z5042 u76 76),Z1413,Z1413⟩,⟨Z2318,Z6563,Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R (R Z7258 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4490,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5234 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6948 u88 88),Z2594,Z2594⟩,⟨(R u127 Z3291 127),(R Z7437 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z194,Z3614,(R (R Z7561 u88 88) u110 110),Z194⟩,⟨Z1072,Z4807,Z1072,Z1072⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5541 u26 26) u90 90),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2849 127),Z7109,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3830,Z7679,(R (R Z403 u88 88) u104 104)⟩,⟨Z1201,(R Z4936 u76 76),Z1201,Z1201⟩,⟨Z2170,(R Z5939 u110 110),Z2170,Z2170⟩,⟨(R u63 Z3024 63),(R Z7199 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4126,(R (R Z7778 u104 104) u110 110),(R u79 Z659 79)⟩,⟨Z1465,(R (R Z5103 u26 26) u90 90),Z1465,Z1465⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6647 u104 104),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3185,(R Z7285 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R Z885 u26 26),Z4668,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5301,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2666 36),Z6977,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3324,Z7486,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R Z7512 u88 88),(R u65 Z23 65)⟩,⟨Z966,(R Z4740 u76 76),Z966,Z966⟩,⟨(R Z1814 u100 100),Z5349,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z7018 u104 104) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3666,(R Z7615 u104 104),(R Z272 u38 38)⟩,⟨Z1093,Z4838,Z1093,Z1093⟩,⟨(R u36 Z2049 36),Z5636,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2906 u104 104),Z7131,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z463,Z3880,Z7703,Z463⟩,⟨Z1355,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1355,Z1355⟩,⟨Z2223,Z6255,Z2223,Z2223⟩,⟨Z3093,(R Z7228 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z718,(R (R Z4316 u26 26) u90 90),(R Z7820 u104 104),Z718⟩,⟨Z1514,Z5178,Z1514,Z1514⟩,⟨(R u113 Z2529 113),Z6895,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3228 u110 110),Z7338,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z7529 u88 88),(R u1 Z40 1)⟩,⟨Z985,Z4763,Z985,Z985⟩,⟨(R u36 Z1832 36),(R (R Z5428 u26 26) u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2775,(R (R Z7046 u82 82) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u102 Z292 102),Z3718,Z7643,(R u102 Z292 102)⟩,⟨Z1153,Z4887,Z1153,Z1153⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨(R u113 Z2955 113),Z7158,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4002,Z7736,(R (R Z511 u76 76) u90 90)⟩,⟨Z1390,(R Z5009 u76 76),Z1390,Z1390⟩,⟨(R u36 Z2256 36),(R Z6465 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3113,(R (R Z7244 u82 82) u110 110),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z745 79),Z4422,(R Z7838 u110 110),(R u79 Z745 79)⟩,⟨(R Z1548 u90 90),Z5211,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2547 49),(R Z6916 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R (R Z7549 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z1046,Z4787,Z1046,Z1046⟩,⟨(R u102 Z1900 102),(R (R Z5519 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2799 102),(R Z7086 u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z349,Z3771,(R Z7667 u104 104),Z349⟩,⟨Z1189,(R Z4919 u76 76),Z1189,Z1189⟩,⟨Z2149,Z5829,Z2149,Z2149⟩,⟨Z3002,(R Z7178 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z588,(R Z4074 u76 76),Z7756,Z588⟩,⟨(R Z1420 u26 26),(R Z5056 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6587 u110 110),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4506,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1629,Z5246,Z1629,Z1629⟩,⟨(R u113 Z2621 113),(R Z6953 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),(R Z7446 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3618,(R Z7565 u88 88),(R u1 Z213 1)⟩,⟨Z1077,(R (R Z4813 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1977,(R (R Z5564 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2859,Z7113,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3845,(R Z7683 u110 110),(R u1 Z408 1)⟩,⟨Z1205,(R Z4941 u76 76),Z1205,Z1205⟩,⟨Z2177,Z6091,Z2177,Z2177⟩,⟨(R u127 Z3049 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z676,Z4144,Z7786,Z676⟩,⟨Z1479,(R (R Z5113 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z6671,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3196,(R Z7290 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z889 u26 26),Z4688,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5313 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,Z6982,Z2680,Z2680⟩,⟨Z3357,(R (R Z7494 u88 88) u104 104),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R Z7501 u88 88),(R u1 Z4 1)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨(R u102 Z1756 102),Z5325,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2691,Z6989,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z232 65),Z3637,Z7573,(R u65 Z232 65)⟩,⟨Z1082,(R (R Z4820 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2003,(R (R Z5578 u26 26) u90 90),Z2003,Z2003⟩,⟨Z2872,Z7118,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z3858,Z7688,(R u65 Z434 65)⟩,⟨Z1273,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1273,Z1273⟩,⟨(R Z2185 u110 110),Z6147,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3061 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z691,Z4178,Z7794,Z691⟩,⟨Z1495,Z5136,Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R Z6695 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,(R Z7309 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7517 u88 88),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z4749 u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u36 Z1821 36),Z5372,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2733 113),Z7025,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z281,Z3686,Z7631,Z281⟩,⟨Z1110,Z4854,Z1110,Z1110⟩,⟨Z2105,Z5681,Z2105,Z2105⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7138 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z482 u26 26),Z3886,(R (R Z7714 u104 104) u110 110),(R Z482 u26 26)⟩,⟨Z1367,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1367,Z1367⟩,⟨(R Z2237 u111 111),Z6339,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3099,(R Z7233 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4390 u26 26) u90 90),(R Z7825 u104 104),(R Z723 u110 110)⟩,⟨(R Z1525 u26 26),Z5192,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2535 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3238 63),(R Z7377 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R (R Z7535 u88 88) u110 110),(R u1 Z45 1)⟩,⟨(R u4 Z990 4),Z4769,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u36 (R u4 Z1837 4) 36),Z5458,(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨Z2781,(R Z7052 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z7649,(R u15 Z309 15)⟩,⟨Z1174,Z4893,Z1174,Z1174⟩,⟨Z2138,Z5751,Z2138,Z2138⟩,⟨Z2976,Z7165,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z550 79),Z4028,(R Z7741 u104 104),(R u79 Z550 79)⟩,⟨Z1400,(R Z5031 u76 76),Z1400,Z1400⟩,⟨(R u112 Z2269 112),Z6535,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3118,(R (R Z7250 u82 82) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z752 79),Z4450,Z7846,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5223 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6935,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7410 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3586,(R Z7554 u88 88),(R u4 Z147 4)⟩,⟨Z1057,Z4797,Z1057,Z1057⟩,⟨Z1923,(R (R Z5531 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R (R Z7091 u88 88) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u4 Z366 4),Z3814,(R Z7672 u104 104),(R u4 Z366 4)⟩,⟨Z1194,(R Z4924 u76 76),Z1194,Z1194⟩,⟨Z2154,Z5837,Z2154,Z2154⟩,⟨(R Z3013 u90 90),(R Z7190 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4096 u76 76),(R Z7764 u110 110),(R u79 Z645 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5070,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2355,Z6627,Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4626,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),Z5266,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),(R Z6958 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7461 u104 104),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R (R Z7505 u88 88) u104 104),(R u1 Z9 1)⟩,⟨Z950,(R Z4733 u76 76),Z950,Z950⟩,⟨(R u36 Z1770 36),(R (R Z5329 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2697 u100 100),Z6999,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z244,Z3651,(R Z7590 u104 104),Z244⟩,⟨Z1086,(R (R Z4825 u26 26) u90 90),Z1086,Z1086⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5586 u26 26) u90 90),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2879,Z7122,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z446 65),Z3863,Z7694,(R u65 Z446 65)⟩,⟨(R Z1282 u90 90),(R Z4959 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R (R Z6178 u82 82) u88 88),Z2189,Z2189⟩,⟨Z3071,(R (R Z7212 u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z702,Z4266,(R Z7801 u104 104),Z702⟩,⟨Z1500,Z5147,Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6707,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3216,(R Z7317 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R Z7521 u88 88),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4754 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u36 (R u4 Z1825 4) 36),Z5401,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R u113 Z2744 113),Z7034,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z285,Z3699,(R Z7636 u104 104),Z285⟩,⟨(R (R Z1123 u82 82) u88 88),Z4876,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2110,Z5725,Z2110,Z2110⟩,⟨(R u49 Z2932 49),Z7151,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z492,Z3978,Z7721,Z492⟩,⟨Z1375,(R Z4989 u76 76),Z1375,Z1375⟩,⟨Z2242,(R (R Z6375 u88 88) u104 104),Z2242,Z2242⟩,⟨Z3106,(R Z7237 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4402 u26 26) u90 90),(R (R Z7829 u104 104) u110 110),(R u15 Z734 15)⟩,⟨Z1534,Z5196,Z1534,Z1534⟩,⟨(R u113 Z2540 113),(R Z6908 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3244 63),(R Z7381 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3542,(R (R Z7539 u88 88) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4777,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1885,Z5496,Z1885,Z1885⟩,⟨Z2790,Z7071,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z334 79),Z3746,Z7655,(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z4903,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,Z5820,Z2142,Z2142⟩,⟨(R Z2988 u26 26),Z7170,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4058 u76 76),(R Z7749 u104 104),(R u79 Z557 79)⟩,⟨Z1404,(R Z5037 u76 76),Z1404,Z1404⟩,⟨(R (R Z2292 u76 76) u100 100),Z6551,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3122,(R Z7254 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z760 15),Z4470,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5230 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6944,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),Z7429,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3595,(R Z7558 u88 88),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1069,Z4802,Z1069,Z1069⟩,⟨(R u102 Z1969 102),(R (R Z5537 u26 26) u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2841 127),Z7106,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3826,Z7676,(R (R Z400 u68 68) u88 88)⟩,⟨Z1198,(R Z4931 u76 76),Z1198,Z1198⟩,⟨Z2164,Z5854,Z2164,Z2164⟩,⟨(R Z3017 u90 90),(R (R Z7195 u82 82) u104 104),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4110 u76 76),Z7768,(R u79 Z656 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5081,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6638 u104 104) u110 110),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3175,(R Z7281 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4652,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1657 u88 88),Z5292,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2645,Z6972,Z2645,Z2645⟩,⟨Z3320,(R Z7472 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z7509 u88 88),(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z4737 u26 26) u76 76) u90 90),Z961,Z961⟩,⟨Z1810,(R (R Z5338 u26 26) u90 90),Z1810,Z1810⟩,⟨(R u49 Z2701 49),(R Z7009 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3660,Z7611,(R Z269 u38 38)⟩,⟨Z1090,Z4835,Z1090,Z1090⟩,⟨(R u36 Z2036 36),Z5606,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2884,Z7126,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z7700,(R u65 Z452 65)⟩,⟨Z1287,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1287,Z1287⟩,⟨Z2217,(R Z6223 u82 82),Z2217,Z2217⟩,⟨Z3087,(R (R Z7220 u82 82) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z709,Z4302,(R Z7814 u110 110),Z709⟩,⟨Z1508,Z5171,Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6889,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3225,(R Z7325 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,(R Z7526 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z4760,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u36 Z1829 36),Z5416,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2755,(R Z7041 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z289 102),Z3706,Z7640,(R u102 Z289 102)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4882,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2121,Z5731,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z7155 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z3994 u26 26) u90 90),Z7730,(R (R Z508 u76 76) u90 90)⟩,⟨Z1387,(R Z5000 u76 76),Z1387,Z1387⟩,⟨(R u36 Z2250 36),(R Z6423 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3110,(R (R Z7241 u82 82) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4416 u26 26) u90 90),(R Z7833 u110 110),(R u79 Z742 79)⟩,⟨Z1542,Z5205,Z1542,Z1542⟩,⟨(R u49 Z2544 49),(R (R Z6913 u82 82) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),(R Z7401 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R (R Z7546 u88 88) u104 104),(R u1 Z100 1)⟩,⟨Z1023,Z4784,Z1023,Z1023⟩,⟨(R Z1896 u38 38),(R (R Z5514 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2795 102),(R Z7083 u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,Z7659,(R u79 Z343 79)⟩,⟨Z1186,(R Z4909 u76 76),Z1186,Z1186⟩,⟨Z2146,Z5825,Z2146,Z2146⟩,⟨Z2992,(R (R Z7174 u82 82) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u4 Z580 4),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7753 u104 104),(R u4 Z580 4)⟩,⟨Z1414,(R Z5045 u76 76),Z1414,Z1414⟩,⟨Z2338,Z6567,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z7260 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4494,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z6949 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),Z7441,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3615,(R (R Z7562 u88 88) u110 110),(R u1 Z195 1)⟩,⟨Z1074,Z4810,Z1074,Z1074⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5559 u26 26) u90 90),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u127 Z2850 127),Z7110,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3831,Z7680,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1202,(R Z4937 u76 76),Z1202,Z1202⟩,⟨Z2171,(R Z6046 u88 88),Z2171,Z2171⟩,⟨(R u63 Z3025 63),(R Z7200 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4134 u26 26) u90 90),(R Z7779 u104 104),(R u79 Z660 79)⟩,⟨Z1470,(R (R Z5104 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6651 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,(R (R Z7287 u82 82) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R Z886 u26 26),Z4672,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5304,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2667 36),(R Z6978 u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3326,(R Z7489 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z7513 u88 88),(R u65 Z24 65)⟩,⟨Z967,(R Z4743 u76 76),Z967,Z967⟩,⟨(R Z1815 u100 100),Z5350,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R Z7019 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3668,(R Z7616 u104 104),(R Z273 u38 38)⟩,⟨Z1094,Z4848,Z1094,Z1094⟩,⟨(R (R Z2054 u38 38) u48 48),Z5650,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R Z2907 u88 88),Z7132,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z466,Z3881,(R Z7705 u104 104),Z466⟩,⟨Z1356,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1356,Z1356⟩,⟨Z2224,(R Z6267 u104 104),Z2224,Z2224⟩,⟨Z3094,(R Z7229 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z719 u110 110),Z4344,(R Z7821 u104 104),(R Z719 u110 110)⟩,⟨Z1515,Z5180,Z1515,Z1515⟩,⟨(R u113 Z2530 113),(R Z6897 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3229 u110 110),Z7340,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R Z7530 u88 88),(R u1 Z41 1)⟩,⟨(R u4 Z986 4),Z4765,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u36 (R u4 Z1833 4) 36),(R (R Z5429 u26 26) u90 90),(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨(R Z2776 u38 38),(R Z7047 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3719,(R Z7645 u104 104),(R u102 Z293 102)⟩,⟨Z1154,Z4888,Z1154,Z1154⟩,⟨Z2134,Z5737,Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R Z7159 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z4006,(R Z7737 u110 110),Z512⟩,⟨Z1392,(R Z5010 u76 76),Z1392,Z1392⟩,⟨(R u36 Z2257 36),(R Z6467 u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3114,(R Z7245 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z747 79),Z4428,(R Z7839 u110 110),(R u79 Z747 79)⟩,⟨(R Z1549 u90 90),Z5214,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2548 49),Z6921,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3256 127),(R Z7406 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R (R Z7550 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z1048,Z4788,Z1048,Z1048⟩,⟨(R u102 Z1901 102),(R (R Z5521 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2801,(R Z7087 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z353,Z3774,(R Z7668 u104 104),Z353⟩,⟨Z1190,(R Z4920 u76 76),Z1190,Z1190⟩,⟨Z2150,Z5830,Z2150,Z2150⟩,⟨Z3003,(R (R Z7181 u82 82) u104 104),Z3003,Z3003⟩⟩,⟨⟨Z618,(R Z4076 u76 76),Z7758,Z618⟩,⟨Z1425,(R (R Z5059 u26 26) u90 90),Z1425,Z1425⟩,⟨(R (R Z2344 u110 110) u111 111),Z6591,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3152 127),(R Z7270 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4512,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1630,Z5247,Z1630,Z1630⟩,⟨(R u113 Z2622 113),(R Z6954 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7450,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3619,(R Z7566 u88 88),(R u65 Z221 65)⟩,⟨Z1078,(R (R Z4814 u26 26) u90 90),Z1078,Z1078⟩,⟨Z1978,(R (R Z5566 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2860,(R Z7114 u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z411 1),Z3847,(R Z7684 u110 110),(R u1 Z411 1)⟩,⟨Z1208,(R Z4945 u76 76),Z1208,Z1208⟩,⟨Z2178,Z6099,Z2178,Z2178⟩,⟨(R u127 Z3050 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z686,Z4146,Z7788,Z686⟩,⟨Z1480,(R (R Z5114 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z6675 u110 110),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3197,(R Z7291 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z917,Z4692,Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5314,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2682,Z6983,Z2682,Z2682⟩,⟨Z3372,(R Z7496 u88 88),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R Z7502 u88 88),(R u1 Z5 1)⟩,⟨Z941,Z4722,Z941,Z941⟩,⟨(R u102 Z1757 102),Z5326,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2694 u100 100),Z6990,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,Z7577,(R u65 Z233 65)⟩,⟨Z1083,(R (R Z4821 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2015,(R (R Z5579 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2874,Z7119,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R Z7690 u104 104),(R u65 Z437 65)⟩,⟨Z1274,(R Z4953 u76 76),Z1274,Z1274⟩,⟨Z2186,Z6159,Z2186,Z2186⟩,⟨(R u127 Z3062 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z692,Z4188,Z7795,Z692⟩,⟨Z1496,Z5141,Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R Z6699 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3210,(R Z7310 u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R (R Z7518 u88 88) u110 110),(R u65 Z29 65)⟩,⟨Z975,(R Z4750 u76 76),Z975,Z975⟩,⟨(R u36 (R u4 Z1822 4) 36),Z5392,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R u113 Z2738 113),Z7026,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3690,Z7632,(R u102 Z282 102)⟩,⟨Z1111,Z4856,Z1111,Z1111⟩,⟨Z2107,Z5693,Z2107,Z2107⟩,⟨Z2912,Z7139,Z2912,Z2912⟩⟩,⟨⟨(R Z483 u26 26),(R Z3899 u76 76),(R Z7715 u104 104),(R Z483 u26 26)⟩,⟨Z1369,(R Z4980 u76 76),Z1369,Z1369⟩,⟨(R Z2238 u111 111),(R Z6354 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3100,(R (R Z7234 u82 82) u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4392 u26 26) u90 90),(R Z7826 u104 104),(R u15 Z730 15)⟩,⟨Z1528,Z5193,Z1528,Z1528⟩,⟨(R u113 Z2536 113),(R Z6905 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3239 63),(R Z7378 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R Z7536 u88 88),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z4770 u26 26) u90 90),Z1005,Z1005⟩,⟨(R u36 (R u4 Z1838 4) 36),Z5461,(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨(R u102 Z2782 102),Z7056,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3742,Z7650,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z4897,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2139,Z5752,Z2139,Z2139⟩,⟨Z2977,Z7166,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),Z4042,(R Z7744 u110 110),(R u79 Z551 79)⟩,⟨Z1401,(R Z5034 u76 76),Z1401,Z1401⟩,⟨Z2271,Z6539,Z2271,Z2271⟩,⟨Z3119,(R Z7251 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z754 79),Z4452,Z7847,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5224 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z6937,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),Z7412,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3587,(R Z7555 u88 88),(R u4 Z149 4)⟩,⟨Z1058,Z4798,Z1058,Z1058⟩,⟨(R u102 Z1956 102),(R (R Z5534 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),(R Z7092 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z369,Z3816,Z7673,Z369⟩,⟨Z1195,(R Z4926 u76 76),Z1195,Z1195⟩,⟨Z2155,Z5841,Z2155,Z2155⟩,⟨(R Z3014 u90 90),(R Z7191 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4098 u76 76),(R Z7765 u110 110),(R u79 Z646 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5072,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2358,(R Z6629 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4628,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1654 u88 88),Z5267,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6964 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R Z7469 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7506 u88 88),(R u1 Z12 1)⟩,⟨Z951,(R Z4734 u76 76),Z951,Z951⟩,⟨Z1791,(R (R Z5332 u26 26) u90 90),Z1791,Z1791⟩,⟨(R Z2698 u100 100),(R Z7002 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z247,Z3652,Z7591,Z247⟩,⟨Z1087,Z4827,Z1087,Z1087⟩,⟨(R (R Z2027 u104 104) u111 111),Z5600,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2880,Z7123,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z447 65),Z3864,Z7695,(R u65 Z447 65)⟩,⟨(R Z1283 u90 90),(R Z4960 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2191,(R Z6190 u82 82),Z2191,Z2191⟩,⟨Z3082,(R (R Z7213 u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z703,Z4270,(R Z7802 u104 104),Z703⟩,⟨Z1502,Z5166,Z1502,Z1502⟩,⟨(R u49 Z2518 49),Z6711,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3218,(R Z7318 u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R Z7522 u88 88),(R u65 Z34 65)⟩,⟨Z979,Z4755,Z979,Z979⟩,⟨(R u36 Z1826 36),Z5402,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3701,Z7637,(R u102 Z286 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4877,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2112,Z5726,Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R Z7152 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z503,Z3986,Z7724,Z503⟩,⟨Z1376,(R Z4990 u76 76),Z1376,Z1376⟩,⟨(R u36 Z2244 36),(R (R Z6387 u88 88) u110 110),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3107,(R Z7238 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4410 u26 26) u90 90),(R Z7830 u104 104),(R u15 Z735 15)⟩,⟨Z1535,Z5197,Z1535,Z1535⟩,⟨Z2541,(R (R Z6910 u82 82) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3247 63),(R Z7382 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3543,(R (R Z7542 u88 88) u110 110),Z88⟩,⟨(R (R Z1020 u68 68) u82 82),Z4781,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z1892 u38 38),Z5506,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z7073,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3747,(R Z7656 u110 110),(R u79 Z335 79)⟩,⟨Z1183,(R Z4906 u76 76),Z1183,Z1183⟩,⟨Z2143,Z5821,Z2143,Z2143⟩,⟨(R Z2989 u26 26),Z7171,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4062 u76 76),(R (R Z7750 u104 104) u110 110),(R Z562 u76 76)⟩,⟨Z1411,(R Z5040 u76 76),Z1411,Z1411⟩,⟨Z2295,(R Z6555 u110 110),Z2295,Z2295⟩,⟨Z3123,(R Z7255 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z761 15),Z4484,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5232 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6946 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),Z7432,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3602,(R Z7559 u88 88),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1070,Z4805,Z1070,Z1070⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z5539 u26 26) u90 90),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2846 127),Z7107,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3828,Z7677,(R (R Z401 u68 68) u104 104)⟩,⟨Z1199,(R Z4934 u76 76),Z1199,Z1199⟩,⟨Z2165,Z5855,Z2165,Z2165⟩,⟨Z3018,(R Z7196 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),(R Z4116 u76 76),(R Z7776 u104 104),(R u79 Z657 79)⟩,⟨Z1447,(R (R Z5088 u26 26) u90 90),Z1447,Z1447⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z6639 u104 104) u110 110),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3177,(R Z7282 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4656,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5295,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6973,Z2647,Z2647⟩,⟨Z3322,(R Z7473 u104 104),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z7510 u88 88),(R u65 Z21 65)⟩,⟨Z964,(R Z4738 u76 76),Z964,Z964⟩,⟨(R Z1812 u100 100),(R (R Z5339 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2705 49),(R Z7016 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3661,(R Z7612 u104 104),(R Z270 u38 38)⟩,⟨Z1091,Z4836,Z1091,Z1091⟩,⟨(R u36 Z2037 36),Z5607,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2886,Z7127,Z2886,Z2886⟩⟩,⟨⟨Z455,Z3875,(R Z7701 u110 110),Z455⟩,⟨Z1341,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1341,Z1341⟩,⟨Z2218,(R Z6226 u82 82),Z2218,Z2218⟩,⟨Z3091,(R Z7226 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z711,Z4306,(R Z7818 u104 104),Z711⟩,⟨Z1509,Z5175,Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z6890,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3226 u110 110),Z7331,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,(R (R Z7527 u88 88) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z983,Z4761,Z983,Z983⟩,⟨(R u36 Z1830 36),(R (R Z5420 u26 26) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2768,(R Z7042 u82 82),Z2768,Z2768⟩⟩,⟨⟨Z290,Z3708,Z7641,Z290⟩,⟨Z1129,Z4884,Z1129,Z1129⟩,⟨Z2130,Z5733,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R Z7156 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z3996 u26 26) u90 90),Z7732,(R (R Z509 u76 76) u90 90)⟩,⟨Z1388,(R Z5001 u76 76),Z1388,Z1388⟩,⟨(R u36 Z2251 36),Z6439,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3111,(R Z7242 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4418 u26 26) u90 90),Z7836,(R u79 Z743 79)⟩,⟨Z1546,Z5206,Z1546,Z1546⟩,⟨(R u49 Z2545 49),(R Z6914 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),(R Z7402 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R (R Z7547 u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z1025,(R (R Z4785 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1897,(R (R Z5515 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u102 Z2796 102),(R Z7084 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R Z7660 u104 104),(R u79 Z344 79)⟩,⟨Z1187,(R Z4910 u76 76),Z1187,Z1187⟩,⟨Z2147,Z5826,Z2147,Z2147⟩,⟨Z2994,(R Z7176 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z581,(R Z4070 u76 76),Z7754,Z581⟩,⟨(R Z1415 u26 26),(R Z5054 u76 76),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2340,(R Z6575 u104 104),Z2340,Z2340⟩,⟨(R u63 Z3137 63),(R Z7262 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4496,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1617,Z5240,Z1617,Z1617⟩,⟨(R u49 Z2598 49),(R Z6950 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7442,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3616,(R (R Z7563 u88 88) u110 110),(R u1 Z200 1)⟩,⟨Z1075,Z4811,Z1075,Z1075⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5560 u26 26) u90 90),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z2852 127),(R Z7111 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3832,Z7681,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1203,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1203,Z1203⟩,⟨Z2172,Z6063,Z2172,Z2172⟩,⟨(R u63 Z3037 63),(R Z7201 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,(R (R Z4136 u26 26) u90 90),(R Z7780 u104 104),Z669⟩,⟨Z1471,(R (R Z5108 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6659 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R (R Z7288 u82 82) u110 110),Z3194,Z3194⟩⟩,⟨⟨Z887,Z4676,Z887,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5310,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,Z6980,Z2669,Z2669⟩,⟨Z3328,(R Z7490 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R Z7514 u88 88),(R u65 Z25 65)⟩,⟨Z969,(R Z4744 u76 76),Z969,Z969⟩,⟨Z1817,Z5366,Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z7020 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z275,Z3670,(R Z7617 u104 104),Z275⟩,⟨Z1095,Z4851,Z1095,Z1095⟩,⟨Z2083,Z5660,Z2083,Z2083⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7133 u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z472,Z3882,Z7710,Z472⟩,⟨Z1361,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1361,Z1361⟩,⟨Z2225,(R Z6294 u88 88),Z2225,Z2225⟩,⟨Z3095,(R Z7230 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R Z720 u110 110),Z4368,(R Z7822 u104 104),(R Z720 u110 110)⟩,⟨Z1516,Z5186,Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6899,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),(R Z7346 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R (R Z7532 u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R u4 Z987 4),Z4766,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u36 (R u4 Z1834 4) 36),(R (R Z5430 u26 26) u90 90),(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨(R Z2777 u38 38),(R Z7048 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z294,Z3722,Z7646,Z294⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨Z2135,Z5738,Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z7161,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4008,Z7738,(R u15 Z518 15)⟩,⟨Z1393,(R Z5011 u76 76),Z1393,Z1393⟩,⟨Z2258,Z6495,Z2258,Z2258⟩,⟨Z3115,(R Z7246 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z748 79),Z4440,Z7841,(R u79 Z748 79)⟩,⟨Z1550,Z5215,Z1550,Z1550⟩,⟨(R u49 Z2549 49),(R Z6925 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),(R (R Z7407 u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R (R Z7551 u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z1051,Z4791,Z1051,Z1051⟩,⟨(R u102 Z1905 102),(R (R Z5525 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,(R (R Z7088 u88 88) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z354 4),Z3794,(R (R Z7669 u104 104) u110 110),(R u4 Z354 4)⟩,⟨Z1191,(R Z4921 u76 76),Z1191,Z1191⟩,⟨Z2151,Z5831,Z2151,Z2151⟩,⟨Z3005,(R Z7185 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z621 15),(R Z4080 u76 76),Z7760,(R u15 Z621 15)⟩,⟨Z1427,Z5062,Z1427,Z1427⟩,⟨(R (R Z2345 u110 110) u111 111),Z6599,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3153 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4542,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1631,Z5260,Z1631,Z1631⟩,⟨(R u113 Z2623 113),(R (R Z6955 u88 88) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3297 127),(R Z7454 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3620,Z7568,(R u65 Z225 65)⟩,⟨Z1079,(R (R Z4815 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1989,(R (R Z5569 u26 26) u90 90),Z1989,Z1989⟩,⟨Z2869,Z7115,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z414 1),Z3848,Z7685,(R u1 Z414 1)⟩,⟨Z1235,(R Z4949 u76 76),Z1235,Z1235⟩,⟨Z2182,Z6131,Z2182,Z2182⟩,⟨(R u127 Z3051 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z688,Z4160,Z7789,Z688⟩,⟨Z1481,Z5116,Z1481,Z1481⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6679,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3199,(R Z7292 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z935,Z4698,Z935,Z935⟩,⟨Z1712,Z5315,Z1712,Z1712⟩,⟨Z2684,Z6984,Z2684,Z2684⟩,⟨Z3373,(R Z7498 u88 88),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3392,(R Z7503 u88 88),(R u1 Z6 1)⟩,⟨Z948,Z4728,Z948,Z948⟩,⟨(R Z1762 u100 100),(R (R Z5327 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2695,(R Z6994 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z237 65),Z3641,Z7586,(R u65 Z237 65)⟩,⟨Z1084,(R (R Z4823 u26 26) u90 90),Z1084,Z1084⟩,⟨Z2016,(R (R Z5584 u26 26) u90 90),Z2016,Z2016⟩,⟨Z2875,Z7120,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z7692,(R u65 Z440 65)⟩,⟨Z1277,(R Z4954 u76 76),Z1277,Z1277⟩,⟨(R Z2187 u110 110),Z6166,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3063 127),(R (R Z7210 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R (R Z4258 u26 26) u90 90),(R Z7798 u104 104),Z694⟩,⟨Z1497,Z5145,Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6703,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3212,(R Z7311 u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7519 u88 88),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4751,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u36 Z1823 36),Z5398,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2739 113),Z7029,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3694,Z7634,(R u102 Z283 102)⟩,⟨Z1112,Z4857,Z1112,Z1112⟩,⟨Z2108,Z5706,Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z7144,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3974 u76 76),(R Z7716 u104 104),(R Z484 u26 26)⟩,⟨Z1370,(R Z4984 u76 76),Z1370,Z1370⟩,⟨(R Z2240 u111 111),(R Z6359 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3101,(R Z7235 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4396 u26 26) u90 90),(R (R Z7827 u104 104) u110 110),(R u15 Z731 15)⟩,⟨Z1529,(R (R Z5194 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2537 113),(R Z6906 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),(R (R Z7379 u104 104) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R Z7537 u88 88),(R u65 Z68 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4773,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u36 Z1839 36),Z5462,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 Z2787 102),Z7067,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3743,Z7651,(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z4901,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2140,Z5817,Z2140,Z2140⟩,⟨Z2986,(R Z7168 u110 110),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),Z4044,Z7747,(R u79 Z555 79)⟩,⟨Z1402,(R Z5035 u76 76),Z1402,Z1402⟩,⟨(R u112 Z2274 112),(R Z6543 u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3120,(R Z7252 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4458,(R Z7850 u110 110),(R (R u79 Z757 79) u111 111)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5228 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6939 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),Z7423,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3589,(R Z7556 u88 88),(R u4 Z158 4)⟩,⟨Z1063,(R (R Z4799 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u102 Z1957 102),(R (R Z5535 u26 26) u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),(R Z7093 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u4 Z372 4),Z3817,(R Z7674 u110 110),(R u4 Z372 4)⟩,⟨Z1196,(R Z4929 u76 76),Z1196,Z1196⟩,⟨Z2156,Z5844,Z2156,Z2156⟩,⟨(R Z3015 u90 90),(R Z7192 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4100 u76 76),Z7766,(R u79 Z647 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5073,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2367,(R Z6631 u104 104),Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4632,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1655,Z5285,Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z6970,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R (R Z7470 u104 104) u110 110),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R Z7507 u88 88),(R u1 Z18 1)⟩,⟨Z952,(R Z4735 u76 76),Z952,Z952⟩,⟨Z1808,(R (R Z5333 u26 26) u90 90),Z1808,Z1808⟩,⟨(R Z2699 u100 100),Z7006,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z249,Z3656,Z7596,Z249⟩,⟨Z1088,Z4831,Z1088,Z1088⟩,⟨(R (R Z2028 u104 104) u111 111),Z5601,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2881,(R Z7124 u110 110),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z449 65),Z3866,Z7696,(R u65 Z449 65)⟩,⟨(R Z1285 u90 90),(R Z4963 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2212,(R Z6195 u82 82),Z2212,Z2212⟩,⟨Z3085,(R (R Z7214 u82 82) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z705,Z4290,(R Z7804 u110 110),Z705⟩,⟨Z1503,Z5167,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6884 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3221,(R Z7319 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R (R Z7524 u88 88) u104 104),Z35⟩,⟨(R u4 Z980 4),Z4756,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u36 (R u4 Z1827 4) 36),Z5403,(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨Z2750,(R Z7038 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z287,Z3703,Z7638,Z287⟩,⟨(R (R Z1125 u82 82) u88 88),Z4878,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2113,Z5727,Z2113,Z2113⟩,⟨(R u113 Z2943 113),(R Z7153 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3990,Z7725,(R (R Z506 u76 76) u90 90)⟩,⟨Z1381,(R Z4991 u76 76),Z1381,Z1381⟩,⟨Z2245,(R Z6395 u88 88),Z2245,Z2245⟩,⟨Z3108,(R Z7239 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4412 u26 26) u90 90),(R Z7831 u104 104),(R u15 Z737 15)⟩,⟨Z1540,Z5201,Z1540,Z1540⟩,⟨(R u49 Z2542 49),(R Z6911 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),(R Z7399 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,(R Z7543 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4782,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1893 u38 38),(R (R Z5510 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),Z7080,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3749,Z7657,(R u79 Z340 79)⟩,⟨Z1184,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1184,Z1184⟩,⟨Z2144,Z5822,Z2144,Z2144⟩,⟨(R Z2990 u26 26),Z7172,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u4 Z576 4),(R Z4064 u76 76),(R Z7751 u104 104),(R u4 Z576 4)⟩,⟨Z1412,(R Z5041 u76 76),Z1412,Z1412⟩,⟨Z2300,Z6559,Z2300,Z2300⟩,⟨Z3124,(R Z7256 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z763 15),Z4488,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5233 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u82 82),(R Z6947 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3273 63),Z7434,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3613,(R Z7560 u88 88),(R u4 Z162 4)⟩,⟨Z1071,Z4806,Z1071,Z1071⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z5540 u26 26) u90 90),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u127 Z2847 127),Z7108,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3829,(R Z7678 u110 110),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1200,(R Z4935 u76 76),Z1200,Z1200⟩,⟨Z2166,Z5856,Z2166,Z2166⟩,⟨(R u63 Z3023 63),(R Z7197 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4120 u76 76),(R Z7777 u104 104),(R u79 Z658 79)⟩,⟨Z1452,(R (R Z5102 u26 26) u90 90),Z1452,Z1452⟩,⟨(R Z2373 u38 38),(R Z6643 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3182,(R Z7284 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4664,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5296,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2664 36),(R Z6975 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3323,Z7481,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R Z7511 u88 88),(R u65 Z22 65)⟩,⟨Z965,(R Z4739 u76 76),Z965,Z965⟩,⟨(R Z1813 u100 100),Z5341,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),(R Z7017 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3665,(R (R Z7614 u104 104) u110 110),(R Z271 u38 38)⟩,⟨Z1092,Z4837,Z1092,Z1092⟩,⟨Z2040,Z5626,Z2040,Z2040⟩,⟨Z2896,(R Z7130 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z459,Z3879,Z7702,Z459⟩,⟨Z1343,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1343,Z1343⟩,⟨Z2219,(R Z6231 u82 82),Z2219,Z2219⟩,⟨Z3092,(R Z7227 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z714,(R (R Z4314 u26 26) u90 90),(R (R Z7819 u104 104) u110 110),Z714⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6894 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3227 u110 110),(R Z7336 u104 104),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3496,(R Z7528 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z4762,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u36 (R u4 Z1831 4) 36),(R (R Z5424 u26 26) u90 90),(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R Z2774 u38 38),(R Z7043 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3716,Z7642,(R u102 Z291 102)⟩,⟨Z1130,Z4886,Z1130,Z1130⟩,⟨Z2131,Z5735,Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z7157 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3998,(R Z7734 u104 104),(R Z510 u90 90)⟩,⟨Z1389,(R Z5004 u76 76),Z1389,Z1389⟩,⟨Z2252,Z6446,Z2252,Z2252⟩,⟨Z3112,(R Z7243 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4420 u26 26) u90 90),(R Z7837 u110 110),(R u79 Z744 79)⟩,⟨(R Z1547 u90 90),(R (R Z5208 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2546 49),(R Z6915 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R Z7403 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,(R (R (R Z7548 u88 88) u104 104) u110 110),(R u65 Z126 65)⟩,⟨Z1038,Z4786,Z1038,Z1038⟩,⟨(R u102 Z1899 102),(R (R Z5518 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2798 102),(R Z7085 u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3769,Z7662,(R u79 Z346 79)⟩,⟨Z1188,(R Z4918 u76 76),Z1188,Z1188⟩,⟨Z2148,Z5827,Z2148,Z2148⟩,⟨Z2997,(R Z7177 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u4 Z585 4),(R Z4072 u76 76),(R Z7755 u110 110),(R u4 Z585 4)⟩,⟨(R Z1418 u26 26),(R Z5055 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6583,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3140 63),(R Z7263 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4502,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1627,Z5245,Z1627,Z1627⟩,⟨(R u49 Z2610 49),(R (R Z6952 u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),Z7444,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3617,(R Z7564 u88 88),(R u1 Z201 1)⟩,⟨Z1076,Z4812,Z1076,Z1076⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z5563 u26 26) u90 90),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z2855,Z7112,Z2855,Z2855⟩⟩,⟨⟨Z406,Z3842,(R Z7682 u110 110),Z406⟩,⟨Z1204,(R Z4939 u76 76),Z1204,Z1204⟩,⟨Z2176,(R Z6075 u104 104),Z2176,Z2176⟩,⟨(R u127 Z3045 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,Z4142,(R Z7781 u104 104),Z671⟩,⟨Z1478,(R (R Z5112 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6663,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R (R Z7289 u82 82) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R Z888 u26 26),Z4682,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5311,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,Z6981,Z2678,Z2678⟩,⟨Z3352,(R Z7491 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R (R Z7515 u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z970,(R Z4745 u76 76),Z970,Z970⟩,⟨(R u36 Z1819 36),Z5370,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2731 113),(R Z7021 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z276,Z3680,Z7626,Z276⟩,⟨Z1096,Z4852,Z1096,Z1096⟩,⟨Z2084,Z5661,Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u104 104),Z7134,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z480 u26 26),Z3883,(R Z7712 u104 104),(R Z480 u26 26)⟩,⟨Z1364,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1364,Z1364⟩,⟨Z2230,Z6311,Z2230,Z2230⟩,⟨Z3096,(R (R Z7231 u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4378 u26 26) u90 90),(R (R Z7823 u104 104) u110 110),(R Z721 u110 110)⟩,⟨Z1520,Z5190,Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z6900,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R Z7355 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R Z7533 u88 88),(R u1 Z43 1)⟩,⟨Z988,Z4767,Z988,Z988⟩,⟨(R u36 Z1835 36),Z5432,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2778 u38 38),(R (R Z7049 u82 82) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z3724,Z7647,Z300⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨Z2136,Z5740,Z2136,Z2136⟩,⟨Z2961,Z7162,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z4020,Z7739,(R u15 Z519 15)⟩,⟨Z1394,(R Z5029 u76 76),Z1394,Z1394⟩,⟨(R u36 Z2262 36),(R Z6507 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3116,(R Z7247 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z749 79),Z4444,Z7842,(R u79 Z749 79)⟩,⟨(R Z1551 u90 90),Z5219,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2550 49),(R Z6932 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3259 127),(R Z7408 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,(R Z7552 u88 88),(R u65 Z130 65)⟩,⟨Z1052,Z4792,Z1052,Z1052⟩,⟨(R u102 Z1906 102),(R (R Z5529 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),(R Z7089 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u4 Z364 4),Z3810,(R Z7670 u104 104),(R u4 Z364 4)⟩,⟨Z1192,(R Z4922 u76 76),Z1192,Z1192⟩,⟨Z2152,Z5835,Z2152,Z2152⟩,⟨Z3008,(R Z7186 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z622 15),(R Z4090 u76 76),Z7762,(R u15 Z622 15)⟩,⟨Z1429,Z5065,Z1429,Z1429⟩,⟨(R Z2347 u111 111),(R Z6603 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3154 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4550,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1644,Z5261,Z1644,Z1644⟩,⟨(R u113 Z2624 113),(R Z6956 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7458,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3632,(R Z7571 u104 104),(R u65 Z226 65)⟩,⟨Z1080,(R (R Z4818 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2001,(R (R Z5571 u26 26) u90 90),Z2001,Z2001⟩,⟨Z2870,Z7116,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),Z3849,Z7686,(R u1 Z415 1)⟩,⟨(R Z1259 u26 26),(R Z4950 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2183 u110 110),Z6135,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3056 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z689,Z4168,Z7790,Z689⟩,⟨Z1482,Z5125,Z1482,Z1482⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z6687,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3200,(R Z7300 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z938,Z4700,Z938,Z938⟩,⟨(R Z1737 u38 38),Z5316,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2686,(R Z6985 u104 104),Z2686,Z2686⟩,⟨Z3375,(R Z7499 u88 88),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37149 ok37149)
