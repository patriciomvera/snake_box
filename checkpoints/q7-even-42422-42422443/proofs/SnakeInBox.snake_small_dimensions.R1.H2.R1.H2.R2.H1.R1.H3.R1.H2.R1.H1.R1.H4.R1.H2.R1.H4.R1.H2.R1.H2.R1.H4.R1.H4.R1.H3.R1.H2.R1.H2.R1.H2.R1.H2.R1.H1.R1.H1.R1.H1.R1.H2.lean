import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 1044957723861254236) (lf 57349)) (node (lf 8191210140627507527822) (lf 136347495596067) (lf 1098999263142838308) (lf 8191210140627507527822)) (node (lf 14765605060) (lf 981890283426496576) (lf 14765605060) (lf 14765605060)) (node (lf 7584210991) (lf 122609103093772) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268778631) (lf 3277145) (lf 8117504215927661133832) (lf 10268778631)) (node (lf 8633913991695816810658) (lf 7600923328666862616592) (lf 936857579513495608) (lf 8633913991695816810658)) (node (lf 51133264076821) (lf 1080959575597514798) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114405) (lf 111057050353700) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 94568939913232) (lf 990907372917112844) (lf 14161207443)) (node (lf 1107989974220161190) (lf 9297978751853001097240) (lf 990900776921169990) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 1135012667535818816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 1044940128856637490) (lf 2072701) (lf 2072701))) (node (node (lf 972865490711117960) (lf 138550009159804) (lf 9003056024455457079316) (lf 972865490711117960)) (node (lf 4362575929) (lf 9150422815860589019164) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 1135026961187078234) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1004421477447696454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3506491) (lf 882780298318807048) (lf 1204359)) (node (lf 12953329817) (lf 6715299469142098378768) (lf 936842186350592042) (lf 12953329817)) (node (lf 8191291231262545068174) (lf 1117005968829251662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 134155384815628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3490145) (lf 936830091722391564) (lf 13624369291)) (node (lf 131403384971407) (lf 981863889644453904) (lf 990907372917112888) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 12214599734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 12818677796) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 783709902542848024) (lf 990873288056274964) (lf 86321931657363)) (node (lf 94905178124558541550665770) (lf 117657945423896) (lf 972891875969794128) (lf 94905178124558541550665770)) (node (lf 12839492374438441861204) (lf 138552290541646) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 122610042732600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 1116988373152940067) (lf 111055640920100) (lf 8043618171440365453450)) (node (lf 1663171) (lf 138548935098396) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 122604673597448) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 990902975072010314) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 666607518889443336) (lf 4630683653)) (node (lf 56628540203047) (lf 702640713149677584) (lf 882803388063350834) (lf 56628540203047)) (node (lf 131955422773392) (lf 136350985551968) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663492304) (lf 1004413777510744084) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13892722831) (lf 3342701) (lf 1044928579017981964) (lf 13892722831)) (node (lf 11289920815357227327522) (lf 6420169582758764707864) (lf 936852083834486844) (lf 11289920815357227327522)) (node (lf 66526426882133) (lf 864793388674187322) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 909832139229970470) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282175639) (lf 107213927710748) (lf 990873288056438804) (lf 12282175639)) (node (lf 35738222026781) (lf 1116976278525444120) (lf 1044953868054364248) (lf 35738222026781)) (node (lf 53332555800657) (lf 16643981408) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105567) (lf 1044957721713770556) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730843) (lf 107214866743354) (lf 936856480001851428) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 11678351406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361844068098148) (lf 972852292678778888) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522841) (lf 1004423677142073424) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 972852292208754696) (lf 11208302727)) (node (lf 15570616456) (lf 783705506442493968) (lf 9002983983354093436978) (lf 15570616456)) (node (lf 981902380672499858) (lf 105564793733166) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 105014500835364) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170760) (lf 3219847) (lf 972885277557686284) (lf 87970662170760)) (node (lf 16376103090) (lf 963864888458526744) (lf 945863681135755332) (lf 16376103090)) (node (lf 136354006220952) (lf 9298276008120105762874) (lf 136354006220952) (lf 136354006220952)) (node (lf 2056315) (lf 882810541734133802) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 107215270019136) (lf 7748569341049868779540) (lf 84628054252200188107210772)) (node (lf 139101174472861) (lf 6862972507520915324956) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 1117010363385823316) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 1044942878508122180) (lf 8658067521) (lf 8658067521))) (node (node (lf 778267) (lf 16107044899) (lf 945870276460675108) (lf 778267)) (node (lf 13893197963) (lf 1080963977670688822) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 6375637004) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 1044957723190165586) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548869) (lf 3277107) (lf 1099000919389798492) (lf 548869)) (node (lf 4362346525) (lf 1080981565829988387) (lf 9002812839971183280166) (lf 4362346525)) (node (lf 61028331806795) (lf 1135012670757371968) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449731119) (lf 122609640030220) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268844169) (lf 3490139) (lf 945830695786921992) (lf 10268844169)) (node (lf 12617883818) (lf 9298023783451228373008) (lf 972888576092618808) (lf 12617883818)) (node (lf 64327672045637) (lf 7084387493895012302902) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 115461539381284) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 1044953867785797644) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 8855274908481676066840) (lf 9002947967751213940810) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 1080969471202164800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889492541) (lf 1098976173398679602) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107144219) (lf 864786790463569966) (lf 972868784883023908) (lf 6107144219)) (node (lf 106115624304800) (lf 8043645193033766928412) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693605) (lf 122605479125012) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 1044957722384859206) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3375425) (lf 945830694041518088) (lf 1335443)) (node (lf 319523) (lf 684626313834856464) (lf 1098971775351849002) (lf 319523)) (node (lf 1712209) (lf 131952938975316) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 860278798225293332) (lf 7584194665) (lf 7584194665))) (node (node (lf 1206980094371930122) (lf 3228003) (lf 1098959680723648524) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 1134986279256752144) (lf 1044953867785797688) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 963870381587464246) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 134148203995172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537345173) (lf 864774695634100248) (lf 765693304271880212) (lf 10537345173)) (node (lf 103916399648923) (lf 138548666662936) (lf 9003002014245277368400) (lf 103916399648923)) (node (lf 16980353243) (lf 16107044948) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 7248535608) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537050976269) (lf 864791188308672547) (lf 120952453529636) (lf 33537050976269)) (node (lf 1459212463387459588) (lf 1080949679992766492) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257831) (lf 122604673761288) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 1044957722653294666) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 891787497707962376) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 819749699845537808) (lf 9002857882564526833714) (lf 10847144912192639614982)) (node (lf 50033483997203) (lf 1135043457082949752) (lf 50033483997203) (lf 50033483997203)) (node (lf 7852679219) (lf 1004418175557320724) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 3178869) (lf 108856349229068) (lf 13892706439)) (node (lf 12282388627) (lf 85772107743256) (lf 7674737355146901635140) (lf 12282388627)) (node (lf 66526426882073) (lf 9298023806540972556346) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554777) (lf 945860936248999974) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 7674692292762348781588) (lf 12282159239)) (node (lf 1423205656064114716) (lf 783720903631814684) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 106390194929471084095471648) (lf 138555109113976) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 909834889686761540) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 13087801408) (lf 107759387836452) (lf 121508719730837)) (node (lf 963883583311200390) (lf 95669055127598) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 1044940126038065160) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 114362027966544) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 7748515291257270468616) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 7084369458605781860368) (lf 882808885621522488) (lf 10994736881380117200906)) (node (lf 51133264076883) (lf 113261375242286) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867123) (lf 105015306240036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 936836693155233928) (lf 3441021) (lf 1098986069003108364) (lf 936836693155233928)) (node (lf 16376103060) (lf 1116987275789402136) (lf 972885278900027460) (lf 16376103060)) (node (lf 67626206978123) (lf 12885688384) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 972882534281707562) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 1597612) (lf 936830093601931284) (lf 84122774184073)) (node (lf 139100905906333) (lf 8043564128240474112028) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 1135026961187029076) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 107759388057668) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 16644595832) (lf 114356457701412) (lf 1319055)) (node (lf 129207314800843) (lf 12483657786) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 105014769303564) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 990910678095855704) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 1099005865245966440) (lf 286739)) (node (lf 6509830169) (lf 131954482479200) (lf 91266713321510) (lf 6509830169)) (node (lf 131405666967755) (lf 14631141466) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 120952655151116) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 3277149) (lf 9002983960264349253640) (lf 1812045835)) (node (lf 12617883818) (lf 119856431841296) (lf 1098989367538040888) (lf 12617883818)) (node (lf 102762089264516544363790356) (lf 9150422830154240180278) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113038991888536552793096246) (lf 118753631862820) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 46731190509587) (lf 107212048072720) (lf 1098999263142838284) (lf 46731190509587)) (node (lf 1405158271937331224) (lf 7600923333064909127704) (lf 990902975944425546) (lf 1405158271937331224)) (node (lf 53332555816989) (lf 9298239982621621616704) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 108864469516344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 13087653934) (lf 1044928579017981988) (lf 10537361547)) (node (lf 140750441922720) (lf 9298023790048298139676) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443580645) (lf 127556167467103) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 1099000917913403462) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3522881) (lf 1098953083653816328) (lf 872488965)) (node (lf 1400995) (lf 9297843639466133225488) (lf 8560199070791429079082) (lf 1400995)) (node (lf 62128917192721) (lf 1080981569856733270) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 122605479067668) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3154255887) (lf 3211625) (lf 114354578292748) (lf 3154255887)) (node (lf 7583834129) (lf 981863890047156240) (lf 120953527566392) (lf 7583834129)) (node (lf 118211661586583) (lf 963870382258569270) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 1004400584578973734) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 963859940656201752) (lf 9002812830075578630164) (lf 1237015)) (node (lf 138001260109995) (lf 1080947480969510936) (lf 8117540285406610391122) (lf 138001260109995)) (node (lf 1826911) (lf 14362083414) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 882810542942093372) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 107214598209590) (lf 882808885621522468) (lf 85835946946058649289785356)) (node (lf 15369543813) (lf 963856088607408156) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 891787499385962504) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 1098989367538212938) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 972852292208590856) (lf 4764803079)) (node (lf 12282290311) (lf 927836090902626320) (lf 9002893911361545863218) (lf 12282290311)) (node (lf 102158438020456222141603906) (lf 9297978763947629002798) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 990873288258060308) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973581) (lf 3252619) (lf 120952453529612) (lf 1140973581)) (node (lf 16308920467) (lf 9150287705672744402968) (lf 7748569367438147846212) (lf 16308920467)) (node (lf 66526963769369) (lf 138550948364346) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238745) (lf 990896932522786854) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 1080971123422527516) (lf 8117450179329202356244) (lf 1253401)) (node (lf 12685107373) (lf 11544002588) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 1080977167783460942) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 936856481008582724) (lf 2023615) (lf 2023615))) (node (node (lf 990895282853224602) (lf 1135012667535654947) (lf 972886377069330468) (lf 990895282853224602)) (node (lf 1663051) (lf 837769597792239670) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 122604674187272) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 1099000918584492112) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9739988966106397196292) (lf 3424597) (lf 7674755336560062316552) (lf 9739988966106397196292)) (node (lf 102815948431499) (lf 9150404794865009737744) (lf 990895278289027128) (lf 102815948431499)) (node (lf 51132995625029) (lf 136351119769646) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 122608163455012) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 3383707) (lf 1044946171204288524) (lf 3422724115)) (node (lf 30239992635415) (lf 7600842268271616311320) (lf 9003056050843736145988) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 927847082797678656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 93465736896554) (lf 16980599003) (lf 16980599003))) (node (node (lf 119307817394325) (lf 13087637588) (lf 945837292856688660) (lf 119307817394325)) (node (lf 516155) (lf 9297942725255005323292) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1135039055815114836) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 1099000917779185732) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 981897981551394894) (lf 115455969345572) (lf 1269903)) (node (lf 14027415749) (lf 102266124894266) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314408036) (lf 107764957872140) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 1044957723592818776) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 134155384815724) (lf 1204357)) (node (lf 10805813401) (lf 1117024662070427760) (lf 8560226090190170095654) (lf 10805813401)) (node (lf 113813078204559) (lf 16912842876) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 127558314950668) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 3375457) (lf 81366276538380) (lf 5033517067)) (node (lf 3154468879) (lf 138548129792016) (lf 1044949469739221048) (lf 3154468879)) (node (lf 48934106587207) (lf 8855301946572114755638) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 122610311200804) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046451145187346) (lf 878287699444989976) (lf 882786895388770324) (lf 10182981046451145187346)) (node (lf 33539064487979) (lf 9150449835259330035736) (lf 8560235120479169036368) (lf 33539064487979)) (node (lf 68725987057749) (lf 119860592590926) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 122609505796152) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 981891932828155950) (lf 1098976173398310948) (lf 14698111123)) (node (lf 614467) (lf 119857237147676) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 666607518017028104) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 1004418179181199434) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 7453151213295266594824) (lf 1409392645)) (node (lf 1315106069256880132) (lf 7084252365015470014480) (lf 936842188229836842) (lf 1315106069256880132)) (node (lf 12396716473473078771728) (lf 1080983768879988826) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541480) (lf 891817739512496148) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 3195245) (lf 127550328438796) (lf 5301985295)) (node (lf 167133284139024) (lf 1116971880478933008) (lf 7969876248729490063420) (lf 167133284139024)) (node (lf 9076798002144061472918) (lf 9298239977124063477814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621024313) (lf 882810541465698342) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5838921751) (lf 107212585041944) (lf 909808493555810324) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 8855401009271242670104) (lf 9003002015344788996178) (lf 9224227824150620029082)) (node (lf 778319) (lf 14630518874) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 972882535489667132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 13087752250) (lf 990895278289027108) (lf 85837127663780156267462668)) (node (lf 12027736550504854511682) (lf 9150666010240467468316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 936823495659749384) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 972891881539829840) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 7674611221371986198536) (lf 4764917767)) (node (lf 15637733513) (lf 1116987275252531216) (lf 8117504239017405317170) (lf 15637733513)) (node (lf 120410953375891) (lf 837765194645454894) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 81371108990996) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957261) (lf 3449251) (lf 936852081955274764) (lf 5435957261)) (node (lf 16443220147) (lf 864785696656195608) (lf 936856481880997956) (lf 16443220147)) (node (lf 16644776150) (lf 963872581281824826) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315284696) (lf 122606687453222) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 48932092846101) (lf 100067102187574) (lf 9002902902068126203924) (lf 48932092846101)) (node (lf 12953559213) (lf 1080958479038808092) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 1135020364117311566) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 972885278027612228) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 14362894422) (lf 936859778536783908) (lf 270359)) (node (lf 12175328513094792527882) (lf 100067101540406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 105013292728332) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 990907373118521426) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188963496839159814) (lf 3424599) (lf 909801898767892488) (lf 1188963496839159814)) (node (lf 129205167055019) (lf 837748701971038224) (lf 972885277557686328) (lf 129205167055019)) (node (lf 46734814781461) (lf 9298086850338686091310) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 108864469516324) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 3506559) (lf 990906273405468684) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 6863008534118911098904) (lf 7969930297422576746566) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 981890277923520576) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969714099905612644488) (lf 11543511107) (lf 972858890620960788) (lf 7969714099905612644488)) (node (lf 1564859) (lf 9150404801462079504412) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 1080981565830070358) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 936857580520210502) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 117660831105108) (lf 118754504278052) (lf 1564823)) (node (lf 120960239354052) (lf 12886310976) (lf 120960239354052) (lf 120960239354052)) (node (lf 1639378441399517284) (lf 108858027065356) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457327) (lf 1098997069152944216) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 120953527591004) (lf 90117)) (node (lf 1318945) (lf 981902379597906006) (lf 127550597431332) (lf 1318945)) (node (lf 14765654212) (lf 105564659777600) (lf 14765654212) (lf 14765654212)) (node (lf 7449960527) (lf 114355585286156) (lf 7449960527) (lf 7449960527))) (node (node (lf 84122371432581) (lf 3359067) (lf 936823496532164616) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 864770298930003984) (lf 972886377069330488) (lf 8633859947400709554314)) (node (lf 64327403610181) (lf 1116988373153349678) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549861) (lf 122609103093796) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 107213927612432) (lf 115455969345548) (lf 12013756563)) (node (lf 1107989974220161174) (lf 7084387477402337886232) (lf 1098987168515063878) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 963875879816708160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 1044957721042681906) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 138551552737404) (lf 1098959680724369428) (lf 1269787)) (node (lf 4362543137) (lf 105563585773596) (lf 4362543137) (lf 4362543137)) (node (lf 7047258149) (lf 1117024657037197408) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 990900776048754758) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3522875) (lf 891787497707765768) (lf 1597575)) (node (lf 12953329809) (lf 6862873421732043227152) (lf 972870983906426922) (lf 12953329809)) (node (lf 8781650092566125297806) (lf 117659287601236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211053) (lf 105013292859412) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624500363) (lf 3514795) (lf 945837291111350284) (lf 13624500363)) (node (lf 855780147877691534) (lf 79171280338960) (lf 115455969345592) (lf 855780147877691534)) (node (lf 119311441748167) (lf 131953610063926) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7248535588) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 878297595049787416) (lf 1044916484390027284) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 10201333784) (lf 9002983999846767853648) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 14362001492) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224522429) (lf 127556167467064) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286173) (lf 1116988373153112110) (lf 114354578456612) (lf 1286173)) (node (lf 1728707) (lf 7896134290838605381660) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 860278797419986952) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 1004423676739420234) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 9002677715489687502856) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 9150287701274697891856) (lf 972875381952938034) (lf 10846928735012479320070)) (node (lf 1728595) (lf 138550008840288) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 936830092729516052) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 3285391) (lf 1098976173398310924) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 6715317487938654404632) (lf 9002947960054632546364) (lf 11289920813158002606098)) (node (lf 48934106603545) (lf 864793389479493690) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445145505848) (lf 909818390569893926) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429659287) (lf 878301993364799516) (lf 1044916484390191124) (lf 14429659287)) (node (lf 68723839311931) (lf 9150666008041444212760) (lf 1098997064119713880) (lf 68723839311931)) (node (lf 106390194929471084095537232) (lf 16912449632) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105535) (lf 891820491177246788) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638229) (lf 1135014320964337722) (lf 945863679390810148) (lf 103914654638229)) (node (lf 127008023109831) (lf 927837192293302318) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1004421473286946824) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 1044949475577888848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 1098953083654176776) (lf 13355786375)) (node (lf 1900680) (lf 9150368766067990708240) (lf 9003001997752602951730) (lf 1900680)) (node (lf 1089988771729391762) (lf 864786792409727022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 122606686879780) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233928) (lf 3375485) (lf 990899676335603724) (lf 936836693155233928)) (node (lf 134153036513428) (lf 981879286968041496) (lf 9002956971651933814852) (lf 134153036513428)) (node (lf 16644776088) (lf 113262583201856) (lf 16644776088) (lf 16644776088)) (node (lf 8389615731) (lf 1004410480452206634) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252196339615170568) (lf 1409059) (lf 7969930269934786052116) (lf 84628054252196339615170568)) (node (lf 12684992669) (lf 7084333436405832597532) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 119853210615892) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 1044942872669577284) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 972891874627551268) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 1116992774689718326) (lf 15772377291) (lf 15772377291)) (node (lf 16040943819) (lf 14965571596) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 115455969452114) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3309875) (lf 127556167499880) (lf 90119)) (node (lf 6509830173) (lf 1135024766928781398) (lf 882796790993584166) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 13825835086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 118760074313740) (lf 16175194347) (lf 16175194347))) (node (node (lf 684626317392527492) (lf 3539291) (lf 9002956938666584981512) (lf 684626317392527492)) (node (lf 12617883818) (lf 113259361976336) (lf 990902974870536248) (lf 12617883818)) (node (lf 51132995510293) (lf 102266795671606) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 115455096930340) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 10939924496) (lf 118754504278028) (lf 1220629)) (node (lf 66524816023607) (lf 9150422813661565763608) (lf 8117540281008563880010) (lf 66524816023607)) (node (lf 1810525) (lf 1116998268757999680) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1099000916571226162) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 878307492130979886) (lf 91266713174052) (lf 3959644171)) (node (lf 140750441922748) (lf 864776896805077020) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 105014501302310) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 108864469827654) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3408193) (lf 972852292208394248) (lf 1597587)) (node (lf 352291) (lf 684626314640162832) (lf 7674728333653995716650) (lf 352291)) (node (lf 62128917192783) (lf 136350985551956) (lf 62128917192783) (lf 62128917192783)) (node (lf 8657969261) (lf 1004393986301149204) (lf 8657969261) (lf 8657969261))) (node (node (lf 1206980094170578948) (lf 3309923) (lf 3758391308) (lf 1206980094170578948)) (node (lf 4362461201) (lf 963849491537641488) (lf 118754504278072) (lf 4362461201)) (node (lf 119311441649815) (lf 100062001266742) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393817) (lf 134155384815652) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10268876933) (lf 864774695835664408) (lf 765693307761541140) (lf 10268876933)) (node (lf 138001394393267) (lf 963853888913047576) (lf 1044949470007853136) (lf 138001394393267)) (node (lf 14832853149) (lf 16643981396) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606779068) (lf 14966161464) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51129237020685) (lf 864791188510081078) (lf 127550328602660) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 1116978477548601372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 882810539452432392) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 111063493083210) (lf 3178773) (lf 3178773)))) (node (node (node (lf 107762072748165) (lf 3342663) (lf 909801896485879816) (lf 107762072748165)) (node (lf 12282355879) (lf 837764098355052560) (lf 7674728338052042227762) (lf 12282355879)) (node (lf 63228026216531) (lf 6863008546213539004462) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 972882532805312532) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892968591) (lf 3277173) (lf 111055640920076) (lf 13892968591)) (node (lf 16308953267) (lf 702645110390882328) (lf 7969885260326791331908) (lf 16308953267)) (node (lf 66526963769429) (lf 12483035194) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456473) (lf 1004418176765280294) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642887) (lf 107212853379100) (lf 7674728321559367811092) (lf 14429642887)) (node (lf 1423205656265465884) (lf 819749700650844188) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 106390194929471083827036192) (lf 963883575726997582) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 909834883244310596) (lf 2056383) (lf 2056383))) (node (node (lf 846764701413228692) (lf 1080971125838446656) (lf 1098986069003108388) (lf 846764701413228692)) (node (lf 1035941177349128326) (lf 1080959579624177710) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145189) (lf 1044957718224109576) (lf 16175145189) (lf 16175145189)) (node (lf 3359007) (lf 114356457824336) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 7969876220142187741192) (lf 13355901063)) (node (lf 102816082665643) (lf 100065222246416) (lf 936852081955274808) (lf 102816082665643)) (node (lf 48933972369477) (lf 11677630510) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867109) (lf 122607492284452) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114359947894920) (lf 3506557) (lf 108858899480588) (lf 114359947894920)) (node (lf 1499191) (lf 1135001674298916888) (lf 9002983993249698086980) (lf 1499191)) (node (lf 67626072694859) (lf 131954281152576) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 1004423674591936554) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307280507029) (lf 11543412771) (lf 9002947938064399990804) (lf 119307280507029)) (node (lf 9298023808194401632412) (lf 783712103512260636) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892547) (lf 131948912312404) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 122608700719172) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 16913031292) (lf 1098992666072973348) (lf 1564833)) (node (lf 120410416439435) (lf 102266124795962) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 12818251788) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 990910671653404760) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 1099005860212703327) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 136352529055840) (lf 7674728331454972461094) (lf 4362346513)) (node (lf 131405666967751) (lf 1409120) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 122610311200780) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3293533) (lf 990866692060708872) (lf 2885787659)) (node (lf 1540269) (lf 9664462864) (lf 945870276460675128) (lf 1540269)) (node (lf 102762974726248130400632852) (lf 105565330604086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130803) (lf 122610042732580) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 127550597431308) (lf 46731190542357)) (node (lf 1405189058732695606) (lf 7896071238244798824472) (lf 9003002010946742485066) (lf 1405189058732695606)) (node (lf 68725718605909) (lf 9298276011418640646208) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 122608834625592) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 93465736462372) (lf 12550643867)) (node (lf 1597507) (lf 113260167282716) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 74773166129160) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 936859779543466058) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 666607514057605128) (lf 1409359877)) (node (lf 1466531) (lf 774704907478597648) (lf 7969930282029413957674) (lf 1466531)) (node (lf 1513271053890756686) (lf 1117010366875762774) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192074449) (lf 882810540257738772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301739535) (lf 3309929) (lf 115454224138252) (lf 5301739535)) (node (lf 167130062766096) (lf 8855419019271705673744) (lf 1098999263142838328) (lf 167130062766096)) (node (lf 9076798002144061571270) (lf 981884780768084022) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 105014500982822) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910035) (lf 963877532842246168) (lf 846758097833099284) (lf 1677910035)) (node (lf 138001260044443) (lf 1116976278525345816) (lf 972892975481421906) (lf 138001260044443)) (node (lf 794719) (lf 131955757547606) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 882808887433527356) (lf 1056863) (lf 1056863))) (node (node (lf 85837127537679366701088780) (lf 981891933365026870) (lf 909830483788398628) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 981870487116922908) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 1004411577682149384) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 1099000918181838922) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 990866690986508296) (lf 2617368583)) (node (lf 15503646887) (lf 94567664353296) (lf 9002902918560800620594) (lf 15503646887)) (node (lf 102158438002440724053245970) (lf 7084387489496965791790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1004423673115541524) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973577) (lf 3309943) (lf 127550328602636) (lf 1140973577)) (node (lf 102816619585683) (lf 783720903363379224) (lf 7969930296323065118788) (lf 102816619585683)) (node (lf 12691900407449987498068) (lf 927843784262795322) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956185305) (lf 1004423674323501094) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 31337759301641) (lf 1116999920441557020) (lf 882786898073387028) (lf 31337759301641)) (node (lf 12685107357) (lf 94568469659676) (lf 12685107357) (lf 12685107357)) (node (lf 827427) (lf 1117005965339295822) (lf 827427) (lf 827427)) (node (lf 1958111) (lf 1004417079266902084) (lf 1958111) (lf 1958111))) (node (node (lf 990895282651873428) (lf 1135012667535679552) (lf 990900775847247908) (lf 990895282651873428)) (node (lf 58829979639883) (lf 864791195556511798) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1098983321566609416) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 972892981051457618) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9739988966106397196292) (lf 3539285) (lf 7748542312855034740744) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 9297978747454954586128) (lf 891820483057057848) (lf 129205167038635)) (node (lf 64327672045651) (lf 138550143057966) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 107764957872164) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 3408255) (lf 111057922768908) (lf 5570207763)) (node (lf 65424633159703) (lf 783709904489005080) (lf 1098986069003436100) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 9150512907644345892928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 122606955888682) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307280490633) (lf 119859855065178) (lf 9002956945263654748180) (lf 119307280490633)) (node (lf 516151) (lf 7084369465202851627036) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1135043453861691476) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 909835989198389318) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564827) (lf 113262784675918) (lf 1098993765584617508) (lf 1564827)) (node (lf 14832771275) (lf 1080966176693944378) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314408036) (lf 107758515421196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 118760074477656) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 666607512983797768) (lf 1335429)) (node (lf 10805813393) (lf 1135039060579942512) (lf 1098969576329019430) (lf 10805813393)) (node (lf 131405532717199) (lf 113261241073742) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 12818677772) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3408225) (lf 81367618715660) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 927820694518611984) (lf 114356457701432) (lf 91277957943849737030778894)) (node (lf 65426915254295) (lf 9298023804341949300790) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 127556167467044) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981044251920580612) (lf 94568200822808) (lf 936830091722522644) (lf 10182981044251920580612)) (node (lf 67624059232299) (lf 9298023787849274884120) (lf 945870278205522000) (lf 67624059232299)) (node (lf 53332555767837) (lf 13825212494) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245757) (lf 122609640030264) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 1080959575597105187) (lf 103358120001572) (lf 12550627467)) (node (lf 680003) (lf 10469769244) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1004384089891045384) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 972888583004946506) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 7674512142180183867400) (lf 2483134469)) (node (lf 1315106069256880132) (lf 85771570872336) (lf 9002956957358282653738) (lf 1315106069256880132)) (node (lf 16174948559) (lf 1117012565899018330) (lf 16174948559) (lf 16174948559)) (node (lf 132507124957392) (lf 891794096455729172) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9731956875) (lf 3244397) (lf 134148203511820) (lf 9731956875)) (node (lf 1466419) (lf 1134986279256850448) (lf 7674755365147364638780) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9298276005921082507318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 882796792805621798) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84023517546404981246148614) (lf 1080971123154092056) (lf 936830091722686484) (lf 84023517546404981246148614)) (node (lf 9224227824150619963546) (lf 9150548914451132366872) (lf 8560280160873489334360) (lf 9224227824150619963546)) (node (lf 1827035) (lf 136354072559706) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 1004421476776607804) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 927848738104918074) (lf 1044938474622779428) (lf 85837127663781805736230924)) (node (lf 12027664488512300269574) (lf 819750801236213806) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 1004417075240370184) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408153) (lf 972891875097378896) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 9002812823478508863496) (lf 4765048839)) (node (lf 1360008) (lf 1135001673762045968) (lf 8560226096787239862322) (lf 1360008)) (node (lf 133605092909203) (lf 8855274920576303972398) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 122605479493652) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957257) (lf 3506553) (lf 972880879511109644) (lf 5435957257)) (node (lf 16443138197) (lf 11543969816) (lf 9002947964452679057476) (lf 16443138197)) (node (lf 14564376728) (lf 1116994970223116346) (lf 14564376728) (lf 14564376728)) (node (lf 1121531563521933528) (lf 1098983323579875366) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 48930482233353) (lf 107214598930486) (lf 8117477200926966628372) (lf 48930482233353)) (node (lf 12953559197) (lf 1116987276057837596) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 981902372551442516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 1004421477313478724) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 14631329882) (lf 972888576092618788) (lf 778273)) (node (lf 12175328519691862294538) (lf 963870387358842934) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 81370235961356) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 1004423677276291154) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188963496839159812) (lf 3490135) (lf 9002920909869565952008) (lf 1188963496839159812)) (node (lf 129204361715851) (lf 9150422809263519252496) (lf 990899676335603768) (lf 129204361715851)) (node (lf 64327135158293) (lf 95663954755630) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 108858027065380) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 3539327) (lf 1044949469739221004) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 100065759117336) (lf 8117504250012521594950) (lf 93696104730988573316399126)) (node (lf 138003542139083) (lf 105559559405632) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 1004418177570586674) (lf 16846250171) (lf 16846250171))) (node (node (lf 972865490711134356) (lf 13087637600) (lf 9002983966861419020308) (lf 972865490711134356)) (node (lf 1564855) (lf 7084387479601361141788) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1117010363385905238) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 1004417079401119814) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1826967) (lf 13087014996) (lf 1098997064119549988) (lf 1826967)) (node (lf 120960239354052) (lf 927847087897952320) (lf 120960239354052) (lf 120960239354052)) (node (lf 1639378441600868452) (lf 122608834625548) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178801) (lf 1099000919121363032) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 122610311331932) (lf 155653)) (node (lf 2214830105) (lf 117658683703382) (lf 1099005860212703268) (lf 2214830105)) (node (lf 1695823) (lf 1080969475228827712) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 122609505796108) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731907717) (lf 3391835) (lf 9002947931467330224136) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 864770299735310352) (lf 1098987168514752568) (lf 8633913990596238000266)) (node (lf 48933972254741) (lf 1135002771931267118) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 114355585286180) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 878297594512916496) (lf 1098993765584617484) (lf 14161240211)) (node (lf 1107989974220062870) (lf 102264782405656) (lf 8560226109981379395658) (lf 1107989974220062870)) (node (lf 9224371956933029675162) (lf 8855401031261475225664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 1098976173398417458) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 91263223513124) (lf 1946378259)) (node (lf 8657575993) (lf 7600923335263932383260) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 1135039055815114848) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 1004423676470984774) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3277117) (lf 909801896485683208) (lf 1204363)) (node (lf 864779649611399312) (lf 7084234350616960499728) (lf 1044928579018096682) (lf 864779649611399312)) (node (lf 8781650092566125265038) (lf 119858310889556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211049) (lf 81370236092436) (lf 7584211049) (lf 7584211049))) (node (node (lf 909820593553129611) (lf 3539297) (lf 990873288056143884) (lf 909820593553129611)) (node (lf 1071961176664260774) (lf 1080943082922999824) (lf 1098993765584617528) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 136351656640566) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 14966161444) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 878301993096364056) (lf 81371108507668) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 131951596797976) (lf 8560280156475442823248) (lf 94905178124558541550600218)) (node (lf 12839492374438441861148) (lf 14630469716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 127558314950712) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944730714125) (lf 1116999921649516590) (lf 115454224302116) (lf 15944730714125)) (node (lf 1613893) (lf 981870486714220572) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1004393985495842824) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 1044946177043005514) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 74770549080072) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 9297861653864642740240) (lf 97863783088178) (lf 10847144912193109418018)) (node (lf 50033618231379) (lf 1117024660526923888) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 1004417076045676564) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706443) (lf 3457393) (lf 103358120001548) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 6862891440528599253016) (lf 972880880853516348) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 8855301948771138011194) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 1004413778718703654) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 81371108671508) (lf 12282159251)) (node (lf 68723570860061) (lf 9298239960631389061144) (lf 1098999263142969436) (lf 68723570860061)) (node (lf 106389051217826615441096736) (lf 136355548954736) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056439) (lf 891820484734795844) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 12885426211) (lf 972885277557686308) (lf 121506840682645)) (node (lf 118211393151111) (lf 95669055029294) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175145191) (lf 990866691188293640) (lf 16175145191) (lf 16175145191)) (node (lf 3391773) (lf 1044949469739343952) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 7969840191345168711688) (lf 11208351879)) (node (lf 1400875) (lf 9297942718657935556624) (lf 9003056040948131495986) (lf 1400875)) (node (lf 1089990970752647314) (lf 8855301942174068244526) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 105014769303588) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358941237384) (lf 3391869) (lf 1044942872669356044) (lf 114358941237384)) (node (lf 16376021140) (lf 94568201322520) (lf 8117540277710028996676) (lf 16376021140)) (node (lf 1794139) (lf 12885590080) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 891817740988891178) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252200188107210760) (lf 1409187) (lf 8117504222524730900500) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 95667980976156) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1080983764853276756) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 1044957722250641476) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 16107044931) (lf 990906273405468708) (lf 1319067)) (node (lf 14698504331) (lf 1135007173199233078) (lf 14698504331) (lf 14698504331)) (node (lf 16040943787) (lf 105014500835340) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 122609640243282) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 127550597431391) (lf 155655)) (node (lf 2214797329) (lf 119859854442586) (lf 936839987327336486) (lf 2214797329)) (node (lf 100949364644900102929432590) (lf 1409108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 118753631862796) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 3178845) (lf 8117540244724680163336) (lf 1138699)) (node (lf 1417386) (lf 9664364560) (lf 1044946171204288568) (lf 1417386)) (node (lf 64327672045589) (lf 837769592691966006) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 122609640030244) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496403) (lf 13087408144) (lf 1098997064119549964) (lf 15944596496403)) (node (lf 66524279136281) (lf 9297996766251510611992) (lf 972888577434910794) (lf 66524279136281)) (node (lf 53332555817045) (lf 1135012667535917120) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 107764957872184) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 11677319203) (lf 93462246801444) (lf 6107389979)) (node (lf 1153027620231151776) (lf 8855301932278463594524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 122610311200831) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 108858899685446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 990866690986311688) (lf 7158066364012550996100)) (node (lf 417827) (lf 8855121781696298680336) (lf 7969876238833885413418) (lf 417827)) (node (lf 53331750412305) (lf 138550008840276) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194641) (lf 1004396185324437524) (lf 7584194641) (lf 7584194641))) (node (node (lf 1206980094371930116) (lf 3342691) (lf 103358119837708) (lf 1206980094371930116)) (node (lf 7583834159) (lf 8855401004873196158992) (lf 1098997064119550008) (lf 7583834159)) (node (lf 135804250415255) (lf 1080963973643927606) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393785) (lf 860280998456541222) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537312389) (lf 13087473688) (lf 9002776801278559600660) (lf 10537312389)) (node (lf 103916399583387) (lf 981868287690965016) (lf 9003056057440805912656) (lf 103916399583387)) (node (lf 16980353181) (lf 16912449620) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 134153237332024) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51131384569877) (lf 13087719478) (lf 7248216100) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 1134992876326518812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 882780300131205128) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 111057922941002) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3162443) (lf 936823494652755976) (lf 1105927)) (node (lf 11745419399) (lf 864785696119324688) (lf 7748515314347014651954) (lf 11745419399)) (node (lf 50033618214931) (lf 100067235512366) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 972858889748545556) (lf 7986896947) (lf 7986896947))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 114354578456588) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 702645111196188696) (lf 7969903274725300846660) (lf 12550824083)) (node (lf 53332287332377) (lf 131953878499386) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956283625) (lf 972882534013272102) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 89620667432988) (lf 7748515297854340235284) (lf 14429905047)) (node (lf 12953559227) (lf 837764099160358940) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 981897974504915022) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 1004413780731969604) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 1116998268757737507) (lf 909835981346619428) (lf 990879889489084564)) (node (lf 1035945575395639430) (lf 1116988376643207214) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016101) (lf 105012488142856) (lf 16712016101) (lf 16712016101)) (node (lf 3408159) (lf 122609506025552) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 8117450172732132589576) (lf 13356032135)) (node (lf 96218878664843) (lf 819734302656217104) (lf 945859281344233528) (lf 96218878664843)) (node (lf 64327403610195) (lf 11677728814) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 12818251812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 3539325) (lf 936859778536783884) (lf 1204243)) (node (lf 31339772796967) (lf 6862972505321892069400) (lf 9003002007648207601732) (lf 31339772796967)) (node (lf 50033349713947) (lf 136352327729216) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 1044940128319766570) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280507017) (lf 11544059988) (lf 7969939277134040809492) (lf 119307280507017)) (node (lf 1564735) (lf 8855220867485170778140) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 136347495694420) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 1098986074036666436) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 113262784577614) (lf 972892974139195428) (lf 1826977)) (node (lf 129206509461643) (lf 963872586382098490) (lf 129206509461643) (lf 129206509461643)) (node (lf 1126030764498567338) (lf 14965735436) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162411) (lf 1004423677678944344) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1099005867393450088) (lf 1106053)) (node (lf 6509830161) (lf 138549404860512) (lf 7969876236634862157862) (lf 6509830161)) (node (lf 131405666967695) (lf 16107536496) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943791) (lf 127556167467020) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3342685) (lf 9003001974662858768392) (lf 5033271307)) (node (lf 1433647) (lf 131951059927056) (lf 972891874627551288) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 864791189650931766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130791) (lf 120959097602084) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 981891930814890000) (lf 134148204101644) (lf 10182728842672787832836)) (node (lf 1405189058732695576) (lf 864774697781821464) (lf 1098989367538319434) (lf 1405189058732695576)) (node (lf 51133398294557) (lf 13825114190) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 122609103093816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 107214061338670) (lf 936846584397053988) (lf 14698127515)) (node (lf 565315) (lf 10469670940) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 122604673400840) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 1004417079669555274) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 666607515399782408) (lf 2483101701)) (node (lf 160531180961796) (lf 6715317483540607893520) (lf 8117504234619358806058) (lf 160531180961796)) (node (lf 1513262256791076880) (lf 1135024765385277526) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303419314385) (lf 882786897200971796) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5301723147) (lf 3342697) (lf 118753161674764) (lf 5301723147)) (node (lf 167133284139054) (lf 9298140877041540218896) (lf 127550597431352) (lf 167133284139054)) (node (lf 8191327264458147414166) (lf 1116992771199860790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 122606687027238) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 981891931351760920) (lf 882786895388934164) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 8043744270026546003992) (lf 9002984000946279481426) (lf 7010609527555859234970)) (node (lf 778331) (lf 136353804124246) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 909830485197799484) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 107214598307894) (lf 936852081955274788) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 9298140883638609985564) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 909801897895477256) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 945870277333106768) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 74774038741000) (lf 4764852231)) (node (lf 100617059360903) (lf 94567664451600) (lf 9002920932959310135346) (lf 100617059360903)) (node (lf 102158438020455122562727954) (lf 102266258800686) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 1044916484390510612) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140957193) (lf 3375481) (lf 7248216076) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 819749700382408728) (lf 8117504248913009967172) (lf 8929061901273685835922)) (node (lf 12691792317210438565912) (lf 102261024522298) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445854497302812360920) (lf 1044940128051331110) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31337759285257) (lf 95669055676462) (lf 9002893894868871446548) (lf 31337759285257)) (node (lf 16980091067) (lf 981879287236476956) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 963883576398102606) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 945863680263340100) (lf 1958079) (lf 1958079))) (node (node (lf 990895282853224596) (lf 13825761358) (lf 108858899480612) (lf 990895282853224596)) (node (lf 12175328519692063694914) (lf 12215222326) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 1098953083654496264) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 972892974609006674) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 7969903241739952013320) (lf 1188959098322862084)) (node (lf 129204227498123) (lf 7084387473004291375120) (lf 936856480001851448) (lf 129204227498123)) (node (lf 51132995624981) (lf 927837187193028654) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 107758515421220) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570453523) (lf 3441023) (lf 945870276460675084) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 9150368770466037219352) (lf 8117477228414757322822) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 9298086860234290741312) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 882810542271004722) (lf 16846315739) (lf 16846315739))) (node (node (lf 119307817394313) (lf 11543511075) (lf 8117540251321749930004) (lf 119307817394313)) (node (lf 516143) (lf 100066027552796) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 981902372954128470) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 909835982755938374) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826971) (lf 1080977173353726030) (lf 990910671452045348) (lf 1826971)) (node (lf 14832722117) (lf 1116994973712973882) (lf 14832722117) (lf 14832722117)) (node (lf 1639371844329750628) (lf 122608700391436) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359023) (lf 118754504335448) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 74769206706184) (lf 1597573)) (node (lf 12953329821) (lf 5756068777307456864272) (lf 9002812842170206535722) (lf 12953329821)) (node (lf 131405532684431) (lf 113261241172046) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 7248535564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3440993) (lf 882786895388639244) (lf 13624270987)) (node (lf 96218744414351) (lf 9150512881256066826256) (lf 1098992666072973368) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 113261912113206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 127550328922148) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 94568201084952) (lf 945837291111481364) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 113259898847256) (lf 9002956978249003581520) (lf 67623924949035)) (node (lf 68725987057693) (lf 131955220676686) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 118753161895992) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111115) (lf 1080959575597277230) (lf 107756703383588) (lf 14698111115)) (node (lf 1614019) (lf 131951865233436) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 105012487553032) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 972888576562495562) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 7748299118475156291592) (lf 4630618117)) (node (lf 1315106069256880132) (lf 702640712344371216) (lf 8117540263416377835562) (lf 1315106069256880132)) (node (lf 14027448465) (lf 1135026964408533082) (lf 14027448465) (lf 14027448465)) (node (lf 140753663541456) (lf 1004411578487455764) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9731956871) (lf 3260781) (lf 91263223513100) (lf 9731956871)) (node (lf 63225878470707) (lf 9298275985030361579536) (lf 8117504244514963456060) (lf 63225878470707)) (node (lf 1777753) (lf 105565599039546) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 1004410480183771174) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 945837291111645204) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 9298122867041077215256) (lf 990910672525819992) (lf 9224227823600260169882)) (node (lf 1827031) (lf 138553095848026) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 1004423675799896124) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186389) (lf 981891933633462330) (lf 103361341259812) (lf 103914386186389)) (node (lf 12027736546106338197510) (lf 837765199745728558) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 945830694914506760) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424537) (lf 1004421478118785104) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 882780298319167496) (lf 9597689991)) (node (lf 1900710) (lf 7084333429808762830864) (lf 9002947954557074407474) (lf 1900710)) (node (lf 133605361344659) (lf 9150422825756193669166) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 1098983322371915796) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 3539321) (lf 936856480001851404) (lf 114908697059465)) (node (lf 16443220117) (lf 927836091439497240) (lf 7969939303522319876164) (lf 16443220117)) (node (lf 136354006220952) (lf 1135009369001033786) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153058410315186392) (lf 1099000915765919782) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 48932092846089) (lf 102266125443130) (lf 909808495837659156) (lf 48932092846089)) (node (lf 16980123837) (lf 1135001674567352348) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 117654187327572) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 990899676537126980) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 1335392) (lf 990902974870536228) (lf 221207)) (node (lf 14698537163) (lf 981884785868357686) (lf 14698537163) (lf 14698537163)) (node (lf 7449960523) (lf 122605478772748) (lf 7449960523) (lf 7449960523)) (node (lf 3309861) (lf 1044950575089516626) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432583) (lf 3211609) (lf 7748569334452799012872) (lf 84122371432583)) (node (lf 129205167022219) (lf 9297996761853464100880) (lf 107759387836472) (lf 129205167022219)) (node (lf 51133264076869) (lf 1135002771931168814) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 122608834625572) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 13086916643) (lf 114356457701388) (lf 14161191059)) (node (lf 100617327796375) (lf 819738701508034584) (lf 8560226107782356140102) (lf 100617327796375)) (node (lf 138003407855819) (lf 1080969471202066496) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 972882534818578482) (lf 16846119099) (lf 16846119099))) (node (node (lf 972861642219094152) (lf 131952939393136) (lf 990873289130475540) (lf 972861642219094152)) (node (lf 1564847) (lf 102265050841116) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1135024762163822678) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 945864779774967878) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 131948912214051) (lf 1044956066809085988) (lf 1564815)) (node (lf 13960298692) (lf 105564659679296) (lf 13960298692) (lf 13960298692)) (node (lf 1957999) (lf 111063492804620) (lf 1957999) (lf 1957999)) (node (lf 3211569) (lf 1044956072647655516) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3227955) (lf 1098999263142862940) (lf 286725)) (node (lf 2214830097) (lf 117660831187030) (lf 134148204101668) (lf 2214830097)) (node (lf 44535523139655) (lf 1116998272247857216) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 115455096930316) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268778629) (lf 3440987) (lf 8117513223126915891208) (lf 10268778629)) (node (lf 8633913991695749628042) (lf 9150449830861283524624) (lf 936859778536783928) (lf 8633913991695749628042)) (node (lf 64327403610133) (lf 9298276001523035996206) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 122609505796132) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 990910671452045324) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 7896044216647034552344) (lf 936859780415881290) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 9298122889031309770816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 1098983324385181746) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 864786790262095907) (lf 936839987327189028) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 864776895999770652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 9298276037806919712880) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 1044943978019749958) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3350935) (lf 936823494652559368) (lf 1597579)) (node (lf 303139) (lf 83572547584016) (lf 93465736577066) (lf 303139)) (node (lf 8781650092016033906830) (lf 11543511124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 122605478903828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206973497100812292) (lf 3162467) (lf 81371108376588) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 1116971880478834704) (lf 990910671452045368) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 138550679928886) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 134153237332004) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 878304192119652376) (lf 1098959680723779604) (lf 86321931657349)) (node (lf 103916399648939) (lf 136349643374616) (lf 990906274479308880) (lf 103916399648939)) (node (lf 12839492374438441811996) (lf 786516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609606975708) (lf 12818677816) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237069845) (lf 878304194132918326) (lf 118753161838628) (lf 51129237069845)) (node (lf 1459221260487139394) (lf 85768350105628) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257863) (lf 105012487716872) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 1044946171204460618) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 882780298319003656) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 783720902826508304) (lf 1098976173398360114) (lf 10847144907794593103878)) (node (lf 63228026200147) (lf 1135039059036438640) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 945837291984273428) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3482023) (lf 107756703383564) (lf 11745222791)) (node (lf 12550856883) (lf 7084252369413516525592) (lf 1044938474891575356) (lf 12550856883)) (node (lf 53332287348761) (lf 9150449853951027707962) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554793) (lf 936853736994242598) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 13087506460) (lf 1098959680723943444) (lf 14429642899)) (node (lf 68723839311901) (lf 9298275989428408090648) (lf 1099005860212736104) (lf 68723839311901)) (node (lf 106390194929471084095537184) (lf 138554572243056) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 1004411581708681284) (lf 2056431) (lf 2056431))) (node (node (lf 121508719763613) (lf 12885450816) (lf 1044942872669356068) (lf 121508719763613)) (node (lf 1035945575865442498) (lf 981880387821846574) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712016103) (lf 1004423672310235144) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 1044957723055947856) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 7674728314962298044424) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 6863008529720864587792) (lf 1098976173398786098) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 9298023799943902789678) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 122606955348004) (lf 2007157) (lf 2007157))) (node (node (lf 114359947894926) (lf 3416479) (lf 107759387836428) (lf 114359947894926)) (node (lf 134153036513428) (lf 1080958478770372632) (lf 8560262135479863541828) (lf 134153036513428)) (node (lf 51133398278219) (lf 117660629778496) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 936842187357421610) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107194376) (lf 1409091) (lf 8560226080294565445652) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 7600842270470639566876) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1117012562409111636) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 107764958199876) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 16107724912) (lf 1044949469739221028) (lf 1319063)) (node (lf 15772246155) (lf 864793394579767354) (lf 15772246155) (lf 15772246155)) (node (lf 16846250187) (lf 122606686879756) (lf 16846250187) (lf 16846250187)) (node (lf 3260711) (lf 1099000918718709842) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 127558314983528) (lf 155659)) (node (lf 4362346521) (lf 1080983770423492698) (lf 972868784883171366) (lf 4362346521)) (node (lf 114912858300615) (lf 14362706006) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 122610042732556) (lf 16175194319) (lf 16175194319))) (node (node (lf 1006739467) (lf 3244381) (lf 972852293551194120) (lf 1006739467)) (node (lf 12617883818) (lf 117657408552976) (lf 111057922768952) (lf 12617883818)) (node (lf 64327135043605) (lf 8855274924974350483510) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 118760074313764) (lf 7986667575) (lf 7986667575))) (node (node (lf 46730922074131) (lf 927848735286345744) (lf 120953527566348) (lf 46730922074131)) (node (lf 66524816023577) (lf 105563317338136) (lf 9002983996548232970314) (lf 66524816023577)) (node (lf 68725987057755) (lf 9150666030031676768320) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 122608700391480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 11677491246) (lf 972870983906312228) (lf 10537361555)) (node (lf 1153027620231151776) (lf 9150449837458353291292) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 127558314950719) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 122608834936902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3506497) (lf 74774038544392) (lf 1089541)) (node (lf 1368227) (lf 9150269686876188377104) (lf 9002893906963499352106) (lf 1368227)) (node (lf 62127843434513) (lf 117659287683158) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584161873) (lf 1004400583371014164) (lf 7584161873) (lf 7584161873))) (node (node (lf 1171471) (lf 3178857) (lf 108856349065228) (lf 1171471)) (node (lf 7583686673) (lf 9150548910053085855760) (lf 1044956066809086008) (lf 7583686673)) (node (lf 135804116164807) (lf 1116992771199762486) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 860285396503117862) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 702645114753925252) (lf 927848735823216664) (lf 7748434233061047418900) (lf 702645114753925252)) (node (lf 138001394393259) (lf 83569326850072) (lf 1098992666073202768) (lf 138001394393259)) (node (lf 138553297944732) (lf 119861129461846) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609204125884) (lf 134155384815672) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51131384569869) (lf 927848737836482614) (lf 134148203675684) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 8043744272225569259548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1004410478170505224) (lf 16577781959) (lf 16577781959)) (node (lf 3227925) (lf 122609103372362) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 945830694041714696) (lf 2617319431)) (node (lf 15503581351) (lf 11543904272) (lf 7969876243231931924530) (lf 15503581351)) (node (lf 63228026183699) (lf 819750796135940142) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332403) (lf 1004421474092253204) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 3342709) (lf 118753161838604) (lf 1187857)) (node (lf 16308986035) (lf 8855139800492854706200) (lf 909834884116725828) (lf 16308986035)) (node (lf 66526426865689) (lf 136351925076026) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283609) (lf 1004421475300212774) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7896026202252887867526) (lf 107212853477404) (lf 7969876226739257507860) (lf 7896026202252887867526)) (node (lf 106115557187757) (lf 864785696924631068) (lf 106115557187757) (lf 106115557187757)) (node (lf 876645) (lf 113256140800078) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 936856480001851455) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939732) (lf 1116998268757762112) (lf 936857579513495588) (lf 8117414157133615939732)) (node (lf 8486466157489704943750) (lf 1135002775152721966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 74774039224328) (lf 16712081641) (lf 16712081641)) (node (lf 3440927) (lf 1098992666073096272) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3342675) (lf 9002893888271801679880) (lf 1122313)) (node (lf 129204361732267) (lf 819734303461523472) (lf 972880879511109688) (lf 129204361732267)) (node (lf 48933972369429) (lf 131953073193006) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724936103172250681444) (lf 14965735460) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1543675923) (lf 3359103) (lf 990902974870536204) (lf 1543675923)) (node (lf 65424767508531) (lf 95667712540696) (lf 1044942872938086468) (lf 65424767508531)) (node (lf 67626072629275) (lf 138551351017536) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599019) (lf 1044957720505810986) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 11543412803) (lf 8117513229723985657876) (lf 88520954912905)) (node (lf 532543) (lf 9150368772665060474908) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 138546787385428) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 1098986069003329604) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 963883583041880142) (lf 990907372917112868) (lf 1269911)) (node (lf 8634058124478159274122) (lf 981886984891613242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 103360468844556) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195179) (lf 1044953873624399960) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 134148204101727) (lf 1138821)) (node (lf 6510092321) (lf 138551552344160) (lf 7969930279830390702118) (lf 6510092321)) (node (lf 131405532717255) (lf 16644407416) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 127550328922124) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 3318163) (lf 1098953083654602760) (lf 2885804043)) (node (lf 3154468903) (lf 136349106503696) (lf 990906273405468728) (lf 3154468903)) (node (lf 1761367) (lf 864791190456238134) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 120952655151140) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 1080971122617221136) (lf 81367618846740) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 8855301930079440338968) (lf 8117513262709334491216) (lf 1531963)) (node (lf 68725718605853) (lf 117661569302606) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 114355585286200) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 963877534318641198) (lf 972875381952888868) (lf 12550627475)) (node (lf 581699) (lf 117658213859356) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 860268901815189512) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227913) (lf 945866978798223434) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 7231790284410349322248) (lf 4630585349)) (node (lf 160535408844834) (lf 6862891436130552741904) (lf 8560226092389193351210) (lf 160535408844834)) (node (lf 1513271052884099088) (lf 119858310938714) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011731804368) (lf 1004410478975811604) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301723143) (lf 3178861) (lf 120952453365772) (lf 5301723143)) (node (lf 167133283991568) (lf 1080943082923098128) (lf 134148204101688) (lf 167133283991568)) (node (lf 9076798002144061571222) (lf 9150666024534118629430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 860290894061338662) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838675991) (lf 89620398997528) (lf 891794094777892884) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 963853889584152600) (lf 990907373990936658) (lf 9224227824150620029098)) (node (lf 778327) (lf 138552827412566) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1004418178241675324) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280076) (lf 1135014320695902262) (lf 972880879511109668) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 1134992876326617116) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 1004413776705437704) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293463) (lf 1004418179583852624) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617434119) (lf 3342667) (lf 1098953083654012936) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 1080958478233501712) (lf 7748569357542543196210) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 837765193840148526) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1044957719029415956) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 3424633) (lf 134148203675660) (lf 44531361882121)) (node (lf 12685041813) (lf 837764098891923480) (lf 8560226106682844512324) (lf 12685041813)) (node (lf 136903762043033) (lf 1080966172667183162) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315284712) (lf 105014501408806) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48929945329673) (lf 107214062059566) (lf 891794097328144404) (lf 48929945329673)) (node (lf 139100906021037) (lf 94568469757980) (lf 139100906021037) (lf 139100906021037)) (node (lf 942183) (lf 981897974907617358) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 1004418178778546244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 1597524) (lf 1098987168514752548) (lf 270363)) (node (lf 12175256455500754599946) (lf 927841590339813430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 1099000913752653832) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 1004421478253002834) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188963496369373188) (lf 3408215) (lf 8117477194329896861704) (lf 1188963496369373188)) (node (lf 102816082649227) (lf 102264245534736) (lf 945863679390810168) (lf 102816082649227)) (node (lf 64327135158341) (lf 9150512897748741242926) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 122608700391460) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 3473791) (lf 972891874627551244) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 9297942723055982067736) (lf 909835983628353606) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 963875879145603136) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 1004410480989077554) (lf 16846315707) (lf 16846315707))) (node (node (lf 720660063086346376) (lf 11544060000) (lf 8560262109091584475156) (lf 720660063086346376)) (node (lf 1581247) (lf 8855256896282189807644) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 9150566962934502342742) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 1004413780866187334) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237135) (lf 1135020368882270286) (lf 1044953867785797668) (lf 1237135)) (node (lf 14832771269) (lf 1135009372222488634) (lf 14832771269) (lf 14832771269)) (node (lf 1639378441600868458) (lf 108864469516300) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408175) (lf 122610042896472) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 74770548883464) (lf 1138823)) (node (lf 10805780625) (lf 774702708455309328) (lf 882798990016839722) (lf 10805780625)) (node (lf 8781650092566125297862) (lf 1080977171810222158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 134148203995148) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3473761) (lf 909808493555515404) (lf 11476885643)) (node (lf 131403384971431) (lf 9298086833846011674640) (lf 972892974139195448) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 12214501430) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 127558314950692) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187332) (lf 783709901133471768) (lf 972858889278357524) (lf 10182981046451145187332)) (node (lf 94902964506261946789871642) (lf 10201235480) (lf 8560262142076933308496) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 136353267253326) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 118760074313784) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 1080971124630487086) (lf 108856349229092) (lf 14698373275)) (node (lf 1630403) (lf 136349911810076) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 74773166325768) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 1004421477716131914) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 8117233999950018412552) (lf 2483200005)) (node (lf 1368103) (lf 8043483056850111528976) (lf 9003001993354556440618) (lf 1368103)) (node (lf 16174948497) (lf 131952938975328) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 909808494965243924) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745239183) (lf 3309933) (lf 93462246801420) (lf 11745239183)) (node (lf 11289668611578869858322) (lf 774704908015468568) (lf 8560226102284798001212) (lf 11289668611578869858322)) (node (lf 53332287348821) (lf 7600923351756606799930) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 891817740720455718) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893319) (lf 94568940011548) (lf 972858889278521364) (lf 10268893319)) (node (lf 1548349) (lf 1080947480969609240) (lf 9003002018643323879512) (lf 1548349)) (node (lf 1827023) (lf 16107044960) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1044940129527726140) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 102265520914490) (lf 1098981670956531748) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 864786797510000686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843598311524) (lf 1004418174752014344) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490073) (lf 990906273606893648) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 936823494652919816) (lf 10134560903)) (node (lf 15570616456) (lf 95667175669776) (lf 9002956961756329164850) (lf 15570616456)) (node (lf 1089990970954113218) (lf 9297996778346138517550) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 1099000914557960212) (lf 16846315731) (lf 16846315731))) (node (node (lf 114909770817673) (lf 3187075) (lf 945863679390810124) (lf 114909770817673)) (node (lf 12617924756) (lf 94568201224216) (lf 8117513256112264724548) (lf 12617924756)) (node (lf 136354006220952) (lf 9150666026733141884986) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153058410180968664) (lf 105014769418282) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 84628054144109948558278664) (lf 107214867365946) (lf 9002920916466635718676) (lf 84628054144109948558278664)) (node (lf 139101174472877) (lf 6715398554930970476572) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 1080981565829988436) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1004423676336767044) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 1597536) (lf 111057922768932) (lf 221199)) (node (lf 15772278987) (lf 100067101638710) (lf 15772278987) (lf 15772278987)) (node (lf 8255266859) (lf 12818087948) (lf 8255266859) (lf 8255266859)) (node (lf 3326245) (lf 1044950569250971730) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3227993) (lf 7969930263337716285448) (lf 9731907719)) (node (lf 6862972516324592599178) (lf 105562780467216) (lf 1098986069003108408) (lf 6862972516324592599178)) (node (lf 64327672078421) (lf 981880382721572910) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980582645) (lf 111063492804644) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 878285499884830736) (lf 1098992666072973324) (lf 12013723795)) (node (lf 855784546461073558) (lf 8855256894083166552088) (lf 936857581392625734) (lf 855784546461073558)) (node (lf 138003407855771) (lf 1116998268757901376) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 1004423675128807474) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972865490711134344) (lf 131954482970736) (lf 9003001981259928535060) (lf 972865490711134344)) (node (lf 1581121) (lf 837755299040804892) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1117012562409160794) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1004418178912763974) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 131954482479188) (lf 120953527566372) (lf 1826959)) (node (lf 14765654218) (lf 963875884916981824) (lf 14765654218) (lf 14765654218)) (node (lf 7584211023) (lf 111057050353676) (lf 7584211023) (lf 7584211023)) (node (lf 3244337) (lf 1044956066809110620) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p34742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c42a453fd84460e3a9fdc3950b0e0eaa9fcc035122d4fde04988b0a6e316149b853f58b12176c11580932762099c9b987d4a7e74f943b78756a7e30e7c29f853d079d200e04c826681d7237c40140e581d607a40724181830216342c492f2830347242c291ca82fb05f40f38180a7df041c23342f786e60bda9f6c77f106d4fae01b83aa8feb23c43fa53e991361f1647387c4a7cf13449c153e58dde1bb42bc439186ee1ddc1c853e386ee0e42211c53f0196108a9f0c82f1143228c45053df828208840bf53d78dd6063419153cf86f21bec9dec60b0ead4ede29d83790dfa1d5a0eac0bf044603820e9c1d303ca07529d7c48f01e2047211dc58304754e662d0805b077d22ee04f856d0ad6159c143819700591e5648b878f80ea1e1e3eb877f91c21e5236fc6110c7908f62bd86df2552164c8d39279044e010c11e86df25521f743c7883d0b2649e41ca91a700864eba36fc77f20c2469c9eb93b7251215ec95585d9122e1f643c388bb0dbe18a42f946df8efe41848d393d70af61b7c95589170fb21e1c3d193b725124ef495690cf0e164a9c04a80a701ae4e6236fc77f20c249e48d3822727ae4edc94483990af64f3c1d546db8dbe1cf436d53d7806a469a9dbd3bd255a15ec9db839527ad4f663b88726a76f4ef4956857b276e4f5e93c91a725560fd41f892a7252a1c2c31389170bee4f569e187d8a76f4ebc41e878f0fba4eda9e5c5f10ab219ca9dbc57b122e469a9d9c87511e21ee29d7c57b0755483e38585f8916300c406b80a68fdb210441a477fa5561dfc8d3478b8ac615741e5477f8efe4ef42da85970f1617649d7478b8efe4a2486780a32446176c113857b27664edc3ec477fa77a4ab445885650ac64f2c93c8047005a1dfc3238649253e041c921477fa34e1dfc89f803f277a4ab4113857b04761f6c3c588cb0fb21e1c45d93cb24f24aac9ea87838e161234339477f916215942b193bd255a469c9e59279008e00b407692ab044e15ec2af80fb248619249ec87d50fae1dfc3c188030ffa0b1418b87ed24460a1c9eb93df241d4f5e9de92ad1162469c2b28563279649e4023802d01f6490c11386490af64aac9ec87d50efe03f494f93d708e64a9c453839b0b3a156c2ec83f525114f7e14a80471e3e3c8414e93790c5205bc15b93dd819e022a3f6c7ed27b7099414647eda34e4ef495688b1279649e495585650ac6011c01680fb248603b411386490af64f643ea877f10060b1418b82c305d6229c3f680fd253e0e6c2af855d050a488c2ed855b0b3a483c867825701260a5413353d9a19e4ec611393b0a7af1f643ed87870f1622ec46586730e164f5695383f707ea4a5494493d38c4e4f462ec85f4a797469c0218395044e4ef4956857b2796011489f93cf27514f2e8d38043044e22c49de92ad0af615942b1802d27964f3e41e878f0fba08ea9e6c1a302394f2e1ca93a9075e44fc23b80fd253d4f062ed85f4916322c48d3803b219d22c645893c1234d4f261d593c78bf24f1641c93c391a222ea9e0c061241e08a42bd823a91634aac2bd87d70f0622c403192830b364efe31485bca77b15ec2ca91a724f20e5402193bd0fba1e3c41e83aaa77b469c2ca9279008615ec48b53bb8f16232c33953b98d460534181484d909a237c41a53b78f0e22ec9d653b581aa41829d9d1a7276300ec11e53afa556164c954857b0aba02341cc93af252a189c9d885f526ca0f629d8c027003e101420383cb25054ebe95585d907321654956857b0ac20234013802507ee4a9c385937f116e1dfc42683db09ca139c232929ea75b18a42fa53ab909a237c3ea4239807a08ac2c78238a753162c020848f075d4e9e23d80f302394e962c6823ca7471a8c0a684b6a743082c0f185470f9623c444c539f8736191c0798454a73b04749cdc7db0f63230c3d8539987ee4a529cbc0ab272b213446f879ea7271b1c3668756a72306ac056538f826e1a240b286c3271b1efc45188daa71710ec9c4c60f0c794e1e0f481e705521d3418253858c220aa29c1c373026a1a2c17c86c32703203c47888d48c8317442fdc6cb0da61d5a2fbc5fb0a9e17da31dc63b0e7e19029bfc5d90bf14df62ab85bea6f715542de537981f203dc100472f8b26480a211c61b08450a9e1be82a68e5b1cb439d872e900b00240018804a6ef05040bb47eb8a7e108a3c9c7930fd5212644b8848a6eb237c42648418efe21029b9c8df0fd9210e421884ea6e31c342fc536f82860802436c78b10d94db600480010b360ef29b5c5bf26d31e0c45848098f162022421c783108520162ec83d88fc71f8c4708804a6cf17e49b2c84d11be22da151c37d054521563c788548fdf1f8c47087eea6c71d8c35f47e191be1f82403c39d07651fc640388d10fe14d860a3814b00594d7e0a4814500594d7609f813d00590e3e1bb838ea6b714ec21d83dd08454d6640c88f111c54d5e03f808500592cee26684cb097e2cea9aac62f0c5a4ad29a9c22f004615ac12b49cb83d207c40e8498b891211c49524917844e08e2484c91713962424157898a922f4d4c4cf82ab122d4b1e316862f258d4d4e15682b112094d46032806904014d3e9a784cb098235d29a7cd7f097e35da9a6c395090a0ea29a5d34b269a00c401a9098a69b4d2c819803b20354d2e0198039007e40729a4c217070d) (ReplayFast.packedGroup 6 0x4e0a3c1c5850f0523ce2c2920e91e30c349f348ef8a7651aa473c53528c509e61be827891cb1bbc9de48e186de500246fc22728150ebe1ca83ae91b30e549f548038bc2200a468c7790c79231e0f59386914700fc9d2423b844e08ea44bc041275d0afe11682be846b089c11a4269845609a2133c22b04cd1526299854887730e5c1dc43bf872e0efa17cc37305f109261148248848b08a412242478452091a121c22904850f661cc83d885f70dcc17d42f586e60bd2190c37106410a6e1ba829a846f089c11b42c5845a0b12160c22d058122261b79348870f0dbc1c343ab872a0eaa419c04126990e9e1ca83a688a70e6c22943bb872e0eea1dec39707790f061cb83c088a30e6c22844f38a6a13ca205c53908151f2e41987ca906320cc41848239066208a40ac83310291f0641987c083c7228c0f147c791461f1a413c8a311111efe45187be8027209c00947df904e1f7a3d4c8270f511e76413879c901b209c406413b912e04ea3c6c8970f19224e44b889290cb225c43247a7912e1e9a462c8c71189216e463885a8ff3231c3fc487191b221c243cc8d910f1232e47388e4910b239c442481b91ce206a453c8f1114d1e464788790910723c4441487591e221d242cc8f110b120664788818901f23c440748c39186232a448c8c3112122064618880904b230c41248179186205a447c8d1111d2186468886090a3234442847ff91a21ffa3d1c8d10f4521f6470887c90bf238442f47fd91c21ff23e9c8df0fa51df646f877c90d3237c434473991ee1ce2469c8fb0e7122b64798738915723e439c48a991ea1ce2453c8ef0e711a4646986908ab722a42ad47d3914e156a3e8c8ad0ab51f3e455855a83c71f440f147cb8fa6078a3dbc7cf03c51e463e581e282771edc09d40138f22004a3c6c78d00251e263c480128f0b1e1400947818f02004a3bec77d00250c7e1b8831e86470dc4191432586e20c92278c53509e1127629b849c893f14dc24f44a18a6e1282206c53908190f5e1cc83d687b70e641ed43d587320f5222ac39b08a9151e29985468a8714cc2a145458a661512a3cc21728f10ece1ce83b2a82714f4a09544584625112a17c379285d50fe1d1943ea7ff08549ff540f8bc2503aa4bc22328094fbe33193eea7530e549d454958b124ec23c5c0630f154f5e1b893d6a7330e5c9cc538586fa4e12a49c593100d0a961be82a4884f14fc213427f846209fa141c23105050a0611882808a0314ec28043ef87420fba210c53f0841107e29f841e884b14fc212430186f60c02182c37b06090c1e1bd830688bf0e8c22f433d86f20cf219bc379066d0cd61bc833484af08bc12b428584620a12233c3a308cd11861d18460879b0e7c1e644bb8a7a12ea25cc53d097112de29e84b685ff0dec17f430386f60c0a16ac23305a90a1e118828687970e7c1e543c7873e0f1a1e4c39f079111961d18464896714f425944b58a7a12d21c5c37707150e261bb8388a6b7183c9ad45098a761422282c53b0a09140e29d85028a0f14ec28343cf873e0f3aa1bc3a3286d509e118942686c308741b053a38a7a4e8a9dcc37b277152460b0948f913a1ef646c87bc8f9b1f340f1548d80820eb2a45d087075921ee451887a9023236440854898c2218e2a43c671075a521641e88cca90708741c7548184420e3aa3fc7b3119916c62d885a90dad0f3e03685b3079d51f606380c300590eb61ca83aca8f70dec34c8141060551e6299876d0a8d51de3b684cd0a36044ca2993e928e151d6a3a846d090e120c8a65475a8ea11ec23b914ea8eb45b424792dc88c70e8c231547386fa02fc9c2547184120d04a37c187036951b623d92dea8d7067405d820090ef1d9429b9463088a220c44288f111ce226443b940703b2127aa34c7650996146ca2994678416519645281b50f9320cc3e45463831a1bac22284f084f309e419b454b8a66152a1d9c0470765518629e84d8a8bf133c26584c1166d5176306860b0af1516e1bd814105fd5166105851b28af14cc3b294070d7a515644e88d791b2235aa29c5330416146c2a35451a2aa4bac23792e2a89f45fc9768479267151361ca80410236421c1d644638cc6118aa25c191039551263b8872888c7041c23154478a2a146c6bf5445874217ac2bc433986f20ce2a21c1e503de05daa20c1ed03f605da9a7cb3b269e11146bd543f81fa1192a1dd43b1d3150f629e84dca8773a342348e92a8730b54016827703360ceaa1bc53b0a7a117aa1ac5b10b5a1d5a161c22d058550ce10c8176a8630e8c07e8462a85f1bcc19c53bd8ee24ef2a16c3a308c51e6e44b879aa8570e7c2d383ca871b0ddc110835d07190cee1bc833aa8530de4379833aa84f17ac0518284a84b086c07342a986fa0aa2a11c377043a0e22a10c5810b7d4b3e2ed85e1259d507e152941d8c3218542bc43a9872a0ea2a0dc22b012609a2a0cc4c9098e3502a0bcc7119da0aac54b501f81b2036c80f54158eba1c52a09c143096d504601e83ae82f307940f78178a81f08ac04c8268875f161c1d7483d912e20f2a06c1e503de05faa05c0f3007e11ec9d29095a736046a3d9c8970f65421e41f87b5904e1ed2836d087212a11dc8365409a812123423a908aa813421c23d9094a80f132c2a35405817e039a1b0c36128071dcc1c754018ec20e1a9ffc5330ed2)) (q (ReplayFast.packedGroup 6 0x18a4b00560582364e6c11d56038c5208dc3ec87d727864da4b00c5f50aaa16eaaffc59b00a20efaafec03f2bf7046c9cd8916abbf164c0fc81eb2bbd57e62cd9420abef05cc12d55f5894650c2af9c4a32be3169c1e655ef8ca203d422955ed808a539aaf5c9172bd319c4af3c8c30fb557960248806abc716541d955e18c9219c2aefc8072bba01240bb55dd8b260ecaaedc657287d569e26495a6abb30dc437488a6abaf203c41455d59062234aae9d5d32baa346c2178a92abab10c42158a8aaba72a5468e842d1a7d573e2b483cb2b9d5746118822f0549573e22d84baab9b1de4a0055cb8eea173c31c465d8cc21972ae4c6e90e2d571e16881090cae0b92a9fc02d28fa54faae2c03f0469570e15382a904de093c2bc55c183de1422a86c0b92a1956fe39e874d0c71102e10a80b30816152aadec21b03a156ee1108388ab7300d42c695b780ee56d63c38916ab67067c37e8504a8af1d7ca2b4083817602f4016407d810601f401655b1830e56be3748322ab5b088c1c855ab868a2fcaad4c51d036d569e09b8689093d56961a294eb2b32204440e55a384460e22173c2bb0cce0b9aad0c58f075955160c383452a89567e1a68388aa8b5514a75559d8a3a53ac9d28546ab372054452558ba6be00b41648302aafb4d740bb4d1f9a82347c6a253af88562e720ead579017e088ca4b81d52afa551c9f183890eee0cfc1ad834d06b24ebaac4c30d2b114ebe05f94c704ca10a4ac58c4115d231245fa8b5b042253c43748187275d562e05f94c700de10a4609958b15b5566618681350d160be2ac5d58b061a2f52acbd597256a1adc9a355978d661aec95b55959646564ea0c8d30ab07560c5934b5596aa30f42888b5c96ab143c28e8b54ab23053425d54e184225382ac7c21102c9563634486beab17305c56d8bd52b1304d4abf558786b6508a082c10502020802ac2c4cd1a55560e2658b1eab03088c9f1557f8eca084426894e0aafb0a9c39f93e2aaf7088c3bc93e2aaf30d74a0155778a2e0f6aabac5cb0c75347e2158d1eaae7186c0658424aae32a5cab88d44aaa704e4aa9557188623502415c81b105554aea9583aaaadf0a0c04d80e6aadb2a5c2168d1eaad714b43955545aa8a06daab4c0c704aa0aa2a0fc533098e04dca0f854aaacf013c12455558c365552ab2c5e90509558eaa281b4aac30114045555f828a0bfa205c40b10b7216c44f55598a320844aac555d829a12e2aadc1430971556626694578a8e515c38a54b58ebe52d2aabd47d0551555606582a8aaa71a3c17b55518846509ca4d554f87ca0674283554b87ba552aaa6c1390d1e4faaaa5c73b0e7e141caa4c1f10fd5551e9f1873d0e7e54daaa2c7c710411fde40d87f6aa871ef43db5541a97a1c52a9fc26d054d54f61b888190f220c8c09882bb060554ee0c484f0aa7307c4283553584960a94151874d2a6954de12582a92a6b07dc18255338f661fcaa98c5b300da0f32a60c34f2981062e055818b01260c92a97c26b2937032ca4d552d814e1ea441f552b8b7e54a69b48836aa4f01bc11f82618b6a0982a92c591100d548e0518282aa170de4a855521808a501c016551fa8ae151aa57c6f1295d545610584cd02265454a294885910a226aa77c7c7105d1b7e3b886dea9835304135838f03ca07a4a77551d90ea22642a553fd8ef24ff2a8dc18f03224d5a3c4c8090f1153a60c394e8aa33063c0c8802ca9d30d14a745517826a0592a01c22328055456a478166aa271cf43a2872aaa231ea4460550f8d361d5aa86c6090815542e37b83390cbb19743ab5509843a541e3bc838eaa0b16fca81d3690fad540639f82a8a9ff20bca7ec8a10a9553ee01e80aaa9f31bec19d54f7830e0d040db54f5840e53c4a79c3450c0d53c628e875f0a915306135873b0e7e0cec0f894c0a9df5304a76c747067553ae0c394e98dd20c92a73c595100d4dbe29e936ea9cb049c090802ca947092c18281f72709077e05781df2945538e0ca94aea9c3152ca478164a8b31da4a2c93fea9bf4da445c54dd80de08fc12f54db85460aa430a8284a9b3163ca6bc04329ab0e9ca69c9170fbe20faa68c089043e531ca67c1f702ed533604280e4a9970e1ca4f8164a9934d7c182468d8dfa1422303c6e9030e0dc428e875f041614cc44c889b10321f144658325064606d40db87170e2a4e8404985db0c9203c42fa88b726e603ac3e9826705861a3430388a6a98f022410f80e0a98b050418154c3817e530613582a6a97f0fbc1fe54bd8f9223b2279c18d09e50b4e16982fea9770a1c14654b9817e5092a5bc141060952d6a2c8548a9671ef40b354b18dce13caa57c3dd0a0d52b62c494aba92a52a69ea85f8a94f0f7421154a5822606d2a51c32504ca0a9aa50c0bf054d52169f085488ceb521433a549f8f7e20baa4ec611054d526e30d82a6a93321b441d54878dce13c2a35c1f702fd518e2a394598e2e515e465889aa8a30064a165439914e2262a0fc7911131502e10e93e2a80f017402f8200a80308849f153eb83c622aa9f3c58b290d4f263af93bd8a3a151a9d7c325274b208c45253a18e2a161438b5391846650e29c7c53327414e1e1ca93c890ef1a2443b53838996515a9a7d45f269d4d361be941ea69313249c7520f8996516247dd47528a123e63b2940691ef00e49c848f5861a) (ReplayFast.packedGroup 6 0x3c40798e692c1a3a22b29d3ed0759594677096291e91593e06a8ddeac7f00dc1d693ed00e9508601b883f106e1e749b48077061a50826fbc30d061e2f4a6eccdd92c7a37da71cc07500f601440aa8e389e233c446f580512c7d0af61bc837b06fa0a0415e827eac9b133c47a564b839204bab24d3690b75591e07d82d4ac8b01140b9808aa71b4e340b055f9808657e448b564380a201dab20c03f02aa56dab1fc0d500e957e63eb93692bf158aeb158916ac7b0144b1dc15500ed58de04980a6ac5f4da42de562b8fba20f446c562986f20df4b10c5eb2c27028c1435605806a08eaa81d5030b79541601a80331c4553f6a7e8812a6fb0b7c39286849e5b13446ba4eb98afe3ae276dc5832a0a08ea76bc4c71afd3b4626484d115552abe5578a2f098e2ae2766c5390172078a763ca2106162892760c0f12c093ae6324963c9d6f0dec1be8e618b6601b412b4e299c5239847fc86b51fdd398635d86b7202138a678f8f230d663cb26f2c03f02aa581215ec567003e095a0c5ced71bca584c730858903163b4415e8e29292a1f649e185f911e61c4475b82dd1db5062e0c58ec71cc23b3475c83f51dae3b046f285892c2600eca4a80951dab1f543ee87d926ea1e9c9e183d9014e10bc2fa4ecd9cc23b262c78ebf808658d20c5c18b1cc20fdc1f98eb91dae3794760858f0086584ca4a80950fba1f643d393c3014e0ac42fa4eb382ba01da2f0c0952c590ee62cd83b8857b0af42f08edb091a123c7688eb91d660fdc7634eb3857a178476d848f1d723b5cb09848d1da258fc3ee87a72c563b543ec93c31cc21634383c6270be91786b148e61007e1c1c2f08ed12c7e1f743d9962f022917862f0857b0b2a3ae4b1f87dd107a398401f83aa9d5b128c6d1c06307991786759963f0fae4da43ea9375057a042c1bc837d1b463ae423c8ec90cae583416f87252c761a1476a86a72bf23afc251845f285a139427a802500423b041e68567050e3ab404c85e107b5368eb1f87dd0f4e368a759d63f0fba1e9c15e8ecd090a3ae42ca8da39bca0ecc6d183f507ee3b04763809511613abe04a80aa8e0f0af40858eb302aa368caf18eb9091611e47688ec90e0e583416f470783160c3c15e96291cc258fc39287d50fae58dc07593691daa3abc2c1937c857b58a4730803f03160decb1f87dd0fb61ecc461811b057a1c1c76d8eb306120c3c65786812c413abe0c582d91d663abc18482c28e0f062c3838671061e3acab10d6411b460af4730803f2c7e1f7441e83b32c415906730803f2c525904b1f42bd857a3982b20c7dd0f66046c0aa8eb2ac7f5714730563d8d66121c3385635922e58ce3ee883d075558b63ee87a7015519be3ed88c30cdd062e12e8e6103160af62c48ed68317062c15e962cac630d941b38b4eac5b398401f89170fb24f0c76b96130bf10af6b168edb1cc2062c01f89170fba1eccb1487012c660474b18837906f60ddc6608c95068a0af475b82d91d5d58ceb168edb1cc2062c01f89170fb6205c3ee87b32c5258f476696352c660452b1ec18b2c5a3b6cb1d8eb90b22398401f89170fb6205c3ee87a706f20df43688685100e15bc00b82871bca58ccb0a8eacac77164424284791d9a3b2436896398cae1a12b1bc59103f21d540fe875102a258d476686d10d0a195c76484791d72137c40383f707ea12ec00a87eb285558d60ab84851b46577475c56338b22062c0898eb32c663b342378ec90cae1a143538314ac67062c2c886d10d0a195c76484791d720ecc12d5631ac5a3b6c730818b007e245c3ee87b30faa03acb148377023604746f281a91d6e0b647598eaf02b20b0c766830d0da233fab17c1ab1bc958b6730818b007e245c3ed88c30e0e58b476887831dad58b6730818b007e245c3ee883d0f4e4ea4b158eb88e0f19243838eaeac570fdc1fa8de51d8e3b04aee80951162368ab14c0f301e23b24b068eaeac3f1d6c47a560d86f20dec6c5c1070cc60b52383c37906f6190c32382d5020e3b220c5cde51c525834b1483631dae584c73082dd1db6163416b8eaf1d660cfc6c5836d00765254b0f87d50fba1f6c3ec87070e0603ac3d38817278617d49ed825b0c4658ac022818aac571a9c35b8ecd02e6138a0c5c649062a0c4c0a882ef025e22b4076881b058a53ac0c556299c523b5c730960d05ba3b6c2c696292c3e3792b14c2dd1db60de41bb87010e160dac0e48ed0ac430eb475c56118092524ab06d6111d5e0de41bd80fb05aa198c76486431cc20b6c76d858d1d663adc3a5874306ee3b5c394870d193658843ed88c30cde19cc18684772c1a2c6ab10ce611db6163411b561fac2652ac73056138bb6584c75645f3a78617cab08ce611dae162411b87d526e63b5c75b8e6106f20df41bb8de5052600ecb088bbf17ce3ab4b109613055e587ab13c2352c4b582c05356238006001413487f1058958867308589292a584c3ee87d90f4e4f0c05683450bf1587e730961da92a1f649e185890be93266687830d1931586e603961986122f8aa3fc31917ed232632480f128fe0b0c40580eb0f66232408d830f0ce151fe1858309023651fc33856178afa4eb2b0ac0930155584e1bc837d0ba6176414380a31d81584618c960f8bb6506ab06d5df1d71582e3d187d8ac130124a735607814e002c03856018fae4da43ec93c30b06))) (q (q (ReplayFast.packedGroup 6 0x379e6fd83cf1bcd595603183c8974b143c5d256518dfa067c19d564f8bb2386e2c38e1a8c9f193c37482c4ac8308bc12e563b8a66146433688f928aa1afab11c355285d4ebe9d78b92aa531dd436e4ed1aa5216f2557ced1155d56de02d8246ab43156422a5591a92a3b5604a85d91da91e9608e87b10f494e769ce9494aa771f7ca4a55058d66134aa6fc1a929534e7448b436986d20a4a9dfc28d05260d44143537d812a029a9b6c4e320221dd43ab5367832a1422808c4e30d2e136a1ecc09507b1402e2cd805107790f662ec83d89ffb054426d4fc3823619c422981511f853f764378fc98f6a046a7e1c4970d4e137a7d5d09529293e9634187289f171a8cac84f87812a17649b383d89ee700ec01a9020866b09c40cd83348aa303d416287e3122d09a67b98551046e1f549b980eb04d13dce160962310121f6c11a42bf89ea50fa134c2c1057e156400782689dc3010cad04e798b1a192448b82c30fc703ac3ea42459cf21f5448b85510a9a0b0c3f182449cf31f840758e78812f025c7704f3fa952245a791c29717753c0607a8f009e23163c02189169e03194422a4eed9d9a22aa772c7dd107a3ade2c7804307553a9e2ed85f89d4320c446e480d858a20343e84097852e062a029c229012e014c0094e9b8abe15bc34247938f2620fa73fc5a71d5939e61228557058539a63f082469c370eb49e285f49c2b013cadb4de9861a0c3c64a48f38bb623ca6e6c09509ce0f6a6e4c02505a9367645a864d8fbe08da1b6c237057b4f542fa418b8c9a36741b6858303163adc15e89171b921f649e196170bb6176477296291ee537261b6859b057a19346ce8da78b06245c3eb8815a6d24efa325c6270b790af670d818b1d6e3e2c325864d1b3a0db42c182bd0eaa07f43a18639122e1f743eb87a726d220547e483f1084e3eac04a80a7019e110240ac59b1b21192e3268d9d06da160c40a864a9b2318bc2de464b922e1f649e1864a902b19346ce836d0b0658cc6ce823b06d91b8e6e687d48c9b0db46ce8583046e367401d836d0fb24f0c6f48e1a8c9736741b685831ece4eb42ed85d92ca10db66ce82bd06da193401d8e1486db062c1bd837d1b92018412b85991b3a0af48058589044e369c75b8f87072e08dc3ea87d30fb24f0c2fc86e30bea188c31585690ace3c8c6c881f906f20db43a883771e02583416a84bb1fba0094323864b050e404446982d9102a0a2c79f838117fe2f4c09c82fa9ccb056408d464d857a062c1bd837d1b92018412b8d9d201616246d382370fb24f0c2fa862d1f8617e43ee883d0f4e15741d98f61075a3854326962907e63bb47fe851f2c29193615e818b06f60df46e4806104ae15742cc8d9d201616241138da71d6e3e1c1cb82370faa1f4c3ec93c30bf2194470a85f50766188c31586e306da364432688ab104e1f743d393751f4a100404a83db0a1654ec0554dc9857a37248054e3381aa37f6b1289169bbf02541ec4dc9857a38546ce8dc9006a16246d38ddf1f4a02546fe87d50fba1f649ba87a7107a4f0c1ed80ab116217e428b8fc31ffa0fdc1d58f609bfb52546ce4ddf857a367470a85891b9200d4b148eed122e024c3ee87a701aa029a6d3c5db0bb23bb4b148fa49b3b062c6ce837b06fa018412b8da71bbe00f4739855d076536766d38d9d0062377a6f4d6170bb617646f44843880e2014421936c9bd337a4b148dfc9bb3166c2de4da7857a1d543a1837d06ee3a6c6ef8ea10afa376473285db051a18e43148bcb180a17d41558da7117d376615e8e9b0c520af474d818b1d6e39e4b148e7f0bb215f42cd8dd89c470184b224dd98b7a537c2fa4dd38f3e37369ba83d89b4f1e9cb1b4d978f4e5852630c2af0562318215ec18b06f60df42d4825904ae005402682bd1b2e36747368e232a0a055403b879d107e524c73993a91cd1365e15e818b06f60df42d48257002a09646cb8dd30b1e163411a8da71c66549472e4da783160af41bd837d1ba6369c2c482591b2e16a412b804d0fba37343cd963a9b4f09646d38f110f0e57126e9c18b04b20af46cb8dd3122d365e01f95051b2d374e75382bd03160dec1be85a904ae005412c87dd107a37646cb8dd3007e0eaca928daa9c73195ca164dd983160af43ee879b1e22541475b8e3901aa3762788d5051d6e3c42753c2bd1d4e541448b82bd1d4e1f7441e88d90f36062ca828eb71e224df475382bd03160dec1be85a904ae0134b208e329d4f0af40c5837b06fa16a412b801504b2365c01f89170fba20f49d494931b550af60c58259057a3a9c2c6937d2c9e59546d5564f9d4e00d49be82bd0b1a062c1bd837d0b52095c02689170fba1e6c41e807511b203546f8537d86f6062c1be85a904ae0054a494ea7857a062c1bd837d0b52095c026801504b23674a498e730b163a9c1d5883f0f3a593c03a42bd86f6062c1be85a904ae0054a4982bc9edb0c245244f3186122eea15ed37d03163c347b682db1dea0b74798838105260de41bb82bd17ce0c64770537da6fa163c0c582592cab3a9cb1a537d86f6062c1be82591d4e16a412b804d1b3a593c03a879d107e23642c38ea09d4f010c01b8d9c9d2b324c1868cec9d131b442e84e6984b23adc73c8d9d1c463a9c01b81550b22590c3cc87b11cd2046c245848508f23a547478e890da2583432b937c9cd3) (ReplayFast.packedGroup 6 0x3f1c07180d7155d02de6e5811702a2221c05b90012cce045c7f88d4d02ae139c9a740b780a602da443c8871b9638643db81ff03da3f1c07180d70ea61d04551842b0c6e2a92445c53d0a761184a1b80210ad24fc2443c0531eca221c80a87490e8214fc1fb900f20021c9c3858d20910f372c70c81ff03da14fc7e380e301ae2a2a3dbd015022e054429e88871cae121c3db4887a02a045c0a8853d2cba3f8423687b789b63fc2029d0152ce6014c0218e9e8c9f08443b28547034f51543614053a02a045c0a880530d4e50f4b388ff080a74054029864727cd014e0d390150b160eb441d88c3106a03ac41f81171b1e14f4298853b1fc20e8c9f78f03175a19243da858b072a225c07886730ce208140c4864f058a0b0c28b84f1068a04d4443888b1022208c3e5959900a653aa0d3d0150b160eb441d88c3107e1ed441a80eb072a045c6c7853d0a762cd47f083a327de3c0c116864918fa4004b2e8e57112e03c43388205034e0b0c3db851d0ce51ede29e85310a7614fc6ba8d570272569c05a88790f6d353608b87410a7a1d3c29d8ff10daa353476b8d769a9b14f429d8d6498fb405441d88c3107e1ed42c58c7d0e0235326b2c4c91e59353629e853b07464fbc781965d0a5e395c0d1889698fb405429e853b07464fbc7818baf8c9219ca59ad0150b160eb441a88690c8e045c22881510e821d3c63e86d72879045e08b8fa9201e17646a68f65166a40046b28fe109ce11c49cb8baf202a191c22a800f000a0f6c9e3c84d075d2ebe6b28fe1166a400408b8fa909ce35347b28471201e4e5c7808f03175e0b6c72b53978bb221ac436885110760f6c00183ae975f35347b28b35200235947f08471201e01040798bae9acb2cd4800900f1a9a3d9429e853b07464fbc781965d1cae010424580f1175f2ebc1d74b35a01e045c7d48d4d1eca176459a853b1c32025401e8d650a5e068c9e396691cae59747f08445272e0f6a9e3c53b1aca14bc0d18d4d1eca386401e81171f52025480783af107e1ea40554d659a9a3d9470c803d022e3ea480785870bb21c046b28725202a59cc9e383aeace7123c23b934face6395a6b2c7011a9a3d9401e81171f52025480785870bb22cd43a487410e52596c2fc8fe1116e22fc9ba883d07b611141d74d4dacee0fdc3a987410c6e3f1ca698fe1166a353422281171f5207fc0f6853f1aca353c6b58407085e3e249a78aa29acb1d4c3a086371f8e534c7f08b351a9a111408b8fa903fe07b46b28407085610b47c48aa5269f3d040714d658a7e34526a6d67729a63f849a790150e821d3c6a6846d1a023fc26a6c3f70a7e14ec6a68d630ea61d047e386371ac959dea698fe1269e405480781171f521d243a0853b20021c9cb354d698e1635a2b35c4e70e1634f2a69c53d0a761184a1b938780321584403534f8b2a4d3c1d9960928813d0629e853f2ca935962158d649ddf579472b4d018dae518263ec53b1ac61d043a78ff10daa13146b34badacba395a08bc53d0a76045c7f0853f175a0fbc0128460975b045c7f0856f286d045e08b8e188a4f14ec5d68d690a2235ba148cd011ae20ab463e41179f923bbc9a781171cae403c2ed8e9f0b1200ec29382911e82534c38083f5270e3d92a69cf410a7659ba7a0cf41201e1d243a081ed03ea400439581d10e2206bc5ae4527a69e045c72b81290076403c2c48fc91dde149c843c7a70fba245a7e4c53b0a7e1ebe05185eb07dd149e01d81171cae403cb1b85271eca1ebc6e580d707e23f1a3d7d34f166a05cc7e44527873614ec293847108ee59dc800452780761624a699410822f403c01c80f3021659ac8438f652cf2405423d81170f5e223c1fa90150ea61d040f681f50a7e40040e6870b0a4e0fc47e3967b8c6e4ebab3cc10b03fe07b40fa95e31b960fd41f89001039a3f1c071847501ae28f2843c03901e60e6c23c9087282159ae29d81a3035606a48008f412cd659de80a96758e4a14bab35c1ab200200e4079847b2cd53f267e48ff0acd70fd47b28baf27514d3e9a78ff12ccf14f426d534facd6599c3a784bd0e821b749a7566b897a1d043a7966b0daa395c9a79673acba3f82b38c6b71e4902de1fb8f64816b02d405b877caccb235c361534f966a14f429d84dd1fe24d3cb32566ba02a2cd43a0874f1fe21b542439665966613145974fc989323f22565c53b1595598e29e853b2cad3f267c4853d0a7614fc1e383c90ace007c1f74b2d86060c1416582530af12b2e5968b2f0a222b2a5d7cfc9107d2cd63a987410a7a14ecb36966520022cd45d78d752cd659747f084e708e23ea47b283f12cc559ae72b9441091a122c80a95e31ec92ebe29e90010a1a14ec28d8baf03da07d40e6965d024e3f8423884731eca539c80a4b358a7a14ec59a850d166d5996b36853d2cca3d94b348e572cba3f842358ff109b659947b2966d2cd2395cb2e8fe108d63fc4b38966b02e607fc0f6853f01c21102b38c7530e82598ab37c1290a5d59963a9874107ee598e7e386372cc65992b36c53d1a45421e843811690fb21f441b566b8ea61d0431c5669891e11e480a9667acb63f823c2c7a30f09599629e8d30acc714f429f96630a7a34cab31c42b1a2d5986ada807aab271a9c29e84d12b25597e14b8246acbb14f429d9658acb7195ca1b565981fa1182b2bc3a327dd)) (q (ReplayFast.packedGroup 6 0xe5424488f3278a5042008cea50013014c3db87d92786160c0038fc9001238b40088e5a80133f2414687530e8218e402987b70fb24f0c3ee883d0f4e00ec2c180090b764014779963701b203547e68dd107e231f40098ff708fa0eb22ddc53b0c524eb42fb8c3f1872176c2878eea80273dac77180118bb64eb2004c7530e8218e4029965d07ea1edc3ee883d0076160c1f983ab00123d5a003c0530022004c003858300761edc3ee87a7107a16ec7d78095014e03647e683f707563daa2ddc0530b0600ec3db87d726d218a43548d610c963ecc2dd86b31aed1aa62ec8095102916e61d6883f08971f7c3db40078022004c00385b8801307fc0f68f5301ce18bc35440079d4a597401880530ea61d0431c80091d1a001c1decda12bda3592004c031007a597475280091f323d5c6df8f4107ee3dfc4218fb6801307fc0f68007077a0fdc07388b91f79001e2be803d0012000c003853d1e9a354c2ec8629275a22dc9ba87d307b6112c2238d5e877b15f401880010a7a3a0c6d085d90c523d049d68e7d0b3612641de8d789173189c354c0d90a7a14ec35448af998a0abc62947cf8d6a301a2dcc5b91d490b0607582c08b73004c00880530ea61d0431c85b92cba3a0c45786290f9d22be2ec857d0a7e4eb445f87a726fa033c06c84411f6d1f3e29e853b1d5612741498c291862111461c45b98022004c74180530afa59743e788af2cba0fdc2dc48af8bb202541cc87530e8218e4029857d0a7a0eac7ab8d530c8e18a49d688b726ea1f4c1ed89fd088a28223e7c5d9012a14ec41f88390f521f3a445c57d1fa2113443dd3d3080e22dc9ba83d88bbb126478945b980a615f43a987411d0e18dc9e985dd0b7222dc9ba83d9080e3d0473e48158a761f743ec87a70f9f4f0c05585f90d63068c380852e8c97014cb2e8f990fba20f43258db7008a1ac4a738f4c8d630e6ca08846b18fa3e7a325c7d726d21f7441e8d610afa192c7ca83f711b23d32354caa51566111455645dd812a15f49e99511116116e62be853d1b6e36fc6dd80950bb2189c9e988b7117e4dd43d383d907b64df42168d6b088a35e2274c53d0a7e01440278f8f079e3b6224ec1c90a7659d2227c2ed1d790f4e2ce859b01c7398c1e78e7c80270044720801301c638dc01e80530b020eac41c93c31cb617649d640e387ee038a1dec8b7117221049b483bf098a16e2071c0530ea61d0429f8e45080e396c31b86271a39004e720801100a638f400980e31c6e396c29f853d079e38ac7a08d9b009e00c44458e49045202541cc8d190afa17641de88af0c960fdc72243bd8efa113c3e940e380223904009853f0a7a38f41e78e2b04520e640298d190b0200f41d5883d1cb617643e78643286e392422380531a3200f42c083ad102a20da009c0531c7a02547a08d9b0062004c71b8581075620d49ba8a9107b5004e1fb80e28023014c0f681f5155e004c7298e41039a00445d58e5f1ca638dc0f681f5039a12f41de8e5f1ca638dc244853b1a490ef668c84890afe00f41d6883b118620d442083991b1214f4298853b09ce13a472483a327de38bc11686492bc21aa435887d30bba0f4c455887b1746127424f805907792e8e29e853f1aaa14445d14d198a7a14fc2ce859b1c560f3c71e4bab9cbe394c71b848900a61d043a7853b1c9e1b5435985998b32359a008ce5f0022014a2cccd6d0a222eaa008c57f29a6392432384730b3238f42cd80108b3314f429f83c70b3200460088a918bb2396a071c1ff03da14ec7228a911c7a3d040718d9a952314ec29f84071a311f4600c880680272abc0098d8f0fa23594b2e87410e9e14ec36a8a911a76139c2348d669a771d243a0853b1fce11fc6b38d6d0a1e1c9c6b94a918a763f5c2738d3a8fa3004c5578d8f2cba372c3e840e381c6035c54847d18a7a14ec6b48ffb1fce11a43e84d6980a61d243a0853b0d663f5c23984e70e4e35a47fb4dcb8d4e51826c7c0531f66372c6c786b51e29372e3a0874f0dad363e7d9965d1f3211cc6954d779aca3e7a6b0c53d0a7e16742cd8ec5079e3dda42ad54302bd004627383991b9a214c42a886d0f9e004422a4d538a7a14fc2ce859b1a973af41e78f46940314f429f8ecf079e3e023e8c4e71ac613146ad444d8a7a14fc76e83cf1f21004e557801300763a62009d0092cba3f6c32380531aa615fc7d1809507321d0429e874f0a7640142ec8d650daa3fb423686b31ac2359c500844d09321f446a580129acb1d043a78d009aa714f429f859d0b36353676983cf1f092abe0298aaf2c1210026a5cf85009a14f429f83c898fb14f40b984da955f596c7298e41155e39225d6c59507662cd6a209666955f396c2be85d91b9a4dd445b93ac8f6f160c9d841179a6210ac69940b7ab2614f46b084c71ad9014e02980b71eca165477780b71eca014c08b95e31b96055479240b79d923a7a029c1170e821d3c5578ff10daa506480a80531eca1edc05b8aaf1fe21d3c3a086d51a9a2cd47d487490a7a0fd41f890011f8e403c39385410e1635f259acf411f122cd480081170a7a14fc1fb8fc7080e354c2648d4a966b045c2738fe12cba395c0ac8f24955f045c545c1512ccd225e2738b98816f045c0a89667016d221e3858aa8816f02dc7d480531eca1d043a78ff10daa0fc46e58e19022e05440ff853d03da) (q (ReplayFast.packedGroup 6 0x3fb40d5853b0c960fc444b8f9e8c9716d43258fbc972f1d4c3a0853f0b6a0fd41fb8f9f1fee18dc5d58fbc911723ccb2d844d0ea61d0429f85b511162e5c7048fdb000e0fd41fb810f1f323f9431b8fb71757101c3138d50972f23cc2ca95e50b6a113424c853d0022043c691488b889a23cc2da888b08d21264285853d03da07d463e8b97039a042c0038bab1aba139c2a08e0107e2381263ec4990a7a14ec69785111a61222eb2d85b51c12001c44581591e35222e2da965b1c12001c08781ab0072047c3d887db11152eae29e853b093211a46ad48f391e616e42da80070e9e16d43a086dd1c1e2eac35d8dec975714f469a8d41097e34aa479c8f30b02043c02083ad107e1f7c5d58c7d2cc63474079823b1d1934760878581289931f65d588f3021e1604a2680ed18fa03cc0788efa98fb14f429d865708cd2eae479810f0b72160402083ad107e1f7c5d589171d252eae087853d1747348c2638d2693fb05640ab8da891e723cc2dc853d0a7627f47ab865708ce39dc076810f0b0600fcafd8f5b02b23c3a4fec8f3089a16e47ad8499021e59b2479c5b91eb611342da80112cba3d5c24c8f5b0e8214f43a785b50dba3c3c35d8d348b7316e44fe88f31ed52a9601f94a891e716e44fe8e770b0623cc087803f2cb63d5c079853d1ffa57ea479c3bd0b6a004463e88f31b5d27f62ca85b513fa2806af2801093fb042c5d645b98b7227f42c085b51402001c5d18de3154a010cb154a018b02043c02080f3075a20fc3da87df122e28025d1c5b51a3916e62dc85b517562a9468e89fd0b02043c02080f3075a20fc3da87df122e2e8a68ecc7d00212eae2c085b5006e2eac003962b1bc52eae01b844d0b02043cb29963c954b16042da8d951b42001c01c8aa49747047429d81a32cea378c0d58e989403378c5008e708b7316042da8e6f008637b4003810f0b712a9608794d4940306a408e49fd8b02596c2da8e09000e00e408783ad107e1f7c445c7b71d1921d643a88d490f7139cad08dcc8c971d4c3a0853f2cf62e6a087c64b007e160cb1a888b2cb6192c01f8583021e14f47ab846f1eb6245c43d87d726d2160c1de85be9117043c085853d0a76222c7b8847b1eae0e8c9f782e49117192c2c1844d0a7a123c2428ffb2bf221ee35384d88c97043c3258e77091e3aaa325c64b2cb63a32325c10f08f239da087c10f0ac21654a1b864b1d5611ec746464b889a043c2b094370b2a2a941fa83f70c9611ec43d410f8766043a43dcfb31c42222c80c464b8b0638247cc8fb710f63f92087c44d0a7a14ec32589fd0216043c6df847b08de375c5d68dc2821f042c9a583f5021e3a3423d846f1d562eb4749410f80a20e5c2c1810f2b6a590a087c583044e0ef40a88157021e245c3ea87d70efa4da42df86a7287a3e7c04a8e0e8c972804325810b175a2a96552900908f63f6a552c48d08ea3f9a500c53d0a7627f63e884609173402c40ac8490fb9192e325965b102a40242438fec902b12342408ffa8c97192c3e9c48108ea3f5a325cfdb08de3fb2226c44d01c714f429f80e2889b2eac3e98583102a22e4325844d13fa191c01a8ba308f6245cafd87db02a2055c4618a010ce21a9ca1e48f3806a369a45ac8b50fbe08ea325c9fd102a22e4085864b154a11e45008bad1a31192e5d587d3174637943254815902a596c22648158a7a14ec1d193ef102a23cc68e848f08c250dc9c38d189a3b2eac3e996050fb6230c75c8a01006a19242c1853d0ce23b04353815109c123ce2da88f29a3314f429f8d4a93fb16d44fe4d01879230e600a8806974703cc0788ba31172198c40a4a09a7362822552c48708de2a925d5cf411cfa2eac7bd85b51872033c1e987b70fba1e9c003803911ee4df47c283f31eed30e67a08bab1ef614fc22087530e8230c62da863897573d0473e862f077a160ca818236974714f429d80ed01e6119c45c4ab381e611bc7324aaf88f619c2556c2a704ad205629e853f10292a96226965b11712a46af38916941300fc08d43bd8b3616742da83bd13fb001c1e948f3acba004240acef9079e3ac21dec1fb03da0ef4085817b0b361674500864b02b21d3c2da87410dba1aec59343bd8a7a0ef440a810b2882136a45cc53d0a7e3b2c1e78f7e902b22e440a85b505b6004245cc5b51ac9210e29e810b288213821ded667102a598c2cd8f411efe31f468c8843077a03cc2a685b502a2046c3d8883b11721d043a795e31a01210e2cd859d08f211ec6a995e30899205640a8d1910860ef601f83bc90872054421966691730eb46a948439a321d3c2cd87410b6a0544a208f411df20ef476094610dae596caf18f7f08f2354a40ac5b52cce05cc13147d38a7a14fc6d983cf1b491c1e29e853f078d192e29e853f1e260f3c75a43d38a7a14fc6f343bd8a7a14fc1e940138b063642008c0071bb9002672496571c5d001e0048e27002200240038fc900a61d4c3a08e670c963a640098e772cba0ef4749943b07e218dc74386270a8235aa1dec0531f92399c3258e99002639dc2ed857d07e23a1c38388bf0f4e4fdc1de40138bb6024c2be8395007a004c755965d1d1a11c4a088835107e20e443487a927860b6c05585f91cd6145c78046a98a2e14746b1464b9f92399c2ed857d07ea39dc01e83ab10724f0c1f987071d0d16ee3e488d28027) (ReplayFast.packedGroup 6 0x1fcc19f90470e5e056c46a825b2247305c5fc82ad06164d3c5e048d5a35a48143158593233a16448d7857b04b6411460b91230c36093446a942b0906467c6b380512c7d448e31691a30abe15ec2ae861d118a104c0679191233d235611f85b5269e1a2c36188d517f1056e3979047067e056c3c5cc17061e2fe20adc5930b2246b48ce862d2346056c12c878b230a467c2d0805b272e0a548918247047a1fa44248c1709924e629cbc55f0aba187421e88c4a24712f403791ad0c5646bc14a861b048e1fa43f2883d0ffe448c06782b3041e0e1c41693a92965448e8d6862d0882468a0add1ad0c5616d412d9045047e4e5c891823d02b6305c5fc93e1ab32575c1c351238c5612f447a9122a72f096c31691a30abe15749cb934f1ec94e5e462934f84962f52891c4bd180e083c9a7472fa356098c823872f05ba448c902cd6715b60224527512382a21f3c314912302b2138c8fb50ad98560c3c5fe47cf82a244940ac84e323f11cbe8d582630b2e4f843e790ad0e5e18a490286b723ed1f3e8d5825d0f9e18a490291f70d6e301c1568309179a092c5f147cf8b2e46ac12e939704961f3a9f0c5972356097413193ad215a1cbc316862923ce4f84462808909c54f8630d824b0882022456c93d386162b52397c72f0d6a481a856d0ad01122ba29d6c15109c51f3e39792070f9e1ad49cec2ad17994e5e39792070f9e1ad4b0c51aba35a18a48d550478e7e1d3434085cd0dad2376019904691ab235446e880f10620be40ec8386a70f1fa44249398a69f18b460391b3188146f610791bc9e273c4c52751fda922152a8dfcad90562287a8dec4d1236546ee0fb80e0a37351e49f08888a3671db4a7f8888a3632fe41568bc0a32301447fd50b98d6a4d0a856cc071fc30ac452c4fcd8dd650e2789c2af17813bee52c8c49855e2f32523d0fd01aa420a462c8c5055e0ab452648c5977e0ac452347f38e7e3f34462838b0e8e1fcc6028c49070246ac2c887291df646ba624c73f0e8e46ec2c88729237e311c2e68c450cda30a23f9c73f07161d1c62487f30b221ca47898c189f8f069c2a54fa5829a092c1824f138b221c347e391ae8fe7312439f838b0e8e46ac1c087f31f4a30223f9d1ab070218b48f3873f0716157c2bd855d0e2247f41fb91c7217209743f98295055e187421e8a4c8fe72efc14f91911c323c4c3f94c498e7e0e2c3a3874d2376466c2c887291fc230242e682ad18922f3c185830f17ca2bac7fec24b296d3f862c991b10b2246fc39f838b0b9a3f8438591b90c5a46d41588ffd215a00f42af855d07e610f48d9861d26fa02fc3d494c7107e391424184e3236d40563d3937c8f471e8c3f2500f8d161b0a056c68b2cc902a63948c18800702b400180a89ff700dc7fd500180c650aa7feca590cda294a60fc42d183d3fee03a93ed11b13fc6a2a854a9fdb02fc7804fe5811a029a462cfcd0e8e1cfc8de88c50e520e2c90191ad070217349038c091fc3301c3368bfc918b1644901489f817e0a8a318c89f118a18c27e6cf251f993f5e52b8bcb85562f2a7e6c73f071646f48d68fc787022fe23e7d1ad0b6a1cfc3a692070dae1f3a7d7c29f0c393eae00f808a9f5307940f880e09f33086c0e54f958c5e30527c4c5552c2d3e0603183ca9ee700f4768ced107553d9621e861c9e5b104c6cd4f258c5230523c9c79307551e2e209878a9e2720f47624f03823a003c0554f0184360382779cc4717e63bcc1a1948318093bee3868c469df31d1c39f8fa49de72d64ad58c469ddf1604a95436d8b120db22a8c6510aa13b6601d939c9daf00ec7d54ecfaba254fa766d41d2b853b2e108941e910b14344424ec5807a0eaa760c03b29bd372e3ad8dca881710b42054eb9841656a275ac75f2ab121de26288769d63120c7024933841624ca59dd45f167516e626285b89d4b00fc48b4e9f8b025232743c03d07593a0e1ae96309ce30dd47664d8f89a2561247cc53311f123c63b288f0829305246c74e6780863dca732c3452b61398e10594f09cb714a4a574e578a56538a13cc6fb04f139161ca9410900708ac40148a3844e228a444c76d11110e363b9838c9c5f07940f880e69c5b160446c4e198126176c1334e058b160eb2700d4db04fd379e351955c9bcb168c2d287569baf089c3be87d50469373628e94589b97132cb1d42f78d160bda355c6ab0e29370e0ca85049b7f1d343a3866528b936ce03583c89b4f07bc0f381cc9b4b00840a395ce9b3716ac1e54d9180ce08026c7c2510609362651384cd151935ee6a18d2d099a2ca26b9cd731aef036c06c902a9ae741fc06a90f69ad3086c05e82009acf0ac45fc4d658a7e030410049338a22151a498c931126615e26b1c2090426083c50e4d618d4e5652445c4c5111521ae447886a968314cc29b8d7a96772cec5a08b3b098635ea6afc35f2805356e30985789aab1d1c3f54d53816610bc2ff840c9aa319643424d4b8e7e1d1c3934d3b8eee5002697c0c11a4b088c0734d1d984e19b46204c7d88de121c2428f712cb63d5a473c43f0c79221625f88e7110a15125d5c20b03692e5e10581b691e70824a7b40b5816602d43cf80a6912f0c2c1848b4091171d94ac6464b8c920b0a2dcc76504225474ad3444d889a07b40fa85b50b7223ccb2d888b1c1e3f5c003810b021e2e5c0e685b5000e))))) (q (q (q (ReplayFast.packedGroup 6 0x5192ad8c4290a8556ae04d8282ab5310fc31d55a18a1207bc25d55958e2a52f6a5e81b4ab271ba4190551faa3e57228dec30f2379519604c85cb0c76519421f8098ab1f1ff43eb5465a8ca293aac2c2111b9619b439a8eb4ab072efc18791bd067e0d0c1a38bbd1692064c19c82bb058e4ad45dd546581321844a328bc105562fe25e1cbfb05562f0aabecbcf05563022aaecad305562b62aaccc0305562f229c6d38d0d7d550e1938280a8cb02642e586110aba1cfc3a6838b27c6098c12e81e700c2095c18182d928c954fe26895238eca152aa32d4190b2d15166158bf50a36061ca328544aa3b0b1c9dc5509829a0c1aa81c35b2a1153fe39f9400a9fb31041868bdea9bb5374ac45467a8ce1522528c431085629429f4d3e90a8d53de1a694f185aa0b92a75ca55055e2f223dfc1350ec65624ac7862f0f7e236c80754e18ebe14642a354df8e9a1cfc36b4cb7861e0c2465b4d6584363592a65c51d068e46e2a4fc24b04b952160e98b50a837304c9a4c42b2362186c60552fd826a538295ac13505ed1e063bf8780a51b141c2808199285948de3b69485111148c63b290d2a44f1a24250522590522222869c21121a548663b4854aa24704d40b05113867a2f9a869d59909a253f2758c8c514ae2f2e5e58c0491eb46c460a48a995b22b4c1568ae68c634de40a745df89a233b2209c68b061a1b0a18dc7690c62152a0b1c0352cc1026604c8c1482b7527c0b140e98206080204cd0470e7e0264ac080e90112033c0ad85fd0826097411f912315b62fe460b820f06de0ab43b58bc111ea0a7c125862917aa537c79490d5244e1a2c40788110f6e20a445487d5070e177c18d9373283523d62af857b256a434c9d8803b0faa1f749b987a71c324df4912928d053e548a209c73f01325604074808900de1d342da825915b62fe460b878b041e0ab43b593491782303c30d88d518162f54609842b2b1103a660a80e90132033c0ad857b0aba1cfcac0826304b616d42c885930b9a08fc2098bf92246305c156876b1782092c5ea88f51d7e417247ac035122e1f743cd883d00ea01ec02888f524e63ac494250f18aca158cabe5059855a2f22074c09902b61cfc074958104c6096c2c985cd20b1439e5df830f15a541662bd91231d7e49d2074cc130856302c30d80c1178203a41569058a1cb16841e050c1833e065c232505984462fe2733c0352c0a01443c74dcd808600ec873409982b6026460a48d5829a0c12208c5d906d9026639f87cf280202646e688d5088215ec04c85931cce245c3ec87ff0fba20f43ea84110f9e23549b9862b0c5a0dfc2af855d0c3a0a5415990c11c320354a6a9058a18317342c985b50e7e50042bd90dd04b608fc12594ea8823026439f87cf280210446e6c2591f56235439f93e303d20e2c2af855d0c3a1b8e1a694da8823373420886e301b2293a371ca47149d104681794f101b6293a04cc73f0f9e50042af857b04c63eac8898629013200ec9d887d50fba4dcc3f093750f4e1b8c22084050c3610441ec8283218248c2371c6290c5a3eac2af86e30c360a0c91b90c18126386415780a68dc7157c2ae861d1f020a5497e8e19246e0a7ca599218813318a4316873f28023eac2af857b21f61104202861b08220a0c87890c1013253fc2ec86e321c9444ea659113149e3c4c06c861b08824caaa65d4f70f6e1f7441e803b0e7e1f3ca0082631e26186ca7f84410af60eaca6554ff808e022c030825ca9ef18bca78cdcd21f953ae1d68adb182e59345ea50e5922e4ec402190e49cd339a43ea54e38042022aa6fcadb2b322f52a6ac29f04b5532e96c862f25dd17ce2f987d8a9671684adb54af8f9e3052791cf231df54eae104834711c1076601d90872c6d075e01d9087000506ee9d583da837306e40eb81ba82cf181c731416382ce07640b154a9830e51a2a46c1dd0369517e24794d8a8b30f2c06382a2a70f168402d9387048d51066758ca306122c92a1ec19726ad50ee19382e4a5374d5494d8629253150de09782e4a83f083ca655419808e022aa08c5290e4d500e6a28b251a7e13446a38ceb1a7e2e7428e91b8a7e32c949f6d3ed1a8947de8fb862923f14f863b3820f27c14fbe1c38ea10d854fb626884cf1ad54fae3458dcaa72f01ac25583cca69f363cac14d6d8c524b626b0cd611ad9481698f8629264146ce345813527d5464e85880d52099462e3b2821109a2152a0adc15b18293c8e26884c9185d3bee5748c41098e30ca3f7c7ef048d1cbe77d862d0e5d3bee901862f23d11fce10b91b28827104c03683ca8f9f359c527472f8c52479a0adc7f3067e157c39f874d02b60d341ae835b27c656040f381e90442411c3e7872f00de09641828f230c5a462c7d594db1df6464c18691ab943e0abc569519397760abc5244fab802e3eaa8c5d1a3230a110430d8efb0502463414b8ad3179256245dd4f23a35a462c8d5861b05023c8c8c9829715a546aeae9844123d13c8e77d8281061a3c8c8c9472f8e5e18b48d58adb0c5a3734826815d09c6478a8d5d1a31b9b110446ac61b1e251cbe60c8a4f17d22d443978c128f9f411c131825d235601843e7862d0c52479c030855d0e9a022c22080470c36165c12b82d906051f3e19f87cf143e2b5c5758abf0e5e2b923e7c08b008a1f3a397c6e91b99056e3f9815b240a) (ReplayFast.packedGroup 6 0x30a418794cb2b0a372c5ac833f1de61a2ca6d8be093032f945ae495992b62564a2e488b8e7e56040b346e383ee039a362c981130615e22dcc43f0b6a18ea2a2c43f01c9059e0b38a4e89db0844a9f94550a891036374888905c71a24aea41678152059c4b78a4b2ab208446ad80990bfa2f2c3078bc3016610b4a9f889d1132235c42c840d05c6240c362854505562f4a171c0a9149655641088d5b1796183c5e1842d2a7e22643b285fd09a2102c1e880b30a6602643a3874d291a0b8c1878bbf12c20dd4a2e9553026207bc0a6879117fe16e422184ed0dc50b8e3a6948d0152292caac82111ab62f2c3078bc3085a54fc44e881109a21d9404c874709d60aac3f989572b062f3c19f945d2aa60b2c33d813105c6042c8fe44eb8e9a5234108953f113a235c3a3896128ba554c165814d17fe16e4445844309d5292eaae8a1e92df573c603491d8cf61ca2362c2112a7e2274268876512ae25545dd945d21a61b149c3491b97fa58645e9454589a21d94a93433b8c161d1c19c833b04660b3c141802728b9059e39f940b113e356c39f93e30716080c19f8167188a29645748c2b18822d6c3078113184210b41a6854482cf1cfc1c5833f27c6080c0b38ae5184e2d5c089834d06ba2fc462181870dd21d6c68e86078a3e56520b3c73f07160cfc44f8d5b0eca059c48d891d15be2afca29834d06ba2b5c3038aea82cf1cfc1c5833f06fe059c5a98e83069a2d745a6866d29b9059e3b2873f07160cfc9f181e70406356c3a681670a36044ca2994692692227444d81dd030e0c343de87c502be06e406a8a49149625ae163830282cf0cfc6148a5312d625bc307834d06ba306c5f58c2d085a059ab0dcc292c322f825f2cbe5185a586609a9490abf705f4a1995f982861362af6c7550e8e1d4c39f943504ae0194a63558d8d125762ab5c7470e7e55aaac4c21b018210f407355478422372a77dcbdf17b256145f24bc7978e30061568c009ab73bec39f95811ab553763748eb4a9b7064c1a982c70671523611782330601506ea2a86c0a69308142a3889d11361ef43e2948d02c146c63a3873f06ce1ca28bbd5d90dd20d148a9c8e30e293c8e28f8f229f4b2f9c1568bbc9e4739941a281872ac53c4e2d185d09df702a48d84df7855a2d226b3cbc5055a2ff26adc0a91e25354e30b8d5a98770b3c19c4c3396b20d1c6234c0f8eb619b435f40a98152184460a4bdda2e211ac8a94bdb8eaa1d4c9bc812e97af45e43149176913f305c56d84cf18191f3e0c996228d8b235c36286672b191e661258798815302a460944eb8cce1992054c4eb01521f3c05f94c715b51e6616583008dc7142460044a18e7e1d343cc40a981521334606414b896e12cc0a583ca815313ac25086e30c3202643e7941b015118665fc830917a902a644f82110ed2185430c87470e7e2f5409a91fd02162fe44b487f30af20cfc33c82e3059e2fa41a180a895c70e8c1cf84b28dc702643a6824b06020c1411981f70dc5128625084eb0ed2184430c809917aa4d242e88c1715ab537486949039bee586a250c2110ed213ac30a86190c3602642fe874d04962fe44b4896518161e2c9a48d67182e0dbc8de85792a7e190c44e88d711aa128460746e385960b1ca0e802729b5128648184a089df08cc1d186630af113ae30d95d70dc613ac609873f28021da456d84ef098e303a277cc110a660e44101854b11322f5439f838b0bfa0d741a68c0f18322fa434795d889d7304c371861b2bae304439f94010bfa14cc3b484eb18662ba46108efb17c604dc10883730d1e152c44e889910f2229c24f844309de560452c44ef8a661d1c2fe80b308161e441e884ef0306142461d44eb83aa1da4371861b2bae304439f940109d614cc3a385fd15ba2b5450f8ae106e604e43458215016613142a5840b113a22641e88879114e1e4424f84ef0306110c2848ae289d71da4371861b2bae304439f94011e4608442a5889d11ae0e2c9f181e52b1208442a588a10a661d1c2fe8bd717b629242dc86890816110c1e8850917ba13ac4558371069a2f42608d5470496231a371c61b2bae1cfca0086150c3202643a68fa51aa656b41c8820303ce07a410e838b0dc6304c3b48c108dc70f2c00f824d0dc5304629984b9097612f41d1854b12ca302c56d8bd5149e2d4444c857906e604d405984570f2206246084d53982e186c6a995d7982610ac6054d539826575c3a68fa50e7e500430d8adb2b0213443b182110a96227444c88d710b2354cac4c30d2a4f434cac49527201d354e5248d5317ad575eaeb8c12abcf0d741c555d7892e0a549c387630e9a3e9439f940115b6434c5ea497192ee25ec2bc496d92da25c42bc555385960c0a9ddc30b201d1e6633c86d68d8b1a3c09c87470e9a21e440886c48e0b0b2ca6244a1aa7e227446b889909a214cc34484a12b1a1b0c45387990afe1c149dd5491899a0844089949128a5240e26681370b72563423d91fc913f08c4117889e89430844a9f889d10f21ef42688689026e1284abf8161076e00cc03a4731a6c212e2362c49f2aa6110c15d86648d831b1439886c09203240c4808578ab9f29641558bccaab3556452a55b7abae2f02a32c1950399026604c95b728ca02645fc95cf2baf0aac52755cf8c222f02ae1c66d0e2956de2e595a8ab6b082c51c5465a9fe)) (q (ReplayFast.packedGroup 6 0xab45b24abf9a520ab46354a4b8b5a097a4c1c2ad18e126065b782ad177125fe3aa87470ea61cfc6f28f130abe18724bec5871ff525b63aa87470ea61cfc4b6497b9b06342c1568c8292f30ab4636406780ce0f2a4bbc5e5050525d604f820092db50d412b42f7a6ba0bdc016496b83de0c0a4b0cd8f1a812576012812e92b3086c71781cc830b0c340c244ed89a21d94102811328a613b444e81dd0f7a057c03780e492af134418794ca92374d64ae447f7847e0aec3fb4901899e349a3fbc29b0fee0c7a47cc5331f9a24ca445c51103124e3a3dcd5d911311b8e28e93e91d7106163ad8205099e044c33681848b7310ac58e44ed822651a2206c30d09d9059e3a68149277205346cd84ef097502a62668ada8133026405481670b9e183430584a1067725a44b2857885c74e048074241811203920c7d5b717f1059e6ad8c148153305c60688f902ce1ee44808c0d015202640c7955918060224120888b16ad09063a6860b0c1a25c43828bdf06161a2c3b382090dc6310c2dc8bf106820e1c41688d7277616d4131418f82ce1ee44808c0d01522fe40c7830b07020b8c094824129a224fa171c0a90e9a0b8c382893f011257b412d42f7824605da171c0990e9a0cec4ac821f01120504a4694c502ee5174163810b128252a44af418f8152059c3dc8901181a2fe410b818f0252090417194d1127e1a2c6e5895705ed0b8e0b381290f720cec04495fa84c357e40be4241825208643a681410e0a05dc044833a831f02640548bf9042e1d943a3873f031e103417182610cf609043a3873f1235090612091b884c302a404c833b01120984275c22f04b509864ac876509d6517444e935311ae0982362c5b527750b8e306860b0d8a2d7428d91b9067e0d041718bf6831f02643a68141291a1c1418184eb28ba0b1c4528941031e20c41a0888892af19ec8d8495588ae199249fcbbb0556292248ec215085a152a48dc50b0e4d2406a7f816691f3132c60947b982ce356c054873f188a30fc61494011796295c3dc8b59111704a4a6847b98112087c39f9401180a132c3b2874d28a6146c44e889b11ae1f143dc8be12bda098613093ba8f730504a628177058e042ca388bf28dc708241a388e11d42303a360c5690ade18722dcc35505c50cee306860b01520264480833b0556255219dc60d0c1602a404c890128ba0aac4ab433797fa2f141558a5285ef55f452d42e38c161d1c1678336831f25744af945c830b04d4345938c82cf2b6c60b888b02ce356c0548099030a063c61f8c0317920b8c19d8b5685c7183c60e80b9041e0c3c1b7897712f6517433d860f183a14e444f8c2702260b8c5ef813502c21ee4407879105ee060c0c382bb2c462fc2171c97712f651743a682cb2aa636fc9dc8131088630bc0b093b32b4d063e0b3818505c60cec1b38d5b12fa25fc29695bd0322063c9ab8fa8867710fc296863b0806577407242e3830a222c04c82e312060cec36087650e8e1cfc37185770cf609042dc46e38c1a182c4b68959026a52444a0893f28b91b063b28d5b2c362d6219dc76512362d3a171cd5b015202643a6948d05c60cec3a3873f0b720cfc525891d0c1a182c4b6945d128251dc4af45b9861e13443b28889237220bc28588a109d619ec6a544eb8c1a182c4b6945d28a6250219dc30f0e9a1d946ad8b59185251dca488bf3026225aa171c4d10eca1d1c3a68c0512c22d3ca2e867b059619942218bfd28a622749dc88792b4e2ffa120c33f0e5106164458d5b015202642fe874d05c630fc601897712f6310c3078767061e083ca2e8c1d0a72061419d8bf106860e1c41495d90d161a245ef8c2f029a554a0c2c5390c86300c107830f0ece0dbc6218bc912ea25e42fe8b57068e0e1c416882f1052204446b87f509d62f7c09a868b27c20bdc73895d9114e09040c286e5101a19ac44f86be89d702e43a385fd0e9a0b2caa98301026207bc11f8e710536061c132833d17e10c760f386e285c7222c6ad80a9013217f44c182e3120613ac19d8c19042216e418e8dcb0d162f4c1a18bd08b731d942998efb2b0a1a2c5fe8beb2bb2489219dc19306a60cea275c4d10eca08444c0840d957e372c3458bd329962d2a171cd5b1116260c3b282110a6602643a385fd0e9a16e4a6d82e3061e52344b08c0917fa2f9ca2e8519059623e49dc88992b1a2ffa171c0a91ab6222c4c1860b0e8e16e4a6d82810c1a134404c85fd0e9a0524171840d0d8a0b2c9dc84dd244651fc921440d8c1e1344108831d0cda14646e588f90d12227446b86c10b6a18ec21484eb09c6366c1a18de717d90c765fe834317d50b8e26887650a662bac16593b909ba3c749119243081a30245fb8c3511120c74171440d8eca14ccac28bfd17d6103461145b99ab6222c4c1860f09a21d941088533015202643a385fd0e9a16e4187948d177e25845fe8bfb169e0dd4a2e80b928a60b2caa98899060204c40f787f5047e1e4414d818704ca444a2dccd5b1116260c268821102ce02a404c8b4d067e292c2dc8c0916ba2fdca3b8c2c8b732afc336851911f2227446b85b90d812d36306860b09a21d1c3a68aeb0596554c9dc81ef03ce1374937836b067a55bc21487f309d52bae4b695850d892afe5fe94cb16a5292e3058747058e0cde19d833703360a0a4c1c4d104221d1c39f8c05188e) (q (ReplayFast.packedGroup 6 0x15e248ec0b1277a13b644c87f509d9069e30785b502ce069a407c37509a21d94299880f16f62dcc5c286e90d1650e448e480f89a21d949de889d1132235c4c4880f201e32fc2da842d15a926264d589a929e632224c3cb63130e2624a2a8c528ff714cc30785fd0e9a33d46648b9118ce02cc216891d06e2061c76588991a0e1fd43c881350ff6235411f84ec9347134418782ab139a532c5b08b670686268a4e6cb7118be31e41a089a3885a46f24c1cd0d055632123fdcc9b05563142099c5df1786183c1c185fd0e9a52940998a851456298455d8a4114f22a6c6b1830f146e4fb40c386e90a7202e44c188e0826752942ef80991786183c1c187b9144e1d9430f84d11532500c4d18a3914ba0ae45408a75277a14741ba87fb0172061c3748899271e03aca2b8819101e04cc3258e649347134418791bd237210a428583ff2c420a322efcbc30c3e0e0c55c87b91d722bd45c78c830ebe1474a5289a10bbe151a4d0c9cd0556268c4d094f318b927364e689cf29e6331aa52d469013151fea9e8898a8d30d441495455a9e64ef2a29c51f29494ef63ad84d1277950f60858160a80728dc51c834514e9203e40788192b320a5ca74491b923653a29f7caf705562c6a9f6cd0f150a2a6c55d8a6f14f2083c29c868b0686576441492249a1f1d9c6874c97816602c463a4b19992e0aac6274ab996322ae263fc50718fd28de1a18347146d4fa6317862d268d4eee107820514712f0e04c8a5f0e7e3f345e14a5f8e7e02647e68a5ea7674a64359929ca71b4a5499186b5263d4e1e10b854aa703232c3894ad58eca2b52074c0e90059490e214863a971f2e3c1558b6e9907321c1558d128bbf320c2ef4fc78eca1a242628fc6a1cb041c23241a799d2338c67387650d12069c48e507f80ce12ea7e6c35907153b1e09494329d730e0c54b4d0b86a253c2381c8a70e061af2684cb8d055e2d8a4b5c2c712d60ce2538c68b06163f32534c05b21c9059e2d185cb0c16183c0b34a2f945e3b1c187830d14d128be5438a2f061229c2640c9910556272255bc2ab161d297e1c18a5e92c3258464082b11d7125864b08ab695e72c541558af299070aac6384b1999060aac6854af596320aac57a4c6194be2f0e6308bc2990334241558c8094bf2a5453f82ad14bd3ae61578c629ac3085cada4b5b944e2c941578aee92c329841568a84920305449a7890112c1242e83f8d612529105620a8151167613841c1809904c60a4c31985cb06b235cc4858b5a98df31b41558a9296b71d1c54b8a7f14762a4c486830f299651745ad8a9897b70b2c33248f18c5e23c220ac263082a02643aa87470ea61cfc6f2897f05260a341a896211b06007c04d9242978731bc1558cea882b105461a8262882b098c1c18441013205442708b3b21a610543098eb9270205545e1835906a208946108bdaa7033c4c59d84e1047946ee55c8abd0a3a290a869c29301313bee1b182889b1f0d8c09281ca94971d1c3a695a08707292c1c1874d1b1e10fc31d831d04b20c126c7ca4b00fe0e0c04c896d04ba18cc2e58293051a0d44b1083b307f92b0e563830b15852be6581830b15f1343e3ad8d0c9a0b10fc1fe45b98b722c8a632c51d2a3d0cd61a882c7066903a63aa875301fe03a21c1c73f2b0202641c18bff86c60a4a5f6c27101492f960cd943c93031dac1c3497b813e360a276d3db05350e0e04c8a4b01120a34149833f06ca0d446c196210176027c4bd898117da0e0c073820327e20ffc28584ed17ca2c245a28b310dd219b4a2b44ed861e34245c684ed19f90e0e77d87550ea617f421480df0402053459d838321a634246328bff198a344468285330a960dd4374868928712fb64c0809905260d9419f8a4b0112500a5f5c4e30479260ea9e88289303292c044897b13020264146829306a258842f29381087a46ea4c0c97909a22faa4bdc09905260d441b2833f051a0994525808912f62fb44c087b91b1e260c6878cdf1b0e4fb41c2959c9307292c04c828d0bca02241498351237658844c1843d27030ff461a84e31b7d46ee4bf861d0b5a09726c7c97b17da363c8dd898397da25ec4c185de9b1f4fb46c75349808600fc8a752bf8466040c9ab5243879a1082912c767070d48165c58cc3068a34328fec0fd025d46ee6a48b9f299633b25bec34316f931ee1568c7aa3634b0431492bea3230ab46425113818210826c7cd8f1a1d434e3b287671a113f363b393ee9e3b01443cac0350f293bee64c8bed196f2bfc1858b16993332dc64c478f806a1e3c11a4ef38b0e46425e1d14f22f22f0c88f4eb9a0a2423c5e1906a9d43469c741d2ab178649e26dfd2050c5e18b49a04a4b949603926c7c97b1302532c6c347b9842e082c1088ac687070e0c3dc4b398292562a525c0990a8a292a3dcc385061e2f9459c8b45161214cc2a586890f71360e2f282869ac305548b14d5b9bce2cea68ec5911e2530d62c98f129843005ca5d4bff9a12084458b4bfb8b560f1a5fbc1e723752fb65f68b42930326045c74bed96320ab457a4beb961e0ab45774a4b851a179421e8a4a97cf0ab462e4be5967e2c545e5c2ad15e52f26591830f1a812f0e2c48ebe96b70d9433d94488e632b8c3984b4d962a08145c54b3b96764d3c6b04b4b84620a32525c61d12fe292a4bccce912f234fa58ecb9d15d7) (ReplayFast.packedGroup 6 0x48125b3c7690ebe34425b1cd4319d20d1c5cd4b618b0e3b1243bc50d10ed16b62f285ac94f7163c53d4b4d841a4eea596c7732bcd2c6634e95528f331a743cc4b11861a4ad2585c69b1b491c1634e870491ab1a8c46a480d807e375a05ac08f01691316116880c898313142608d41097e34d2581c0412c9d2bfe3b285468983131426584c0898b349c69584c51a452bf656f8c27098e308a570c4bf099a2b824f1c42b13c52bd60318d9a95e7248491e4af191f651d4242846b22e52ba667d8b870a2233e256cc3ad15ab1484447c88f10712b4623d90de94c32b44530912695a311dc247911c8ceb162c020848f0ce92b361ae93fc958702fc07045ad8b5a3eba55ed5d718292ae610b820b170516e62dc8b24953f11bc2409338953b121c23f846d22dd1fd63fa8c048ceb19d41d54a9ba3de448423d920095131e1c11a4a87a26a451c23b913c950303cc23c944c94fb11dc9f34a7b8b0e16049014a798b0616242c792ee94eb00dc9f34a6fa3fa0b92532ca65091e11e49524a65a4fe11ec93b4a6394c640dc81e84772085298e531848f08f2422a531d06f08f641a2530c47923e5297e323867294bb470c88c847b239529166948d150856349a260c4c11a61290e480823c947f138c26c8143097528e669884c31645273634189cc939f1d1c39f87291df2273633d945c935713b404c49a9a23e05548d340e9846603a24d1c041091e4f9a4d0c66321c9267604996269337582c11a498985be1c9417249838b0e06023dcc98317f1177e2ef87b89207240c56c498786122dd242dc85b2a19260e5a8834117d10986130817692f7240c9e98ae8870725ec1c147b98f722d323fac7f516b125ee1878ac2928b0c2c1878afe912f085c1078b2285e3225c178830f15f91e2e3c58ada925745bc23b91509253323c1848b08903f33a440f8cea9243160c0ec4901a69e2404591491f89722cea17ac68b05e92476651842b193922be107815e911303ec097481f8856338a407c67f0dad1fde1ee84208feb0d045f94735a3fa199238bc73506491aaea468b2c8d232e6c2688ac88c8b2b6c0898c0c8bbf1ee410782091599167e2cf8343068e2dfa2cfccdd06822eda24dc6e9030e52f438b438396f20c24568432184d60c7e1a8828a85e7398c9d294e885e3225c65a41a796160c2464841679a160ba20a4c309197504ee04382628267418c06a90d680af026414685e505260d44143897b2c42099419f84ed02662ffc39f9401070617f43a6805702ce04ec0a4861f0c1e0bc43ad81a706e21ba41798b8b192e318c67894e90a72207c40d87f9115a0a6c345823f296e2c62179c75b0c1e1cfca0087470a660bcc44c831f0a161474287850717110c7e10a85df0a910bce374875b0bfa1d3440c95d929d20c8434582bb298a2dca0d3c73f280232f20a4c9611a12147445794e9030e208445087c71cc603645cb413b8e7e04cca0083830e8e17f41b782ab04260ac43b081a70c1e0bc409d8b6b18b231d4a7486e90a72206440d882911c622b491286ad0e2a142c28b8c7e8277183c10987470bfa3154179814902750bce285851d0a1e553c5b4413b8dd214cc3b0813a85e32ae45c7956d1342398a0d3c2b1055625844ce899b16da316ca7994e9030e1474731882101b21f1c5cb41678e7e04cca008cef055631ca02bc099051a09941498351067e13b40998bff0e7e50041c185fd14be183c0b3805714722a1452e8a8714ea082ca74851d0a661d7c1ba86e91042206440d88a111c622b4355854680af02645ff813309da0a4c19f8351051a099452f860f02ce179461082872c421cfca008151070617f43a6836f0ec2015c53b86e9034e29045308a9b29d214e405c881f10361fe4456829b0d1608fca5b8a6e834f2ffc3a381a70a161474287954f147d069e39f940117fe0a4c19f85fd034e10a4aba880707f9069e37487610a66358409dc5491132226c45295d9119620c438a86ad1111015e3b0836f1572290c0d38a63237629ec2998d6129d2061c05c86e91042207c40c881b11421f1c73887f911c622b42a38bab01de0a6c38a859f05e6126c02b864502761a420b3c73f026650041c185fd0e9a29140b38abb1512299454f8a7d0416061c299836f01720bc44148889061629cca5b87f729890bc62fe874d0fea20643c8829b063e08fc17894b714e51fee33684cb0a32515a099c09917fe026427681328bbf10b467144ed86ca0a4a20ad0cd01aa417a0d3ca9d18ee0aac679416799062af2099c0990e7e3f340994149885a31a2099c133034e2bcc09981a713062f0c3078c970bbe343c04c838328d2182c2fe874d041a10546618b8b19e20dc40c386e90a7246cc58c814902ce098c610808a882b083464b836f061e0aac5b58c5918ea0d1c0c386e90a722384417882903c604d4a9e8c4e834f02645e185df026651a4307861f0eca1ee40d393ef082a0aac5888ac7160624ac494842d29e91056560891f12422bb4578851d29e610b42a441a78f72177c3b28099178604cca34860f0c3e17f426889a30ff6261c05881a7061a203c0b3825d248608fc276953e82cf1d340a48bc30c160e0c04c8c2102ce022c20a480f96e626249de41a781322f0c30f87b9130e1344307860d0c1617f43a6880f291a069c12e924304c608fc037957f0262554c48e894517d6)))) (q (q (ReplayFast.packedGroup 6 0x13541fa8fea89ab3f5474543a7887210d415f8f590002579215fc57f1ac20afc42e885f108220dc1dc93a9074e4fec46c8477007a135221ac4390afe10d47b482bf1fea40dc23b8fe320d2128c7c683b9108220d443583aaa0d314dc2998d30a06f15fc7b482bf1fea14dc29983a7106a210443483b908a23e347f184a31ab9403e2448fea9f5f3df47ce4eb9abca366243fc5390a663eba21ace1d1d7221fc7fa8001087214e429b85330766373c06b843510ba210443495ff08a23e347f184a31a450f561ea8ea29d73387400083b31b9e10e429c853301ae10d442e937504723eb41fa8807200601242468e5890ff000421c85390a6621fc23f900307ea38747d68239109e217c21a80d70766373a43fc4390a7214cc43f8eb89fab11fc2468e4c9f5f035c21a4f7d807a08e442683aa89ab381c26a8df91b2615a47be444b8896215a7becead1c1917c62ec8f2126ca17c2446cf21111a3a2a77cc6270a7214cc21988671de31f7cb024b938a7214cc790843310be213a000c0011726164c214863b0c5e14cc69f4ed5804204ba75cc5370a6654126dec5390a66189c6de84329727000421c85931d3a385c80685610af614d42998b93034639c47ff870b1d23149444ad53b112939c629a85330a5634e25c9ce17007640342148b9307ea56447d34b939c2e403429c85351ffe0ffc2908fdf1ce22e4c1ee8b989ce314e429981ab1caa50fc1ee8d1a800300047b48df31cea036429c8533086a36f6a9d886690ff21fc4308e7087ab14e429a85330c5e10cc42e886526ea22cc1ea85550025367e29c85330c4e14842198f5510ba218c420889107723a2c7a2848d08fe38d4afa8f589ac314e42998eb890fb14e429b8d16857f14dc29984830d660e9c43e84d2847314e429a8ef8800310e42b08001057e20d441f823926ea1f7c6b08dcf1b3e3c8402183af1b6a36f427a943f114636626b0c83710be14e4299843501ae20e67648de089ab381c6ed8df92bea383215fc57b11b2373c6cf804327f508e641d88910472373c6e284891d1508e641a88410ac215ec29c8537006e34ac11c84830912123c7f58fd91ca257d46c78f82847315ec06d8838800310e411c85610af614e429b8001009a018c26a83a7106a20ec420937510d222441dd8f2108a23a2c7be8f751f060afc6b044d58002018c02682390a7214dc23b84d5106a21041dd8e7b1daa3df226aceb727f600f46f04001847200042bd84d5106a3adc9fd83a7275200bc2418e25011605cc74844d590d2135423b845089ab08e49ba8f21000215842bd8d61008a022c0a881731de20e9c26a883a9de3120c2448ef089ab224444085370a6613547458ef19fd63f5415f8f9c9ac308e429c85331ac238949d4883710be3eba745c5350a6640da6b0c2390c5a325a11cc57b1d46010c6958eb7106a20fc9ba87df10823f8c6b082391146396211cc5650ac614e429a804501fa00b404683d71f5a028c70e82391de1358629c8537009a018c1dd8f8c9a5711dc8074001819e158429c85370a6641a4241848f08ee34ac6b0843510ba217c420883727f600041dd8e7b1c4a3a2cafa8e909a57033c2bd85390a6621ac69583aaa0d3033c2bd8838a01f0eb4a4c84518a6a14dc323845090d7010c75148398a7214cc21a8839074d148629a85370c8e11cc290886b08a1148629a85330e1611cc29043af8a6a14dc23b8647201e0eba76ac0430ac215ec6fc8f1129b23b54244848f1eea3e0c15f8e3aa06f1c2c290500fa93211427d7c62d0865211e44088469e4314e429a85d907a901d603a879d10cd0ee629c853707713c7e3db8e1e9df302541eb4ec58356148a446d37511193ae631384329ce318bc2194dd781fa00b26d2c5330a72346a21cd0170a7214cc70f8da50c5a036421c4da590ce1f7ca4a8ea89b1f01441dd4d618a7214cc75b8d2b907210d264bc5390a66325a68ac6510585343e3b9838a9a1700c403a4d098b3a013c41a94210fc2559a160c4d700f509a6176823504d21f542ac82c09a0f085c91b4cf986f61a643ab4cf3847e0aa2661c06d19851cb61b3872c99e31a5c36b4cc9a6a2095a661c5b3079532fe34f84b899770cbcab24cb58b1a57aa32fc1872ac653a232dc65f0cb61d5a64ec69b0eae197c25d42b58f6e1f643ff82b4992f3adc41c843280cf50ac2d3806700da4e12648c75b0dd253a49ac87149073218441c4c8f8caa194c3ab47138dce144c3894c85824a04b4a3e4c839afa0d0c66c4c7f9e423c7c10046958d2a1a4c2bc4c798eee502a361d29f255a11dc93c44c98d1213243614c77a6fa4e541ec4c758d323ff2634c1370992489a633c769042a10c42a54c63896201ac1e6407b8d2e12e203cc07b000201e25fdc5af0ead06466f285d0824f54c4154861b17f50486093812106fa51f4100819129c9317eae8802d28fa01841544c5d87420e742004c5ba736045262cc5750aee571c0164c5384b616a42e84c238ad21742610ca5317fa0ac4614496592ca25a40164bf38ad2019a5e1ca8d1a520ac46724bab83d207c47cc8d8f025a020a5c7c7470e7618e25c4c3650e592e1e3a3873b0c792dfe2e485c327c92dee2e285cb27c91136226805296f3163c23c80f32bf9047e06a8a8900e1046608f800502312dc62ec961696db03cc078924c96d3168c744459f8b3e) (ReplayFast.packedGroup 6 0x195432b83dd0a5614243468bb103e233649ad83451af222f4a0a83c5166d0c8e29a85330a6e01f46ba8001085214a429a85330a6e35d437883dd251a195c6cf419f833e1bf419c41cf8a6e01f429981cf17620c8c59b8b41000219fc6be851f07f2106c1a394811a05106e03e8b410a6614dc0e78bb1000219fc6be851f140e19e450286811aa614d46ba86670e6e07840ed873308521c5447587c707ba06dc3f580c101b22aaa1fcc5370a66000433f8d7d0cce1cdc0f081db0e660cfc38a83c591d61f1c0db85370a66036455580c1298d073e299807d0a6e0c8c59b8129039e0d8c61741cf843214d429985371aea065429581ce864701f45a08001085214dc29983f91762281450385351aea199c39b853103c2076c39986810cfe19e463c8d7d1aa6340c1e2841b276e336420e88e311da2064418832311c20aec1848cb119f20c0412988b2883b1c5428583dd07fd106e3a28e56878b14dc2998a05140e14d46ba833f078a320a1fcc5370a66281450385351aea199c39b81e103b61ccc340867f0cf235f46a988bd067e0d1466c83c5985e59441398695276d06662d38da280fb217403e81fd0a6200040cc8c8f03ee07c421483dd1cb6107c1cf83c3078a106c26b86970eae12dc37c84f710c60fe220dc00108521a142c88637000216542998d3f08363da47648ea2883700042c885950c4e213c7b143c583320f7403e81f11cb607f42988001191e0f14480868509c616542c88f59109e3fd21e2c19908520f7420f83c3073e01f40f88e5b03fa14c40008c8f03ee1cdc0f081db0e6614cc34b93b70eae1be443183c5096e13dc1fc43c587860e7c1ee86670946367c295894d09a9066603e81f7000214cc3a686170c26107425d83a30cae06644ee84d483331d3403e81f7083a12ec00086570852106c0f88e5b0d0a16541fe407d90ba10a46e084af10ba1fdc1e284ab0946000421489bf0c1e138c3a384170a1206640ce81e51b3e186c1cf85330a523554016812b02ee01f49f18960937f21743a384af0fee128c20b868d0852367c9b385291ab9253650a8937129a325c4df4d5d8a661ccc0ed81e10e6e000433384d71a862c8c5cd8c9719951fde21487f69aab15942bb8684917b147c45e4c978a3e0d1445ed54128a5218e2ca8807003615e242fc5910d0913563408578895f21742148dc1095e0f741ea44af800210a443186570e9a2b8c3098617095e15e21eac0010b2a16441ea884f1e9613547b1484f909e3c847d38e810c4e325a427d375106a213c42f8d611d6e3a721eac0010b223eb41ea900c90c71d346d884b7082e3552257c53313b912a60cc802c88731dbc36c40018a7214cc0008d1a857f115c34d814a800321742548001087214c42998429057e0e8c834845713ba349c6a98863095e0f0c459857907d2108c3f58c6d03fa03043ab8a93117a0abc69f48bd8a6214cc47287751a8619b46a048639aa6107c21283e903ee32fc2bc42bf90ba0f7429b85331d7221742548439085222f415f850903e21fac3a6873f1aba19b436c8b40857f10a442e85370a663ae45028a07057e000421c87471166107c2d388631ab935560f781f71aaa142275cc85d095210a46d88eb90e9a1d1c20b95c1096d3ae6214885d1d7207dc6e04eb9885212a46d8885d096e1d1473dcdbd1b830f743f54dbd83e210642844db1896a12cc0fb874d0849292ea778386895314d429984a91a71218e7ef847708f6218a4aec41f08421d340fb84ba8953369443580010a6e14cc254895d074636f46d88d7d142a292a6d8cda510d610a46e085291b6137064ae85370a66128c6984dbd8a6e14cc21487eb083e07c42518e5b1af925766d2886b095210a46cf85330a52350a45ec4291b3e14dc29985291af912a629b85331a6221ac6de84290002369429988bd073e12a44ee895c895310a44358da51b7a22f4254839f0d1a10e45c9866d0002076c299874726ce27746a08b9b1996354c26b866516460aec0898f229b7b10a4000886b1b4a14cc1d190690946115c20f89dd1aa536c620f84210e8e54e26cfc5010a061d1caa4468d833e1a32695c5290a012e4e2998d269497115c6a9495d883e1fac25183c303e222cc28448bd9496107a459c6f50df215e2449c60f0fd521fe2c684730e1e297a435c85d07ba3692433c0c10849218e7b195e51ca921862c58d2a90bb14d42998d388b83006c014812e886b005c4ae44338b4a1a6c2bc43a78ee218f215fc3a7087210d415f84331be513563138b9288670e9c21c8435057e36f473a43a7874e10d400083b307ea10cc3138b931b7a3a02219cd931df237821d3c3a7086610d400083b309a910ce21a86270872000429c85330b823be4219886311223a2c2468807009238922e0c0010872170424683b31d71170621c857f086a189c3858e8b1122224c45e88cd27950e9e21c8435057e3d7421c8435057e14847aa85c1074e189c29c85331b3e10cc2b488671d5a1f7c6d696051ce9170621c8435057e189c29c853310ba17047a2485d886a189c00085390a660ecc219885d10820ee46d88ef91cf517061dc884510c210ca1d3c439086a189c2bf85390a660e9c359843310ca22cc2e044d59b8a3be474b43a79c1a0e9c21c8435057e3d6400084d50766370226ac439086a0afc7ac862710fe2e4c4318f9d1122)) (q (ReplayFast.packedGroup 6 0x3ce41348e4b05b63a3c7fc887f0b1a193446742699d1e003477e960d1fa609147f4847504923ce40d680f3007e04743d887db2b8909260f9800d1dfa58343a582450a0a3fa40f587431fa607e40fe837b0ea20ddc16c82d71d1e3fe47258c7f0db2163401f847301e6213cafe8aa50e02145c28e8a051afd09166b080971c163a3c1fa83f71fe63e6c4b08fb8801b3a3c12481eb001a3ce41228ee90632062c0fc81fd03e609a2122c245049300ec705424586fa0de4b108f9b1fe617640068f390b12245c3ee87d90f4e4f0c12293711ff109162c48e0b012a23142a88e4a801b358404b818b03f207f40f581f3048a0b7463f82ed17c63a3c0c581eb03e607e40fe824518fe0bb416e8ff90b1a358404b804906c608dc3ea87e101d6192c00680f504923f4c2ce91fd1fde57740bf4be38ea21d0c36c837b06ee2f8c48195df1c5109167f9824506f20df46be8ee904fe005c6bc4d7d9d1e382c0c5829727e909167478e4b007e3fcc14680f1048935e615d8d61012e539c172426984d231fa6bac4891d0d35866b08ff2940b0c3c5024d619c163a3c01e85872c6652523c6c2971c31154604a85d9292a52ac3ea87dd26ea1e9c1ed80ab09ca0d14aed85511fa50916705837d06f258847cd818b03f207f40f581f31d1e31fc176878d048935762b784649aab14f4a87435f86be541a6a6c2f30852039a68ac34d0715340e32e82d486530ca416a4cd98b1a245a5a1cc991685334e0228dd699630dcc09a87ca992f325c246848123f5325e900848723e932560f7833899071ddc1c54c3b8ef20e2a5eec42d1cc52efe37b8c3a9763330c6f34b638a5a1cb24bac27f013625d24b0c58912c12a1e5328a86968326847c54b37a772137a555c0f51a291f8e07a87e31a292a462c18236942b171c2e685788c6318c41004a078ada15942e84a05861a32543368c9a920714c448149bf8b0e16042c5934692f749e494f8479227d258601d9590929b159c2af85d0927f173ca9448e78d320c0a164c2c905fd2386a8c81ca917b517431c4097917a0a3404b48bd9ce637c445e80d51b5623841be83792c423d247b385d903165254b0e87d50c521f849ba8f6129660f647a18405200123861be83792c423d247b38df10bb222f4157961d1ce5231601c81a9015522f66f8837d06f258847a48f671ce6204ea4a803b0fef40543ee47ef8f5223049b8478d8bb2525401d836d0fba0abc80a40979e1a025c3aa87430f1a1fdc47387ee8fef3c3404b878d03fa0dec1be8bbb0612531c56947ef9e1a025c3c681fd06f60ab45f094c70f9b0c24573478d8eaa0df41bb88c50f1a572c7eb409783160de41bd837d06ee2efc5e9809705da0a0413f8ef50ade37223c6c37b06fa573c185893e8a630dfc4bd44b3896645e49748479266512ce5ee848508de4b8221cc20f042628aa1e7c67f08710f160ff81ed0a7e039cae943b781ce18f4ae942278456024c3be410f8da2136202ac0551d31016629e853f078901567098ec91ebe01547d19005292a1f649e18fc91dd6176c2c483f10bea18b47e040558966384c04a83cf1b8e3b247af8f411f0a0e5c01d8227122e1f7402c87ef0f1a016c08795e300aa4022087c10f034b577402940599ca6584400340558fee00ec48b87db11861f743d987d510d24dcc04a8397044e3634298853f0fde1e3476095fd023a19cc65a805b00b2015479e8205034a1e443e681e31132206c40993bd2b3239e477f8e652cc6503c7ed8eeb08a60c9c1db8cd290c71b4451f43cf9c2600ec113853d0a76218c1e790090b1a22f47d18fc91dd6024c48b87d50fba20f44708f5f072a0eb43be847701da11847ed48e19f923bac1f881d901ae3f0246cd52d11b122f61e790090b1a384c04a803b1c650f3e709803b044e03541e78f85072e399c0298591117a3e8c04a8ec91ebe029c431879f0efa1fbcaf28e52917b3f2477581d90967162480243cf90c600ec29e853f079e3b4c45e8fa31f923bac14b84b2917b025406a803b014e1e9c3ee94952009218e29e853f009e01446a6484f8b1a2a4452f47ef81e603c43f747f78c92191c3f7ceff2cc63f6a37ec0f308f618de32384548a9b15348988477225d1536247847924bd12ce04984b30a9e153426ac7ef04cd12ce48b84b10faa15549b98266896339a448b44af8a3a082ca2b44a983ce4f8a20ec69709650fe616e817a87d32eaca1243d585b24ee21e2c5a7078d06762948d5680fb067425440019b4a21741ee83d5085201f4834885d07d21cfc39d80010a66552c1ee8e570e3e107c3f583c50d0a12c40f881e90eee349c6a1853300fa2e6c39d80010cce1cdc0f081db0e660fe408582db05ba181c19c859e87f314cc1fc8b9b02f62c8c00086670e6e07840ed87330a662d8c45e43f990ba0fa403e873f0e76000421486cf2a960f7438f841f0fd60f1434281e9018a128cafa855d09ba50b4756801921e10fa642e80010cae01f439f873b08520f741e2c41f1b7a1faa03ec07d17250c8e459857907d2141a0e7d5c5007e03c484a407d839e1a9c03e800108520c8c1e283f88837195432b8dc287f314dc29985351aea0f746cf86570d0a16541fd43c580fa14dc29985351aea000421483c50b2a0f741fe43c58a16073c3538001064601f429b85331afa14d46ba86670e6e07840ed87330d0a) (q (ReplayFast.packedGroup 6 0x1a1c51f4fd384420d7a7e0c38d139124ce3b289329f73523c57f493181160c4a492c5750ac615c42b5839f07461a2434589311f1624927b0c0bf0aa13c361a882c705bd3bb64e48221071227241ac896892770e7c1d0893a926b0e841d1893493df0d14a3749af873e0e8c4d78f8b13dd241e1cf83a3120d3b2ead1890c932f0e7c1d189851f16265a6f8c6091dd936f626782ea9407280c7c589b2992b4e0444d4919899e12bca2b821112312f761c789c895c737c4241846b2549133e4ef84cf097e275a4d2c293051a0d3c143496585620abc0c489c9124634ec4d244cf93b2275c25e8ae312ca133c4f44965897a25944964af185620abc0c4899694373cf44ca4a178ede19fc3944a0b8e8e1ca24bec60113e925961cf83a31ec123260fa87568ca30c5c16244118d320c021d4c03911910db61ce83a107f90c461b9836f06210bae20890b508220e8c8f683a123b60db41898023073a007401e809505d6447c6e480f3075220fc3da87a90236029c0a893dc85d7275c08583a10822476c04a836d007a0e7c8e883a323da0e4c23b91fb1b7a0b6c8cb822d0ca203d44b283ab106a20fc075877d0f520b14555805b01560bac8c4834103124d4a4b2c58723f11046764836d8056008c013801d12ca0e7493c839d238a0e74974839d07424b341cf92cb0626158c2b585d90b120db411b861f0c521f5497387e10ba209645059215257252cc1ac82ad13910c4e2b1839d0ad60e844be92cd0626471413185d10c3e10449744a13806a0af62c482bd122d0c4e353897d073a471493c825b14164ae41ce897d20d600d411a87db102e284c0c4831305d64d4a509c39d12fa41ac01a82350faa03ac1cf92cb00a20e8c96e8a13023e4382509c1550612453c55582d7249d25f6764839f20a2474485a805101aa25f48fc4a0b867e0e0464189c893870b1c18082ff0e8a325249fc699127d27062c5963e937b1d1439d86d8936f45ec23c9334936b1d1439446df8dbe0dfc64046df8dbe27aa4a9c37306ea26124a8c39d0a5a100a4a1c4bd15e124f621d839f07423c3249dc43d222524e626d90110975244e4d594c2851326aca504189831207544e441899392062414489132a06251a489c90d1226561c4a88f3d129210bc4a7840d12a61ddc7e689409227561c48c86e39b8e2502144c9c903120a24ac38942851330444e4418993923174486891312d224e40c494c11e7a0e7c1d1828913ee270c4db8a1701660dc40c38f8b1df210b45058a1b0ed23b2a144cf3d051230444d742898dc60d641448c1113690a26216828905e51b8ea608c11134d062649c896929822434103850b1e7a0e841d18373026a0d6449d86e31376270429c80b3085a398c44c8791030606244de85090e763f32371c13506e6081c2858f3d030e0d1449e89f30ebe284c9c780d10dc5284e26689ec927b061c09a8373040e14e405981e3104253a4144c265051124ee1ac820713ee270c50b85390166061c65888a527fe30ec50d493992d2243479e89390166371c49749399e7a28644b494c1121a081c2858a131b8e24f449289270dd20d140c383591df20e2c49c893b0e7a51fc9ff4a139e7a2864a608a13030e371c4934a198a6614e44f94a139e7a284c4528dc7125e24f45ee893894270dcc10387cb026204e42ba85630ae215ac1cf83a31b8e24c425d873d1f9924d649a868d124d276e1d083a313721a344ed4913965a2722483c9071f16244a508ca1114261da450c4a118ec61d945084fa38eee3f3248dc34512353e6ea798e629f0b3e147c4c51f0a3a27ea7c2c94b0a32253a7b3c26b051d3d860a184b495c71a5c5714f5f84ca0bca7a4c2c705c13d0e1a295c89a570e841d186f11a553cf630d839f0742032c2134f39a6624b9423b933e9e1b183c20f49f9873e0e8c09a8137136326c47c589f89dff1a6418181e70721170e2ae85690b8622f277ec211277a566c5884ef986b230ea77ad43b05d13bae10c94649dd34d6c2974ed38876330a760c3430ff520ae41593aa9d7318b41794eb7aaaa366c1544eb38eae13f474c4ead887a330a74ec6810db53a6632d84649d1f0d641494da38b5e1a8c6d14bed83362fb2739d2d32646123c8b14e698b5e1a5c6d14e678bd20cbc1434af58c1e2bd272bc0991b61394e29784029ae30d8c0e94ba9975233f46b594cb1ae1325e64b911e9c9713d4297491b8ebe147448d4c1f94ae307c61f4e3383d21cfc1534dc9a38a47b423c911e828f051c6e44a7b8cae119253cc09b013a17b21f6c0c507d919f653c8a7b239215f48e346778cee19f42bc4e298fae1554b174d6d9c5218bc6b64e29a5ae18b49774e19a1724d02709cc071fc23112705d2c7236137c693b846d24fd375e6eb91790906460a6ebc485091e4d0a6e4c697096d35e62b78d789b8f0d64add4dc39aa20b7a6e0c61100ad16f67c485bc9b7b47ec8db82dd223d0fb61f687ea8f3f00f404980a70f3e1ea49b9883f04ce153c1d54db1817e0aa26d5c1430d2e135c25b4d9f842a548a08cd48b0231363635195089aff13d44d04d7d84e61bec19e4d7984de4d326b0c15d2c852f8e0278eb2940b1b2426c48cf881e330a3a5c5690ac21742326c40f0795115643484548aa3092c15442698d3252da124c3092a2d091699d8629267900360068efd2c1a3f4c1228fe90492) (ReplayFast.packedGroup 6 0xe8c0db84cf13d204c44eb89eb0a3202c444e88d7004e02e44d3868b01ea303c493830b1392371c4af40b9899e27a409889d713d61464058889d11ae22843b281b90a72009c05c83730d1603d4607830b0312272410e88ab0dce24d41a695ba843b18244cf95cd124502e61d183a10d1a133c4f4813113ae27ac28c80b11136232c05c876513661b9c38a833f043a3d9c4ad421d93d21d944f589d7099e04c428c80b10dce36f445081b90a720e7c1d18953130a18247ea88aa817327a405c89d68373275c4f480b913be27ac01389db099e27a409889d70a3202c444d88cb113a235c3b281b90dce1c5419f8dbd13ae27a4267839f07420e8c51f84d90d0e1cf43a68f8b181e109c4d6830b03d22f720dcc9d70262009c4f484cf07420e8c4fb89bb13e61d6c34685330a3202c44f8889d1132226c45086e710f2235c44188cb0e261c5419f81b9135e1a24222849f03ba521a0dcc75b099e0dcc34586bd1156303c310830b13ea30ec4e44131874210a41ce83fc81eb1a2c07a40b98cda27aa058c7650a8502b63798357289101ce345830b0d7d00ae013835506ca257a013c0b100e627a405c894f1296077c0c48027062e15c414389c90cda15d42b180ad0d0a00ac1ce801d074604c491d922f08f244b4371812e826301cc4f480b9129e252c0ef89c90cda3e1437485750ac602b43428317099e00ac1ce801d073e0e8c17589411b8e04bc26e89191f160c6416a854d24a102c64ef80b113ae27a405c875b0dd215d42b180ad0d0a0c5c267802b004e15c41ce83a10cda14640ef81b903120b541439263247e0c6438a88eb07f62284ad840f5861a551a058c9d70a1614ac07a81b913d202e43ad86e906e2133c1cf83a30cda277c29981df0312272410e86870d16280c25d8985031a04c40a1892504223ad42a3833f11321e440588eca843b077c0c4852b0a1608ac10e89990c1218044f8893d141d08ae299875b0dd20dc4267839d074222ac450854308520ff210ec1df13920624336850b0eb61ba4267839f07420e8c2fe821d04562574213842903ee150c25d889b0e7a232c38a833f290508ae4cf897d132508760c681df1392087428586e9127a08ac19f950684571de4336875b099e1fec38a821511d62284413854329621024ac0890e83bf1ba410b8ec083730e7c1d181b79f1603d626780ef89b20baa05cc0ad13d501ce05689eb1f1201cc05c820b13f502e607a81b9143201cc4f680b9068a27a43ad86e9030e0dc4115899503120d7c2fe85ff0c0618140db882301de077c3e541b780e623f41a289e90eb61ba41c988ed0e2a4e847a186690ab64f0c2fa40ef868a061c3e48823036e27bca748093007203bc133953302350d7e1a2875b0dd2061c1b888d322ee1f2441888230cd606dc4f793ab07523992115c6e906e2133c30488ab1142151c4fd41b980e63cf449d893d132a244415789fe81eb01cc05c834513d21d6c374818706e208144fc80f5132a06e44f6822b127602c4488422b899e4e3c4fd41b98a7237c207ac9e9099e062418791b913f501ce1a289e90eb61ba42ba8563015a1a14336871511c6206473282bb00e600ac0d1801d286d01ce2ba8563015a1a144f48073068a19b43ad86e90e2a238c40c8e6505760b92039c5750ac602b434281870dd227a43ad83450cda324438a88e31032399447587c711d221c4267810b0c0e125424981b9040e03d4267807302e60baa039c03d012605441158393073e267482b91d700a21e0403940ad9a5602b205cc9e9073e0e8c4a840ad93d2133c0568771017228343b282eb12e6111c48a821506be10a42a5889d11ae11244e48fd309c50d7e2238701073e0e8c27889c906be3f4c46881e709ba13ce3a684ba89e31b7c48a444993d228343b284cf073e0e8c51f84d90e9a3e2c31c86c51365111e1ce83a11a0902e605689df13ae0e741d080b90a5a100205cc9470a1a063437589e9099e0e741d089331132226c40c88830f8a13cc2788449088e02e414a8189068251c447993d723720c9423c809506164b3c13387f1058502e628684cf13d221dc49e839d074236f405c89c9068246e41858d05132e0aac48340b9841627a43b2818d0dd614d41b88625159a02e2312c4cf13d224cc452820b031a14d43128993132e02cc6588fda8c4b27a43b28371099e0e7c1d180b1111604c431289af0c1223e434384bb071a1372312c4cf126622941058765031a14d41b8868b196223e4304838d125d02e64878905120e0e3405c8609236623fa056c9e7015a13b44b940ad93be28444f484cf110a243449d89490bfe18044f6899310ee14340c489af061651e444e8625015925264a489d692a31a2434589b092932844442890d129210ac375853506e227a4267839f074621dc28685431132229c34589ad1f1627624a4c93b0dd614d41b889e9099e27b443b850d135e1a2c45388f9113225242a1842912a122160c686eb0a6a0dc44f484cf042a10c4633889915e21a244428a1a95e32bc44f44a1b914e17fc3008a1b13d92bc629a8af1099e319c4528899042a0e7c1d18fdf1fd2229c34384bb02621f2c05880b31fc13fa62ff86011fc326bc79e89969fbf133c63388990d16229c3008991056206227edc38d1245267e2ff8609133d280e1cf83a30d121a2c5014fd7a1c6440423b91109fab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x584479780f51e1d253e01a8053077a3b6a4a5d65d1e3639bc4a589431e1d252e087805507ea0fdc78a8f2b1bda258478c493b83fe07ec3a0853d03da07d43a786d91275252653f8a371531251e29e8b3a8e0f14f429f87070aba34023c3c10f07ee015203bc78700ed250e23594d880ef00d402780769283009414240e39d1a1264071493d8b06535a49dcb3b18fd21ee9ba886910f5113e7878ef704b2113c555492d85da2aaa098cd4302622ca2491c49927311f4e01d8cb48b3303547fd45758b1a2eba293cf4d1f923b8a234c6470c923a34b318e6a87f3248c5d04131898e34da087c527021e04c429e867f09b10e067ad8ec91d25043e29d810f125a1d040f693e315d207fc0fd81f50aea0fe44998c7f07023cea1fcc52703fe07ec29e81ed03ea16641fc846916760c3c63f4599821e24b429d85988aeb149c33f813088d3043c4968aca821f149c29e857508ea11a43e9893b021e1654af28e4e9277149c3e985950aea11d450047d38aea11c423a874902621d04285872b0a4e0b7471b45758e9204c43a0850b0e56149cb2d85751eae122c16e8e488e4f014c2268d091c5915d6293965b0b2a15d4af28e488d53001c70445758a4e596c2ba87d28a4f1d043a4850b0e4e04c649681310d52149a098c53b026224ec2868513176d24ee29d8131176a14645d946a9925a14ec3548ba5174d1aa629d86a8926b00fc76d49338a7a1302498c6d9167524be3689460925b24b449789311266144c1b18367188524ce498892d0a760d8c61b4931925e24b429d836306ce249a497c92d0a7624bc1b18c24925f24b4497893106c630b2498c367125924be496850f06c6309a496c50b03da07d40e849278a32143461e49259542146455a461783f607b4368817a8c271d3439f86170c26246436c492396fa2e0a48cc6810cf215e21afc36306bd2456079847908a5244e33382e48de31bc4a0849118d2e1b62487cafd15c22b942618c2e80d701ac6c8490d91b60732484c0a30bd60a0a483c21b0399241610c944303950326064802c91ff4304a1747f781aa00d43fb9494866722cc19981a091fb15e447285d08cef16a411785910d9a4e4c64785e90af116ae2d58bfa803b007433b45c3803a170a47dc01d2aad23e600e8d7891e7007466948ed803a2852191c01d064522ce00e88b28867007421948bd803a22f203ec01d00f9238600e88e091d3007462f48db803a5462469c01d1755234600e8b7a919700745bf4695803a1a52464c01d1909048600e812091170074a6440e9803a03a2442c01d1399220e00e89ce8d5700743554879803a2f9243bc01d2a3521d600e8b3885ef007417b4871803a4afa418c01d1aa5209e00e8ece810700740414823803a3b32407c01d2b151fee00e94e48fe30074a0e47cb803a54823dfc01d28b91e4600e93908f0300749a64713803a4fca379c01d27c91bae00e935e8dc700749ae46df803a4d82364c01d26ad00b600e802c8af300742bc46c58e1617da35fc29f0d1b0a3404c466b8c9232d2262c9d513c62772078c0f10c9213121d0c3a107f919a60f988c8888f082c2234445861a11120dbc47f036d0afe2b482be8c4b16445b446218eda4e1a2a8c6110aa10ca608183288c1300ec66c46078b1635d2302c5831d4910e610b84388593051416446038eda2d9a2bad60917590fb630983ec80030004721457380023d422b8c0011b7115b60008fc48ad700047df456380023c5a2adc0011dcd15360008e848a97000470144f180023f2a267c0011f2513260008fb4895300047e7449f80023de224dc0011f75125600e833b28f9124e1a2849a8893082ca3344478ebe3192222c4d10f7d102601d899c87070dfc1c143fb840a514a1f4c487153d0ea610293bc87470c249f043a1880614ac1f7439f81821faa1cec30d063222721c9c233045e1042160c14305810cee2bb85650ae615b45a5833a85ff0c0417f873d09510db61b182e886bf00741f443198d1604d43de881111ae058458886bf02160b9a189c4a32a610bae264887518d1099e36486cf0ead08ae6a18b9b0a2e34e210ec48b08f24a820dcd47511f6250c4db41b7890611b496f41b188fe11f423492e28263145428f851b1b01009e86c92bd0356452200ec9df12d2009c00e8fa3139100762678131003a1fcc0c4c33f052503d63238a7c803b03d400e892d004e56b44e4818913ce0ab44c880bf298d062607a8027003a24b404485cf04c503d600e80270d4e24b44868eed06fe259464089e70eea173ca4440238eea173c36b401d803a009cad689c90612133c1758151073e0e8c01189ac81df1dbc40740b98496096a011cf8b09b500761cf83a301723e2c2678023003a054404584db062502e605c89c9004e1ddc7e6896881730c244d640b18d320c12015c7910f8606c2013c02b004e02c422389e6816302e44b48d5f1226272415689908057133c07780f5017200ac1b684411e7a0e34484402b98ba0e7c1d180f5028612ec3a2874d0e7a1a1c31e80b90a1603d421481891f8202e4058802b0e5102c62858667186227a43b384cf0aea158c2b8856b0d7a236c45080b112e1062607a80b913d2133c7e981892892199c0db88db114202c44ef41b793d227243b384cf18621af20c4c02b0171009e01389b881eb133c011801d09c624c205cc9df073e) (ReplayFast.packedGroup 6 0x3a6224ec0070c6111a600385fa889f001c4ba444d800e340a1e9c0071939064600381908243001c09043c5800e196a1dec007191d0ede0038cc88737001c67c438f800e35a21c0c0071bc90bb6003936c8587001c32e4105800e0412116c0070f9508a6003950a8403001ca0341ff800e23920fdc007286907b60038712834b001c9c9417f800e4f3a08cc0070c81043e003937881eb001c3ab40b7800e080203ac75b2b8501661048341149651c202ac6950db1014e203805100ea10da002c00f000a029a008c03b0072445a004c327058e2ab2003c0f5001214f426c8e931d92001a004c1ed02a21a9c00380590e821d3c00886d902e600240298a810b0e162c80c4053800e397c23b81a4801301640f6874f0e82004436c81730dae0544353853f0a7a595400383950a76014cb31846108be03b401286430ade09641f780b71cbe38c471e80091c56390411682ed00b63774325803d00a902de29f853d00b2595400383950082268c7c88f2f1e163b747d9822d05da016c71082c300ab02543c44053800e043c02a853b1fce39242c586750082123c380817f023100460f686a7000e01643a0874f016e014c36e83bd0b0205cc00880412a5502de36880b683db03d400383a52cce0e020d2c6471bba00f49f340f58e821d3c25e81a501ea12640ff965b0db2597425e81fb0a7a07b41c741ff800e0e9429e839b1c9207fc4a984bf098613041148b228737001c1d28c7d03fd0e3e0bd8b3a83ff12f429e84c11a4e02dc2ee41a583fe01647a08053034a39f449e800683ff001c02c853f20020e3c6fd8f8f03fe39121c7c007074a254c235897083ff016429f9001107e1f7ca4a8e7c81eb03d449941f5868e341a0d2c007074a254c2358c7d2cb61aa207ac4bd016e14f46918007074a043c02a895308d631f4b2d8e49093a3cdc0fa8f1a816f043c02a81fb03da1d3c29d83cf0a5e04a40bd4007816e1e1c3a987410c7a02dc00387870789001e05b80070f0e3ef407a94d31f6d001e05b800700b21d0429e874f09b2577436b40f5816e1e1c02c8f411ef612640d284bd016e1e1c0038fd10e8214f43a785b50d661b5469a40b79cee02dc6fa80071ee2043c02a853f0b1a03d422083f30c3e3d347b5949527aa4f4207acdf50076001c7b8858d01ea033c6fe40e3ac4a1eda05bcf530ea607fc3a081ed0a7e0eda03bd49500765892003c0771bea596c03b8f5700b214fc0718f5b016e38dc00390011e8e0b6c227880b04b221244918ebc8453043c02a853b0cfe59ba0fac74103da043c02a849d071e1d2429e81f504520e6c58982db0cfe0ce459e8343160d0e6e29e84cd1a6108a63a081ed021e015424e838f03f614f43a78cf716560b6c1848303195102de03b80e31eb6596c7ab80590a7a14fc0858c7d045240047a38499016e185c7878159165502de03b80b71ed508a603b8f5b0a7a130403b8053077a1a9c49a8e76816f01dc0718f5b18fa596c7ab80f3016e3b5c73b40e380ee03d449780070072038a07ac0950126149a071d65b00ee3d5c07980591e823d1c497844d00b6014c114839b0efa1f543028e7680ef578c02cc05901c6365403b8ec91b5d01de02c80e3021e257c02a405981c63b2402c8035021e015429d80771ee2163448b87dd0f4e03d47a983f31bea3dac7a68965012a1ac4055417f834614ba07ac42901c63b2403b803500b23dc42c689170fba1e9c6fa896907f901de03b805901c6043c02a83f707ea1c1c545895d01c600d42c689170fba1e6cadc894f2c8613a41e98f7b12c23dda03bc0e3021e015403b8ec91eb60fdc1fa84dc80ef1d3c3a080590db207ec0f6817f128d0166071846900ee582402c8ec91eb5016607a80772c12042cb2d874f00b21c9c0038df480b30164431407788d2038c087805500ee0fdc1fa8b3509bb3fdc7cf8e0f12c23ef203bc0e31d9211a407180f51eb638dc497815500ed11a623484bd03f607b40bf810f00aa14f40fa874f0a762cec1e7852f03960d8c487446981c603d40ae80770b2200d4764846915122f8c6b08d1888d307ec0f684bd02fe043c02a853b0e9e14f459d83cf0a5e04b440340e381ea043c02a81fb0a7a07b43a7853b1b4211a40bf8e9302ba038c713895b09ba2cec1e786810a5e04b458f846b100e39da26ec4691d2607ec0f6817f0e8214f43a7893081c7368401984691d2603d40ae81fb03da05fc29e894b1d1a11bc55987ad0efe2f8c0718b2a88d307ec0f68469021605dcb33446989ba1a9c6d08e2712b625cc02986d12c223aac73b846908ee29d226ec74f09ba014c02c88431c4e597451f44dd83f614f40f6897302ee13724b9c5b50216001c6f14971acb63dfa4b4c10f00aa3f241f98ee327ee3d4a4b2d4950fb24f0c2c48ea7295a3b8c2ec8fc91e99257e1fa8db71ba225841fb8dba801314f429d800892bb3f447d98e2112c240624adce8d2cba389a4a9cc7d12a63dc472f846b2cba3f9a4a9cc7d090611b471b965d1ead254651c84bf099a2c8249dcce7098e2c3a2eec4c7163d03d60f681fb01ea042c0bb8da91cde07fc29e81f52cce31fc49d89fd2cb601dc5908f1b00b217724a5c7410a7a1d3cb2d893081eb39bc6d481ff03f614f40f681f51c62252c63f80f509b1253e01a8e1480ef014c22680772c0903d6718965d1e3600d4353894f0da2)) (q (ReplayFast.packedGroup 6 0x2f9643c8a1697c72e6ca748cca97bb0d44b108d04976f360c00f896c976b0d046684bab8f7e07e2465c8cb2891285e04f82869353513c50b946d0bf51d0e3af8c950a91170e60b843f97f20c2c5ea4241887e09045d5401d8b9e59043b887432b7e170c4d481ff00392eae5d5957b0f162eacad4889f087e0394aee84e31d412ece5728c41061e300a5d8c40d17a92ebe06f80dd016d2eb616584109757173c21f863f8eea18fcb20860a941b283407a4ba5856e563c11a4447868a111a5cccadb17aa4bf46094b7f8ee21caa487c4bd1bce243a354c33b0d520ba2054cc0d0152304a265cc0d1826132c60b4b7d824a04b40164b3998320d1c5a84a9f8e8a2a7a4bac12b024600b2071c03b01c5183646d8b388c17182c306897483f7062c0fd49b18a2630da354c12d136108ae11586a91742144469e450380fa140a08ec47502392dee0f780a50dd5127646d849c96f3118c0dc430786f61bac01680b702060c1a4ebc9d7016d2da628e8b9496cf1d7ca3149978402265a5a1c2c729891a161de8684967b010484c433d86d60b1c19e4b3983360daa59ac0a100fa0fba598c48329b1193e268864e965730e4a1546e38dc600b4087817a964f19248f54b138eea170cadf86390dae182c48c4afb97623632352c5a50d491df65838b270efa2bea583ce9506120c3c6524afd997e095a578c43505c92ba6a21937715592b86110837727be503455645ed85ca00241b541f98bda15e20f5c1eb03f205da566c2c305c92b2e3b2875b1b09260e2c5858f1306481a4ffc5910e36064237bc33d0dee27fa55ac59105c92ace12d8aad8b520eda17bc12b05ed2aae0aa8b7895430b1c1b54a0f8d2e0f3a36cc74d0e7e1b6243ac6a310e91bee37b86fb11d905fe0bf8a0e953f17b42194a8b8dee0cf2544c97d1f552a06661825c801b1d440fc891f001929f689d9293253a49d49d494990c2d29d62d886d70d32095a525c5e9149529b63b88638832f065c05b80ff0679275e00f89d694cf4ee4a984a4b865e0a0251cc3c528591fae1f087ea800f001c1e649f386121fca38ec71d13e528de0f4865526ed23a600f88e894471a64077439b8ede0e6a50dc4bd1ab5286624585fa942f17ec247944e942b288c1848a6694232a0c514830914d9283e37b857891d300544744a0d9aaa1a7c2bc473585ba1cd24d3c9a71a25282651e8a831546532c5544a03a02212fc0dc492595062a9c1858a6c8a1b2494286850f155128061088a2493ff1bec2bc49fda84e10024fdd5971c312556459895493f313d43d749f788f2123c88249f5a13a42a423b90a293e71c8c07a49f19c960ff24f6ccfd16620c2465649eba2824acc23d92a08d431a8434e857893d301f428349e78ade0b522f3c5e701e9278e087812e93bf246417249db8bd6509c48c943a93b3375c97449d7804a053a4eac10f05c9264601e862f132124564798914939f471488f848b23e927360848494927724ec67448f191e248c24e4c8d10e5522ee0f481f70caa05da255c3c91f0212ac45d80b68eab1b2404180a48e871d0c3aa86389377057459249b982d605c405b49b7825224124d9c389071607a4a8049b1824a020a4d7cfa91f3126b650b874501dd26a6a6f95ca934f326c1868b1a91930cec0f881e91192072a4d1c33b0ee2220c31c48e9804223a24cfc7450e761b5a4cec06319863ada4ccc0db1ff5265e0a780b6932b08649b749938d2a07b24c8c59b0b023b424c2c5811ee525f60b68175016d25d648c94de92e7236c05b497181f600b24b4c8b30cd125966748ca1061635024b0ca6b152e0c2c53f495f941257124aeca4d14920c2c52c495b86f20d54197877b0701254e49787dc929f1b7c25d494b814202da4a3c07d0a0924f61528eb083fb07ac0fe80e6885b10b4527493587fe028c146493391661402498c05f063a022a393c73d0e4d24be01c87b30f4e3c0a438c09f10e124ae3ee8234924703fc0a749159b160b9247ec4ef05c92396b16823487070e0c5c1487b993232dc5a147878f0e324c1878afa90c70d64ad1470f8e221c3c997442d981610b4609485b835616240eb48558b124f449ea89168f97210c2a787ca90934f5436248478b1216348c1484381b2202e01d90870f491f2e06c80951ba61e923d6c6df09691eae2f593bf12111e9601d937c8f13211c2694787861a1df61858b0e8eaf1d443a186d88ea71a5c0a5474f8bb258723a4d3bf120506ee2ec81ba85e30bc4674474193560daa393c74d0c791c4e01c87a5000519a62f383ee89ff13fc33447079166141a08ec0f3035600e443d87ab02391b762038c7688cf020c016846707cb01f41f280a48dab42ac8d481ab222d1aa628e850f1731066e0cd8197005919de42d8e628ceb07a4a67465d818a02ec220465b86fa050c10c812126de05dc04388da8cab048c09584948ca70dcc09a88548c9751141fe464184ee066ca7682a680eb147c03a463180d2019405b46178c8e2452302cca1061a2c8a2fdc5fb0c0a45cc244914c8c0b11c423991548bf724ac8bf45dd813e02da2d5c6e9068a12ba29fc53f0b5605740ab91168b5741140ac90328a7f26a4828453d8d0a14ec32986550c6618d407a453b98461a12035c589046d001e003806a8a4f001c33b44e9800e16aa26ec00711f9099e00382668987001c75944bf800e) (q (ReplayFast.packedGroup 6 0x280a255c06309551c0e3ad870293b708c44ed4319861a0c623aac0850ea92a7e3a68a9e93ff1c844ff41eb83d62ba229ec5910a790cce04f833291b30dcc46c488b988630dc28b8b568d431a844454a5196f634f21c5c38b1c660e22217cc1f14a229542178c1c835b393c0d781ad2135239601d88e4804f009c66c4e4fa26649c40d590c49c93036c06c902c9c8b262c93f4e4396f60c0a49ec099127905660ac815d207539062528ad085430a84ad54e3d84962352445cb7b0d550956ab482550e9a222a3a8c73d0ea11aee9c693b30d6e1aec9964e3782821a8435542d385aa0b4c12b4e2b9c56123423991609bfb37f401c803f216137f688d803b2141009e6fe80269c63446c8f0847b23d538b6715931708f64592715d16b263a11d49944ab1a2ea4cfc23d9330904f09345584513849a209a286c50d0a25070e4138256837b070c0de82009c4f2a6467782b11a8d388600c94e29c372bdc1568b4498ff00ec63f4e0f80b6383a70cc26d15751fae01680c90fd5385633782369c1f0a5c2584e09806a01c23c0ce610793526c3c04127824e031c06583c88f031e04661855d28b1380e20490e0886710ccaad4dfd835a06bc8504dfb83e2109a55dc49505452ac614f88268a272a8c55d851315611276096849c9beb43e406a90809be325446f6cead00f53796118824f053e264a6f1d06d01aa3f5a6c2cc951bb917ee25285fa9a4346446c24bf38ed601625dac0d521751e06a4d8cc30f022fcc15149cd854607c40fb89cc831708fc0c54889892a0a9a1fcc3f9176a222418b834507f110ae6a38d4308563482565d14b29b2446a455c60111551d7e565875f0ed2361a064c0c50191019603284249ba7040c2264c95838a06fc05b41b7878a50c20d8c1b1036d2ed65da8cee836306c464a84891ba532560d88c9525d506de79c81b725da11ac99c4ddd802a3b52506c03d21611d463a2874d0ea228326e9c47325b925062f4833112821132568c8b30a1127de2e982bc93eb27d44fb8ad121d1360e5ba830b173d310606a8c768ecb4f1436246bd8eca3fc43b286bc9837050c1e942298452360c60d4bdf980631041858bde8e531bcc3944dd18ee2220c31e4d378082386a615c771139126de1b189b697b32f64615830b17f9177604d85dc983708a469b4b538bee4f540354677978a309c5a98c1b0cee30b26dec5d9295935e62018d7907f936ee1868c8899ff4ed486747b997aa1ee460b8a7117f1272619d89c8995f32bc1848cfe9b7323449ec44c3894a130a589c33b162536ce6d98a1e9b6f33bc5948309194d357e1988d5e9b673db452646198c322b6a6d7c5d9142536a683580d521c1368650f8a5914aa10345244bc9979233a22edc5db1c352dee0fb8b7a95bf42b456f4a2b840e28aa6cac5eb014625a45064d91a4ea3b248d14ae3a4f63b248d446c395c61b0a22fc3c508bd36361de885e9b0709cc2bc4d8185c2591c1744ba38c2223ea4a8c951174521262c48849122d35e61ee852e8be717cc48b4d75a4d23b248cd4d69a0be055c89d4d5f8bd21bfa1e3ccc3078d35762d3842694c308c45304d5b83d251aa6aac5e307f9105680f84149aa70e042bc4d3d8d420c121e3c8d5078e36cc2d783049a6f53e42bc4d35869a30ea695d5e507f90c06350830094c3298448c4c9d802e201a530c5e50bd206924e0c10305a9256e1a6895a8cd301444e044fb88060ff427d866887430e8464e4a5d94c22972593cb272329348e1f2852e9a3330b45fe834716a5344e65b891698bf07bc62f41c7838e070405b4a1980fa1422183c699060d26a608287ac86f70decaaf810381fe040a2fdc9a90bf6123450c4d098ffe0aca682c62925d1340e146829306ae58822f3c9f905190d3e484834f2c41178e2f185e69a0335741f74ba397462c7a67ed2db1d9247aa67ccd83197d32de0218cb699ef07a42134cd9a57a43e40d4916499a755446614cd186ca26b2407c699101d192e2b3855f0c951eae14a87aa9993246436c4aa185d22a841724cbf81ea36c47334ba18a3614645d04b3d807a2cf265bc03b007e4272656c353044932a60418d24994b1d1c3328830993b27c42014c3998720a324fcc3fd13f2100a64cc71d0ef5325623893349923160c0eb4c8fa75e2e6a444c34719791cd6444873496732ce45fc4c85a5a63b248f14c818fe20aa263fc05b096131f610281130a3e124a634c6a111153196919840921ed231604a88c498bf079c0e54ae184b22b82470c33b11c1048610c812080e71d9c03948fbaba223ea47cc55f11f1208e19d88228f030cec3c04acb8ec62b2a320c20b27910b4e0618640828b05141694c5d82823b1a232c56108c907ee11f81fa91b314dcaa64037806e236208fc035023d197e1a2865e901f523440748838676220a61ecc3d226a11bc93b4bab86762eaa61ec46b090a44f261cc29306a258841fe464b8ade192a618c28d185e0a1a50cc47514324b8a617c28d064e0a4a612d1a329b249d2611c03b1bf9222ea46888a97bb469ca6c927896030c2c580491f897a247a2a2cca116460c246744103820602da120c54504822f741494c0fa6fa54449e84bddab525774120828d2b520964a398bdc97f70cec04146d78eea1b5a4acd1b90fe6142c214895891a70d8c4698f0097c7048c0bd482b9a862e6c674882b17c5) (ReplayFast.packedGroup 6 0x234aee8259019e400448084e3025e06c496991e321ee485c97c9163072a163ca6c81d700b6044440641019a0a22a40898b4e81ff577404484e3028a03fc1208a07010a01fc016800d04b2395c120894d0592033c14187090112240c6978241019e2af408041458112240207fc089120200340fe8089010a0904503807f005a253412c80ff028a0c7c135829319f60d5c197877b0e922fac0c841b1811209042dc8d1f103e0c3c75040ff8482253407f94bb001a09044a682592aaa5774a5f40ff8112021400689310482281c03f802d129a096407f8459051a0a1c05f8db11d6e13ca07fc241129a022427080ff2975040663291e281ff0034120874b0112096405f8ae9280a525c11e88c70ef900361208a07129a022412c807f010a037c21e81b1051a00341f98b3501461ebcb148baf005a1b7c37580ff020203dc29d95b313ad003604481b1051a0a4c21e90012bba037c06e84290482281c4a6825900fe0214200850b07ca2cec270800d06f600941368bed013e265c233821f0523072421a421fab02090410f8ab50601087e1468265067e0aec16c8b7909da087c148875f0a86226440c959318ae33041568cd688cf09043918df686f70224270800d051a0904503874b129a00b41bd846702061a9429d897f134a326465f453b848236c468e82e487cb022421e900101be03741208a0700fe02141f2802d09c600344d44467821e138c00643e58112096446a843d2bba10040d8828d052640040428241004a09b44bf964b0112138c00682410e96281c4a683e50e3a14ec0b343e58ea216440b341b183620d6e04484e285ff53f457241b184b2395c1f2843d20020224aee8241140e253412c889f0362164411e82ff05020d343c542ff8112227c06f84672af24f8c39d86a1069a0d6c33b88d505fe0b5c61e46a186fe033c528446781121e2a0d8c089113e090421e897f07ca400400695dd01be0374503874b04b201fc04280cf0ba2169435087012af21c744ff8e2b0802240c48488d506f6119c0d88bc48d430f9412085d1129a1a844ad82808d43037c044808500fe096421e95dd200200341f286a127c61cec12080dd140e282c1a6835b0a7a19da528cd6714a253647014a51a3a21f948c4467781ba01fc0428677080214bc6918915143119de21e8429011202141e883f30cee06c46c58a6e94170904503874b129a23541bd8a5108ce0fcc29d81b118191a86044889f0482281c4a680cf0ef60644525870912060c0435082d705b20fcc4868aa08e134aac8d39279219e488c2c381d887cb10f48008089001a577406e8241140e1d2c4a6825900fe021403780cf2b46227c505877b1cae38b40c883e52556469c5ee927924de433c7158c3f11521c242c3951503ad0f964818c6913860a041f286fe9c5b022444f95a30f1608f2505c2411c5a36c468e8a0a9c5b1c04044889f019e1e2c715d2ab234e49e48678587295a07642ec922312124a226fbc8630ef537d69569279234e517c89f47e58b42016c3f244d58b42135229dc5910a7533e6149827119f119362d3864c9afb11c47704d6b8cda506ca704d67a45a53648c74d5f8da214f2032ce6100ca095a692cc15149e10c460940cd80ba0332690c3c309712ade5778ab7144d345e5ce8a3b05622e0a684ca7f068e2a6246cc6e911b11a463488b9e822f045c68b4c478bd20a0a5fdc21b03a204940968bfa987f300c82c8c3e8c3b022444f4271851a0904617827104d635f430e8cbe8fcb597c14b8d090fc930ce60991b917f130267158e2c94071d345014bcf979e30241568c46980b30cc6024d0d811209045ea8c1718262b6c4788c149a0718a415b4c29a67a47d4883881326152d6621e85ac969f2d645a74bfd9a4234325e2c24117892ef61618d5f01e922a6044824111512d261568b4906822ef226ac29700b6135210fc21f1ad52f1604c8bfd185236c41568bc497f72fec64a4a0b8e7e282a5f1c13d17c530f65bc82e492f730f44bd4cfb9a4a02ec4d24c7b98262fe426587f289d313a41e64b5d9a06100210fcc7b19f50226044821e88c7118c1724b4196824ee2559cab304c52d666fb8b5885ef2f646b1421f843e038405e80bb17ee05dc27582f6962b2c5428d851916b934166b38c2896af3524677830b194d260ea7b82e88303260c0c04b559fba4e7a036c22f00da00b258acc430a3e2d5a250c4a1208e20c210ed27b043a450237bc2d90ded2a1628d844894b31d4425d49bf937e2964978858525dd29662be857f25e5279e68292e6864f0c9c4f39542940316343ca46f98b0615fc2be92068a0356cca1382850df21402445cb55111510e621c8a00841b10e458a820d150904260fb8109019128ae1028a2a851709cc145464f94922964345864f143d2c5621c8a011629193e52a864f14b12fc65ab8c43068a2fc26e1c24b2aa931266248a589b3b002cb1f4c4998923112500c215140128ce5248a59143e48c452a418594a628cc5248a5b14b2061450f4d6397fa1fcc6134ac79ac62b1a69ecec92269336684280d521fd285e0fd825688d711ac88e49d7850e285c04d89d6990303548504c379c9237d232ac1e903ee19540bd4c1f9b860ba22dfc5831b3a16fa60ecb7b016107ae12c81ea866708c41994ae98676320247cc33b11f10a862f282a092e308cc4b84a038e7a)))) (q (q (ReplayFast.packedGroup 6 0x51e0a3848508d5051e8e1846f223104962c880f511a21a1208cd55500cd043612c955481d308fcaaa40c1849615441648a37016b021c24a409f87361bb437788ed144501f626882111f720582014ccb716790036aee800d0052027c03e95ad01121862014c09f023203a4060807d0052037c06e8429001a17342e3828d16960a4c21e814707e602d41bc826b065e2fb413986c911da04140c840b5851a0994ad68cbd0a160cfc1b8853304822ffc27686030a92226440c80b517222e145c68b732b261ba42ff82ef114d02d612086030a92226c3e288a50a6602246a68187172e326c58d8cf513a2274c65884490072043405a409f84b2003420883930052037403f808501be0c1c04f80e9001a56b45fc4119801a0464074c02901be0374044800d0b9a0964120812503e624dc59f8ae5051a03a45e541f3824a090469f8125182601f418481250052037c06e800d0b9a096403f8085051a2d2c15680e9189e07cc183827511d903a603f808501d107ce5d68c4e813f0a3413a809e824b0964014800d024a0e4c06e807f010a037c1838411048207cc16588ed07ce307413a8c1483e70964014800d024a0e4c06e807f010a037c18384110b9a0ab40f982cb11da0f9c60e8275178107ce6d887990fe1049603e8089001a56b412094410052096403e80df01ba00342e6807f010a0ab419d81f3051a0a4c132812501d30df46d887f104da1d343a380e90d92041433c8664824b02245778309024907ce04480991b62025c5694191801a1a4c2b78293051a171c12c8c3117ca0a1c33283790d9a09c20a3c07f010a100405194450f5e1b244b4845d128d0496276835117fe312c5af8d4d18a1030604488970182003408cd5ad19d10306044800d2b5a085c1088b0e813f0b2c4764097843e0ab479840918b1a385203ec029087a096400685c7019e400403e8091012e39b453040978b8e3b2404b8a608123024404f8ec9243d027e08c854f0b1e431c905927301261352048d0ab230a46748c682970f3d01f6014900104b2033c03e8091011a03048559185233e46748c6803d013d03060588119184642fa048c0cf0112024406f80dd018202c408c8edf217e043c0eb86c90346170208cc1d9218e42f486480430b42383a060c0df01ba39b4087833b0d91024604890ab230a467c8c68011013f58dc2d0805b0f46597a048c09f0162076404840b18b1a163c93f409fa45244a4a2f921e8123431c86b945f213501f605882310052037c06e807f010a02440f988db013e21c4196807d13aa0682048c0b1046200a4800808904b2003406f80dd00fe0214060812506c60244183802d122a044408c82e5150e040c04b94d91cd9046608784db0ead024611882412002003404480cf011a009413a826d012223b43608af101be0374044800d0b9a171c120866109de0b2c08c841d132d049601480b1018240040448259001a0374ad680cf284e380404680250122049417281470cc62a1c5e24147846217342e38089048223b457485e50bd204646fa890f064d049614884008183037c06e8089010a0de41a989e31de902c6118802904b2003406e8293016221e40608bbf04fa23b2058c181019e509c700808d016246b485591af233a46848cd803d0bb21fbc05340b1846e1f743ec87a7278602c486a8dcd014d02c603b90d7219643142ec9370812337ac73680771e4d00a6044800d04b209040149001028e0644058812503fa16e40fe82ad0c5a0244116d0c71d9242aa048c091007a00ec8ce4091812246148d7919f233a52cc2c587928123083c1b78563019e08d43ea87dd0fc21e9c053800b011a024404780c1067e260441781e3026a090c90841fda53a4a0490691a3219a163415685a118fd04960c8808904b200340149001028e07f418e8e2f2b5a171c12080cf103e4a74940920d2346433493a858d0b423c443f2805b00761f7491084b10f4e0a547f280c1024a01ec49d9294824b1b2c3698cbf19f225da058c191001a00a4ad68241019e02c440f91a324ea0ae4ac78f10816302241208301164a06440378259001a00a48008147063a02c40fe8e2f0b9a56b42e38241063e0dec092822d067e30143fa833b018226ac4c9827d285108b63b6941f026a328a092c1fd1c5e090410d80e701761aa419f87f312b21314092822c86f70904006802920020c740c8831f0eda01bc12c8147016207f4717837b072a0db41b18bfa872b323c97e8b7686f7090401481910eda01bca8a8a4518490c7e25e84c700f634ca180c2411a7d087e04482410f9a2f820d8c089048216e440f8309123a022412085b9061232820c8c259001a00a40a385cd0b8e01fc042819107fa08c405185eb288a27e401684fb0d2a0b443324191863a02c4ad68089051a18620a3c1fd0b8e1b1c366833b1aaa24620a2c4db02231a5c4a740ff8b1a08dc3ed88c30ce25784323925681830cec17482e101f61b22014c00d0b9a07f407f811101821b6401488310e9a022426d845b05a23292060c00d03fa0304073821b01fe00a42e685c710ce066473481ed028a116c0a384690dea394a0a2c39f07be23b2088c0290da21b1c3668111073e0ef42f188ec822300a430940ff810a01fc0a2833b0059003600695dd01fe04440a2c3e107f9044607f80bb001a039c10d8089010a090450380251952) (ReplayFast.packedGroup 6 0x123488e416598a6098a09bc1ad1c9e43440d49140822f08c4ad996210a05020e0b2813701060224042807f08520c7408b800d04ba330caf183b30aba0a3412b94b9292e17840d884bb23fa06ea0d8c6972022290a0adc0bf104504de0069641001a04dc08b8429063a01fc0ad81b1150212ea0d8c0892021056e25b84b50b5e0f2a09bc083010a01fc214831d022e00340ee95ad0362056c09b8241011210a42518a4506be16e464791fd022644d484d91371322450a0adc083011256b40d8824108520c7408b85b900de02fca5c899d191e01ec52284bd0856044c0ad41dd8852020c03f831d022e00340ee80bf133a0d6c25c874d13f252820eec429063a0224271813789e60972041c3c7048210a418e81170d4602241818233010a16e4006806f1bce3e2c25e8443020e020c65486c901ce509440f8203191e179c1d284e32bc6267c5a0954f0526142c19f8a450226124443987c90f8206d40ee88ae822f09040b28117026e06c404485b9103e0c3c68f86990852003418e830305260b6426d86da82cb090455e41378482568c1ac8abc822f090408b8c8f04822af412084c508520d7a08bc089048216e42f9881f041e045c09b806f157a10ac41687bd12a20592215c241103e4eac276842a8be7218c1208223001a02241c884e116763e5495445e1a93e06c22e0cb51162a30b428e8c268b43086448645519646289c2188b248a9f33a42188cea8a7714ec8f38581238114ee2c1858f25ad105e4ba956087b70fa455841bb85ca3bd46c5404fa24e1684893804f07e2457c1fb917f230642a442381ba809f0f6c2a8904322d6013c8c1862d0a75013e8b583db0aa2410c2e090a901ae013c72e85930da6153c8ac8b2b082e169c893884703b244b456694448b8345ac8af83db0b26153c8ac8b2b080a449c3e590a88a9f0f6c2a8854f2085013e8b583db0aa2410c2c9804f0ba2169c8ac854f80a2460c85480d71a161dfc3eb9495224d0f6e854918323020f6c8b58627224e160ca4a8e292c390f6e2a79127230652543ea93752302160c1ed41bb812a52540dd85d9043e145ca56453ba2f601bc027914702fa26ea027c53b208642a406a80312306187c8938847292a1f543ee87d901d61e9c3ff82b7052a284c0ec8005014e15642e9912d011a0a1c1418317185e0b1402745a19d9245522a7c3f122bd14ee2a89181224e160c2a790a922aa1edc3ea93750b4214ec8c145a18aa218ea2b1d37b2c3915462a795dd22a9153e76491268a770fc48af83db8bb2025410f94ad07b60fdc28b917e85db183c176450f8d36255208acb6d0229141e373850f16cd13ee7898d5d0ba113ce7308afc89ab1dd453a44c7898e391495944c7898e4a8423b927a898f262c239927689631464a6c4495801a096a0c5c00d03162eba237c80f166d062e0c5825c88d7249c4d88c42884334742c886570f7d107e4d78fa917ee2fea0a3c1471b910a8620f82a10841119ea6c9045233e19a48d7445d96921fd222dc22f02060bf44a5802c886f066ca14441d92460b92208c647155d0f9619d867f11950a5e14b89ac87c352543ee87a70faa4dd401d85d9012a0f6ca5680ab09ca1ac21cdc1e903ee05ea1cac6b52c010dee2d382eb8b223a22123c64701e61ec44618a5f023619c43ad815505d507ce01d81f30ab252b2047c58d27f1013e02791990076430a027c08f2412013c932859d2332091c92e8013916a004a027c08f24120dec82d804f2332091c92e839524a2163c4cc4395ac220b921a7c7a50f4e1f74ae2433181b61e52123c24724cd0a6e022817323f9091e8cc808f24120cc49288f110fb24f0c3ee883d0f4e1f543f0937329b2010c14d9265072a0fcc86192630f1a35f423e848b243a497c93091310462028c1cd85f7295a187c2aa83e1035e146c92483e5014e002c1238295069e24245ae8bfc87cb023c90480d5055e416ca598e7f24a50f8678887dd0f4e010c2c7800329f60abc00584b087373c1c388851f2492000c06a905b008a05cc47981bd23f90e561989251053649948cc808f24123c443ec93c30b1e49549e887dd0f4e1f549ba87e121860e543fb83d9055e416c20294b32002494a198d19907e20fdc861926724aa498c193d4950b12176404a821f0faa52b49ba957685374664198925107e2499c86192550c521d3a047c32724ca023c3149266811f499c14d808f24aa17648cc961d2185023e04783f124ba0364861429ba3320c9c93285831d7e4942047c32724ca499c11f91991e123c1492390c30c52160c01d87b703b20c1cb0e87dd0fb21ae435785d50bae1e9c3ff8739014e340c3fc808f05350c9e8cc90c3007624ac861837b20b603543cd83270736494a193c8650f4e430c1bd905b01aa330c202832724ba499c3168436864f0cc492890c306f6416c06a919907e20c9a1cdc0511a150e56861832723310deeaee925106633b248cc432f8f4e22c2193c7a524a90c7e0d5821e860f5254b0e87d70aaa5922050c0a115110c062c886d104fa217a165c33b11a507e637981f8852f0cec3b785c70b9a1ca2148c73d136909f638f8719077a354a139c90117d509c62c485f2805300a41d6426b911e0eb2121c3c71f15087e01d85e1276107f61538eb083e7163433789168323360417082cd06621e420b0c4b9096a1cf43a28507097d)) (q (ReplayFast.packedGroup 6 0xc061bb8300824b0ddc092473986ee357a274c37709d11ca61bb8bbc8e470ddc55941b786ee06da169c37705a51c761bb8d848e2f0ddc64a471186ee374a1d3c377074d1c261bb8c1a88bf0ddc22f470586ee36321afc37706bd12461bb849086af0ddc1ab46f786ee28e2081c3770205071e1bb81c68bc70ddc2f1468586ee1a12371c3770dc51bce1bb871c8dd70ddc4ff400786ee001a373c37714051b961bb8aac8daf0ddc4dc46c186ee25f235cc377132918c61bb863089570ddc255453d86ee14f2293c3770a4d13761bb84dc84cf0ddc13344bf86ee12fa234c37708d1113e1bb844e889b0ddc22643d386ee0f4a1e2c37707890ef61bb83bc876f0ddc1db45c986ee4dba1c7c377071d0e061bb838085870ddc161410586ee04122d8c37711dd08061bb8200834b0ddc0d2410f86ee043a07ac37701e902de1bb80b689ab49a4937919b128649b21b5c377053e149a143cbc1149e0abc60a426983ee41fa0f6c3770bba0a1a011cd3b04d224fc0f6826900460ba4368877506761c1434088bc80471a64134947b05b6008a134c08904d107b604481ed04d331d475841ed86ee0264a3d82d90d322d0c134833b0eea1b5c2e485b103da0dac62e826901121a647fe806104b213547584249841e09220acc159121505fe3a2817e8c0308148914413802e00940fa42e7802e104a039cb1105ce01ca17cc82d1052204440c871705f116ee44c8819066916de4bd8bdc8a270ddc10c89728827009470c437586ee05f404386e280b308241b786e91e46147c02c947105de16ea17dc2fb0bfa02bc679434786ca19fc17441f58a2623ea05acffd04961d3412d82a9059202d2078c51d03e901f62688641113a235c30088a1113214742998763061a3bf4345813511e2104caec936306ea01f42ce85b70dca03c20ffc3770b8a0cec3b881ff068d1ac62418485009d1abe37b836a854355cc48482a08d53003407246a5a80a02b2141c37705051a86040817688f7191c23d80f31f850dd61ba88aa8d3f0204043819a8d3b093455d469b8d3637a458f469b995e2cca33bd5e50ac257d20eec1dd169a2b1a339c081010e00b21bec04502e619ca1bbc37d06ee02b2339ce21025d07ee38c871f03f519be2518e388cd3424c06a910e8cab06ac849463981aa036c87e46278b1600da123c24708a5184e06d8cd88c1724bc45f45f3823202b22f3c0f316a90fa61f490da8bc34194848870d211d16e6201840108761eba2d7c35b0af10fa6886870d22150f6e1ed83e9091a11d499a45498ebe1522080c24102010d2e158834a8aef1614244870b0ce50d1e61585cb04fa0d1a287c655055113ce2c28c0e898b1bcc395428b8cfe0a2a21bc33b086d0de62c393d0832f0de40cb44c38d3a2f6a1adc57706b50d5e39d835684530dfc11444b58d3e348221cc29f176d083621c820c893b082c51542d38252127200fc01f05a512461188d94888f5234721442b86fa37921d3c4c314710d7e3688d8c86b715a428743578e8e25021a3c33b0e510c762bc83e3175502b60568241063a0a4c47a431d815a090447a8363015a08a412088f5063a0d94677431d84522e0c18e851f19c90c76056824104522e0c19f88f5063a0a5c25e80ad048208a4675875d01122c3c0c3897919ca111c089862d08910c76056824111ea08a40448b0f17060c746768979075222641a88819197a0cd69ed94e8863b08a4056824111ea25e418e833f01122c3c1a88cbd0dd23ad4672431d9706199c1a88cbd0db60034072842903250a5e1a88cbc85170d9414b4229815a0904044828b11ea25e418e8b1d05262afc1a894770452333218ec0ad04822ffc47a428b95de0ab45924229855a3152056cc61015a077e2e78b12815b318405687710e7a0d6c637941703be0aac54c8229063a28ec145833512ae2ada19ac51d042e1d9c5a194c514ee0aec3748e6510422064450882911c62bfc9d586b70e290a2e1ad81df055631840568771153231bc10b941712c229ac9f58a8c845306240c741df815a1cec39e818f03be31541a8822912d63132114c35b18de3184056877118e6085ca0b830b27d631aa0efcc61015a1dc4639835b18de505c0ef8c6a815b063c1ad80ad055608a42768c72845331846e086390b960d6c05682ab063a2d944c6898f0c7a10a40c78c6f282e187c19d83470a3a398c8de8d0729e62adc1858c55189a0d441458e36815b063c0568a7704520cd41b48a98866b0d6c637941703be2a32114c0ad14ee31846e0863d0852063c1ad8c6f147613b454c8193a7b60bca056cc611b8218f4214818f06760d440c98a3b045202b44d1422986b631bc0c78351282e0cec54c8d090a3a46f46838ab712c23c3419a89c304a225d20c9c18f06a231846e0833b032618e42e585c5045102b62e5837906ae02b44e4828b04f90d6e630835b1b8229fc0c7842b074e33bc674821509220d7c06c8bff17060a4c146835104ca551465e449199d233bc28c8ce486bf29fc630835b1b8210ac6748215282e063c1d38cef0eb6271c4e2861f0a920c741af8b828857063c215844389da33ba215cce9063a063c5c189c718c2187c4e284291cc60d7ea79946919790d6e19d8c612b96173c305431d97fe063a141c5dd050507761028207041228920d8c473207906b654d81ad224e11d48f941ad88e6) (q (ReplayFast.packedGroup 6 0x3874708826b1d1507169e38f20811f067400380a107e638746f98dff0bb23c8442b93750fbe20d445b93a91bb61f9400380a108ee120c7038e0d1bc2001c70e80a126e237bc0e4829b011e364a0cec54b000f028400384f1040215ac2a6819d000212340d58953114506760ce849b0e161f042b981c509920de433b849e833b11fc0ce4379838a132438587c10ae60de424d847f08a258442b643798a7258441ed856d07ae15c2100c00709e215341008ec90ae508061fa805b099d07160e28573037e133c29083f50ad506fe29c81bf0a99071601e83ae800f001c5c9419d912a3a2a045d4951ce9016e29c81be800f001c050853900b6022c0ce87cd07823d720cec08b000e02840ce83f7038a0fcc7a541c58a7239d40dfc3d92a76215a0cec58509060fcc7d7408b8142001c2c284d306f20eac045853907e63e1c7a5408b86f20eac05080070b0a14e401e83af091e06741f9808b0775067629c83f30895032629c853714d1022e1bc83ab033a032426d84a3094e13d414d8045038a06fc3ab8201011513d600383f30142161429c8f871b6a3dd43c58e808193067419d80fd0a6a14cc09580c90dae13e469c419d8a7214d4299819d1ab10eae1bc84d300b6028400385851eba1e4401e83af1fb20eac6e284f5053507ce35a81f289eb1cb42998bff18850eae01e8f7d07563e8441a84f5108212a47c1437989a60de42b4c86b080106f619d829b02e63eac0de88f28a470f7469c43798142001c26983f30a66304c386858506f20d647998f7d1e690de629c85230c0e15a41bc46079d923a022b4c03d0a7214cc63b82b119d1148e7a583e11ce9134e02d800707ee14e41e0ce97292a1f549ba83d90fd9016e05080070b0a14e4385848908e612341e0805b1eaa0fc4225cf871f2d0f0623f84890e16161429c8f5907e23e1c7ce405b800e0284385850b0b0a14e402d83c108960fc41dd444b8a720fc4af285612bea3e1c7ba43c19e8a13d4200405b8e16161402d8e351cea1c2c01d83db1b5a525440a83c087b714d4299829b03463a421e0c5390a6e01441e0855507b5016e1f8853900b60eee7c38e3e80b714e402496112bca15842b29431094e016c7c38e8080b714e401d8f871f4e016c76183bb1b6a0f5e45c960487770a6c0308e2311b6062a003c0a10a7214d40038f6907763a8c1fb9003091a39641f896111f5a403404a844b07ad114629b85330d661e241dc43bb800e3da41f88fad08a2164c8068ea30f6e0eec3ea4451812a001c7b485390a6a0f5c42988912bca39643e583f720050eee9ba8238800f00f40038ff50142120c29b85331c0a20ec44084d30d6e3ca2003c0a10b160eec7c684511fc6128c27a8fad0f7e1f242448e592862400cb2c856909b613e40b8800689eb128c207887c88a302842c584770f7e11447d6886d07e620ec303900287771e8c806803d0142162c29c85350a6e14cc7be88611f5a3f8c27a90030c0e122441a883b1082224425483bb0a46373c02681ab001a591472c44f58a6a14cc27a47a3807a02842c585350a661e8c7be886109123eb47f1900309eb13d469c47ed87e23e8227bc79f27f506de1e281b7287e129427b80f48fcb3b846f047cd8906403a3e5c5350a663b123e4c48f0f7d1f0629a85330c0e122456a47bf8472213474347b18b1638149f388370aae4daa3d1ce050f3f1fb41dc47918912123c72840a18142405a1bcc3d926ca0de2050cea901421e42254c5390a6e363a050ce1f014212a41f887f71f611e4e14a82288143375405090132bba1e467648f6e8143387c25480a11ede0fdc1f89007064e3ec2050cee51e3d027604e80a080b7166c29c853700b6245c40a83c08f1b0eac4268f208f17010c29c853700a2245c40a83ba8bd317a423444078b1218b406d80d9204a408c2ec84070bea22dc46093750fbe201448b433180a20cc23bac22d083203543ba919d233e3bcc8d647759d9249f493985c98b123c7220cd05d1d9241121e6c00d15861b9217ac3cd08321722171c2f50eb60b8a300c03f18b6245a289c59304c5072e19d80870102144a0bcc12902f208641b181ca8bbf0a5412445479b8218f22a0c02d08b2251a124c24918190cd608182e48493062427682411a521dd463580890546092458f8309193d09262a38bff06fe02242ef8981105a20bc41487bd1142206412483352372349a19ac0bf097a0cd4006825b001a12f404486a917ee37c219ace9d0db619e4411424997fe0c8404482491af60cd42a08e6317290cd65d3833519a909265ff822b06420a8c05f808904821e2c5978ba71ade335465594e91cca09243008265057601bc08581ab054e0b941318625219d1e2e3c686208a8f2ffc1bf80890bbe0a8c120869b0f161dac4c0882f1142240469385470c4208ac3c6ca450852529a3c5d3f117511dd667281d518d50a8e05f824b293e36c4151800d29a91db655c938287b7162479f41fd813207f20a9c15307b62a740274767a06640e4820901b064e40fa3afc5890ebd19568208655205d1d7e2c291ae8363502402781b1207d08265a88209040e29320a9c3db1562013c239916c8057054c0aa802a86ef0ddc4e0475786ee3592176c37705d91d261bb89e288b70ddc22d441f86ee107a0dec377037902861bb80a08bbb0ddc2ee427d86ee09f20b0c37702c1) (ReplayFast.packedGroup 6 0x8021c0c5cf1b810de619d888506cf1dc413c8361185509e6368872509c613b413c43618da2164434282dd0e02187c1808b530da90b368d682cd05ba4512166d2b10da2164416683011aa258e492292a308ea138c0a881ce860306a41b28b50859b4ac40d590d484fb1b44312894d0e960c0213cc88306760d9ca248b7f0b2209f41b082792bee096c16f8081010e1a7c166802d14f21b0213cc36111061dc41b380f51ba22dfca248a050d46164419d827d07ee19ec1c0838d04b209e416d82cd003e012c0168369849a02b213cc27901590d86441877106ce03d46e88b7f289228142568591067619ec1c0836906c205c41f98bab0bba113c126897486c3220c1b394490ee203d450286a306c10da6441877106ce03d4a248a050d4657dc1b0c2df06c211321b3c33b11a10d863b88883024606a41c68241041212f41f285b501ea136435182df05230b343dc41ff82fa0964148888303fe544c28586870cce0e341f285b5048206a42878293066e55643b6896e83ff220c0ff429191060a440ff4325a34e4a9c95590cf064e4a220e5c1cb1d8d0c8e19d87f0805709741318061142d0006000802a80b3000402c430d8002194a135c0010e0508e60008cb0840300048bb41e3800257620f0c0012a79076e00081e283a7000445641d18002229a0e2c7210e3603d20dfcc030d7a301a0d4c52d037e06a45368367185506a6296836716c60da40d4836103a6272c16d87cf2c121004a1381fc837f0d9cab541b5843207346d381f10396510a0d4c36704360cec29689cb03a221dc780419f8a0a07bca2186a1010e251a074ca490d16287c18686a7042202646d08429035203a431e8771033d06a63458a1f061a0844596819f94b6372c52940e994ae3ac421780e911e1067687d862921f906560ca8d431736147c693419597422da469640c98b4e18d49c58f811986096a047c591077a15e2045ca670f01016e0be853f163d001e19d84168003001c0df85331a4e016c04583f30a7214cc68d8001087a10ec0898a931a7e2c8c60982b11b8e33a2000c0c90002023c71f8e590b0e3df202dc001074a15a2003ce71000e00041d285350a66148c20040078a6614e429a8d570192065404583f303a621f400080071a9e06740cf8e5108e211f47238e4d08b219bc71d836700b61ce472a419f8a6614e46a785351aae03240e9887d01160004003848b090a11e47ec8feb08b219bc1b38f830e72016c7ff419d8192000472c848b2005065629a85330a72355c00083a50339032600382dd10ba001c064885d10d600041d28401033a14cc0ca8b9a833b14ac200419590ba14a4285810b000e199c39b81e103b61ccc2998195036a1f0c3e3881911d61c5466e832504ca0a34621419590ba14ac29985290b3e3a3c5f840c985b6067a050ccc31f15022e0008ec90a99016e0478001007a13da000c5370a6634c402d808b1c6a023c0508001038a3d72000c0a10a66001c045805b1c6a023c5cd81a91e661c946a185391a3600041f98f4b087608e47b48d3f10ae17bc73a87df1a250286738808b000214e429980a101163d1402d8da7011e001c29c85350a6634e468d89dd0836065477581cd03d203242c8819c81930c8c4188567096a109c52c84e309fa099a045c00100b6001c29c85350a6e14cc2ca808b0192142c1f88d391a3634c44ee841b032a0c8c41881cd078633da064c05b00020fdc04581a3011e394401c83f11f4208e49ca8eae8117023c29c83f107ee022c01880c9037e06ac8018c411f4103261fb83f10a72394472c8e3f037e2e4c28f8e250b123e1a045c0070116578c6cc408b87ee001caf181c51b89000602d808f0ae6000404580c90ad607160d581bf8a662e6a064c3f5099e06fc278408b9ce2068c04780010072074c6b883530a9a023c27883ff292a509c3ee8d970ab5016e003805b2c1215ca02dc08f000e58246d28e75000e022cb04840f1e96016c7b440a18802103c68d408b800e022cb048f44811702840e280c910961f7c0458f68819303242548ebb04b236b2045c0a101150716050819d9ed23d8c1dc884b0fbe15f49d88e7481435824003408f800e023c6ed88392c1237ca047c10b0a96001c0478e11033a028470b85910e721b443808e1d038a37ccaf183f11bc237fc27185890be2022430f84410cea13ea0e2c5350a66122c020858715b102860478e11038a37e41008df309160282100c54b000e14e4af18d9307e2402c70e8dff108a214479041c5833a023c7088007172611d42458e071be6195c251945129cd0676706808f1c2212045c9408f8a96023c1fb8df2811f023c2a5800708f201042428e071c1a195c0ce8e170b221ce436887190e3e13641c0833b094a13720cec54b0b020fcc70e878d1bfd02863cf8e9e811f023c6f980410a960fcc6ff81c51c39023e1fb854a800f001c0ce808f01420fdc70840a1800e08046ed8e1d011e0674050848d111a0fc46ff4201800e08047038e1d011e067405083f70a423842100c201011e001c70e819d01420fdc1f88e11111a37fa100c08f000e38740ce80a10a6a14cc6f082011b260fdc1f88e111bfe11fc3858f211c1a214c14d889103461492100c007011e0674b088e171c3a0fc46ff8f211de2215a047c0071be6028404780071c22122410080431bc10806050858b000e))))) (q (q (q (ReplayFast.packedGroup 6 0x57347c595131b720d84276895c83b3173c3a6860f1b3628fa0b6c50b2c22172c2e785c5067605b2002c50b2c22172c2e785c5067600140b6c807003200c46dc826102da3704066416d8a16172c2e785c5067618d41ff84d904560f8c22b8578819b0e9c37b84bf0e0e129427f40318b96201c00c85cf0b8a0cec71c84212c7212943b881c509890016b0885cf0482001488190a708ea294c2768270800b584404e85cb0b8a00c40f6821f04f2001407981ab0e25001613c861f009e44942c681d9276244ac3ea87dd0fb221a43d387ff014e1e9400282b7011a05b431b829507e217ac27280cd07dd09c6130827084f311cc23a804e84e309045548a3d0a3a2a8a130c50b0482138c775850c843f5844a9280170c3e087c8928409046a44ac3ee87d90f4e1ffc3d282b70f56457210fc0f3035611d438941edac2247c48b881ab1336000a0b6d1df02da45720e5c0d5216506b60b680d511461f6c46191030e161e0c2ac827082db228c3ee87b30faa21a442786fd0a2e4e9a084c0d5216d01963078b872c2202742e7806505da1364251867508490196b08809d0b9617140bf816d2936183c5c3833b02120ffc1ef85790986019412d410987ea04220bfd3890ee2183c5c387272c2202742e585cf0c3e54946a882ed09b228fc01794c504b6054433a8143039607b4730935b052a08ac61b82b710021ff43cd87a70fae08d485b960720a505b69c487710ef22e1c3939611013a172c2e785c50482187c0b682951b86529c211944507ea4d2c33282cf2aa22ffc1158c3702fe24945d281ac82ff12f411589eb141105b6b08809d0b961714066cb870e4e0334084c8930cea0bb2066c909288a17ac6188664813b0a0caee85cf09b205b4ae6809d0e4e096406685f3097503360b9809d0212100c1fe8d7f05c9030608382e4813b0a0c0b995cd0102021c0a880cd021257740c086330c6a10a412c85cb0b9e171419d861f05ca0ba416185790ba6027419486c102fe03b4083833704f2068c2d083f304c22f644fa8a5d2c3a180410f915c813b05b40ba8081010e090419d94b701820b241638745089e00b404e8baa84f318cc31a8283021205cc17282c305d257340408087019a096425e85cb0b9e171412085b511aa0ca43608209052205fe19d82c30af200b4226817f14f1033606686330c6a042412c85cf048213845ff8e2111aa09e41be82e4819b18cc31a810904b2172c2e28241067605cc0ba833711aa0ba41728351058611343888579004a23e406643378b9e136213ccc2f0899033621d80cc84c3042425e82e505d2041c19f8a871ac506de04785d3142504866618259024206dc0cf85cf120107c656d8c1717aa48c460941b782420a0a0b8c71105c904862e780c50b96096419d85b502fa19d4a2195cd097a04840b883f3036e1d1426c82610d721a8c2528a9f0406142429784ed1dea1ee20dbc0c504b2173c2e5817d288619d431a8dc10b8a0cec07a88b311a2136435c852e82e3048406282590b9e172c0be8cc30c6a37042e2833b080205c42f18579078a28fa0b8c4012b9a19d40be8dc1048206dc0f88171051907c60be83370bf613620dbd49d02e3124426c4121818a09642e7817d097a573433a8635085237042e28241067616d4333808f024210040da85e30bd61a1c146949d041225bc35e9558824309e41af40c58b9e3704091961102420314661838d02e257340b585cf0b96096419d81f10c6a06dc26c83f3147e2a7c2ee836912e907c6661816b0e4e18f43b88a3f1d8e27c2090d611080607c4091961104b2173c2e5838d018a100c3198635085257342e28241067636e42008cc302d612f419d84d90e1212442bc828d07c62d04a1f83ab098e358c19b8d19049a04821d5c2f512ba11ac6f142f5866e092c5ec41f18b9e14f416e8c2a818b0e3409196110b9e171417a811902d603140f88717075503160b8833b01890bd617a81f126b50bd619d85c50b9622cc3078123071a05c42e786d70c62032c12b84d90d4603d431a83dd1a55031636b8631018a032c3fd825709b20eac5a082f508010eae9c587710a5d0e3609182838b9e138a091c1232c22173c14189011d410a0e2e7825902460a0c177877c8507090430f95031876240477c8d3506ba293c4b1896718260a0c5a8437998262d440e3cbe929ea3062091c2591ab65734091949d0159048e09182592b9a173cb088241149e071c3ba8ed30829071e60b82ef087d048eae681230256071a177c24b01590a0e5f48c191aee53d20e3c82701590706815907520a2423c193908c833f067c85a9051238a47e48e880d51de5067e764906b25d236a42e492ca823310ec20141098b8a096419d86d10b22136427181190286021cafb819f1aa20e0438296390e721cf439d8a3f183e3e040f681c10212071a0f6ce7b0a5d067e13c8119823230ac17782d9033d046612c86d109c657dcae681750102021c26c81430b8a16446a896391d36067c51f8c1f02320a0c1a881ed05190a0e0ba833b0c1a0a0c2d086ae85df171419d86d10b221dc426e81250cae2bd451f419f84b21b4427195f72b9a05d404384d911aa578c19d86870e7a1d143a684a50e0a0b7c0cf836505de0de416642ef8e0a0b640d482410cce16d42dc89cd17b20c041048bdf0a364e0c4b742c58fc601aa100c2c505de) (ReplayFast.packedGroup 6 0x2daa08ccab90962515a084cb51095e5562079c6670b6a09040e2836506021a1c4b7920f2ab1032600280c50b9e172c0ff8c1e818b0e0400281232b9a143c056409d8252027410c80672b9a00142e7817b027a05040a181b518be14ac23085b706c6170a04ec5cb000a01c6b0883b302f9019e033808104b201c4ae685cb0b8a00142e7833b013a0f2c21984cb11f202b204ec5cf1b82021c04085cb000a0cec9c5843b0fd61cf43b88025282658e447980c080cf0014033812304b501c62e784c080cf00140be405385562902002c09d000a096c029840302320482032c64701e6091a029c05327161dc42e784d909c6050c04e825b018a50cc33a8ee880a7173c26c80050b96171419d805304864ee41e38b4108ae13e427788b3063a019c3254053800a02740328053170e1c9c2e784d909c6050c04e85cb0b8a096c0628cc3286628fc29796391c96115c0dd8baa80cf0cec2e285cb116618d431983f31c8203d2029c005013a014c032c12104b5014e3b885cf0a8d00ce96091b521b20f8495d40058b96001421d8c9d00c900160029611013a172c2e2833b0c3e00cc02980670c6a18cc1f880c9019a4d2c0389053205a1d3c83b407180e242948ad87f7224101c62e2861f024a05b41cc85d900e2284c2a98109216e47bc8e9937d012a03cc028878482db0cec30f9313036e4772092c58500e243bc8ee92f501aa04760288a0080e317649e88a13117e042480a90b680cf1c9c0298033000a02742e585cf0b8a090430f807120a64204816961d0ba610b449a811d00ce4efa038c09d000a014c01996110b96173c2e28b2b269630dc3938241023a43e48f292fb292a01443ee879b275a01c208ec3ff085a0a34a2287af036228fa029c0332c2202742e5861f07ee0fd440380152856014c08e80db01aa464c6d790ec823b04742ec8125204e5874826412581b2101c80e411da04a03648384053813a4d2c30f8053024a176408e90492c3a408a092c09d0e4e172c2e785c50676187c812904b0b1258746e0854703ae174c26c8a3f0ee2068c2bc84ef024a0d6c297411d90aa407436e904c80a702749a587270b96173c2e2861f1b82138c51f8151024a047430f8053239a284c2e988fc80a7176450990af09e6475a019c5cb0b9e014c01983f7100e1c9c00a826080670274002816d05060544b08909322fa00cc0bf83f1221e4c4404a80a70f421dfc038804d00a250ac980417f800a014c99b961122fa0a0c0a891ff11be05fc9a2405385060544002809d0b96201c00a942b00a605b633483f70c72420c06c902e80a7584404e934b000a187c0b6904122fa455c1fb83f522d2014c8ae416dac2202749a580050c3e05b400285cf1b8213642528125268a445490383f5069e4c52092c5cb0b9e0cec09287712c7105b60b6811d212640bc82a83f707ea1634841884320f105b698090eb23aa0fdc1fa858d25fe210c97b411d80a201c43cb87ff00630adc3c982b8800b00c40b6848d0676142c3338db9023a00140d686390e1634b20d8c45709b106b6018816d091a0474019833b0a1600142e585c50c3e18d431980cd035a072c002811d006205b41f885cf0362125c270815101e6191c24680330bce046c27387b3119a1e0c06a90f2836305b407980310c8e047419d85c50b96142c31a8633019a0fc4499848d0cce36e4229886f0f6a08ac01993cc819b1f44066416d823a001428596110b96171419d81b1100e05b400c86350c6603320d8c031023a0014b08816d07e217142e5850b067624cc3338db92c22035485390a32cd6427a0b6c0db190100c62859611097a172c2e785c504820cec2da816d009e5494018801503b205fc214863507e21ce4092893309b206a45968c2b09da1a1c3518209067e0c040df82f70a36511c28a8a71196505b608e80050a1602742e585cf0b8a090419d8807002a00640b6803103b207b40bf86350e72023c5968c2b09da096c2e981b1059a440c23a82f48363027412d85cf165a090430f836705ea284c0d8417f8b96201c00a85cf0e4e05fc13041ed823a035400241b188ea072a0b6c50b013a172c2e785c50676187c5da86130c6a18cc21d80cd09c61364a15814314b2174c50980d52229047608e80050a16584404e816d0caa410484b902f01b200e484183f120f23abc3d387dd114641520b6c61f013a04740b680052c2207b436281b1118254ec81941eda0ae0364193908507e241ea0d8c61f013a04740b681ab091a182c362416dac22406c81885850d8a23043ef8ea520390476002850b2c22027430f9525006200bc0b6811d203640a480e847501e6162448b8b53057a2a943ea85590a2e115208ec50b036206ac08e904f01b20c9c83e83f120e506c63b380d907e240ea08ec47501e6047476c904b01b20fc4826416d8a1619548449041205e415423a892f1255001604e816d000a06c4a92802f03da422410f902e83630274b08800504e209e40b6850b013a584400281b10522422482080f30e2640ba148c271013a05b4002850b2c2206c4385804f211603cc389903084f3142c32a870b206206ac027427184820cec2858db91531001600281ed82da172c2e78807002a005c0f6873d0c6a0194130d42b147d07b6285816d0b96201c00a81d90b9e1714120833b271618f4a1583f11266138c26c8a3f0a1a)) (q (ReplayFast.packedGroup 6 0xb940d886d30132052c22641b185ca1d2c1bb89831dea07f20d3c099054d05ae2c880d90b52001404481f702f634ec06640d98b5207bc0f3825902821c8c00281f7045e03642c888230ade24642e840d983de079c12c81410e4604f40d3816b02fa1b4c17280d9053e0a320b5c13d02d61b6409581f4835b1d2c0b341a78b5209640a180692be205ec2c98774819b026429381fc8143164400280690b521744af88c6327460602020c041007e2372029c5670abe05ea011c6d1000a58442c982e905ca08cc011832b059e11a402988310881008e011809908d1008e368961105ca08cc36986cb000a0fdc2c987472bba171c12d80cd100e0064226953700460a1c21e80a109b5063e8738bcc830339841b5878082ff2df40e6417b800a17420b6c00d18a5046608d811882971bec2344147aa62096a097d0ff00764cb411d87d726d24cbc31485890ac504962dd864081b30b0c19082d481570dcc1b78371191100e601c95e301b100e633383f101b2004405590d5251e00e41fb92b103563abc3d387dd114646b2055c3f701b2004405590d1251600e42ec91a9057a18a4aee92ae8157049486580ab0f4e1f7445191a0815706ac01c848d0156003c76c91a0824b1c2c2c2937f117e23043d387df114642ac0d580391d5d036695b801107ee4acc3af91af07e24a4418f90d680230494008913b01b20fdc89a4125a13645048a291170b12004489d93b1064e1f7489c883d07e22d8489a4011a13610a40088125206a0364aee9134824b445c06b914481b30e9469e91168027036454a4011a286451489d909b0c5e445c00880130aaa5872091c00505d50486ac0844081af035c2c493b10f2a1f74005832e82372be41878dba8233069c6634115a64e1c349944109800a18ea02fc17300ba017c38e40f38bd223b2062c6191865027624a8071887a09042d6868c80cf1afc02b40538b4600341208c3500a613ac48c824100a6003461a960907ee3ea4ad685930bca185433f880704b601c40334053801a3ea43a68241186a0fdcb088bf72b5a352c029830516b201c64838747051a0cf48694067802a25b2029c00d0132014c033835104b610e414640678b46090414785e51ec9014e2c98241186a00341fb84eb2c2256b43f88fa9120e535414690d30e820b3c54540298e8a1a5c2744005800a00a409180530482096c71080451746019c038818e80cf0014014812300a609045ff806704b501c600280290246014c120825b2a06019e7108045025d00a62e78dc100a6172c2e280050b6a090419d861f12020274214863500ce234407a8687005257741fb83f1100e07046dc872b002e199c1de808f06020d941aa835d1756174c12d80c5093a06fc13f824b0a6100a603387010c6a240419d861f0052023c2e9807101e62d4c8e28d37223d03ce8fc94d925d101c603891f922f24ba49a4823509161f7499e87a707e61c94986910b118a4b12038c7010bee2d4c45f911f139e1e9c1f9872523b642d446291b6805310ec31a82410de200a437380211c420f2c0cf40678c6a240419d861f0a7a01c4033818103720f142bc85d313b217d446087df01e63c4488f848f23f503ce87094952389019e30f95dd07ee0fc49a58c9700ce0702038c61f048200a4aee83f707e24d2c0e08067216a47e48fa91fb01aa221a033c067221645e498680d5069d019e50985d9261e212498540298c6a187c01483f300e2438497491c507c24b32014c1810c3e019c8e291f923ea47ec3b28028813b02742e785470ef2014c480800501e635cc12c9555015903ce2e785470ef21dc40298901048203cc5148aa714a62a0c1878bff141103ce2e785470ef21dc402982410b6a24041068a7f1526289c54b8a99061e35aa04ec5cf0482014c2a38779041a1dc44808005013a03ccaee8d7314fe2a3c5468a93144e2a5c54c8689061e372a079c5cf0a8e1de439380531202001475080ad29461df204ec5cf0a8e1de43b880530b9617140028727029624042da8241013a15bc15f8b0b0cc62bec0798403074227e42858fab051a35cc481864e81e71c9c0a589010b6a0904aee88071ae6005c2868a2f1a02193c1ff829306c614ba04ec2410676187c2bc85d3013a10b4146826f01590326149889e818b469c50992aa813b4c848f1961d21ed01c6a6c91db23f22c0c88f40678676187ca6c90e125d24b9401d961d1092174c04792ea80a7172c0028071013a019c0a885cb0b8a00142e7833b0c3e03146e0805325d2453c8e28589007e3a943ea87dd0fb203ac3d993c30bea4f049e885f70ab2174c2ea922d259a1c042bc80a301e64bacb1c808f0cb203242db8b6d25ba04543ac924f08ea080416240f38b123a943ec93c30bee1c049e892cd007e212446f92e51c964b72029c0c500ce001419d861f00a653648fc911f0b0e01041d6964f0bb620fc8ed918f0f6a028c064c151023605f4076867280a7173c06280670b9600140298147223e273c24791fb2c721c940ff405380ce001406293490b9e370404e95cd0b96171430f817d04b2032402982e50372375c4fb84ee80a70cfc2878f110fb24f0c3ed88170b1e4d240a882410c3e199c16c945b01e61a14b1c8759096616dc15e93c10bee0c442eb85d502120d4408c80530242147c8a9412190320744a748c8d0d16336a029cb8b00a6) (q (ReplayFast.packedGroup 6 0x52bc014c12b0052011412d824b04c6001402a95a3050d0156022802902421cf40968bf700a904b6014804504c6096c002824b050d0486014804504b6092c13180052b020a1a02ac2d7060500a6022826304b616a400280990092006c00b801504ae04b42e6877719060e440f482a71976149c06b80f500aa00a42f584270242192a096c1330ee61cec00a804504b6098c2d48257025a508c1c4838b03ca0054022825b04c616a412b80cd002e061444f814106720b6c60c84e30bc203541f44141850a15bc74d8d80825b04cc3b98759002a011412d82630b52095c066823f000a042c19f834d2b0e2d4409681850b821274a4d842f02820bfc2a48449113a061c4088ad717a256645fa414188821052099c015008a096c13185a904ae02649f181e9054e3454096c01700a60a12021c12d008600ec86e412d941a470208ec59b1ddd044e1a68cac81ef074444c40c5988a384c60380c52739039e12080c5187d038660c8c1301e22fe206dd1bf15cd033604c8f611b6208fc68680991ec2033406295ad03522d440448241052a2b6c30c8c1517f2304c09a876b29220922062c0c5013236c411f8f611a190316062808915b5035e0a5956508d10316ad680991b62093c12694a1017e3d84044833b01ae031410d812d05a62df446d8f0104f60f34073806f123210a40548cf10eb218645cc40c581323d842e080892b5a02a459c80c481b3043c36480e081af0a5412480991b6209347b0833b01ae3fb45a881132b5a022430c801081af56b40448241001a021460a8bf90c324d54008929b0226037c5a8890d11c2142c19f8d071825033604c8f6117a903062c483068107020cae940a18b363b6a03dc59102f501e613180050da2164462940698b4a28fa032c5a7272d016e35a87b0808f242c0ac8d6880832a5c6a282b119d900fe8d38e83007e4184023823d100d00fe8d390cf25563a8401f80d7252900fe1fb83f1064900de01b803f008209642d4812300b50106020803f0b2200dc2d48259004a0064117812302f61b1c0c0873102fa004403494d917ba073c5909273248212640839276808300fc2c887d0807f00fc00c9492807f096401b8011008200fc03280c1233a00448d793a91076230c41f87b5106a21a42c5847b234901968d7919d0b160044076853f289900fe12c8037007e004407680b100f201944af94d917ba055c82e4079a9b249fa032c4bd1d4a1f6c46187d510d2096402080ed047e16d44af8aa5040a0194a6c9241020e49dc323884f0822114c1718fc7194101963358e792c3e15d201fc0370042096400c9493002201eca988497007e036c03291af233a4ea441a883f10d21e7430b8079234a57cc29f4065807e0ed400880410b6a02c4a6c8ea502c649fc3ea87db00d221a4af9806524ed01ee03d80db007f00fc822407b88ce41748ce927301620cc2034cbdd002214fc0ab803fa9b2417201bc037004216442d4825700320024117803f0fe25494091817b030225ec36681a500f622cc22f403f8b52164400c8657100e048c4bd40378032524c00880c114c900260f38037001607dc19a8069001200fc0028037001606b2034c2fd006e002c172403f800a1a9c01b80090016036403481f703ce07bc2d4822f05ca0ba417e810312460d8c1a8836504b21b940b38ac3092e362c2e686430cc2033401f89eb0a0a08aa01fc011019a1414050822b007e46a2066c52f15a20f741f983f52ba629f2050c505045646a465a92b2806f16440f385a9036e00242c881f7104615bc2d4822f123205ea004c0050016036403480a1001200dc20e400981ee002405080cd001607dc36c81ef03ce053437282a712221dbc1c880690b520ba40dd85ed13b6369c3a983f7084503de0f380cd0722002405086d904b2002c0fb81ef006e1b941538bf7037606e461040cd801203642d485d1113e08f2050c25903ce028436693e303ee038406640a18b2200be2d4817a801316a4091800b006e16a401780a10e96048c005806903ee079c17282e902060b540d88071001102862d48123001607dc0f3822f0da602640a5803702e100be2d49397005e0a842d680a1001607dc0f382e51dea0bf4081835705aa11a43a540a18b52048a01bc2fd05c900be2d4800b03ce07bc01783b705fa048c172402f83ee069a005c2592c22106412c802f0b52048c9cb96110142002c8cf8051233a162c2cc90aa8017096401785a902464e5cb0880a10b1a03dc500800b00a2432401b927281ef584406a8ec9218d02868d79063250a02c40998f1c805f00bcb0882590eea16a40508c63235e03dc93f402fac22096406c8069023a00bc0a695f10369047633385a9234e49e408e8c6301ef1b0ca6c402f80d203dc06c814f092e0964b08822f028600b40b5802f0cce00142d481bf18c61b0c0e2864703821a9c2e8857b03960504a6c90448397199c361919d24fa08dc427870d0faa135443482d72bde49020a0c16b01aa53646ce8140838b4694a6c927683831f4c9f3919c837f09643ba411da0c2469c67f811d250506de0bd8391015906d617e824b015a3bfc50d4143ac22096406c814282d742ac8638b31219d050e116808d028223940d18434828341148ce80d50c4d036606c8259028601a4af896110ee9036612c817d02d60364002813d028202240fb81e7045e) (ReplayFast.packedGroup 6 0x286429795791a09058e4ce84aa82b7045c0068089048202a40ac910b1e4a44220acc117019a02242718137ab5a02b208bc0df02b2045c13a81370159056606f80dd010a01fc0158231005a040c06c82e4822f08c403f808501ba037c136802d01b2040c01582e4820310f411884010202028c3d786f509fa140408b859702b5040621e840101461ebc0168105128d00ae080802a826f0754747959f050104060b1808501ba037c04481a90cf61a0c4d58b2d09da1d2409b816d0512056426f93b9020105660bd816d035202242768b2d02c600340678901007e05645a88adf0a362eca0bdc1630cf61a0c4d58b2d09da037c0d4808501ba02243a48137131105b60b1867b0d0626ac59684ed01be06a404280dd01121d2409b94e7035202243a4898905be0d544fe413783520034b20807f010a037406f808905b2040c12e86c916a205b42ee82fd1206007c0fd813682db10dc1bb825308b607e20b1d5ad01ba02b401380cc8057003409182dd04ba00ac06e800d011209040b68e8f2b0e3054054816317ad05b604480ad0496033401389010efa00fa015c08909b6003409184e301ba19e41ea802b0dc256b419f866702da009c056416d8482033402c8bcf01ce3ad468241238526568c0904067819e08ac6144045815a0224ae9808102de01140b98123049e092c12c86db0d76384c5f180670385048e040816902de01140b9833b17c6048c016415f81f625c4091c5dd157503a66c18b8280f339cc0af92db090e452a029c2e92b76320cad1805313663044126874b00020642029c0791e92014a03ccc1529d631240748431055e2b4c2068bba80a7014c14040698426085c52a401b8da200141bd801b00d2048a00dc0790036100c002833b04f9006e2c886d12c72006c1b2800506f605b4789817b1342576c16f401b8cae1b442c89639000a0dec0b6801b0246014c78986eb0b5205ec4d08a7b11fe00941428b2d127905ee22083dd1bf6396a00dc5910da258e4002833b003629ec00c952504fa100a00dc00502da1b4429483ff08060f74b0486eb2ba6006a080c08912060404008416d84821b442c8816c82f3419c0aa914a82e3192c146416ba93e54d43cc826f11d9058e3228b5082bf1ac47394159a67647d4579910682531bbc37688ed133d025e0948219012e241404388e0811f023c366807a80571b3c1338681064600aa0a3c199028d036e2d880da82af1d6c10283a909a20e720a7c33b02f204a41b1821901020e6ca258374829b218c60c414b80be591209fc5ff0ed2102a03cd5e300f1034671c8462807704bc8f54031855a063a009c0132bba04fa009d115240e4d1c3db87d90ffe004c067803b265e4fa40184013a22a00ec997863b27d2004a01dd207222a4d1c3db87d526ea00ec2aa859d0b36486c98188cf19864c542028dde8077481c88a93470076034476d413fa40e3b249794133a3d23b2496c40db871e2df2069c0ed1c420544afe40d1ab2e27ec01f40c59892568c06240b180b2036a055c01504a9025e09f86a080e3005434e4059819a22a202ac37f08b900a60668096803f009400f40278cf21a04411401b804e521200bcbb9061e2b3a005ccbd160a0c246454001802a006c00b8b7d12ea00a402280490216000414982d717ee002c12d82630b52095c4738053277d002e149836506a20cfc072842917ee218c120829504920a8c12d8071294209bc756826300161dd408c838305e2061c3018a84801717344768695001612e44a8819e8017136c36983d280030114014800105260d64177825a800304cc00a801b002e2df44ba8029008a00640a58fa300aa0c8400080d100b2105405581271e5a1a5c1128441019655541e182630b9a002c41180b703420ccc22b8469096d02ae0148015008a0154190800100921dd202cc029002a01140a5805501a20c84000801b002e2df44ba8049029a034c0a780b100b202aa0a7c0291f46005400d801716fa012433f82dd129235d2069c50b024e1a5c0a780d30da2098a0a7c03f079e36245cd8d7b0a3e2a8a069c26f1f4612f425184c701a505360148015008a04cc0a58fa300aa0c84000801b002e2df40858a77147629fc5f98a9481a7282412d82630b9a10aa068c28d005102ae8ce927301564172058d1af20c64a14055c0b11e3901662448a8c80030054099802902963e8c00d801716fa25d40ee810b029a000402c82b113da13b4068830916ee02ac65c40d1959e02ac5a24059870a3e8c0ee8a1101a228845168a1d09da28c428f80590c46124a068cfa303ba0c2451a84ed14e602ae28f93db0cbd0006014814b1f4629fc014814b1f46324c08580450052005400d801712ea2df4099814b1f4601245e18fa300aa053413180ab00023e8c58784cd19d100062e68fa303ba2c3c5c18187031200040a7830d01a24082000c0d301aa00020a7c13502be1eec3e28187061a02bc0688823036619e42449030829b3e8c65e8929056228520a5c133002a006c00b8b7d12ea00a4022810b04c6014c9df8e8f051a13b419081dd04ca052c43d8383145e1a6c15889a70a3e197c08c414b808a005400b801b12ea04cc131814384e6314a0a0c4030c9a1002099c045000a098a096cd4715320abc639412b8b2e16ba02ac26304b616a412b402980aa00a4090c0cd015901560228263000a)))) (q (q (ReplayFast.packedGroup 6 0x1e4047846f08e6177c12b408fa3ca4c9494b932721f20e543044079a3c24c6494990f526364c5c38581f28027004c35384bd2c12018e35d802f8b2600ba009c01300a7144caf2401380a612f416e95dd265a47ac00986f92c05014e03084bd045e199caee86db00f2479c94c858d05ae08dc92d80630fb6192447988c3102e19c423f9325039210d431d808900a6371c0204079897a199caee86db00f218a431d8d4480f30184117808f00f211fc16b809b11e602842cd85bf23d1028699381c9086a4bfc0b4816f0bba022a04dc46d2635023e33385570b7e0b5c5934079a3d215fcaf48a9080e700d4036d61104b9018e98c846d01fd015e0008970806b49d40398063028e026c01a80c1293609b4137861b019601cc03180a120ce02dc8e080c727f21f5443485a700ae0cec24b808f25b6035c03686df00f203ec07e80f9021e492c96895ef08da11cc96992d50dae1c5c747822480f302dc04d80350182526c136807301ae01b407680632382169c19d861b04de023c96d80a1229605e446f895f25a20c4c03c40d780e6018c04d80a101ab000402540c180e6330c05bc07300c6026c12d80a1821a4002031c63b1ada00d404d807325ae43741e48127052a49d471e91c104c6097415a829d19864b642768063128a0302031c07300c6049c19d865b1af101ce039809b987200d2039c073238249d402190dd2592026c96b853b04761f5c9b48d6d1bb1026e14a8057018e245c3ea87dd0fb21f843cd87ff2966484c12c824b20ce014406a8e09056605441bf8a2e80e7470402192c90d4e01cc8e0804321ba0a5406389170faa1f84a59921304b2419c02880d50f1d01ce96480a125ad015e04491c100e6039400692d7008649d412e8057259202b42cd824b0f0e3b6a02bc0e5001a0974b208cc3016e015c250809b03ce02dc02b80e5001a097473088e7198600d41cf828d02e230bcb0940b781ca010c8e0800d25ae08ec3ec87ff019e0a5468192d880af0394006825d2a62330cb20809b006a0a4c0f394cd00e6090473080571b464ee41cf8875058e2c641b283ed07d61bfc3bd80f481371a94039c8630069019611f8287049607c201ac03500e64b62029c08902a2384c1bf8314806b026c8e092d90b120194915805304b2419c06e87d92786001460a8ea70d523ac4a75803525aa147406c403580ca48ac04d91c104b2419c06e87dd0f4e00d405b81a32c2a437205bc50b000a3054354805301363ac4a7591c125b2162493a825920ce03743ec93c300ca48ac75386230faa4dcc2da8f4f16a2082c731889d1132226c46b87c5016e0884add8ae11a7607ac16e84bd18924b6c356826a816f2d448d5906702aa27bcb0790dc80cb014c48483fc80a7026c8e0927504b2419c06e87dd0f3600d411f822f019a092c02992c900ca02dc6b092d3013243741fe80d50146035c51940dda7f2031e2c492d8816f02649158065013609648338053259201441cb9573019a0a548e0803524ea00143ea87dd26e61e6c4018d61016e05e4000888901da089c86e40b7982a287c56e813f15c901960a8809b04b2419c02992c900a2470408f90dc80a7026c1268259045e026403281e9054e014c669827712ea3bd400d817c80a7026403281e9054e026c125824d019a09648339275000a02dc0ae92d321ba006ca1580d52aa236cc1a68052816f033404d825920ce287c06a90dc80cb026c126825920ce49d4002822f018e02dc03292d302ba037404c82a70846554405180df2b3e02c206fc6e3000205f205bc099018e0a9c04d824d04b249d4002822f016e0374aa8819b065a00041c4817902ee02c206eccc30135031e04d824d019650aa04dc09904ba037415282a903d207dc063809b2aaa0a5419d91c1242649d412d9001259252cc3f387e110121f54ae2914b0002057c479924b125a4b4206ec25d092a00141434073a5ae18ec7924067848203345e7402b841e04d4a1e80728007000c01580dd001a019cad694df054e02b2042c52f07e62862037c68b01ed019e03380030519019e0069641087a000c04280df085201bc0448241019a30540568adb182e2f046098c0b2af20e24ac0814d088a462c19f873d0e762f5444c881910b254341e88067088e2dec5f482bb0316060cad740d9ab0e2d42033c00301ba037c43c81970ea9000e08b80cd0006019c06f823101ba04141f883f700fe02140808389149627a406c4101822e048206cc465100d019e033886300ce55e406c802b001a1b6c00183f707e20214118807f0a060224120889f182a0914ac3888a80cf0364015800d0db6000c1fb83f1010a08c403f85030112090403381a91712227c0668c15187e2d3c01f82450a2230040c7406781b200ac00686db00060fdc1f88085046201fc281843d01ba0224056899d019a09b43d68b3b17fe019a06cc0df01ba021421e8163000608c4015807f001a022440384e309b615740888f8b004a537c12e825703860332001c003022e00340448241019a30540ac89e7026e227a053c0cd0112090427195ad1a0900f606681368007056408b8241182a056c01e800d01be0374042807f005604041f989bf0112033c00180a901b2023405387a70fba3c448fb40d9846200b406c81050371000e066803d0462090406783ad107e1ea40538003011a068c0168c47020a) (ReplayFast.packedGroup 6 0x1ffc9e18d032c2e0a542ac8c312c42194492c40298006005c009800d00521cbc00190b1019e446c47b87a911821e849b4800d004615f42de40298006005c0098035001a008c6fe86291092578c09740238006033c87d91e7264a216c8b34017802e0034014829300fe0e9412e80231986562400183fd08060f74b3a402980063b2485891e7239e166c3978984804759040018293074a010c0118cc32a6216ccac4802905ae022c9dc864b04ae165c201812b0ea21afc379852e8053000c1d28043074a33f47648d9123ce446c247805a80470e9467e8ec923ce468c8e786b50239005e00180e4802b03845a84003800613b400b861d002a00a40118bf8805309040668c3e8047005c00a80890046240c15180328047022400b84290c42008c270889d11ae20443de8241182a00a400a87f3067e02c406682ad00aa2f34a8e802b1775008e01f8241182a005c00a808912060a8c01840178112005400189ab002e186400180230112283c4a8803e8067005405640178726027a00acb2d0007000c03140098c36530a001c33f0052022401e835900660124214801706a2000c004801503260ab434887f307060a8c5b791bd158100ce0048003002e02241568033190e2d1c1518149009900ce004800301120cfc0248429048246f470d82a31602013200ac089002a33848de8b0c802b022400a8b8101e204641518be6802b02248de8ac501e2046c15182ad15d9000e0018009807a0d646778009005200f41ac80490852064c5c14009807a0d6414b4003811200f41a880170092000c2148009006603c41568193008a096c00a8aed0612312a019c0170052000c12d801515d5002619f8017007a000c0448009008a096c156801500662bda00ac003049a2fdc00a4009809210a43f984bd00060224131825b026200246f64017809200f401484290482218c02c8063067e0d4400b804500ae014c6a3405784822e72029c089048203c40c98928802f0224214824100a6005c02b81930112090458491bd19bd015e0448241168a46f46c340538852014c3f991bd00ad018e149803c80b30124120803d10c600a42148d11171a064c66294690079015e21480890d2203c46a44053811209045678b4501e22c5a024c03d10c601240018241011205945e48272809b000c13180890482050a024c00317ee000c12d8369002b00f4022800304c6027412d84eb0b8e173401480150112095c05f8823004e1a4c024801905a20b8417280fd0e6a22cc4de852f028224e2024c015000603540fa40458006096c13185cd002a090434c825117ee239c3558fa9008a09d41f38048807b304c09082232b3e0e440a68089113e00a45a8820b0852090460a921911361f1444c88190a3a2fa44f78e650b56042c15d89128053000c78080bd01763ea410d804d011200f40d484eb02fe142c20f8353067e02fc05795870a5602a402980590482305421480e700ce188c31582110a8622644528bc71f4a1ba40f18687031a078411c802917a5014e02c842901ce019c1088507296a1ba45f7403d809a0224054803f007a138a026c0030595012632e80a4808b203c02b804a8047000c011825f135611a433f800309d604a2011c9ab0cfe08bc011812908d1008e044901101dd005601195e50aca1584024800301123ea45fb801523fa50fc10d80da802b000c5fb80150112008c26d90112bca157421e893904d20f2c7808ddc80670c246284023808a005400182410066164c0118c52808b0a4c146836500063ea411883f707e200cc0228593092a16a43834045802a00cc00d8495005e000c00a826305ca027436586d30e5100ee5948ac9161e03c459140158006098c00182410b26059409b800309d62fdc7d483f707e210f412082950076005400c83b1009209241318165092a02742e3942b02c25284383852708c2054a01dc0032926098a019c00304c5007e1fa93068027004c01a9609003e5844019804500760fd4031803b0e1a47ac87f83e12611011601a8013003e5844022806d009a00d4009801f2c12011403683f500a657942bd961100d61f649e185f90ab2176404893050d6a4a1a036c3f52c22018e87e91e926564c1c04a80e3019e052c5234045806658241ff8063008a4cbc99391e90c1206bc3ed88e5104a024c1a49239062e0a4ca134045803e00ccb08833b008a01368f3863b05263c92022c06307fe52543ed882511861f544208b53295a1554af285610af65844b04804d0c520112026c0490cee50c4a1f849709fa553c2a0804d00da0efc97d406d835e0d2c0eb4063ac2242c487e819d16a500ceb0891b500664b047058b528067582496092c30e164af41fa803280a74cbc87f93091b7a47aa00fc01f00d90116996932510fe4c6201dc70f0229007eb04833b009200ecb0888070db615742b082e101f6014c03089710c76007c149824b0132305406287eb1b7e343c02280c8802700d4009807280771a9c03140138026582401d961126424c7c35d91e321ee5804a4a403babca15842ae803b28620b5c9dc8053053601840de94b904ad00eeb089609007602841318079011e026c0b9806108e60a3405394188143584413183f505ae0724af2855d045e01240b98061086a11bc12b842319860514271409bac225824024803b2bca15741ff80a304c605cc030941912e2)) (q (ReplayFast.packedGroup 6 0x5e00780ad1b86004ca4f40159d72246a008c001001e33aa000c37f0032345c000837f002a004415880251a8e084ca57801700361ba43b08021051a0994a74865f1032042c47189130e2900961bf84ed295d00861a183411a8e06a45ce400186fe52bc1148001064229da000c37f295e00042768a98803f31f45e1400186fe006468b81870682000401194af051a0994a7488210f8e0fec5e1401986fe2ffca57400186fe52bc114833b003a345c00f801904de0004043813b0096535412d817d0b5200bc36980f30586277a00ec363012d0066114837f295e00742768a9906760c8453b801f04da25d400c802c803f0dfc14694ae803302d41bf833b04ca09bca74881910524eac4b08019003e0974127829d13be246408181750db5007e2e388ed05a2277a00cc2630b9a006200ec021010207d4a6a80708037147c5e1401785760d040c3831706fe0ac410986e92b5e207441088191036204441488e32756005c02080751785005e3b0837f295e08a41b7833b002e05aca204017857631d46518d8b1b5634cc347813903a60bec0ed401586fe52bc1a8837f04523d9ca574011997a0ac46664005800a003c056861114da003c0568611000a527c00b80110642001431d95cb0852005200bcbff001e2fe46098c1900d2001400780ad293e2f5430895cb0b86305c9f58c0c8023001400780ad293e1844008801717fe2fe460c8be90686572c2e18c7a802f10a408440118212001400780ad293e184421481df002a104c5c7801112ca005c5ab819301d1005e65e8ccf0616322a008c00f015a527c214825d04c60184003833b002200e433e801702a204ec339801b032a007400f84590a5e2b8a00fc4c109b200fa00ec0850439006e07680d3289a467200bc25d047e003c00a83f900760a34132882b0062329c67783a31a9100562e18014801f003c0028017003a31e469a863f0852187c77c896712c60de45274017801e540c69a80171df22d4200bc00f0ef2151c214861f1df22cb44b38963149e071c609400f8052574c00f800f0036005c3bb8fcd1825007e0078c110049006e01294c11825005e0078029002e304c2208ccb1a82561c59683590c0a2e6c6a1834524d5003e01a800f0052574c00b802b16b6561c5968fcd06b2007c096873d0e760e240c981e5003625ac19c803d057600dc1578ca3081a3512015d5d3298200ac5829587165a00cc564402baba6010ca608c112b0e2cb41ac840d00560e2c5cf8f5f1a91010ea608c111916561c5968b750326329a01ac00f0052574c00b828715b6305c6088bb0801f00a4ae9839118f21ddc0f48fa301320a1c5a882a7165a3454132800e8067064c5944029802e561c59680291f460d647e683890eb21cf439d820303ca00cc5ad812d003e009401a801b12d60ce415d8037007a0abc6a28efd194500f65358157152d00de6388efd189900d60c9812509a255c2019d5551b8654bc11f80331652351c6a48d4311e2329a019d49b04ca555411f8dc3006635046658b9b164656946504033a93609946e1803108521544ab894a709a208ac57f889d11320c6440c8c8b29d22dd2018c02b05e62e7c5ba840d159100ae5828ccf081a322a014cb2d2b0e005c1438d25182630645a89555293601941328c8307220bcc0898be8802f56eca008773002e561c6e3834d16a20a1c6928c1318322fa47af949a804b34fc54982af18d9007e51d8b9d055e2d9200dcccd14ee0abc62a4017a8021dcc3ac95bb1a76371c1a684cb050e30546058c13149e306460b8be9182217fc63383710dd201bc5ea4013802e096400980052ba6110405694af049a007c2e68347004a05f445d89b709ae510c00d8bc310460b94330802900320342014cc091c6214bc2848ec907ea00d2012c013000a52bc00f8347002e096405680b92ba611040118047097a006c174836d067e0d447138025170633a40c98cbc804b009415889e11a7e2e7466689e51f35009653589f31525008e5878b250562289a00cc025003222eca21813d18b2208a00fc005295e005c12c80ad017216a400995d308821d2c0b2802f00f601040b3857b09da00d417280ed006e041c5838e27003e19b47188a63009e2aac98e401fa89a2b2a009c017000a1104ae98013074a04cc2c38259000a1104ae98ec9209a005c66191cf00a2464c7fd4017800a574c220825b2bba400400b8287015a3e8c6e383591f9a0e2439e81e7123e138c6424017800a1104ae9825b2002577401a8ec9239e461c6c8833b0b6a0a54a5987e90fce20f4461801711f20b9c00f911b000e020402e88e9015617f439f85a31f9a1514a20820d0efa33244768027097a017c32191eb063615dc8f2401f806a20cc9d48c85003647aa00bc099295e0aa415289b3069a030c3258284801f30641798be8801b000c072800d0006005c01a8013019e003c87e91e9265645a464885830356202c00f9326801f00340018017006a033c00783f5004643ec8f388132609008e0018017006a003c1fa80131bfa0034067857d004642c48ec872f181d008e0018017006a003c1fa80131bfa08ec3ec93c300462dc487640238006005c0098dfd04761f649e187ff019e01dc0468d032c2e0a542e993be801f003400180170026033c1ff8023005243e48f28921292a01dc91a87d50fb2003c04685eb01d6) (q (ReplayFast.packedGroup 4 0x2b400194b901120904415929b0c062c946668ceb19460e1c0c3813505f1003eaaa8007801a000c12080068013003400182410012001e04180e4800b000443180d90002022456d8c13042203345e095ad182e55e460c889f048230544b395810e7a0cfc320807d11322f541a68be90dd200540c3829903c100060028001001e02b4a578a7f00260c8465e8007029e345c674854f0326110a003c00f178612f400080ad295e0c8465e80171926001c020868b00221d8c53f8ce90a9e08546cf889909da33bc37481e30cda146431187428027000400780171926001c0208a7f004633a42a7840c800f003ca5780131a2e000400d8cbd00220a2c67780070c5a064c67440078022003c00094af000e0a2c677875d0026006c68b8023003e32f2009c00f015a006412694af06760d8c4648efb004e09b45be836c800f001c007801d295d001e0078001003632f400b8c9314fe52bc05680111a2e081c0c38013000e0f24a4d82c119c6339c05985ff19a233bc3ae88d8800f003ca5780130276006c0568019049a093c00b826f04da0a74413833b04c6246400386db13be05d41688376802700040078a7f1a2e006c65e8019295e02b412c85cd1176208c674854f002615bc0c9949b085633ba00dc00f015a0c84a57401984ba003c05695550025) (ReplayFast.packedGroup 2 0x81230002001405680cd001e08fc1208009001a000ca5c808906ca001c00586a917062e74564949f130e4d52003c001000a02b4066949b000d002e00080ad067e000c044824104ca1aa4a02949f04060044a20800b1b6e00542a240118002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34742 : (runProg 6 (evenMask 217) (s34742,get4 s34742 0) p34742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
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
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h84 h88 h90 h92 h100 h102 h106 h112 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,Z6692,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4665 u106 106),(R Z7289 u82 82),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z5368 u22 22),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u63 Z2815 63),(R Z6072 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3729,Z6865,(R u84 Z175 84)⟩,⟨Z1071,Z4851,(R Z7653 u92 92),Z1071⟩,⟨Z2149,(R Z5503 u112 112),Z2149,Z2149⟩,⟨(R u90 Z3006 90),(R Z6203 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u22 22),(R Z7023 u70 70),(R u65 Z447 65)⟩,⟨(R Z1389 u92 92),Z4990,(R Z7792 u118 118),(R Z1389 u92 92)⟩,⟨Z2342,(R Z5737 u106 106),Z2342,Z2342⟩,⟨Z3177,Z6438,Z3177,Z3177⟩⟩,⟨⟨(R Z617 u92 92),(R Z4310 u22 22),Z7171,(R Z617 u92 92)⟩,⟨(R u24 Z1617 24),Z5136,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2544 49),(R Z5865 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z6721 u70 70),(R u65 Z25 65)⟩,⟨(R u79 Z790 79),Z4738,(R Z7427 u92 92),(R u79 Z790 79)⟩,⟨Z2025,(R Z5395 u22 22),Z2025,Z2025⟩,⟨Z2860,(R Z6100 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R Z6894 u70 70),(R u65 Z238 65)⟩,⟨Z1171,(R Z4884 u106 106),(R Z7674 u92 92),Z1171⟩,⟨Z2214,(R (R (R Z5613 u36 36) u100 100) u112 112),Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R (R Z6226 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z486,Z4063,(R Z7049 u82 82),Z486⟩,⟨Z1469,(R (R Z5015 u36 36) u100 100),(R Z7825 u118 118),Z1469⟩,⟨(R Z2369 u38 38),(R (R Z5767 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3216,(R Z6476 u92 92),Z3216,Z3216⟩⟩,⟨⟨Z669,Z4361,(R (R Z7230 u82 82) u92 92),Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5156 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5964 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,Z6615,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z6746 u118 118),(R u1 Z44 1)⟩,⟨Z935,(R Z4764 u112 112),(R Z7568 u92 92),Z935⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z5413 u22 22) u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6140,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3817,(R Z6943 u70 70),(R u79 Z335 79)⟩,⟨(R Z1257 u26 26),Z4906,(R Z7716 u118 118),(R Z1257 u26 26)⟩,⟨Z2245,(R Z5656 u106 106),Z2245,Z2245⟩,⟨Z3095,Z6262,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z544 79),(R Z4128 u22 22),(R Z7114 u92 92),(R u79 Z544 79)⟩,⟨Z1503,(R Z5052 u112 112),(R Z7846 u118 118),Z1503⟩,⟨Z2465,(R (R (R Z5784 u36 36) u100 100) u112 112),Z2465,Z2465⟩,⟨(R u127 Z3251 127),Z6524,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z707,(R Z4500 u112 112),(R Z7250 u82 82),Z707⟩,⟨Z1791,(R (R (R Z5317 u22 22) u36 36) u100 100),Z1791,Z1791⟩,⟨(R (R Z2673 u20 20) u36 36),Z6011,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3439,Z6640,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R Z6824 u92 92),(R u65 Z117 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z4809 u112 112),Z7626,(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R Z2131 u106 106),(R (R Z5454 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),(R Z6170 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3868,(R Z6996 u70 70),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z4946 u22 22),(R Z7757 u118 118),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R (R Z2293 u100 100) u112 112),Z5707,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3124,Z6310,Z3124,Z3124⟩⟩,⟨⟨Z588,(R Z4272 u22 22),Z7152,Z588⟩,⟨Z1542,Z5090,Z1542,Z1542⟩,⟨(R u113 Z2527 113),(R Z5841 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6558,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4577 u36 36) u100 100),(R Z7272 u82 82),(R u15 Z734 15)⟩,⟨(R u102 Z1901 102),(R Z5349 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,Z6664,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3559,Z6700,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4681,Z7331,(R u15 Z761 15)⟩,⟨Z1980,(R Z5372 u22 22),Z1980,Z1980⟩,⟨(R u63 Z2826 63),(R Z6080 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z184 84),Z3739,(R Z6872 u118 118),(R u84 Z184 84)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z4858,(R Z7662 u92 92),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2153,Z5587,Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R Z6210 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4008,(R Z7028 u70 70),Z455⟩,⟨Z1400,Z4999,Z7802,Z1400⟩,⟨Z2347,(R Z5747 u112 112),Z2347,Z2347⟩,⟨Z3192,Z6447,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z622 15),Z4327,(R Z7183 u82 82),(R u15 Z622 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5143,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2548 49),Z5882,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z6725 u70 70),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4744 u106 106),(R Z7433 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2030,(R (R Z5400 u22 22) u106 106),Z2030,Z2030⟩,⟨(R u24 Z2872 24),Z6106,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3769,(R Z6900 u70 70),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z4888 u106 106),(R Z7679 u92 92),(R Z1180 u88 88)⟩,⟨Z2223,(R Z5632 u106 106),Z2223,Z2223⟩,⟨Z3073,(R Z6231 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z497 90),Z4077,(R Z7070 u92 92),(R u90 Z497 90)⟩,⟨Z1479,(R (R Z5020 u36 36) u100 100),Z7829,Z1479⟩,⟨(R u102 Z2382 102),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3225 u118 118),(R (R Z6487 u92 92) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z688,Z4425,(R (R Z7234 u82 82) u92 92),Z688⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5175 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R Z5984 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z6620,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z6755 u82 82),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R Z4786 u22 22),Z7587,(R Z941 u20 20)⟩,⟨Z2090,(R Z5417 u22 22),Z2090,Z2090⟩,⟨(R u49 Z2921 49),Z6148,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R (R Z6973 u70 70) u92 92),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),(R (R Z4911 u36 36) u100 100),Z7734,(R u90 Z1264 90)⟩,⟨Z2252,Z5662,Z2252,Z2252⟩,⟨Z3100,Z6270,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z555 79),Z4160,Z7121,(R u79 Z555 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5073 u22 22),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2478,(R (R Z5788 u36 36) u100 100),Z2478,Z2478⟩,⟨(R u127 Z3255 127),Z6538,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R (R Z4516 u36 36) u100 100),(R (R Z7255 u82 82) u118 118),Z716⟩,⟨(R Z1813 u100 100),(R (R Z5323 u22 22) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,Z6018,Z2684,Z2684⟩,⟨Z3458,(R Z6646 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z6842,(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),Z4827,(R Z7633 u92 92),(R Z1048 u22 22)⟩,⟨Z2137,(R (R Z5465 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2966,(R Z6182 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z404 u88 88),Z3876,(R Z7000 u70 70),(R Z404 u88 88)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4950 u22 22),(R Z7761 u118 118),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2303,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2303,Z2303⟩,⟨(R u63 Z3128 63),Z6330,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z593,(R (R (R Z4276 u22 22) u36 36) u100 100),(R Z7156 u118 118),Z593⟩,⟨Z1546,Z5097,Z1546,Z1546⟩,⟨(R u113 Z2531 113),(R Z5846 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z6563 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4584 u36 36) u100 100),(R (R Z7276 u82 82) u118 118),(R u79 Z744 79)⟩,⟨Z1911,(R (R (R Z5353 u22 22) u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R Z6042 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,Z6674,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z6706,(R u1 Z15 1)⟩,⟨(R u15 Z765 15),(R Z4712 u112 112),(R (R Z7341 u92 92) u118 118),(R u15 Z765 15)⟩,⟨Z2006,(R (R (R Z5377 u22 22) u36 36) u100 100),Z2006,Z2006⟩,⟨(R u127 Z2841 127),(R Z6087 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3746,Z6877,(R u1 Z199 1)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R Z4863 u36 36) u100 100),(R Z7666 u92 92),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2158,Z5596,Z2158,Z2158⟩,⟨Z3042,(R Z6215 u82 82),Z3042,Z3042⟩⟩,⟨⟨Z466,(R Z4024 u106 106),(R Z7033 u70 70),Z466⟩,⟨(R (R Z1415 u20 20) u26 26),Z5004,(R Z7813 u118 118),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2352,Z5751,Z2352,Z2352⟩,⟨Z3197,(R Z6458 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4332 u36 36) u100 100),(R Z7199 u82 82),(R u79 Z646 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5147,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2569 113),Z5943,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,Z6600,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z6730 u70 70),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4750,Z7465,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2050,(R Z5405 u22 22),Z2050,Z2050⟩,⟨Z2880,(R Z6124 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z308 15),Z3794,(R (R Z6910 u70 70) u82 82),(R u15 Z308 15)⟩,⟨(R u24 Z1202 24),(R Z4894 u112 112),(R (R Z7683 u92 92) u118 118),(R u24 Z1202 24)⟩,⟨Z2230,(R Z5639 u112 112),Z2230,Z2230⟩,⟨Z3082,Z6244,Z3082,Z3082⟩⟩,⟨⟨Z512,Z4098,Z7106,Z512⟩,⟨Z1491,(R Z5039 u106 106),Z7833,Z1491⟩,⟨Z2401,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z6494,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,(R Z4444 u106 106),(R Z7238 u82 82),Z692⟩,⟨(R u102 Z1757 102),(R Z5179 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2635 113),Z5995,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z6627,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R Z6759 u82 82),(R u1 Z92 1)⟩,⟨(R u84 Z951 84),(R Z4791 u22 22),Z7596,(R u84 Z951 84)⟩,⟨Z2104,Z5442,Z2104,Z2104⟩,⟨(R u49 Z2932 49),Z6155,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3854,(R (R Z6978 u70 70) u92 92),(R u24 Z356 24)⟩,⟨(R u90 Z1271 90),Z4919,Z7748,(R u90 Z1271 90)⟩,⟨Z2261,(R (R Z5671 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3111,Z6278,Z3111,Z3111⟩⟩,⟨⟨Z565,Z4180,Z7133,Z565⟩,⟨(R u90 Z1531 90),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2511 49),(R Z5820 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6543,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4549,(R Z7260 u82 82),(R Z721 u70 70)⟩,⟨Z1871,(R Z5340 u22 22),Z1871,Z1871⟩,⟨(R Z2694 u100 100),(R Z6024 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3465,Z6652,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3710,Z6856,(R Z162 u20 20)⟩,⟨Z1057,Z4836,(R Z7639 u92 92),Z1057⟩,⟨Z2141,(R (R Z5471 u36 36) u100 100),Z2141,Z2141⟩,⟨(R Z2989 u26 26),(R Z6192 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R Z7013 u70 70),(R u1 Z414 1)⟩,⟨Z1355,Z4958,Z7767,Z1355⟩,⟨Z2318,(R Z5728 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z6343 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z604,(R (R Z4288 u22 22) u106 106),(R Z7161 u118 118),Z604⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5101,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5851 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),Z6568,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4632,(R (R Z7281 u82 82) u118 118),(R u79 Z748 79)⟩,⟨(R u102 Z1951 102),(R (R Z5359 u22 22) u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2774 u38 38),(R Z6062 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3521,Z6680,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z6712 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4724,Z7380,(R u79 Z785 79)⟩,⟨Z2016,(R (R (R Z5381 u22 22) u36 36) u100 100),Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R Z6092 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z6884 u70 70) u82 82),(R u1 Z213 1)⟩,⟨(R u24 Z1132 24),(R (R Z4867 u36 36) u100 100),(R Z7670 u92 92),(R u24 Z1132 24)⟩,⟨Z2191,Z5605,Z2191,Z2191⟩,⟨(R u127 Z3051 127),(R Z6220 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4052,(R Z7043 u82 82),(R Z482 u26 26)⟩,⟨Z1452,Z5010,Z7820,Z1452⟩,⟨Z2360,(R (R Z5763 u36 36) u100 100),Z2360,Z2360⟩,⟨Z3209,(R Z6468 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4352,(R Z7226 u82 82),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5152 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z5959,Z2594,Z2594⟩,⟨Z3355,Z6608,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z6740,(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4757,(R Z7472 u118 118),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2054 u38 38),(R Z5409 u22 22),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6134,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3811,(R (R Z6914 u70 70) u82 82),(R u15 Z320 15)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R Z4899 u112 112),Z7692,(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2240,Z5651,Z2240,Z2240⟩,⟨Z3089,Z6254,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z531 15),(R Z4108 u112 112),(R Z7110 u92 92),(R u15 Z531 15)⟩,⟨Z1496,Z5044,Z7839,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z6514,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,(R (R Z4476 u36 36) u100 100),(R Z7244 u82 82),Z696⟩,⟨(R Z1786 u36 36),Z5190,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6003,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3432,Z6634,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,Z6786,(R u1 Z103 1)⟩,⟨(R u84 Z1006 84),(R Z4797 u22 22),Z7614,(R u84 Z1006 84)⟩,⟨Z2122,(R Z5450 u112 112),Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R Z6163 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3861,(R Z6985 u70 70),(R u24 Z369 24)⟩,⟨(R u90 Z1321 90),(R Z4941 u22 22),(R Z7752 u118 118),(R u90 Z1321 90)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5694 u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3120 u92 92),(R Z6288 u118 118),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z581,(R Z4262 u22 22),Z7144,Z581⟩,⟨(R u90 Z1537 90),(R Z5085 u22 22),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2518 49),(R Z5834 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6551,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4568 u36 36) u100 100),(R Z7265 u82 82),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R (R Z5345 u22 22) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6030 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,Z6659,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3719,(R Z6861 u118 118),(R (R Z166 u20 20) u36 36)⟩,⟨Z1064,(R Z4845 u112 112),(R Z7647 u92 92),Z1064⟩,⟨Z2145,Z5487,Z2145,Z2145⟩,⟨(R u90 Z2995 90),(R Z6198 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7018 u70 70),(R u65 Z437 65)⟩,⟨Z1366,Z4979,Z7777,Z1366⟩,⟨Z2328,(R Z5733 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z613,(R (R Z4299 u22 22) u112 112),(R Z7165 u118 118),Z613⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5125,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R Z5857 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),Z6575,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4652 u106 106),(R (R Z7285 u82 82) u118 118),(R u79 Z752 79)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R (R Z5363 u22 22) u36 36) u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6067 u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3540,Z6686,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R Z6695 u118 118),(R u1 Z4 1)⟩,⟨Z758,Z4676,(R (R Z7290 u82 82) u118 118),Z758⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R Z5369 u22 22) u112 112),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u63 Z2820 63),(R Z6075 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z178,Z3733,(R Z6867 u118 118),Z178⟩,⟨Z1072,(R Z4852 u106 106),(R Z7655 u92 92),Z1072⟩,⟨Z2150,(R Z5504 u112 112),Z2150,Z2150⟩,⟨(R u90 Z3009 90),(R Z6204 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3988 u22 22),(R (R Z7025 u70 70) u118 118),(R u65 Z449 65)⟩,⟨(R Z1390 u92 92),Z4991,(R Z7796 u118 118),(R Z1390 u92 92)⟩,⟨Z2343,(R Z5739 u112 112),Z2343,Z2343⟩,⟨Z3182,Z6440,Z3182,Z3182⟩⟩,⟨⟨Z618,(R Z4312 u22 22),(R Z7172 u118 118),Z618⟩,⟨(R u24 Z1623 24),(R (R Z5138 u36 36) u100 100),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2545 49),(R Z5869 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z6587,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z6722 u70 70),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4739,(R Z7429 u92 92),(R u79 Z792 79)⟩,⟨Z2027,(R (R Z5397 u22 22) u106 106),Z2027,Z2027⟩,⟨(R u24 Z2863 24),(R Z6102 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z6895 u70 70),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R (R Z4885 u106 106) u112 112),(R (R Z7676 u92 92) u118 118),(R Z1176 u88 88)⟩,⟨Z2217,(R (R Z5614 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3063 127),(R (R Z6227 u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4064,(R Z7050 u82 82),(R u90 Z488 90)⟩,⟨Z1470,(R (R (R Z5017 u36 36) u100 100) u112 112),Z7826,Z1470⟩,⟨(R Z2370 u38 38),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3219,(R Z6482 u92 92),Z3219,Z3219⟩⟩,⟨⟨Z671,Z4363,(R (R Z7231 u82 82) u92 92),Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5166,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z5966,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,Z6616,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z6747,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z4766,(R Z7573 u92 92),(R Z938 u20 20)⟩,⟨Z2083,(R (R Z5414 u22 22) u112 112),Z2083,Z2083⟩,⟨Z2912,Z6143,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R Z6970 u70 70),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),Z4908,Z7717,(R Z1259 u26 26)⟩,⟨Z2246,(R Z5659 u112 112),Z2246,Z2246⟩,⟨Z3096,Z6263,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z545 79),Z4140,(R Z7115 u92 92),(R u79 Z545 79)⟩,⟨Z1504,Z5054,(R Z7848 u118 118),Z1504⟩,⟨Z2475,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2475,Z2475⟩,⟨(R u127 Z3252 127),Z6534,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z709,Z4512,(R Z7251 u82 82),Z709⟩,⟨Z1808,(R Z5319 u22 22),Z1808,Z1808⟩,⟨Z2678,Z6012,Z2678,Z2678⟩,⟨Z3451,Z6642,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R Z6828 u92 92),(R u65 Z118 65)⟩,⟨(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92),Z4811,Z7629,(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92)⟩,⟨(R Z2133 u106 106),(R Z5460 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6172 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3873,(R Z6997 u70 70),(R Z401 u70 70)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4947 u22 22),Z7758,(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R Z5709 u36 36) u100 100),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3125 63),Z6312,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z589,(R (R (R Z4273 u22 22) u36 36) u100 100),Z7153,Z589⟩,⟨(R u90 Z1543 90),Z5091,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2528 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6559,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4578 u36 36) u100 100),(R Z7273 u82 82),(R u15 Z741 15)⟩,⟨(R u102 Z1905 102),(R Z5350 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2738 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,(R Z6667 u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R Z6702 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4692,(R Z7333 u92 92),(R u15 Z762 15)⟩,⟨Z2001,(R (R (R Z5374 u22 22) u36 36) u100 100),Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R Z6082 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z189 u100 100),Z3741,Z6873,(R Z189 u100 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z4860 u36 36) u100 100),(R Z7663 u92 92),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2154,(R (R Z5588 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R Z6211 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R (R Z4010 u36 36) u100 100),(R (R Z7029 u70 70) u118 118),Z459⟩,⟨Z1401,Z5000,Z7808,Z1401⟩,⟨Z2348,(R Z5748 u112 112),Z2348,Z2348⟩,⟨Z3194,Z6448,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),Z4328,(R (R Z7186 u82 82) u118 118),(R u15 Z632 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5144 u112 112),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),Z5891,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R Z6594 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z6726 u70 70),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4747 u112 112),Z7446,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2038,(R (R Z5401 u22 22) u106 106),Z2038,Z2038⟩,⟨(R u24 Z2874 24),Z6108,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3773,(R (R (R Z6905 u70 70) u82 82) u92 92),(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z1190 24),(R Z4890 u112 112),(R (R Z7680 u92 92) u118 118),(R u24 Z1190 24)⟩,⟨Z2224,(R (R Z5634 u106 106) u112 112),Z2224,Z2224⟩,⟨Z3074,(R Z6232 u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u90 Z499 90),Z4079,(R Z7080 u118 118),(R u90 Z499 90)⟩,⟨Z1480,(R Z5036 u106 106),(R Z7830 u118 118),Z1480⟩,⟨(R u102 Z2383 102),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3227 u118 118),(R (R Z6488 u92 92) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z689,Z4427,(R (R Z7235 u82 82) u92 92),Z689⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5176 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z5990,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z6622 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3651,(R Z6756 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u84 Z948 84),(R Z4787 u22 22),Z7590,(R u84 Z948 84)⟩,⟨Z2095,Z5431,Z2095,Z2095⟩,⟨(R u49 Z2926 49),Z6150,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R (R Z6974 u70 70) u92 92),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),(R Z4914 u106 106),Z7736,(R u90 Z1265 90)⟩,⟨Z2254,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2254,Z2254⟩,⟨Z3105,Z6272,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z556 79),(R Z4164 u106 106),Z7130,(R u79 Z556 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5075 u22 22),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2479,(R Z5817 u106 106),Z2479,Z2479⟩,⟨(R u127 Z3256 127),Z6539,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4544,(R Z7256 u82 82),(R Z718 u70 70)⟩,⟨(R Z1814 u100 100),(R Z5324 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2686 84),Z6020,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3460,(R Z6647 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,Z6843,(R u65 Z129 65)⟩,⟨Z1051,(R (R Z4828 u36 36) u100 100),(R Z7636 u92 92),Z1051⟩,⟨Z2138,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2138,Z2138⟩,⟨Z2976,(R Z6184 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3878,(R (R Z7007 u70 70) u118 118),(R (R Z405 u70 70) u88 88)⟩,⟨Z1341,(R Z4951 u22 22),Z7762,Z1341⟩,⟨Z2312,(R (R Z5714 u36 36) u100 100),Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6336,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z595,(R (R Z4285 u22 22) u106 106),Z7157,Z595⟩,⟨Z1550,(R Z5098 u112 112),Z1550,Z1550⟩,⟨(R u113 Z2532 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R Z6564 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4588 u36 36) u100 100),(R Z7277 u82 82),(R u79 Z745 79)⟩,⟨Z1912,(R (R Z5356 u22 22) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R (R Z6054 u70 70) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,Z6675,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z6707,(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z4716 u112 112),Z7355,(R u15 Z766 15)⟩,⟨Z2009,(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),Z2009,Z2009⟩,⟨(R u127 Z2846 127),(R Z6088 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3747,(R Z6879 u118 118),(R u1 Z200 1)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z7667 u92 92),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2159,(R (R Z5598 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u127 Z3045 127),(R Z6216 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,Z4028,(R (R Z7034 u70 70) u118 118),Z472⟩,⟨(R (R Z1416 u20 20) u26 26),Z5006,Z7814,(R (R Z1416 u20 20) u26 26)⟩,⟨Z2354,Z5752,Z2354,Z2354⟩,⟨Z3198,(R Z6460 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),Z4340,(R (R Z7200 u82 82) u118 118),(R u79 Z647 79)⟩,⟨Z1659,(R (R Z5149 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z5955 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,Z6603,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z6731 u82 82),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4752 u22 22),Z7469,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5406 u22 22),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2891,Z6130,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z309 15),Z3799,(R (R Z6911 u70 70) u82 82),(R u15 Z309 15)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z4895,(R Z7684 u92 92),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2236,(R Z5643 u112 112),Z2236,Z2236⟩,⟨Z3085,(R Z6246 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z513 15),Z4100,(R Z7107 u92 92),(R u15 Z513 15)⟩,⟨Z1493,(R Z5040 u106 106),(R Z7835 u118 118),Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5776 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6495,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z693,Z4452,(R Z7240 u82 82),Z693⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5183 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z5996,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z6628,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R Z6760 u82 82),(R u1 Z100 1)⟩,⟨(R u84 Z952 84),(R (R Z4792 u22 22) u106 106),Z7604,(R u84 Z952 84)⟩,⟨Z2107,Z5443,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6156,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3856,(R (R Z6979 u70 70) u92 92),(R u24 Z359 24)⟩,⟨Z1273,(R Z4937 u22 22),Z7749,Z1273⟩,⟨(R Z2263 u36 36),(R Z5683 u112 112),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3114,Z6280,Z3114,Z3114⟩⟩,⟨⟨Z573,Z4184,(R Z7135 u118 118),Z573⟩,⟨(R u90 Z1532 90),(R (R Z5081 u22 22) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2513 49),(R Z5821 u106 106),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3260 127),Z6544,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4551,(R Z7261 u82 82),(R Z722 u70 70)⟩,⟨Z1885,(R Z5341 u22 22),Z1885,Z1885⟩,⟨Z2700,Z6026,Z2700,Z2700⟩,⟨Z3467,Z6654,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3715,Z6857,(R Z163 u36 36)⟩,⟨Z1058,Z4837,(R Z7643 u92 92),Z1058⟩,⟨Z2142,(R (R Z5472 u36 36) u100 100),Z2142,Z2142⟩,⟨(R Z2990 u26 26),(R Z6194 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R (R Z7014 u70 70) u118 118),(R u1 Z415 1)⟩,⟨Z1361,(R Z4962 u112 112),(R Z7768 u118 118),Z1361⟩,⟨Z2319,Z5730,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R Z6344 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z606,(R Z4296 u22 22),Z7162,Z606⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5116,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),(R Z5852 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),Z6570,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4636 u112 112),(R Z7282 u82 82),(R u79 Z749 79)⟩,⟨(R u102 Z1952 102),(R Z5360 u22 22),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2775 u22 22),(R Z6063 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3524,(R Z6682 u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z6713 u70 70),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4728,(R Z7397 u118 118),(R u79 Z786 79)⟩,⟨Z2019,(R (R Z5390 u22 22) u106 106),Z2019,Z2019⟩,⟨(R u127 Z2852 127),(R (R Z6094 u70 70) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z6889 u70 70) u92 92),(R u65 Z232 65)⟩,⟨Z1155,(R Z4879 u112 112),(R (R Z7671 u92 92) u118 118),Z1155⟩,⟨Z2199,Z5607,Z2199,Z2199⟩,⟨(R u127 Z3056 127),(R Z6222 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4057 u22 22),(R Z7046 u82 82),(R Z483 u26 26)⟩,⟨Z1456,Z5011,(R Z7821 u118 118),Z1456⟩,⟨Z2361,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2361,Z2361⟩,⟨Z3210,(R Z6472 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),Z4357,(R (R Z7227 u82 82) u92 92),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z5960,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,Z6610,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z6741,(R u1 Z41 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4758 u36 36) u100 100),Z7478,(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z2059 102),(R Z5410 u22 22),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6135,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,(R (R Z6916 u70 70) u82 82),(R u79 Z328 79)⟩,⟨Z1235,(R Z4900 u112 112),Z7705,Z1235⟩,⟨Z2241,Z5652,Z2241,Z2241⟩,⟨Z3091,Z6255,Z3091,Z3091⟩⟩,⟨⟨Z536,Z4112,(R Z7111 u92 92),Z536⟩,⟨Z1497,Z5045,Z7843,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5781 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6516,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4484,(R Z7245 u82 82),Z697⟩,⟨(R Z1787 u36 36),(R Z5314 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2669 u20 20),Z6004,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3433,Z6635,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z6817,(R u1 Z104 1)⟩,⟨(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),(R Z4798 u22 22),Z7615,(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92)⟩,⟨Z2125,Z5451,Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6164 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3863,(R Z6987 u70 70),(R u24 Z372 24)⟩,⟨(R u90 Z1324 90),(R (R (R Z4942 u22 22) u36 36) u100 100),Z7753,(R u90 Z1324 90)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z5703 u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R Z3121 u92 92),Z6290,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z583,(R Z4264 u22 22),Z7148,Z583⟩,⟨(R u90 Z1538 90),(R Z5086 u22 22),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),(R Z5838 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6552,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4572 u36 36) u100 100),(R Z7267 u82 82),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R Z5346 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6031 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,Z6660,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3722,Z6862,(R (R Z167 u20 20) u36 36)⟩,⟨Z1065,Z4847,(R Z7648 u92 92),Z1065⟩,⟨Z2146,(R (R Z5490 u106 106) u112 112),Z2146,Z2146⟩,⟨(R u90 Z2998 90),(R Z6199 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R Z7019 u70 70),(R u65 Z440 65)⟩,⟨Z1367,(R (R Z4981 u36 36) u100 100),Z7778,Z1367⟩,⟨Z2329,(R (R Z5734 u106 106) u112 112),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z6428,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4300 u22 22) u112 112),Z7166,(R Z614 u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5127,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z5858 u112 112),Z2541,Z2541⟩,⟨(R Z3316 u112 112),Z6576,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4660 u106 106) u112 112),(R Z7286 u82 82),(R u79 Z753 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5365 u22 22),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6068 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3545,Z6688,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R Z6696 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4678 u112 112),(R Z7291 u82 82),(R u15 Z759 15)⟩,⟨Z1977,(R Z5370 u22 22),Z1977,Z1977⟩,⟨(R u63 Z2823 63),(R Z6076 u70 70),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u84 Z179 84),Z3735,Z6868,(R u84 Z179 84)⟩,⟨Z1074,(R Z4855 u112 112),(R Z7659 u92 92),Z1074⟩,⟨Z2151,(R Z5505 u112 112),Z2151,Z2151⟩,⟨(R Z3012 u106 106),(R Z6207 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3992,(R Z7026 u70 70),(R u65 Z450 65)⟩,⟨(R Z1392 u92 92),(R (R Z4992 u36 36) u100 100),Z7800,(R Z1392 u92 92)⟩,⟨Z2344,Z5740,Z2344,Z2344⟩,⟨Z3184,Z6445,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z619 15),Z4320,(R (R Z7176 u82 82) u92 92),(R u15 Z619 15)⟩,⟨(R u24 Z1624 24),Z5140,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2546 49),(R Z5870 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z6588,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,(R Z6723 u70 70),(R u65 Z28 65)⟩,⟨(R Z810 u112 112),Z4740,(R Z7431 u92 92),(R Z810 u112 112)⟩,⟨Z2028,(R (R Z5398 u22 22) u106 106),Z2028,Z2028⟩,⟨(R u24 Z2866 24),(R Z6103 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z244 u70 70),Z3764,(R Z6897 u70 70),(R Z244 u70 70)⟩,⟨(R Z1177 u88 88),(R Z4886 u106 106),(R Z7677 u92 92),(R Z1177 u88 88)⟩,⟨Z2218,(R (R Z5615 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3068,(R (R Z6228 u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u90 Z491 90),Z4072,(R (R Z7051 u82 82) u118 118),(R u90 Z491 90)⟩,⟨Z1471,(R (R Z5018 u36 36) u100 100),Z7827,Z1471⟩,⟨(R Z2372 u38 38),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3222,(R Z6484 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z676,Z4364,(R (R Z7232 u82 82) u92 92),Z676⟩,⟨Z1712,(R Z5173 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z5968,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,Z6618,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R (R Z6752 u82 82) u92 92),(R u65 Z63 65)⟩,⟨(R Z939 u20 20),Z4767,(R (R Z7576 u92 92) u118 118),(R Z939 u20 20)⟩,⟨Z2084,(R Z5415 u22 22),Z2084,Z2084⟩,⟨(R u49 Z2914 49),Z6144,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R (R Z6971 u70 70) u92 92),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),Z4909,(R Z7725 u118 118),(R Z1260 u26 26)⟩,⟨Z2248,Z5660,Z2248,Z2248⟩,⟨Z3097,Z6264,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R (R Z7116 u92 92) u118 118),(R u79 Z550 79)⟩,⟨Z1510,Z5055,(R Z7851 u118 118),Z1510⟩,⟨Z2476,(R (R Z5786 u36 36) u100 100),Z2476,Z2476⟩,⟨(R u127 Z3253 127),Z6535,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,(R (R Z4513 u36 36) u100 100),(R Z7252 u82 82),Z710⟩,⟨Z1809,(R (R Z5320 u22 22) u106 106),Z1809,Z1809⟩,⟨(R u84 Z2680 84),Z6015,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3452,Z6643,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,Z6834,(R u65 Z126 65)⟩,⟨Z1023,Z4812,Z7631,Z1023⟩,⟨(R Z2134 u106 106),Z5461,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,(R Z6174 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3874,(R Z6998 u70 70),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z4948 u22 22) u112 112),Z7759,(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2295,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2295,Z2295⟩,⟨(R u63 Z3126 63),Z6314,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z590,(R (R (R Z4274 u22 22) u36 36) u100 100),Z7154,Z590⟩,⟨(R u90 Z1544 90),(R (R Z5092 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2529 113),(R Z5844 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z6560,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4579 u36 36) u100 100),(R Z7274 u82 82),(R u79 Z742 79)⟩,⟨(R u102 Z1906 102),(R Z5351 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2739 113),(R Z6038 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3501,(R Z6668 u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R Z6703 u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4696 u112 112),(R Z7336 u92 92),(R u15 Z763 15)⟩,⟨Z2002,(R (R (R (R Z5375 u22 22) u36 36) u100 100) u106 106),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R Z6083 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z194,Z3742,Z6874,Z194⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z7664 u92 92),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2155,(R Z5594 u112 112),Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R Z6212 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z460,(R (R Z4012 u36 36) u100 100),(R Z7030 u70 70),Z460⟩,⟨Z1404,Z5001,(R Z7810 u118 118),Z1404⟩,⟨Z2349,(R Z5749 u112 112),Z2349,Z2349⟩,⟨Z3195,(R Z6454 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4329 u36 36) u100 100),(R (R Z7190 u82 82) u92 92),(R u15 Z634 15)⟩,⟨(R Z1655 u92 92),Z5145,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2550 49),Z5938,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R Z6595 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z6727 u70 70),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4748,Z7448,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2039,(R (R Z5402 u22 22) u106 106),Z2039,Z2039⟩,⟨(R u24 Z2875 24),Z6112,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3774,(R (R Z6906 u70 70) u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1191 24),Z4891,(R Z7681 u92 92),(R u24 Z1191 24)⟩,⟨Z2225,(R Z5635 u106 106),Z2225,Z2225⟩,⟨Z3075,Z6234,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4084 u36 36) u100 100),Z7081,(R u90 Z502 90)⟩,⟨Z1481,(R Z5037 u106 106),Z7831,Z1481⟩,⟨(R u102 Z2394 102),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3228 u118 118),(R Z6490 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z690,(R (R Z4432 u36 36) u100 100),(R (R (R Z7236 u82 82) u92 92) u118 118),Z690⟩,⟨(R Z1736 u36 36),(R Z5177 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),Z5991,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,(R Z6623 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z6757 u82 82),Z88⟩,⟨(R u84 Z949 84),(R Z4788 u22 22),Z7591,(R u84 Z949 84)⟩,⟨Z2096,(R (R Z5433 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6151,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z349,Z3848,(R (R Z6975 u70 70) u92 92),Z349⟩,⟨(R u90 Z1267 90),(R Z4917 u112 112),Z7743,(R u90 Z1267 90)⟩,⟨Z2255,(R (R Z5669 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3108,Z6274,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),(R Z4174 u112 112),Z7131,(R u79 Z557 79)⟩,⟨(R u90 Z1527 90),(R Z5076 u22 22),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2509 49),(R Z5818 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6540,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4545,(R Z7257 u82 82),(R Z719 u70 70)⟩,⟨(R Z1815 u100 100),(R Z5325 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2688 84),(R Z6022 u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3462,(R Z6648 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,Z6844,(R u65 Z130 65)⟩,⟨Z1052,(R Z4831 u106 106),(R Z7637 u92 92),Z1052⟩,⟨Z2139,(R (R (R Z5469 u36 36) u100 100) u112 112),Z2139,Z2139⟩,⟨Z2977,(R (R Z6186 u82 82) u92 92),Z2977,Z2977⟩⟩,⟨⟨Z406,Z3879,(R Z7009 u70 70),Z406⟩,⟨Z1343,Z4954,Z7765,Z1343⟩,⟨Z2313,(R (R Z5715 u36 36) u100 100),Z2313,Z2313⟩,⟨(R u127 Z3151 127),Z6338,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z600,(R (R Z4286 u22 22) u106 106),Z7158,Z600⟩,⟨Z1553,Z5099,Z1553,Z1553⟩,⟨(R u113 Z2533 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),Z6566,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4624 u106 106),(R Z7278 u82 82),(R u79 Z746 79)⟩,⟨Z1913,(R Z5357 u22 22),Z1913,Z1913⟩,⟨(R Z2750 u118 118),(R (R Z6056 u70 70) u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3517,Z6676,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z6708,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4718 u112 112),Z7357,(R u15 Z767 15)⟩,⟨Z2013,(R (R (R Z5379 u22 22) u36 36) u100 100),Z2013,Z2013⟩,⟨(R u127 Z2847 127),(R Z6090 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3749,Z6880,(R u1 Z201 1)⟩,⟨Z1129,(R (R Z4865 u36 36) u100 100),(R Z7668 u92 92),Z1129⟩,⟨Z2162,(R Z5601 u106 106),Z2162,Z2162⟩,⟨(R u127 Z3049 127),(R Z6218 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4032,(R (R Z7036 u70 70) u118 118),(R Z480 u26 26)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5008 u112 112),(R Z7817 u118 118),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2355,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2355,Z2355⟩,⟨Z3200,(R Z6464 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4344 u106 106),(R Z7220 u82 82),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z5956 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z6604,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z6736 u92 92),(R u1 Z38 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4755,Z7470,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5407 u22 22),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2902,Z6131,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z315 15),Z3800,(R (R Z6912 u70 70) u82 82),(R u15 Z315 15)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z4897,(R (R Z7685 u92 92) u118 118),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨Z2237,(R Z5648 u112 112),Z2237,Z2237⟩,⟨Z3086,(R Z6248 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),Z4104,(R Z7108 u92 92),(R u15 Z518 15)⟩,⟨Z1494,Z5042,Z7836,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5777 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6503,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,(R Z4456 u112 112),(R Z7241 u82 82),Z694⟩,⟨Z1765,Z5186,Z1765,Z1765⟩,⟨Z2647,Z5999,Z2647,Z2647⟩,⟨Z3420,Z6631,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R (R Z6762 u82 82) u118 118),(R u1 Z101 1)⟩,⟨Z960,(R (R Z4795 u22 22) u112 112),Z7611,Z960⟩,⟨Z2108,(R (R Z5444 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6159,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3858,(R (R (R Z6980 u70 70) u92 92) u118 118),(R u24 Z365 24)⟩,⟨Z1287,(R Z4939 u22 22),Z7750,Z1287⟩,⟨(R Z2264 u36 36),(R (R Z5689 u106 106) u112 112),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3118,Z6282,Z3118,Z3118⟩⟩,⟨⟨Z579,(R Z4254 u22 22),Z7136,Z579⟩,⟨(R u90 Z1533 90),(R Z5083 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2514 49),(R Z5824 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6547,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4558 u36 36) u100 100),(R (R Z7263 u82 82) u118 118),(R Z723 u70 70)⟩,⟨(R Z1892 u38 38),(R (R (R Z5342 u22 22) u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),Z6027,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3488,Z6655,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3716,Z6858,(R (R Z164 u20 20) u36 36)⟩,⟨Z1059,Z4838,(R Z7645 u92 92),Z1059⟩,⟨Z2143,(R Z5484 u112 112),Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R Z6195 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z3883,(R Z7016 u70 70),(R u1 Z426 1)⟩,⟨Z1363,Z4964,Z7772,Z1363⟩,⟨Z2326,Z5731,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6410,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z609,(R (R Z4297 u22 22) u112 112),Z7163,Z609⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5117 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5853 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z6571,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4640,(R Z7283 u82 82),(R u79 Z750 79)⟩,⟨(R u102 Z1955 102),(R Z5361 u22 22),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6064 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3536,(R Z6683 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R (R Z6714 u70 70) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4733,Z7422,(R u79 Z787 79)⟩,⟨Z2022,(R (R Z5393 u22 22) u112 112),Z2022,Z2022⟩,⟨Z2855,(R (R Z6095 u70 70) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R Z6891 u70 70),(R u65 Z233 65)⟩,⟨Z1167,Z4881,(R Z7672 u92 92),Z1167⟩,⟨Z2210,(R (R Z5609 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u127 Z3057 127),(R Z6223 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4059 u22 22),(R Z7047 u82 82),(R Z484 u26 26)⟩,⟨Z1465,(R (R Z5013 u36 36) u100 100),Z7822,Z1465⟩,⟨Z2364,(R (R Z5765 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3213,(R Z6473 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z659 79),Z4359,(R (R Z7228 u82 82) u92 92),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5154 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5962 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z6611,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z6742,(R u1 Z42 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4761 u106 106),Z7479,(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z2060 102),(R Z5411 u22 22),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6136,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3814,(R (R Z6920 u70 70) u92 92),(R u79 Z331 79)⟩,⟨Z1248,Z4903,Z7714,Z1248⟩,⟨Z2242,(R (R Z5653 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3092,Z6256,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z539 79),Z4120,(R Z7112 u92 92),(R u79 Z539 79)⟩,⟨Z1499,Z5046,(R Z7844 u118 118),Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6520,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z703,Z4496,(R (R Z7246 u82 82) u118 118),Z703⟩,⟨(R Z1788 u36 36),(R Z5315 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6007,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3434,Z6636,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R Z6819 u92 92),(R u65 Z115 65)⟩,⟨(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92),Z4802,Z7617,(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92)⟩,⟨Z2128,Z5452,Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6166,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z386,Z3864,(R Z6994 u70 70),Z386⟩,⟨(R u90 Z1333 90),(R Z4944 u22 22),Z7754,(R u90 Z1333 90)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5704 u112 112),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3122 u92 92),Z6292,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z585,(R Z4266 u22 22),(R Z7150 u118 118),Z585⟩,⟨(R u90 Z1539 90),(R Z5087 u22 22),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2525 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6555,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z7268 u82 82),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),(R Z5347 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2712 49),(R Z6032 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3495,Z6662,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z172,Z3726,Z6863,Z172⟩,⟨Z1069,Z4848,(R (R Z7650 u92 92) u118 118),Z1069⟩,⟨Z2147,(R Z5493 u106 106),Z2147,Z2147⟩,⟨Z3002,(R Z6200 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),(R Z3946 u106 106),(R (R Z7020 u70 70) u118 118),(R u65 Z441 65)⟩,⟨Z1381,(R Z4987 u112 112),Z7779,Z1381⟩,⟨Z2338,(R Z5735 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6430,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4302 u22 22),(R Z7168 u118 118),(R Z615 u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5128 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5859 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z6579,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R Z4661 u106 106),(R Z7287 u82 82),(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R Z5366 u22 22) u106 106),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2806,(R Z6070 u70 70),Z2806,Z2806⟩,⟨Z3546,Z6690,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3557,Z6699,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4680 u112 112),(R (R Z7292 u82 82) u118 118),(R u15 Z760 15)⟩,⟨Z1978,(R Z5371 u22 22),Z1978,Z1978⟩,⟨(R u63 Z2824 63),(R Z6079 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3737,Z6870,(R u84 Z181 84)⟩,⟨Z1075,Z4857,(R Z7660 u92 92),Z1075⟩,⟨Z2152,Z5508,Z2152,Z2152⟩,⟨Z3018,(R Z6208 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4000,(R Z7027 u70 70),(R u65 Z452 65)⟩,⟨Z1393,Z4996,(R Z7801 u118 118),Z1393⟩,⟨Z2345,Z5742,Z2345,Z2345⟩,⟨Z3188,Z6446,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4325,(R Z7181 u82 82),(R u15 Z621 15)⟩,⟨Z1629,(R Z5141 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z5872,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,Z6590,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z6724 u70 70),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4741 u36 36) u100 100),(R (R Z7432 u92 92) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R (R (R Z5399 u22 22) u106 106) u112 112),Z2029,Z2029⟩,⟨Z2871,(R Z6104 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3765,(R (R Z6899 u70 70) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4887 u106 106),(R Z7678 u92 92),(R Z1179 u88 88)⟩,⟨Z2219,(R (R Z5616 u36 36) u100 100),Z2219,Z2219⟩,⟨Z3071,(R Z6230 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z496,Z4076,(R Z7052 u82 82),Z496⟩,⟨Z1478,(R (R Z5019 u36 36) u100 100),(R Z7828 u118 118),Z1478⟩,⟨(R Z2374 u38 38),(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3224 u118 118),(R (R Z6486 u92 92) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z678,Z4424,(R (R Z7233 u82 82) u92 92),Z678⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5174 u106 106) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),(R Z5982 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,Z6619,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R Z6754 u82 82),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z4784 u22 22),(R Z7577 u92 92),(R Z940 u20 20)⟩,⟨Z2089,(R Z5416 u22 22),Z2089,Z2089⟩,⟨(R u49 Z2920 49),Z6147,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R (R Z6972 u70 70) u92 92),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z4910,(R Z7730 u118 118),(R u90 Z1262 90)⟩,⟨Z2249,Z5661,Z2249,Z2249⟩,⟨Z3099,Z6266,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4152 u36 36) u100 100),(R Z7117 u92 92),(R u79 Z551 79)⟩,⟨Z1516,Z5056,(R Z7852 u118 118),Z1516⟩,⟨Z2477,(R (R Z5787 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z6536,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z713,(R (R Z4515 u36 36) u100 100),(R Z7254 u82 82),Z713⟩,⟨(R Z1812 u100 100),(R Z5322 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u84 Z2682 84),Z6016,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3456,Z6644,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,Z6841,(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),Z4826,(R Z7632 u118 118),(R Z1046 u22 22)⟩,⟨Z2135,Z5463,Z2135,Z2135⟩,⟨Z2965,(R Z6176 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3875,(R (R Z6999 u70 70) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4949 u22 22),Z7760,(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2300,(R (R Z5711 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6323,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z591,(R (R (R Z4275 u22 22) u36 36) u100 100),Z7155,Z591⟩,⟨(R u90 Z1545 90),Z5094,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2530 113),(R Z5845 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z6562 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4580 u36 36) u100 100),(R Z7275 u82 82),(R u79 Z743 79)⟩,⟨(R u102 Z1907 102),(R Z5352 u22 22),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2743 113),(R Z6040 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3503,Z6672,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z6704 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4700,(R Z7338 u92 92),(R u15 Z764 15)⟩,⟨Z2004,(R (R (R Z5376 u22 22) u36 36) u100 100),Z2004,Z2004⟩,⟨(R u127 Z2840 127),(R Z6084 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3745,(R Z6876 u118 118),(R u1 Z195 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z4862 u36 36) u100 100),(R (R Z7665 u92 92) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2156,Z5595,Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z6214 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z463,Z4020,(R (R Z7032 u70 70) u118 118),Z463⟩,⟨Z1413,(R (R Z5002 u36 36) u100 100),Z7811,Z1413⟩,⟨Z2351,Z5750,Z2351,Z2351⟩,⟨Z3196,(R Z6456 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4331 u36 36) u100 100),(R Z7197 u82 82),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z5146,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),Z5942,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,(R Z6596 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R (R Z6729 u70 70) u118 118),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),Z4749,Z7452,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,(R (R Z5404 u22 22) u112 112),Z2040,Z2040⟩,⟨(R u24 Z2878 24),Z6120,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z300,Z3793,(R (R Z6908 u70 70) u82 82),Z300⟩,⟨(R u24 Z1192 24),Z4892,(R Z7682 u92 92),(R u24 Z1192 24)⟩,⟨Z2229,(R Z5636 u106 106),Z2229,Z2229⟩,⟨Z3080,Z6242,Z3080,Z3080⟩⟩,⟨⟨(R Z507 u106 106),Z4092,Z7101,(R Z507 u106 106)⟩,⟨Z1482,(R (R Z5038 u106 106) u112 112),(R Z7832 u118 118),Z1482⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z5774 u36 36) u100 100),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3229 u118 118),(R Z6492 u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z691,Z4440,(R (R Z7237 u82 82) u92 92),Z691⟩,⟨(R Z1737 u38 38),Z5178,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),Z5992,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3415,(R Z6624 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R Z6758 u82 82),(R u1 Z91 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4789 u22 22) u36 36) u100 100),Z7592,(R u84 Z950 84)⟩,⟨Z2102,(R Z5439 u112 112),Z2102,Z2102⟩,⟨(R u49 Z2930 49),Z6152,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z353,Z3849,(R (R Z6977 u70 70) u92 92),Z353⟩,⟨(R u90 Z1268 90),Z4918,(R Z7746 u118 118),(R u90 Z1268 90)⟩,⟨Z2258,(R (R Z5670 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3109,Z6276,Z3109,Z3109⟩⟩,⟨⟨Z562,(R Z4176 u112 112),Z7132,Z562⟩,⟨Z1528,(R Z5077 u22 22),Z1528,Z1528⟩,⟨(R u49 Z2510 49),(R (R Z5819 u106 106) u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6541,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z720,Z4547,(R Z7258 u82 82),Z720⟩,⟨Z1817,(R Z5326 u22 22),Z1817,Z1817⟩,⟨(R u84 Z2691 84),(R Z6023 u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3463,Z6651,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z6847,Z141⟩,⟨Z1053,(R Z4834 u112 112),(R Z7638 u92 92),Z1053⟩,⟨Z2140,(R (R Z5470 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2987 u26 26),(R (R Z6188 u82 82) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R Z7012 u70 70),(R u1 Z408 1)⟩,⟨Z1345,(R (R Z4956 u36 36) u100 100),(R Z7766 u118 118),Z1345⟩,⟨Z2315,(R (R Z5716 u36 36) u100 100),Z2315,Z2315⟩,⟨(R u127 Z3152 127),Z6340,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z602,(R (R Z4287 u22 22) u106 106),Z7159,Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5100,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z6567,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R Z7279 u82 82),(R u79 Z747 79)⟩,⟨Z1923,(R Z5358 u22 22),Z1923,Z1923⟩,⟨Z2764,(R Z6059 u70 70),Z2764,Z2764⟩,⟨Z3519,Z6678,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R Z6711 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4720 u112 112),Z7378,(R u15 Z768 15)⟩,⟨Z2015,(R (R (R Z5380 u22 22) u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6091 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R Z6883 u118 118),(R u1 Z206 1)⟩,⟨(R u24 Z1130 24),(R (R Z4866 u36 36) u100 100),(R Z7669 u92 92),(R u24 Z1130 24)⟩,⟨Z2189,(R Z5604 u112 112),Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R Z6219 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z481,Z4040,(R (R Z7041 u82 82) u92 92),Z481⟩,⟨Z1447,Z5009,Z7819,Z1447⟩,⟨Z2358,(R (R Z5762 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3201,(R Z6467 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),Z4348,(R Z7222 u82 82),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5151 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5958,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3353,Z6607,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z6738,(R u1 Z39 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4756,Z7471,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5408 u22 22) u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2906 u118 118),Z6132,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3810,(R (R Z6913 u70 70) u82 82),(R u15 Z318 15)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z4898 u112 112),(R (R Z7687 u92 92) u118 118),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2238,Z5650,Z2238,Z2238⟩,⟨Z3087,Z6250,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z519 15),(R Z4106 u112 112),(R Z7109 u92 92),(R u15 Z519 15)⟩,⟨Z1495,(R Z5043 u112 112),(R Z7838 u118 118),Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6512,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z695,Z4468,(R Z7243 u82 82),Z695⟩,⟨Z1783,(R Z5189 u112 112),Z1783,Z1783⟩,⟨Z2658,Z6000,Z2658,Z2658⟩,⟨Z3428,Z6632,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R Z6763 u82 82),(R u1 Z102 1)⟩,⟨Z969,(R Z4796 u22 22),Z7612,Z969⟩,⟨Z2121,(R Z5447 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6160,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,Z3860,(R (R Z6981 u70 70) u92 92),Z366⟩,⟨(R u90 Z1320 90),(R Z4940 u22 22),Z7751,(R u90 Z1320 90)⟩,⟨Z2278,(R Z5690 u106 106),Z2278,Z2278⟩,⟨(R Z3119 u92 92),(R Z6286 u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z580,(R Z4256 u22 22),(R Z7143 u118 118),Z580⟩,⟨Z1535,(R (R Z5084 u22 22) u112 112),Z1535,Z1535⟩,⟨(R u49 Z2515 49),(R Z5828 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6548,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z7264 u82 82),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R Z5344 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),Z6028,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3489,Z6656,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3718,Z6859,(R (R Z165 u20 20) u36 36)⟩,⟨Z1063,(R (R Z4839 u36 36) u100 100),(R Z7646 u92 92),Z1063⟩,⟨Z2144,Z5486,Z2144,Z2144⟩,⟨Z2992,(R Z6196 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R Z7017 u70 70),(R u65 Z434 65)⟩,⟨Z1364,Z4965,(R Z7774 u118 118),Z1364⟩,⟨Z2327,(R Z5732 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z6412,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4298 u22 22) u112 112),Z7164,(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5124,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z5855,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z6572,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4648,(R Z7284 u82 82),(R u79 Z751 79)⟩,⟨(R u102 Z1961 102),(R Z5362 u22 22),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6066 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3538,(R Z6684 u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R (R Z6719 u70 70) u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z789 79),(R Z4735 u22 22),(R Z7424 u92 92),(R u79 Z789 79)⟩,⟨Z2024,(R Z5394 u22 22),Z2024,Z2024⟩,⟨Z2859,(R Z6099 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R Z6893 u70 70),(R u65 Z237 65)⟩,⟨Z1168,Z4882,(R Z7673 u92 92),Z1168⟩,⟨Z2212,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R Z6224 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4061,(R Z7048 u82 82),(R Z485 u26 26)⟩,⟨Z1468,(R (R (R Z5014 u36 36) u100 100) u106 106),Z7824,Z1468⟩,⟨Z2367,(R (R Z5766 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3215,(R Z6474 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),Z4360,(R (R Z7229 u82 82) u92 92),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5155 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),(R Z5963 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,Z6612,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z6744,(R u1 Z43 1)⟩,⟨Z917,Z4763,Z7485,Z917⟩,⟨(R u102 Z2072 102),(R (R Z5412 u22 22) u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2910 u88 88),Z6139,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3816,(R (R Z6934 u70 70) u92 92),(R u79 Z334 79)⟩,⟨(R Z1256 u26 26),(R Z4905 u22 22),Z7715,(R Z1256 u26 26)⟩,⟨Z2243,Z5655,Z2243,Z2243⟩,⟨Z3094,Z6258,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z543 79),(R Z4126 u22 22),(R Z7113 u92 92),(R u79 Z543 79)⟩,⟨Z1500,(R Z5051 u112 112),Z7845,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6522,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R Z4498 u112 112),(R Z7247 u82 82),Z704⟩,⟨(R Z1789 u36 36),(R Z5316 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6008,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3437,Z6639,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R Z6822 u92 92),(R u65 Z116 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z4803 u36 36) u100 100),Z7622,(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨(R Z2130 u106 106),Z5453,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6168,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z397,Z3866,(R Z6995 u70 70),Z397⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z4945 u22 22) u106 106),Z7755,(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R (R Z2292 u100 100) u106 106),Z5705,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R Z3123 u92 92),(R Z6302 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z587,(R Z4268 u22 22),Z7151,Z587⟩,⟨Z1541,Z5089,Z1541,Z1541⟩,⟨(R u113 Z2526 113),(R Z5840 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6556,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4576 u36 36) u100 100) u112 112),(R (R Z7270 u82 82) u118 118),(R u15 Z732 15)⟩,⟨(R u102 Z1900 102),(R (R Z5348 u22 22) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2718 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3496,Z6663,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3727,Z6864,(R u84 Z173 84)⟩,⟨Z1070,(R (R Z4849 u36 36) u100 100),(R Z7651 u92 92),Z1070⟩,⟨Z2148,(R Z5499 u112 112),Z2148,Z2148⟩,⟨(R u90 Z3004 90),(R Z6202 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z446 65),Z3976,(R Z7021 u70 70),(R u65 Z446 65)⟩,⟨(R Z1388 u92 92),Z4988,(R Z7780 u118 118),(R Z1388 u92 92)⟩,⟨Z2340,(R Z5736 u106 106),Z2340,Z2340⟩,⟨Z3175,Z6436,Z3175,Z3175⟩⟩,⟨⟨(R Z616 u92 92),(R Z4304 u22 22),Z7169,(R Z616 u92 92)⟩,⟨Z1606,(R Z5134 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z5864 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),(R Z4664 u106 106),(R (R Z7288 u82 82) u118 118),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z5367 u22 22),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u63 Z2814 63),(R Z6071 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3547,Z6691,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34742 ok34742)
