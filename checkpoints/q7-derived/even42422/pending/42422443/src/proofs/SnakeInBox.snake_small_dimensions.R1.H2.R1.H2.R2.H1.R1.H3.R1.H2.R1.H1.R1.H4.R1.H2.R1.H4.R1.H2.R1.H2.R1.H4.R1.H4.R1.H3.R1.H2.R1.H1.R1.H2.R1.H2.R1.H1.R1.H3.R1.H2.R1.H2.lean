import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s40484 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105595) (lf 13556596772) (lf 90117)) (node (lf 1315073083908046852) (lf 954870335600754742) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 97926681115941660810297348) (lf 8265105215404137693238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 13959422032) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9597722763) (lf 3359007) (lf 103361341259824) (lf 9597722763)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 11745452171) (lf 11745452171)) (node (lf 6241787973) (lf 1080980466318344264) (lf 6241787973) (lf 6241787973)) (node (lf 66528037642281) (lf 8560036922513145774088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1243039678521843716) (lf 3408201) (lf 115461069619256) (lf 1243039678521843716)) (node (lf 134153036562580) (lf 9297978760649094119464) (lf 134153036562580) (lf 134153036562580)) (node (lf 102158438020456222141603906) (lf 1044940126038065160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 666609717912698892) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86322065875085) (lf 3178869) (lf 120959835799626) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 8264979110216524578862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 105015306240048) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 93468420816916) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1204363) (lf 8658067521) (lf 846767993437683750) (lf 1204363)) (node (lf 100616656707719) (lf 1116999922857476160) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 8855392020763685584954) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 16376127604) (lf 1990885) (lf 1990885))) (node (node (lf 10537246853) (lf 3309863) (lf 1044946171204288560) (lf 10537246853)) (node (lf 61026184060971) (lf 7822284264148849655836) (lf 61026184060971) (lf 61026184060971)) (node (lf 100948774286038799349235726) (lf 8855392031758801862734) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080992019110461608) (lf 7674674271766769500168) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3691175943) (lf 3490127) (lf 909830486070214716) (lf 3691175943)) (node (lf 100617327796375) (lf 9298023796645367906344) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 1098983321835044876) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 990868890009862156) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117288054694580748428) (lf 3416479) (lf 14093746258) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 981880382318772270) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 12819251250) (lf 6241869909) (lf 6241869909)) (node (lf 1153058410180968632) (lf 7674755343157132083220) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 9463472261) (lf 17248821441) (lf 9002920926362240368678) (lf 9463472261)) (node (lf 26940786663433) (lf 1080980466318344227) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 1080969471201968192) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 630578721870413832) (lf 7852630117) (lf 7852630117))) (node (node (lf 5436219407) (lf 3326259) (lf 1098999263142838320) (lf 5436219407)) (node (lf 7583703087) (lf 8855392004271011168284) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 9150566962934502342742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 7674737322161552801800) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416360585) (lf 3440987) (lf 111063828348996) (lf 12416360585)) (node (lf 16711622839) (lf 9150539916047970631720) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785941) (lf 1044940126843371540) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 8560172032700990390284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319063) (lf 963877533110681628) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 9298122879135705120814) (lf 516151) (lf 516151)) (node (lf 105181121531399715726983196) (lf 945860937725395004) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727732019261) (lf 11140382756) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 127554758180906) (lf 13355786375)) (node (lf 101716168335497) (lf 7600815248872875294748) (lf 101716168335497) (lf 101716168335497)) (node (lf 129206509461643) (lf 9150548936441364922432) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986798631) (lf 846751500763168776) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3440961) (lf 103366441533496) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 7084333443002902364200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 925777) (lf 860264503768612872) (lf 925777) (lf 925777)) (node (lf 16040714415) (lf 9127690248) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698127515) (lf 3228003) (lf 1098986069003436100) (lf 14698127515)) (node (lf 33539064487979) (lf 6863008546213539004462) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164807) (lf 127556167467044) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 134149814779916) (lf 16712130803) (lf 16712130803))) (node (node (lf 532513) (lf 954858784151855150) (lf 532513) (lf 532513)) (node (lf 1153027620231151776) (lf 7822284278442500816950) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1826911) (lf 909835989198389318) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 12348489764) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 155655) (lf 2056439) (lf 1044949469739221028) (lf 155655)) (node (lf 1315106069256880132) (lf 954870335869190202) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125357547602052) (lf 7600923351756606799930) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153045214564941984) (lf 990907379560972370) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11476787339) (lf 3490079) (lf 990899676335603760) (lf 11476787339)) (node (lf 15771984011) (lf 7084369465202851627036) (lf 15771984011) (lf 15771984011)) (node (lf 6241787917) (lf 1008923970718318664) (lf 6241787917) (lf 6241787917)) (node (lf 108807456308923179341512744) (lf 828737101985349640) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537312403) (lf 3162443) (lf 134152767569976) (lf 10537312403)) (node (lf 31339772698647) (lf 8264979106917989695528) (lf 31339772698647) (lf 31339772698647)) (node (lf 102158438020456222074355730) (lf 105012755988492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663492304) (lf 9395535884) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 121506572230797) (lf 3252619) (lf 990902975944425546) (lf 121506572230797)) (node (lf 1548349) (lf 864786790799114286) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 111057050353712) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 990873288056373268) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 91266713255974) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 119859854393416) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173319) (lf 8265105217603160948794) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990887) (lf 120953527591004) (lf 1990887) (lf 1990887))) (node (node (lf 122887) (lf 3244331) (lf 990906273405468720) (lf 122887)) (node (lf 91277957943849737030778894) (lf 8855301932278463594524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967755) (lf 8265105231896812109908) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925227) (lf 7305757404690416893960) (lf 1925227) (lf 1925227))) (node (node (lf 1499287) (lf 3293523) (lf 115461338054716) (lf 1499287)) (node (lf 9076653869361651925142) (lf 1008898681950765096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 860285395295158292) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 7674674273965792755724) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8117414157133615890572) (lf 3539325) (lf 134155183489116) (lf 8117414157133615890572)) (node (lf 1581245) (lf 1135002771931070510) (lf 1581245) (lf 1581245)) (node (lf 6241869853) (lf 105015306715186) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 114359142055956) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 9002956955159259398182) (lf 13221601413)) (node (lf 57727112241161) (lf 1135023667417153620) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532530700077023300) (lf 8265069192104676802624) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7852564517) (lf 6789068426640514777096) (lf 7852564517) (lf 7852564517))) (node (node (lf 5436219401) (lf 3277113) (lf 101167015591986) (lf 5436219401)) (node (lf 11216124835161333678120) (lf 8265105201110486532124) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7583965263) (lf 9298167937122211463254) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 7674755336560062316552) (lf 7584210991) (lf 7584210991))) (node (node (lf 101165808402580) (lf 3277149) (lf 8117504248913009967172) (lf 101165808402580)) (node (lf 16711622839) (lf 9150548923247225389096) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 12818186276) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 7674755338759085572108) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269911) (lf 864783491928686632) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 9298140893534214635566) (lf 1564855) (lf 1564855)) (node (lf 139103053766869) (lf 1098983325056270396) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329235005) (lf 101158828245028) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13355901063) (lf 3457297) (lf 11945787440) (lf 13355901063)) (node (lf 101166412513416) (lf 8264898035527627112476) (lf 101166412513416) (lf 101166412513416)) (node (lf 1053955576127045770) (lf 8855446067257749012544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257863) (lf 936823494652755976) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3547567) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 12685041813) (lf 7895990182247599030312) (lf 12685041813) (lf 12685041813)) (node (lf 7584096337) (lf 860285394489851912) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 1044909887589253128) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698111115) (lf 3178857) (lf 9002947965552190685254) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 7822239238048180518958) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1108007568553951430) (lf 12819152934) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 1098955282677858316) (lf 16577880279) (lf 16577880279))) (node (node (lf 12953329821) (lf 1008901980485607470) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 778319) (lf 13288333382) (lf 778319) (lf 778319)) (node (lf 1139548161054572732) (lf 891820483057057828) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 2023615) (lf 15570108452) (lf 1138821)) (node (lf 56628540203047) (lf 927848738507571264) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 8265006138411358617658) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 115461539594322) (lf 876645) (lf 876645))) (node (node (lf 13624500363) (lf 3227941) (lf 936857579513495600) (lf 13624500363)) (node (lf 12617859212) (lf 9297978754052024352796) (lf 12617859212) (lf 12617859212)) (node (lf 7315431437) (lf 1117012562409111624) (lf 7315431437) (lf 7315431437)) (node (lf 132506789404841) (lf 936823494652854280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220741) (lf 3391821) (lf 7674728343549600366652) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 864783492264230952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410819158163) (lf 860288693293219852) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 828739301008605196) (lf 7718199347) (lf 7718199347))) (node (node (lf 121506840682645) (lf 3449251) (lf 127557308317776) (lf 121506840682645)) (node (lf 68723839311901) (lf 8043645202929371578414) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675162) (lf 120959097602096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 101165002326036) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2483101701) (lf 17249050865) (lf 101166210285606) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 138551552344136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 9150666026733141884986) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 6936606350433440595976) (lf 1925315) (lf 1925315))) (node (node (lf 11745222795) (lf 3457327) (lf 14093533232) (lf 11745222795)) (node (lf 1071961176664260774) (lf 954848888547246108) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967695) (lf 8855446078252865290324) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 7453367386077380771848) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159239) (lf 3359063) (lf 134153036005436) (lf 12282159239)) (node (lf 35737953558569) (lf 7822347321140702724136) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995510293) (lf 909832138022010900) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 7674692288364302270476) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 778273) (lf 3473791) (lf 1044956067077619804) (lf 778273)) (node (lf 139101174472861) (lf 7896161322331974303790) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555767837) (lf 12348809272) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 115458653700116) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 134151559610406) (lf 1006706695)) (node (lf 31338833158153) (lf 1080987066810892384) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 8043735284817523802176) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 7674512142180183867400) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090458612383756) (lf 3440955) (lf 9002920932959310135346) (lf 10035389090458612383756)) (node (lf 11289920813158002606098) (lf 9298140883638609985564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436465225) (lf 9298167939321234718810) (lf 5436465225) (lf 5436465225)) (node (lf 16175194347) (lf 114358336749576) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269787) (lf 3408225) (lf 8117513256112264724548) (lf 1269787)) (node (lf 1515689) (lf 9150566937645734903848) (lf 1515689) (lf 1515689)) (node (lf 1098999269653364932) (lf 111063492804644) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 114358605185036) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237135) (lf 954870334661230632) (lf 1237135) (lf 1237135)) (node (lf 96716463925156082222497824) (lf 9150666020136072118318) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 123709890928797) (lf 13154902084) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658288700) (lf 393252) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4899282953) (lf 3277077) (lf 936849882931986480) (lf 4899282953)) (node (lf 1044936279962468488) (lf 6715398554930970476572) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315529803) (lf 9298239982621621616704) (lf 7315529803) (lf 7315529803)) (node (lf 16577781959) (lf 74774038741000) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 3293509) (lf 882806689282687032) (lf 14161436819)) (node (lf 16443220153) (lf 9150368779262130241576) (lf 16443220153) (lf 16443220153)) (node (lf 131956429430990) (lf 909832137216704520) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991999184976) (lf 6272559594774731063308) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 51129237020685) (lf 3244397) (lf 13288439878) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 8855256906177794457646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 882798991828877354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 936830091722522644) (lf 16577650871) (lf 16577650871))) (node (node (lf 15101075617) (lf 1116988376039227438) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 1080963973643829302) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 945866985240674378) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 990899676335603748) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 1098999263142838308) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687883271) (lf 1008908577555415098) (lf 56630687883271) (lf 56630687883271)) (node (lf 942187) (lf 15570821224) (lf 942187) (lf 942187))) (node (node (lf 106507) (lf 3162407) (lf 108858899480624) (lf 106507)) (node (lf 12617859212) (lf 8264979100320919928860) (lf 12617859212) (lf 12617859212)) (node (lf 12249124504285802430476) (lf 1135030259721961544) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 136904835899561) (lf 74774038839304) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295474325) (lf 3359055) (lf 7674737350748855124028) (lf 14295474325)) (node (lf 101717107957911) (lf 8043645199630836695080) (lf 101717107957911) (lf 101717107957911)) (node (lf 8043744303020015894674) (lf 945860934504169484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 909804095509233676) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 3187075) (lf 1044949470007853136) (lf 121506572181645)) (node (lf 106115557187741) (lf 9298023799943902789678) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555817045) (lf 860288695843356722) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 7674728321559367811092) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630618117) (lf 17249018081) (lf 107763280150566) (lf 4630618117)) (node (lf 26940786663461) (lf 963886881576763476) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 954868679756546112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892968591) (lf 3162419) (lf 884784) (lf 13892968591)) (node (lf 3288719401) (lf 1080949679992668188) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 9298239993616737894484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 8117450172732132589576) (lf 15772246187) (lf 15772246187))) (node (node (lf 12416376981) (lf 3490135) (lf 8117459212916736180292) (lf 12416376981)) (node (lf 1405189058262908968) (lf 9150512894450206359592) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 12544200348022960848916) (lf 945837291984273428) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576213) (lf 7453367388276404027404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 188431) (lf 878307490923020316) (lf 188431) (lf 188431)) (node (lf 16980091037) (lf 9150539919346505515054) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 105015709368376) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 134150351650836) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 93465736511530) (lf 4765048839)) (node (lf 57728186064937) (lf 6715371533333206204444) (lf 57728186064937) (lf 57728186064937)) (node (lf 58829979607051) (lf 9298113881832055013440) (lf 58829979607051) (lf 58829979607051)) (node (lf 7986815079) (lf 9002677715489687502856) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422724115) (lf 3277117) (lf 11946262578) (lf 3422724115)) (node (lf 16308953267) (lf 9298239962830412316700) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 9298276037806919712880) (lf 7583965257) (lf 7583965257)) (node (lf 16040943823) (lf 115457848393736) (lf 16040943823) (lf 16040943823))) (node (node (lf 6107389979) (lf 3514795) (lf 134153572876356) (lf 6107389979)) (node (lf 136902151184553) (lf 9298167911833444024360) (lf 136902151184553) (lf 136902151184553)) (node (lf 1098999269653250196) (lf 1564708) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 115458116829196) (lf 8121147479) (lf 8121147479))) (node (node (lf 1318945) (lf 878301994572759086) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 837769591081353270) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1008927827197329564) (lf 1044942872669577284) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067049149) (lf 11945787428) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 92368171745412) (lf 3391773) (lf 909830483788398640) (lf 92368171745412)) (node (lf 10994736881380318601250) (lf 7822203199355556839452) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5033730061) (lf 1117005965339246664) (lf 5033730061) (lf 5033730061)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841))) (node (node (lf 1243008891726479364) (lf 3227975) (lf 8117477220718175928376) (lf 1243008891726479364)) (node (lf 134153036562610) (lf 819747495990444072) (lf 134153036562610) (lf 134153036562610)) (node (lf 50033618231379) (lf 12818907144) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 7453151215494289850380) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 85837127663781805736280084) (lf 3457393) (lf 114362765934666) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 837765193034842158) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 11409285162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 7231871355800711905300) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 417827) (lf 1135002771931029550) (lf 417827) (lf 417827)) (node (lf 5704851525) (lf 8855392018564662329398) (lf 5704851525) (lf 5704851525)) (node (lf 12987084341976450695200) (lf 990902975072010314) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 936857579513495588) (lf 1007711) (lf 1007711)))))) (node (node (node (node (node (lf 155653) (lf 2105591) (lf 990902974870536228) (lf 155653)) (node (lf 1315106069458231330) (lf 1008906383028650038) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 125908377182341) (lf 8265123229802647207990) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345474209) (lf 14966980688) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403029131) (lf 3408159) (lf 909834881834975280) (lf 10403029131)) (node (lf 15772016811) (lf 9150368772665060474908) (lf 15772016811) (lf 15772016811)) (node (lf 7315529797) (lf 1117009263874179144) (lf 7315529797) (lf 7315529797)) (node (lf 62129453998121) (lf 747672312182259720) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10537312403) (lf 3424585) (lf 120958627840056) (lf 10537312403)) (node (lf 1499191) (lf 7084387486198430908456) (lf 1499191) (lf 1499191)) (node (lf 102157552558725185994768402) (lf 105012488142856) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507124957392) (lf 9002677717688710758412) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 103914386186389) (lf 3277173) (lf 127556905664586) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 8855274920576303972398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 105015708942384) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 882786895388868628) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 8658034801) (lf 882796790993518630) (lf 1335435)) (node (lf 127005875314855) (lf 1135014321366990912) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 9150539925943575281722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 16375513183) (lf 1876163) (lf 1876163))) (node (node (lf 85771370446980) (lf 3424553) (lf 111057922768944) (lf 85771370446980)) (node (lf 91276186993368266130636814) (lf 7896071240443822080028) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465358) (lf 8043744299713359953998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020816129425576) (lf 101164197019656) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5838921751) (lf 3162451) (lf 114361826410556) (lf 5838921751)) (node (lf 135801968418983) (lf 927833887450136616) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995625029) (lf 105013292859412) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 1044912086343614476) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939732) (lf 3441021) (lf 134154512400466) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 1008901980485648430) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605909) (lf 11946156082) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 111060607123476) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 9482761497348356702400) (lf 114360350015526) (lf 10000343173)) (node (lf 57727649128487) (lf 1080980466318344259) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 1116998268757803072) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 666607514057605128) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288440841) (lf 3359031) (lf 127550597431344) (lf 3288440841)) (node (lf 4362477609) (lf 9150539909450900865052) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 108860778528776) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12416458889) (lf 3473755) (lf 8117477227315245695044) (lf 12416458889)) (node (lf 12953526455) (lf 9298113868637915480104) (lf 12953526455) (lf 12953526455)) (node (lf 134704470319301) (lf 105013293449236) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980582645) (lf 882782500026875916) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319055) (lf 1008913529384468508) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 8265123225404600696878) (lf 516143) (lf 516143)) (node (lf 123709890978005) (lf 12819333180) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889558125) (lf 1044926379994693668) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 11409391658) (lf 11208351879)) (node (lf 128105521160359) (lf 7822176177757792567324) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314768011) (lf 8265123235300205346880) (lf 129207314768011) (lf 129207314768011)) (node (lf 6912794663) (lf 882780298319003656) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3473729) (lf 8117414170323392626744) (lf 10403094675)) (node (lf 12685090995) (lf 783718698971414568) (lf 12685090995) (lf 12685090995)) (node (lf 62128917192777) (lf 666607518017028104) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 134149546344456) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12550627475) (lf 3260771) (lf 111063962566726) (lf 12550627475)) (node (lf 33539064487963) (lf 7084369475098456277038) (lf 33539064487963) (lf 33539064487963)) (node (lf 118211661586583) (lf 12818677796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 8560280119092047478796) (lf 16712130791) (lf 16712130791))) (node (node (lf 794657) (lf 954870335063883822) (lf 794657) (lf 794657)) (node (lf 1153027620231119008) (lf 7896071254737473241142) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 794719) (lf 945864786217418822) (lf 794719) (lf 794719)) (node (lf 1153060609606975676) (lf 1044936275599491108) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 155659) (lf 2056431) (lf 114356457701412) (lf 155659)) (node (lf 1368103) (lf 1135009369000796218) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9445746397716005126304) (lf 990907373118521426) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13624270987) (lf 3522847) (lf 1044942872669356080) (lf 13624270987)) (node (lf 102816082649227) (lf 819740898920677404) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315529741) (lf 1080981565829988424) (lf 7315529741) (lf 7315529741)) (node (lf 108807751456828358694338600) (lf 846751500763267080) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10537312389) (lf 3244363) (lf 990893080339775544) (lf 10537312389)) (node (lf 65424633258023) (lf 8855274917277769089064) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 860280996711710732) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 990868890009763852) (lf 1990771) (lf 1990771))) (node (node (lf 121508719730843) (lf 3375481) (lf 1044946171472969802) (lf 121508719730843)) (node (lf 35738222026781) (lf 7600923345159537033262) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407790235) (lf 115461539381296) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554745) (lf 1044916484390125588) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1089541) (lf 8657969217) (lf 1098969576328527910) (lf 1089541)) (node (lf 127005338427527) (lf 123156241842248) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575865442498) (lf 8265123232001670463546) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892547) (lf 127556167499880) (lf 1892547) (lf 1892547))) (node (node (lf 385039) (lf 3260715) (lf 1044949469739221040) (lf 385039)) (node (lf 96218744414351) (lf 9150449837458353291292) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 8855401042256591503444) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742795) (lf 7674692286165279014920) (lf 7315742795) (lf 7315742795))) (node (node (lf 1761431) (lf 3342675) (lf 120958896275516) (lf 1761431)) (node (lf 9076653869361651826838) (lf 1080956277062434856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 860288693830090772) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 101164465455116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 270363) (lf 3359103) (lf 15570141288) (lf 270363)) (node (lf 12953559197) (lf 7822347324439237607470) (lf 12953559197) (lf 12953559197)) (node (lf 68725718605853) (lf 882810542673657912) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 8560226080294565445652) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 120957419880486) (lf 13221666949)) (node (lf 31339370061861) (lf 981902379597906006) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101424440460528091144) (lf 8855365002464456196160) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 6936642379230459625480) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035244966473235529736) (lf 3326265) (lf 7748515314347014651954) (lf 10035244966473235529736)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 663631) (lf 9298239994716249522262) (lf 663631) (lf 663631)) (node (lf 7449960527) (lf 111059801817096) (lf 7449960527) (lf 7449960527))) (node (node (lf 101165137297544) (lf 3293533) (lf 936856481880997956) (lf 101165137297544)) (node (lf 12953526441) (lf 9298122875837170237480) (lf 12953526441) (lf 12953526441)) (node (lf 121510330671253) (lf 105015306240036) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 111060070252556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269903) (lf 878307491728326696) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 121510733455517) (lf 891820491177246788) (lf 121510733455517) (lf 121510733455517)) (node (lf 68726792364093) (lf 103358119936036) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13356032135) (lf 3490065) (lf 990889780730806320) (lf 13356032135)) (node (lf 127555698237606) (lf 8855193845887406506012) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053962173196812426) (lf 9150593972437638709312) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638257831) (lf 9127100424) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 3178821) (lf 107764488110136) (lf 14161207443)) (node (lf 16443220147) (lf 8043564134837543878696) (lf 16443220147) (lf 16443220147)) (node (lf 132506252353743) (lf 860288693024784392) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 9003056017858387312648) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14698373275) (lf 3211625) (lf 115462009143366) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 7896026214343152943150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999917328870719638) (lf 11140849702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 747678904554389524) (lf 16577880247) (lf 16577880247))) (node (node (lf 15100813469) (lf 1008913530592428078) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 927841584031531062) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 1044943978019749958) (lf 1843423) (lf 1843423)) (node (lf 1153060609204125884) (lf 909834881834975268) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1204357) (lf 1958111) (lf 884772) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 954870336271843392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 8855301948771138011194) (lf 56630151028807) (lf 56630151028807)) (node (lf 942181) (lf 1098993770618060882) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 945864778902454320) (lf 7453250302387237781643)) (node (lf 1540266) (lf 7084387479601361141788) (lf 1540266) (lf 1540266)) (node (lf 7315628045) (lf 1135026961187029064) (lf 7315628045) (lf 7315628045)) (node (lf 136904835915945) (lf 9127198728) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14295408773) (lf 3440973) (lf 107764756545596) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 7600923341861002149928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361377491) (lf 882810539720867852) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 846753699786522636) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914654638221) (lf 3473785) (lf 13959528528) (lf 103914654638221)) (node (lf 1423205656064114716) (lf 8265006131814288850990) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9224371956933029609626) (lf 127556167467056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 7674692292762348781588) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630585349) (lf 17249050849) (lf 8560118003799113007142) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 954876383787122766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 9298239979323086733370) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 7231754255613330292744) (lf 1990851) (lf 1990851))) (node (node (lf 13892706443) (lf 3522863) (lf 1098993765584617520) (lf 13892706443)) (node (lf 1071961176664260750) (lf 963856087936204828) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532717255) (lf 9150593983432754987092) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 7674728314962298044424) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429642887) (lf 3408215) (lf 7453376426261984362564) (lf 14429642887)) (node (lf 66524816023607) (lf 8043708250025619996712) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327672045589) (lf 909808494965243924) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 103363488743436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 221207) (lf 3506559) (lf 1099005860212736104) (lf 221207)) (node (lf 1548445) (lf 8043735274921919152174) (lf 1548445) (lf 1548445)) (node (lf 8389402717) (lf 14966784056) (lf 8389402717) (lf 8389402717)) (node (lf 16846315739) (lf 120956211920916) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 1044926380263669798) (lf 1543577607)) (node (lf 57728185999397) (lf 1117015863829921888) (lf 57728185999397) (lf 57728185999397)) (node (lf 6107553867) (lf 8265096213702441074752) (lf 6107553867) (lf 6107553867)) (node (lf 134155989721284) (lf 7748299118475156291592) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 10035389090458612383752) (lf 3473723) (lf 114361155321906) (lf 10035389090458612383752)) (node (lf 11289920815357025861650) (lf 9150593952646429409308) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510223439) (lf 9150666044325327929434) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 8560226073697495678984) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946378259) (lf 3440993) (lf 120959433146436) (lf 1946378259)) (node (lf 16711622825) (lf 9298140890235679752232) (lf 16711622825) (lf 16711622825)) (node (lf 990909030104334484) (lf 111057050353700) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 8117504218126684389388) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1564823) (lf 963877533915988008) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241712) (lf 9298239972726016966702) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139103322218653) (lf 13154115652) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 127550328537124) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205152082650513412) (lf 3293461) (lf 12348489776) (lf 9740205152082650513412)) (node (lf 127555698237576) (lf 6862972507520915324956) (lf 127555698237576) (lf 127555698237576)) (node (lf 5436432397) (lf 9298276011418640646208) (lf 5436432397) (lf 5436432397)) (node (lf 16577781927) (lf 1098953083654012936) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 108863999754296) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 9297942731852075089960) (lf 16443187349) (lf 16443187349)) (node (lf 131956429430990) (lf 909801897895477256) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225344864161882050265136) (lf 6567707499954620760076) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 51131384569877) (lf 3285391) (lf 134153707094086) (lf 51131384569877)) (node (lf 103916399648939) (lf 9150404811357684154414) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 891817740988891178) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 9932406804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 303139) (lf 1116988373153112110) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1116992771199664182) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 945866978798223434) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 1044942872669356068) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204359) (lf 8658067577) (lf 127550597431332) (lf 1204359)) (node (lf 100617059377319) (lf 1008913531800387648) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768226848834) (lf 1080966172667084858) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 15570108511) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1946263557) (lf 3211559) (lf 936859778536783920) (lf 1946263557)) (node (lf 1540236) (lf 9150422815860589019164) (lf 1540236) (lf 1540236)) (node (lf 1695823) (lf 1117024657037197384) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 1098953083654111240) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14295408773) (lf 3408207) (lf 108864268189756) (lf 14295408773)) (node (lf 135802102669491) (lf 8265006128515753967656) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929188018558074372242) (lf 12818939916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 936825693676109836) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719730837) (lf 3219847) (lf 1098992666073202768) (lf 121508719730837)) (node (lf 139101174472891) (lf 927837185985019950) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321755) (lf 882810542271004722) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315284664) (lf 107762072190996) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483200005) (lf 17249018049) (lf 8560172046994641551398) (lf 2483200005)) (node (lf 31338833174565) (lf 981901280086278228) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 963875879145504832) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349))) (node (node (lf 927837190347636870) (lf 3195187) (lf 16375513136) (lf 927837190347636870)) (node (lf 62125695688745) (lf 1116978477548503068) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 9298276022413756923988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126030764498567338) (lf 8560172030501967134728) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12416376969) (lf 3539287) (lf 9002902928456405270596) (lf 12416376969)) (node (lf 12953526455) (lf 9298086847040151207976) (lf 12953526455) (lf 12953526455)) (node (lf 12544308438262509764628) (lf 12819005460) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549875) (lf 7674728317161321299980) (lf 16980549875) (lf 16980549875))) (node (node (lf 778263) (lf 107212853280796) (lf 778263) (lf 778263)) (node (lf 1564735) (lf 9298113871936450363438) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1098983324787834936) (lf 6241820701) (lf 6241820701)) (node (lf 16846119099) (lf 828753594659684388) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 101166478721066) (lf 9597689991)) (node (lf 57727649128457) (lf 6862945485923151052828) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 8043744292016778559552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274567) (lf 747672307484622856) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570207763) (lf 3350935) (lf 134152364916786) (lf 5570207763)) (node (lf 12550824083) (lf 9298275991627431346204) (lf 12550824083) (lf 12550824083)) (node (lf 663625) (lf 105013293342740) (lf 663625) (lf 663625)) (node (lf 16040943791) (lf 9002956938666584981512) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537361555) (lf 3539297) (lf 8560280149878373056580) (lf 10537361555)) (node (lf 16711688377) (lf 9150666016837537234984) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 778276) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 120955675049996) (lf 8121147447) (lf 8121147447))) (node (node (lf 270365) (lf 878307492130979886) (lf 270365) (lf 270365)) (node (lf 869299194305118368) (lf 7822257256844736544822) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135030266232520860) (lf 107764958199876) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 846777889042399268) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1138699) (lf 3473693) (lf 936852081955274800) (lf 1138699)) (node (lf 10994736874783047434250) (lf 7895990175650529263644) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315628107) (lf 1135020364117164104) (lf 7315628107) (lf 7315628107)) (node (lf 66527500755017) (lf 7748380183268449107976) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1243039678521843730) (lf 3260743) (lf 909828287046959160) (lf 1243039678521843730)) (node (lf 1098981675520901268) (lf 7822239234749645635624) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 63227757764691) (lf 9127583752) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507192074449) (lf 7674512144379207122956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85837127663781805736280076) (lf 3482023) (lf 8117504252211544850506) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 7600896323561772761134) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 990896932791222314) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 7748380189865518874644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 878307492667850806) (lf 1368227) (lf 1368227)) (node (lf 4899512325) (lf 9150539923744552026166) (lf 4899512325) (lf 4899512325)) (node (lf 106390194929471084095471648) (lf 1044946177043005514) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 13288128548) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 286725) (lf 2105583) (lf 111057922768932) (lf 286725)) (node (lf 10773348921001831055364) (lf 878307492936286266) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125358554259650) (lf 9150593966940080570422) (lf 125358554259650) (lf 125358554259650)) (node (lf 1153045214564942032) (lf 14094426194) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476770955) (lf 3440927) (lf 936856480001851440) (lf 11476770955)) (node (lf 12550758539) (lf 9297942725255005323292) (lf 12550758539) (lf 12550758539)) (node (lf 5436383245) (lf 1135023662652096584) (lf 5436383245) (lf 5436383245)) (node (lf 66527500509225) (lf 93467615510536) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220755) (lf 3457353) (lf 127555697705016) (lf 1220755)) (node (lf 31339772796967) (lf 837761894499958824) (lf 31339772796967) (lf 31339772796967)) (node (lf 102158438002440724053245970) (lf 1098983321566609416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541456) (lf 882782497342259212) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 121506572230805) (lf 3309941) (lf 13556875338) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 9150422825756193669166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139035) (lf 107764957872176) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259417144) (lf 936830091722620948) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1597579) (lf 8658034785) (lf 936839987327270950) (lf 1597579)) (node (lf 127004935774343) (lf 113262784528456) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023109831) (lf 9298113878533520130106) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 1044956072647655516) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3162411) (lf 945870276460675120) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 8043645193033766928412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 8265123242996786741326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621465768) (lf 8560117987306438590472) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1237139) (lf 3195219) (lf 936852083834486844) (lf 1237139)) (node (lf 7010591510958326464662) (lf 954855485617012776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045651) (lf 860280997248581652) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 76973062094860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414157133615939724) (lf 3473789) (lf 127558113624156) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 1080959575597318190) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294557) (lf 990896933328093234) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 9002920916466635718676) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 936839989206581286) (lf 13221568645)) (node (lf 31338833174537) (lf 1080980471888609364) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1135012667535720512) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 666607514862911496) (lf 7315693605) (lf 7315693605))) (node (node (lf 5435924489) (lf 3424567) (lf 1099005860212703280) (lf 5435924489)) (node (lf 7583703081) (lf 9298113862040845713436) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 8855446079352376918102) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 8117459179931387346952) (lf 1957999) (lf 1957999))) (node (node (lf 828750302433935496) (lf 3490139) (lf 909834884116725828) (lf 828750302433935496)) (node (lf 12416639145) (lf 8265105207707556298792) (lf 12416639145) (lf 12416639145)) (node (lf 117112149942421) (lf 1098983322371915796) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 9002893890470824935436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1564833) (lf 878297596123529256) (lf 1564833) (lf 1564833)) (node (lf 1581247) (lf 8855419035764380090414) (lf 1581247) (lf 1581247)) (node (lf 139103322218715) (lf 12617244732) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 91266713174052) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 1098971775352274986) (lf 13355835527)) (node (lf 128104447402121) (lf 7895963154052764991516) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173398212802) (lf 8855419045659984740416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040927463) (lf 891787497707962376) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3506497) (lf 8560136028093227171896) (lf 12013707411)) (node (lf 12416606357) (lf 7600842277067709333544) (lf 12416606357) (lf 12416606357)) (node (lf 6510223433) (lf 105012487553032) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 8560280116893024223240) (lf 1974385) (lf 1974385))) (node (node (lf 14698111123) (lf 3309923) (lf 114362497499206) (lf 14698111123)) (node (lf 32439015923739) (lf 819750794525327406) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164759) (lf 134153237332004) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130775) (lf 990868891083964428) (lf 16712130775) (lf 16712130775))) (node (node (lf 6510092321) (lf 963877534318641198) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 945864779774967878) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 12616957988) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056383) (lf 14093533220) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 105564055601216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276495052932) (lf 7896071256936496496698) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564843680) (lf 1044950575089516626) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11476885643) (lf 3178789) (lf 107759387836464) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 7822239228152575868956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315628101) (lf 1008926169741606984) (lf 7315628101) (lf 7315628101)) (node (lf 108807751488355205353373736) (lf 882780298319101960) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1286293) (lf 3293515) (lf 7305793462074738245692) (lf 1286293)) (node (lf 93694038668630720082395158) (lf 9150422822457658785832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605092925651) (lf 105012756086796) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 1044912086343516172) (lf 7852679251) (lf 7852679251))) (node (node (lf 88521223348365) (lf 3408249) (lf 115462680232016) (lf 88521223348365)) (node (lf 68723839311931) (lf 7822284274044454305838) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675210) (lf 1564720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 81371108605972) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 872488965) (lf 8657838145) (lf 6936804525309719674918) (lf 872488965)) (node (lf 6715398561535624495238) (lf 123158389325896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 9150593969139103825978) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892515) (lf 1099005865245966440) (lf 1892515) (lf 1892515))) (node (node (lf 647183) (lf 3309867) (lf 114356457701424) (lf 647183)) (node (lf 131403384971431) (lf 9298023790048298139676) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967751) (lf 8265123246295321624660) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 103363220307976) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159251) (lf 3391829) (lf 127555966140476) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1116985074618269736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158293) (lf 882810540257738772) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 828739304498331660) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 270359) (lf 3383707) (lf 134155988795496) (lf 270359)) (node (lf 16980123837) (lf 8265069182209072152622) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 909832140437930040) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 936830093601931284) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 127554489745446) (lf 882786900221427845)) (node (lf 26940786647049) (lf 1008926174237950042) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532530700077023240) (lf 9150512907644345892928) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389081661311385608) (lf 3359035) (lf 107764085456946) (lf 10035389081661311385608)) (node (lf 11289668611578869858322) (lf 9298122869240100470812) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412361) (lf 8855446081551400173658) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 8560199052099731406856) (lf 7449927759) (lf 7449927759))) (node (node (lf 101165808402568) (lf 3318163) (lf 9002947964452679057476) (lf 101165808402568)) (node (lf 1581241) (lf 8265123222106065813544) (lf 1581241) (lf 1581241)) (node (lf 134705007206549) (lf 107764957872164) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 8117477196528920117260) (lf 16980549861) (lf 16980549861))) (node (node (lf 1564827) (lf 107213658587176) (lf 1564827) (lf 1564827)) (node (lf 1581121) (lf 9150593962542034059310) (lf 1581121) (lf 1581121)) (node (lf 139103053766813) (lf 909834883244310596) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 107756703318052) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 1044932977064558640) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 9150341751067296202780) (lf 127554691580040) (lf 127554691580040)) (node (lf 8634058124478159274122) (lf 9298167925027583557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 990866690986508296) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013756563) (lf 3195205) (lf 8117450199120411656248) (lf 12013756563)) (node (lf 16443138197) (lf 8264925063722461151272) (lf 16443138197) (lf 16443138197)) (node (lf 15034097870) (lf 882810539452432392) (lf 15034097870) (lf 15034097870)) (node (lf 62129722499121) (lf 1098953083654602760) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8043618171440365453450) (lf 3260777) (lf 120959567364166) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 8043600166933097791534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951382) (lf 105014769352746) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 81367081975828) (lf 16577781975) (lf 16577781975))) (node (node (lf 1581217) (lf 1080971124630487086) (lf 1581217) (lf 1581217)) (node (lf 680003) (lf 954863182198407222) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 108864469827654) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 936856480001851428) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1335429) (lf 1958079) (lf 16375513124) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 963877535526600768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 56630687899719) (lf 9150449853951027707962) (lf 56630687899719) (lf 56630687899719)) (node (lf 876647) (lf 14765514844) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3309861) (lf 13288128560) (lf 1155085)) (node (lf 1392780) (lf 837755297430192156) (lf 1392780) (lf 1392780)) (node (lf 12249052440094292082700) (lf 1080987063388209224) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 136905372803301) (lf 990866690986606600) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1745045) (lf 3457357) (lf 8117450201319434911804) (lf 1745045)) (node (lf 93696104730988573316399126) (lf 7822284270745919422504) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 133605361344659) (lf 891817738975625228) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 882782497342357516) (lf 16846332147) (lf 16846332147))) (node (node (lf 121506840682637) (lf 3506553) (lf 134154378182736) (lf 121506840682637)) (node (lf 12953559227) (lf 8855301942174068244526) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 12818677808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 103364025614356) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1409392645) (lf 17249050817) (lf 8560136018197622521894) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 963883583041880142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 9298276008120105762874) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 7305541231908302716936) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222791) (lf 3211569) (lf 14764703792) (lf 11745222791)) (node (lf 1071961176664227982) (lf 981870486714122268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 9298167936022699835476) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 7748515291257270468616) (lf 16846250187) (lf 16846250187))) (node (node (lf 14429905047) (lf 3424599) (lf 7748524331441874059332) (lf 14429905047)) (node (lf 66524279136297) (lf 8265069178910537269288) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327135043605) (lf 936853735786283028) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 846753703007846412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 221199) (lf 3539327) (lf 221199) (lf 221199)) (node (lf 2072765) (lf 8265096203806836424750) (lf 2072765) (lf 2072765)) (node (lf 6510321693) (lf 990896933730746424) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 127553281785876) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1098969576329019430) (lf 2617319431)) (node (lf 57727112224777) (lf 1135030262339436640) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 8855392024062220468288) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090458612367368) (lf 3506491) (lf 115460666966066) (lf 10035389090458612367368)) (node (lf 12550856883) (lf 9298167905236374257692) (lf 12550856883) (lf 12550856883)) (node (lf 7583965263) (lf 9150666047623862812768) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 936823496532164616) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959660571) (lf 3473761) (lf 127556503011396) (lf 3959660571)) (node (lf 2039993) (lf 8855446054063609479208) (lf 2039993) (lf 2039993)) (node (lf 1098999269653364884) (lf 115461539381284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 936825695555420172) (lf 2023543) (lf 2023543))) (node (node (lf 1564815) (lf 1116985077504344104) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 9298276001523035996206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053717661) (lf 990899676537126980) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245789) (lf 7248150564) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11342520455) (lf 3326229) (lf 1044936275599491120) (lf 11342520455)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 6241738821) (lf 1008919572671742024) (lf 6241738821) (lf 6241738821)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3162439) (lf 7674755362948341383224) (lf 1220629)) (node (lf 16443220117) (lf 6863008542915004121128) (lf 16443220117) (lf 16443220117)) (node (lf 16107962577) (lf 945860934235734024) (lf 16107962577) (lf 16107962577)) (node (lf 111225898279995991998988336) (lf 6936642381429482881036) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85835946946058649289785356) (lf 3408241) (lf 8560280150977884684358) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 9297978763947629002798) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 909832139498405930) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 990873288056274964) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 1116999921649516590) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1135007169977581622) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695248) (lf 13557555274) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007735) (lf 107759387836452) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335431) (lf 8658067569) (lf 1099005860212703268) (lf 1335431)) (node (lf 96218610196615) (lf 1080971125838446656) (lf 96218610196615) (lf 96218610196615)) (node (lf 98530627489893313900199942) (lf 1116994970222919738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1564780) (lf 1892581) (lf 1892581))) (node (node (lf 237581) (lf 3227943) (lf 13556596784) (lf 237581)) (node (lf 1433647) (lf 864776895194464284) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1135039055815114824) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465828) (lf 7674647250169005228040) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1237015) (lf 3440975) (lf 7674755365147364638780) (lf 1237015)) (node (lf 101717107859607) (lf 8855301938875533361192) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206032956583854226) (lf 9396019212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 945832893065068556) (lf 16577880243) (lf 16577880243))) (node (node (lf 121508719730829) (lf 3375485) (lf 120960372670546) (lf 121508719730829)) (node (lf 1548475) (lf 954858784151896110) (lf 1548475) (lf 1548475)) (node (lf 68725987057755) (lf 891817741525762098) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521933496) (lf 108861583835156) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630683653) (lf 17248952545) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 22542605918217) (lf 1008922875703066708) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 981890277923422272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 8117197971152999383048) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435940877) (lf 3227955) (lf 1044956066809086000) (lf 5435940877)) (node (lf 4362477615) (lf 1134992876326420508) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297806) (lf 8265123247394833252438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194667) (lf 882780301003620360) (lf 7584194667) (lf 7584194667))) (node (node (lf 10805747849) (lf 3359067) (lf 7674755369545411149892) (lf 10805747849)) (node (lf 12416639145) (lf 8265096200508301541416) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 9932890132) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662549) (lf 107761535320076) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572614215221262) (lf 927848736091652124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 8855401021365870575662) (lf 532543) (lf 532543)) (node (lf 68725718556701) (lf 882810542942093372) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 846767993437601828) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 107763548586026) (lf 10134560903)) (node (lf 57728185999369) (lf 7084306414808068325404) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 8265105220901695832128) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274535) (lf 74770012209160) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422773267) (lf 3375425) (lf 7305757431078695960632) (lf 3422773267)) (node (lf 16308986035) (lf 6715398561528040243240) (lf 16308986035) (lf 16308986035)) (node (lf 7584096337) (lf 107764958093380) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 120955406614536) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537361547) (lf 3162467) (lf 990899677409542212) (lf 10537361547)) (node (lf 16711622825) (lf 9298239969427482083368) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856248672278) (lf 120959097602084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896951) (lf 127552744914956) (lf 7986896951) (lf 7986896951))) (node (node (lf 4362346525) (lf 107214061240366) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 864791188845625398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135028616763703452) (lf 107759388057668) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224522429) (lf 882806686598234148) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2885787659) (lf 3490077) (lf 12616958000) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 8043564128240474112028) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241738765) (lf 981901273039798344) (lf 6241738765) (lf 6241738765)) (node (lf 66527500738633) (lf 91268592222216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1243039678052057092) (lf 3293511) (lf 114361557975096) (lf 1243039678052057092)) (node (lf 134152768077972) (lf 8264961092519480180776) (lf 134152768077972) (lf 134152768077972)) (node (lf 63228026200147) (lf 990896930509520904) (lf 63228026200147) (lf 63228026200147)) (node (lf 141303419314385) (lf 81373255860236) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85837127663780156267462668) (lf 3506545) (lf 936859780415881290) (lf 85837127663780156267462668)) (node (lf 138001260044443) (lf 7822257252446690033710) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 105014769844266) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515496) (lf 91269397528596) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1400995) (lf 100060390408227) (lf 1400995) (lf 1400995)) (node (lf 55531042054213) (lf 9298113876334496874550) (lf 55531042054213) (lf 55531042054213)) (node (lf 12987084341976450596896) (lf 111063493083210) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974943) (lf 1044943972181000228) (lf 974943) (lf 974943)))))) (node (node (node (node (node (lf 90119) (lf 2105535) (lf 13959299108) (lf 90119)) (node (lf 10773348921001831055364) (lf 107214866546746) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 116561454579844) (lf 864793387868880954) (lf 116561454579844) (lf 116561454579844)) (node (lf 1013431976714698912) (lf 14093639762) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624254603) (lf 3473695) (lf 13153894448) (lf 13624254603)) (node (lf 15772115115) (lf 6863008536317934354460) (lf 15772115115) (lf 15772115115)) (node (lf 7315628113) (lf 981902372551442504) (lf 7315628113) (lf 7315628113)) (node (lf 108807751488355205487820840) (lf 801715503818473480) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14295408787) (lf 3539273) (lf 12348915768) (lf 14295408787)) (node (lf 31339772796951) (lf 7822257249148155150376) (lf 31339772796951) (lf 31339772796951)) (node (lf 102158438020455122562727954) (lf 860268902083624972) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731804368) (lf 909804095509135372) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 103914386186381) (lf 3342709) (lf 134153975529546) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 9297996778346138517550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 111063492804656) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710125199416) (lf 9932505108) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1597587) (lf 8658034753) (lf 11140464678) (lf 1597587)) (node (lf 100617059360903) (lf 117660831105096) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 8043744288718243676218) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 120959097733212) (lf 1925351) (lf 1925351))) (node (node (lf 122891) (lf 3195179) (lf 13959299120) (lf 122891)) (node (lf 91277957943850287122137102) (lf 8265006121918684200988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 9298167932724164952142) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621449384) (lf 7231970428395444469768) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1237127) (lf 3277139) (lf 9002947960054632546364) (lf 1237127)) (node (lf 9076653869361651925158) (lf 981877083783888936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995624981) (lf 105013292957716) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 3506557) (lf 14764834908) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 1116988373153153070) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369947) (lf 1044940128856637490) (lf 8389369947) (lf 8389369947)) (node (lf 8389615675) (lf 7748569341049868779540) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 115459861659686) (lf 10000375941)) (node (lf 57728185999399) (lf 1117009268907638868) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 7822347334334842257472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 6567707497755597504520) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436219405) (lf 3522871) (lf 134148204101680) (lf 5436219405)) (node (lf 7583834161) (lf 8043744272225569259548) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 9150593984532266614870) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 9002902895471056437256) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970997764232) (lf 3539291) (lf 114362363281476) (lf 87970997764232)) (node (lf 136901614297257) (lf 8855401018067335692328) (lf 136901614297257) (lf 136901614297257)) (node (lf 134704470319253) (lf 105014769303588) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114405) (lf 108861046964236) (lf 16712114405) (lf 16712114405))) (node (node (lf 1826977) (lf 864783491727163427) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 9150566940944269787182) (lf 1564859) (lf 1564859)) (node (lf 123709890977949) (lf 1044940129527726140) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 97859890708516) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208417415) (lf 3440913) (lf 882803388063301680) (lf 11208417415)) (node (lf 128105521160329) (lf 8043537106642709839900) (lf 128105521160329) (lf 128105521160329)) (node (lf 981897982089117834) (lf 9298140903429819285568) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577798375) (lf 909801896485879816) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 3522881) (lf 7453367412465659838520) (lf 14161191059)) (node (lf 16443187379) (lf 7822203205952626606120) (lf 16443187379) (lf 16443187379)) (node (lf 7583965257) (lf 860280996443275272) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 990866692060708872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550627467) (lf 3342691) (lf 936857581392625734) (lf 12550627467)) (node (lf 67623924949035) (lf 7600878309163263246382) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116066455) (lf 882796792805621798) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 1044912086612508684) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319069) (lf 1008901980485435427) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 8855301946572114755638) (lf 565315) (lf 565315)) (node (lf 778327) (lf 13289119814) (lf 778327) (lf 778327)) (node (lf 1153060609606779068) (lf 1044938474622779428) (lf 1153060609606779068) (lf 1153060609606779068))))) (node (node (node (node (lf 1106053) (lf 2023663) (lf 14764703780) (lf 1106053)) (node (lf 30239724199943) (lf 107215269199936) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 8043645209526441345082) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1044950569250971730) (lf 843877) (lf 843877))) (node (node (lf 13624369291) (lf 3195173) (lf 1098986069003108400) (lf 13624369291)) (node (lf 12684976269) (lf 9150404801462079504412) (lf 12684976269) (lf 12684976269)) (node (lf 6241689613) (lf 1080983764853276744) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803303) (lf 909801896485978120) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295474325) (lf 3375437) (lf 7453367414664683094076) (lf 14295474325)) (node (lf 93696104730989123407855654) (lf 9297996775047603634216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211795902611) (lf 860285394758287372) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 76973061996556) (lf 7852679219) (lf 7852679219))) (node (node (lf 103914654638229) (lf 3424633) (lf 120960238452816) (lf 103914654638229)) (node (lf 68723570860061) (lf 7896071250339426730030) (lf 68723570860061) (lf 68723570860061)) (node (lf 8191345281055680184474) (lf 778288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 1098959680723877908) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1409359877) (lf 17249050873) (lf 7231952430489609371686) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 131954482479176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 9298167921729048674362) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990891) (lf 5460866824533992112136) (lf 1990891) (lf 1990891))) (node (node (lf 5301985295) (lf 3359023) (lf 1098992666072973360) (lf 5301985295)) (node (lf 855780147877691534) (lf 927827290380369948) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858267791) (lf 8855419056655101018196) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 8560136001704948105224) (lf 7181262891) (lf 7181262891))) (node (node (lf 14429642899) (lf 3424597) (lf 12617351228) (lf 14429642899)) (node (lf 1515577) (lf 1134999473396187176) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 891817739512496148) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 7231970430594467725324) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 270351) (lf 3408255) (lf 16375513196) (lf 270351)) (node (lf 16980123837) (lf 9150512897748741242926) (lf 16980123837) (lf 16980123837)) (node (lf 68725987057749) (lf 12819300408) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 9002947938064399990804) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1105927) (lf 3260675) (lf 11140956198) (lf 1105927)) (node (lf 57727649128485) (lf 1008926176385433690) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077006856) (lf 9298086860234290741312) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241477) (lf 7453151213295266594824) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457404407816) (lf 3391803) (lf 108863597101106) (lf 10035389090457404407816)) (node (lf 11289920815357227327522) (lf 8265123215508996046876) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843434569) (lf 9150593986731289870426) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 909801898767892488) (lf 7449731119) (lf 7449731119))) (node (node (lf 101165808386184) (lf 3375457) (lf 115461874925636) (lf 101165808386184)) (node (lf 16711688377) (lf 8855419032465845207080) (lf 16711688377) (lf 16711688377)) (node (lf 134704470204565) (lf 108864469516324) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 909804097791148044) (lf 16980549845) (lf 16980549845))) (node (node (lf 1826971) (lf 927848736896958504) (lf 1826971) (lf 1826971)) (node (lf 35738222010417) (lf 9298167915131978907694) (lf 35738222010417) (lf 35738222010417)) (node (lf 139103322218709) (lf 945863686705791044) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419772) (lf 114354578391076) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1122313) (lf 3178773) (lf 882806686598234160) (lf 1122313)) (node (lf 1044936279962468488) (lf 9297915703657241051164) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436432453) (lf 9150666030031676768320) (lf 5436432453) (lf 5436432453)) (node (lf 16040911015) (lf 1044909887320260616) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161240211) (lf 3260741) (lf 8560172056890246201400) (lf 14161240211)) (node (lf 12685090965) (lf 8855220874082240544808) (lf 12685090965) (lf 12685090965)) (node (lf 16107839694) (lf 891817738707189768) (lf 16107839694) (lf 16107839694)) (node (lf 62129454063665) (lf 666609713080860684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 3342697) (lf 127556637229126) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 8264961095818015064110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108007568553853078) (lf 860285396771553322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 882786895388770324) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843361) (lf 1116988373152940067) (lf 1843361) (lf 1843361)) (node (lf 1614019) (lf 1008906378532159542) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 1098987173548294214) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 13153894436) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1597573) (lf 9445859000902036996286) (lf 120953527566372) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 981891934036115520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47833655336967) (lf 9298023806540972556346) (lf 47833655336967) (lf 47833655336967)) (node (lf 942183) (lf 14764728412) (lf 942183) (lf 942183))) (node (node (lf 1946263563) (lf 3326245) (lf 990900775847247920) (lf 1946263563)) (node (lf 12617859212) (lf 7822257242551085383708) (lf 12617859212) (lf 12617859212)) (node (lf 12249124504285802479628) (lf 1117015860944044104) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132506789388457) (lf 1044909887320358920) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537312389) (lf 3490125) (lf 882808888305942588) (lf 10537312389)) (node (lf 101717107957927) (lf 7896071247040891846696) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056162730178) (lf 909832137485139980) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 891789696731316236) (lf 16443662547) (lf 16443662547))) (node (node (lf 121508719763613) (lf 3539321) (lf 990906274479308880) (lf 121508719763613)) (node (lf 12953559227) (lf 9150449847353957941294) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 134153237332016) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 7305793440084505690132) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2483134469) (lf 17249018097) (lf 7748515307749944885286) (lf 2483134469)) (node (lf 1384489) (lf 981897981551394894) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 927847081589669952) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069))) (node (node (lf 13892706439) (lf 3244337) (lf 15570108464) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 1008892084880998428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 9150666041026793046100) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 107761266884616) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659209) (lf 3473751) (lf 108864805060676) (lf 10134659209)) (node (lf 66524816023593) (lf 8855364989270316662824) (lf 66524816023593) (lf 66524816023593)) (node (lf 12544308438262509879364) (lf 945860935041040404) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114419) (lf 7305793435686459179020) (lf 16712114419) (lf 16712114419))) (node (node (lf 778267) (lf 837759151358033948) (lf 778267) (lf 778267)) (node (lf 16980091037) (lf 8855392014166615818286) (lf 16980091037) (lf 16980091037)) (node (lf 68725987057693) (lf 1044940129259290680) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 9932996628) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 11408900138) (lf 4764803079)) (node (lf 31339370061833) (lf 6420223628153316507676) (lf 31339370061833) (lf 31339370061833)) (node (lf 6107521035) (lf 9150539929242110165056) (lf 6107521035) (lf 6107521035)) (node (lf 7449944167) (lf 666607518889443336) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3522875) (lf 120958225186866) (lf 1204243)) (node (lf 12282388627) (lf 9150666010240467468316) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 9298276029010826690656) (lf 6510223433) (lf 6510223433)) (node (lf 16175194287) (lf 9002947931467330224136) (lf 16175194287) (lf 16175194287))) (node (node (lf 6107144219) (lf 3490145) (lf 13154222148) (lf 6107144219)) (node (lf 12953526441) (lf 9150593959243499175976) (lf 12953526441) (lf 12953526441)) (node (lf 1098995421161226388) (lf 115455096930340) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147507) (lf 9002947933666353479692) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627507527822) (lf 819750800632234030) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288176160) (lf 7084387493895012302902) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135030266232520916) (lf 1044942878508122180) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067245757) (lf 134148203610148) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11342520453) (lf 3375389) (lf 882808885621522480) (lf 11342520453)) (node (lf 10994520702000933650442) (lf 783712101901647900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7315480645) (lf 1080977167783411784) (lf 7315480645) (lf 7315480645)) (node (lf 9076870068535266164902) (lf 6936723444023752441864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509587) (lf 3211591) (lf 111063023042616) (lf 46731190509587)) (node (lf 103366442500244) (lf 7084369471799921393704) (lf 103366442500244) (lf 103366442500244)) (node (lf 1728595) (lf 945830694914506760) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 7305577262904345001996) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85837127537679366701088780) (lf 3441009) (lf 990900776921169990) (lf 85837127537679366701088780)) (node (lf 138001394393259) (lf 7084387489496965791790) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 12819185706) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393785) (lf 747678905225494548) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 352291) (lf 1135002771930857507) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 13556768842) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007727) (lf 1098986069003108388) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1597575) (lf 8658067553) (lf 134148204101668) (lf 1597575)) (node (lf 127005338443943) (lf 1116998271643877440) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1135009369000837178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 884831) (lf 1925349) (lf 1925349))) (node (node (lf 10537246859) (lf 3260711) (lf 990902974870536240) (lf 10537246859)) (node (lf 26941189349415) (lf 7600923335263932383260) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556295) (lf 1135043453861691464) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579048063144) (lf 97865662087176) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3691175955) (lf 3457359) (lf 111063291478076) (lf 3691175955)) (node (lf 135802102669479) (lf 9150449844055423057960) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206034056095482002) (lf 1044940126306500620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 9395634188) (lf 16846315731) (lf 16846315731))) (node (node (lf 6936696433977169445004) (lf 3391869) (lf 127557442535506) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 963865983540854830) (lf 12685107357) (lf 12685107357)) (node (lf 53332555816989) (lf 909832140035276850) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186360) (lf 9002902902068126203924) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4630814725) (lf 17248952513) (lf 108862791794726) (lf 4630814725)) (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1008911876090298432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 8559919828922833928200) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457225) (lf 3277107) (lf 120953527566384) (lf 3288457225)) (node (lf 62126769446959) (lf 8265096193911231774748) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 8855419057754612645974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501035) (lf 9002893888271801679880) (lf 8389501035) (lf 8389501035))) (node (node (lf 12416458901) (lf 3391835) (lf 7748542345840383574084) (lf 12416458901)) (node (lf 1515703) (lf 8855392010868080934952) (lf 1515703) (lf 1515703)) (node (lf 134705007206611) (lf 990896931314827284) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 8117450174931155845132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319067) (lf 954870333855924252) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 9150548926545760272430) (lf 516155) (lf 516155)) (node (lf 8389369885) (lf 882808887433527356) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 882796790993436708) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3293449) (lf 120957688315946) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 756690504137375772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416439435) (lf 8855401031261475225664) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927719) (lf 828737101985251336) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570453523) (lf 3408193) (lf 7674692312553558081592) (lf 5570453523)) (node (lf 16308920467) (lf 6862972514117985091624) (lf 16308920467) (lf 16308920467)) (node (lf 794705) (lf 12818677855) (lf 794705) (lf 794705)) (node (lf 16040911023) (lf 127552476479496) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550643867) (lf 3195235) (lf 1044942872938086468) (lf 12550643867)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248573974) (lf 120952655151140) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 9396125708) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830173) (lf 927848737299611694) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 7600923349557583544374) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135030266232471708) (lf 1098986074036666436) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664395965) (lf 936849882931986468) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 5033517067) (lf 3522845) (lf 990895278289027120) (lf 5033517067)) (node (lf 12550791339) (lf 8264925057125391384604) (lf 12550791339) (lf 12550791339)) (node (lf 7315480589) (lf 1008922871206674504) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642313) (lf 8117315064743311228936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981046450943836164) (lf 3342663) (lf 936849884811231288) (lf 10182981046450943836164)) (node (lf 134153036513428) (lf 8855256902879259574312) (lf 134153036513428) (lf 134153036513428)) (node (lf 63227623530515) (lf 990866691188293640) (lf 63227623530515) (lf 63227623530515)) (node (lf 1153054011731804368) (lf 8117234002149041668108) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663781805736230924) (lf 3539313) (lf 115462277578826) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 7896044228741662457902) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439131) (lf 1098983323848310826) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 9002758786880050085908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1466531) (lf 100060390514742) (lf 1466531) (lf 1466531)) (node (lf 46734143692805) (lf 8043744286519220420662) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345474257) (lf 111057922941002) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138689183988937637950) (lf 936859778536783908) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))))
set_option maxRecDepth 524288 in
private def p40484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249a917c6370c46187c200852f0a5248f423550c9800a3a8c91f91090c6e00840438f2b005a48bc87583e7088a48c420090c9124e440a918c0051d46021c795802d0c6e23c442a88951fc20954102522f800a3a8c0438f2b005a024482d81f70042006491f91090c6e188c30e8fe1220e09543568205111a211c4ae80c521fa124c881922f22020fb4386861b0cb648ca917c6230c4214f491a522da3d223aa909d23f0cf2194a002c005220d432624784752495249e31186210a4214a491b40059fc2001491f86790ca648b400290f7010e3cac01b8679247e194c0f980110c6e188c918889310a221c42499103080e148429e854b22023e4406d921301fd00167f0924f000922963e285330e6100160028fe1114a43ac4938f91007607cc31b82071126214443886250c46011401480d7008a101c29080fc924f3f8491f9109000a189431188a521d6011401480e521921c3c06b8637220e48bc10180e72202249c2908406840707cc101522fa49e3f828fac1f3245d249e1f6888d1126211c42889231306141c39892550ae61efc3e290e12206152c0cd85dc914b48fc88486230c3e249c44688471246229402080431e563e4423c848f0a6a43dc881921b08d52296493889310a221c47f0803f000a48fc88486250c4600a406b88a51f2214d407e48a581ae225442a88f1111a211c49183e7247e442431b80e501ce4324880870f0a521414200855b1149249e9288fe0914f05bc07f48a58c46187421b843121e522660f38148800b494c883800521c23f8401b8f2b11320a3c82d4899a4a63f8402f9031047e441c0fa806121e6196c0279073053e229c8fa4005809e017c818806121e6196c00d9253124e416c7f086ad000207d491f91090c6e1894310823f040622344238899114a22e410c827d000a0c0c1af82e12191249e02f903103ea18dc7f0823f220e249c1015253a4a6495c7f05259931225c292bc05f206207d431b823f040d494e7f0804f00c243cc44688471132017c81881f50cb608fc10b925320b60a7c8395253a20e249e30f862500c243cc32d805f206222344238899009e07d411f8217053a0a34449885112ba0fa402e805b247e442431b86231b5e36cc929861b0d5643dc235816b03ae04f44938f90a4ab1f1c398525380ba016c8848daf1b661c3c864837306f20c0409e81d6a4a300fc31b9250a47f494c7f0865121d600fc0f991070c6e48fc9278206a4a71944875924d220d4946102924f849e41ca926c4770922492e87b80871e5548fe32890eb247e3e4424684912206492679592478332491602380a2a487126c25390f30cb6015c20f523f912a2154478865121d648fc920c47721ed48fe32890eb0c46187c920923f08d549067f0865121d600fc1f3864d220a18dc311861d0802120c21b844521fa43cc75184a700c210ba91fc52b0a6248f2493c9270a6614b491ed1030af64402493c9271306486c39887c5220548ee3b88135065148e60f98208a46f440491ac57b0a3948ce87984a7085d48c67f0922f806e0822916cfe1245a3e4488380250022101c2a5847b220548b68838651221200440f983ef0076101c290922111262144438847b220614f4880922b81b603f2914c6eb20e5489e0409225827a04dc0eb52238a5a036c07f52218c92082290fc771026a15b290ec1df037a17e444089ad129d486e2b9857b22020fb438680db0a0d486607f9217912648564b98870a42700dc0f9852102e2440c29e910101b60824908c89310a221c407e520f837a24fc4d08882a41b1e243c78816a417012420452098daa1c12903c1c303820ad4407832aa40b1b5c15a41c7838e07042b688170a1a1adc31a52038bd61832900c3f324011c263358263063a019c11947038e06201438452018d72024423440e181c603840eb40bf806202fc7e84981917226644c051f9a3f2226225ec6e1097947fe1e582b2a37717c437084c08fd706040c6809f03ae03848dd47e98fd220043f551bb83f6028c0148181031a46ea8fec129067e05128fdc5f1097923f64a688fc9213266448451e9908e23d2002c005000647a28fcc99912d124564bd89148a9f0fbc2a751f7933222928fac00500021ab413d51f38256075a465c857119547c64288926a3df196c20f51ed909625aa8f5c64f23c947a61b0870f05a522fe42888be91ef212c47b489b9136266c45d4f0d806600c4016802b1e1a479478248a7914e085a8f3c99b113547961f784088a9f19442a7840c855f0f2c157490d90aa2432453c89b1336229a786cf050c9e3c328f1c999113122f645e89891151478606a91df92aa47764bd8868a3b704bc0998028a3b304c40968028a3af049c092802887c30f141f051d58f5e05842c851d381560af406951d180d608ca42dc8cd135a26721ebc3bd07ad216636484dd1052179405581e30bf6253c4aa885b10b224f443489790af2034423f86f4a39f201c4028281056547360f381290299472e0ae816108d547261f983ef238e4484248910ea38f11fc23c9116a38b07ec00f862b0469470e21b84451d8508160f98204a383201c400815f070527b64f68a1d0582276a4f6c2c7057a27b2264c4c909b646fe26f8c948993136426e84c918e946f603191bb80ce075a8dcc049081946de8db8f5f091e469a8dbc491091a3d6a8dac1e507a9) (q (ReplayFast.packedGroup 6 0x4ba60ff87b10f560b82973c0b5016200a2200c3e708014b96315801f04614b8e1e4876702520ca2970c5e3105a17e296fc5cf0c114b761c592daa06f40dc29685291f3540de7d88535229d146e1fa851a9ef740e429a8f7c9ef33de47bd8535206d3de629685291ef14b6e2d892b8a5b307741c5893382aa05e20d6c1550bce4b5427c893d127e26b44d08877126605e40d6855ca5af077c4ad817910ff23a443f52b983ca4ae296ac1590f5213e42bb52d38f620e022fec5e30bf9102e022840aa5a319ac35152cfa2aa3ed429891a4a59b078c96252cb8da61b4431a52c9879204a419252c783be16c4962c5e3104a17e4961c77d2583254c4c7c991131d4afe2f181df0b6217e295ec66b0d3d42ce40188090fc122be1f3803d01fa22bc200451b8e46146a824c15d013e067a81ec8310fc53dfe7bf90490a5640f27c7d08f1f1e14ac85952bb83de052228dc0f10a354ae62f1882d0bf225c41eb52b787e61ae431a52b58bd607bc419860887070f1c1c152b3837e07240a252b183de1822957d29f255b079c0e481a2a557039c28e52a9a5464a92953d00d0a463fba952c05f04654a8e339866f102d4a8613f838085a307e4168529f83ce051294ec2c1172d4a6e5618c230716315a94cc3f501ce146a94bc7b107054a5641a83dea5270fd428d485f929a217a948c1fb0cd608ba947c3c503da0eb41ef528d81560a9a1c2c3c707094a2e1e387b107094a262e984f4856b0f2c15a5287878a07a41ed468b8c7a1a2a942c2b125071b7c36d8634a4ff49fc8aa843f226d49fe222843922dd0f8e42083e2a4fb49f493f8f3f08ee3d9293fd27d24fe11d47a15281888a18f4200527f88f649f67a78f4d091a3ce293dcba7057a310a93cc80910021e7a93bc81d0fa149d6095856ca4e711f423c915ca4e306fc0e48146a4df07dc03f827c91e32534478517d837e07240a6496181b600ec2969211244121ce4a68872915f23cc43ac8db10e922b6246848f1c8122a631386290f79227633a917c90d30f1442081f107bd1d7641a87e6805b13a40f188290bc61b241e180ab06be253c4aa89ad12f6220445789ab10d225e493582a701a2034c37a86f704ea197402a807d005a1ab431c827d115a22a44a6898910a6258444e800d0c36086408f875d037a1ffc0a887a3070949b642081f107c149ae36483c3058202ac1524975933e26844ba52698762499e41a83e0a4cb20841ea52638bc620a427485fa8fd7027c3f58063005149868fb888ca4bf48a441788168c1b210430647958f1a1e5440b525d80fe09ea45cc999117118362f581f10c193fde7fb86490c8a45827fbcff50c823fda811c24d04823efa0a7cfcd047a408a0a5c14b0382053a92dc1150ab1495e078851e86230f04188496b877a25aa929c31722f949468a3848d231d493e8a384911ea149360438466a4972374924c9ad115d3dde7b6823d1eed490e2f185fb02ee48fe4a88879934221e291ec12b029948a63d687ab0c6908c60fd8230a3a3021c234517d83f6474289ed0ad08ee426a764cec9229648a489e4ec99d9211e423b8f549d9345f42488f489d673acc76a84771d9148de1e283e2a46b06d406852318f5e17343f3522f82ae15e2914c47f08ee3cea15dc6c905761bda25ec5f1017212f290dc08708d5484e1dc87e89c733acc76a84911c7145268a4914b091e3d528a4c48d09263cea7a9cf53232e12448a450c98bc607944b585fb12e323944abc95912ad25ae0f283d8924f011c070802891eb1ea40ac836c90e30f1c3dc86d1102d21762f585d10c1121562f683c70f76205a204c04b081106a63a087e4834f069c0df81a8840f18fc10348518cc60164210484d911e212e4cd885c8c2b1b5c38240058c6e0014882864f1fc243ac0f9803f04120014882864f21d6441c2488f2b112a2154478884b0c2a4382425c89310a2260c00291050c9a442432790eb220e18dc311861f08ee493424690f72206249c23592550af61c34880461588ee123487b9103033a493400291050c9e43ac88384911e56185475188478082028a30ac005220a193c87583e71fc200fc32691090c46187c9178439088643cc87e84a708d100160028ea31fc20954423861521ee18dc88386ab040a22444268971109648a4361484b800a3a8c7f08255108e18dc9099107040a224c42888710c2a43dc91f91090c4611fc79580491096101a42bc16f0bb9212e29087c5220614f42a5910124563e423d0c1f3111a081a3cec7a110061e72423c0311fc1185686486230c3e18541f483ed21e64404883846b08d215ec2539103090e43f2346c8310fc1185686480051d4618dc311861f243643ac7f0910704aa11a491a8f2b009208144468897108e215c49588f50c2a48c487e46158dd2001475184470c46187c864846b0ae648fc88486370c4a223c448884b109a25ac4b886890d1a185430b865b0cba43cc818806b0052035c24391030af64404283872b0d8548d612a8205111a211c47a9231018a43f2918d243094e10fc879521ba436440c91f9109219200147518445245e23ac42388f50c46187c2349243090243f290dd23f2212249c86480051d46111491788eb108e248c47a86230c3e48c490d8f9108d2490c87e8485249148ce0cc80a2a4634324311861f08d5249e29a852f0a523e44881910101ce) (ReplayFast.packedGroup 6 0x4d8e02f8230a6134c242fd5235a46a05ea9b0c66b04614d7e9a283d6a6bb07ac2e9860aa6b7130c306535982c2164a9abc07101a54d5633a8430a6a7055c2d593518f4a15e29a7c1e7021e06829a6c80f0add1be61b7827523fd1bce37c87f10de54d2e0ef85faa69307749a3c82b07ad4d1643588e4a687174c9965341905a0f5a99fd23f02f54cf641683d7267725c42fd53398252052299bc0ad09454cd64bc86f6a667120c78a533182f648fc2fd532f8d8e1044252497f91ce25fa996c1eb0c114cae9408078a653055c3d284f90aed4c9e4ab897ca64b495406953239232218a990c6d723fd4c7e37091fea63b1b3c153531b8cd64a9298cc6690d454c5e13a809505293e3e81b8f8ea62b193c202531381a6495437b531182f60354987d1dd10f523be8f888eea61b1e942bb530b83a20532984c7d3260f260c4a852dfa5fa4b568ef80d287c70f141f152a991e22222950c10702914a36429894ea50b07a491b528180b601740eb527383da48da932c0f50289478627491e125f925960de8964a4bb034437a925590da25fa37fc6d50dfd490e3d28998a45f02b4069522781620aba910c6d70561235e46b895a805b0f1c01641c783fa071a3f5c0470fd5487632387a0835b16940d652078bc6487242cc59b10b10ace0fd82b2a3df0f2c94251d383f64aa28dac1df2485408e0419226829f408c0a745f9904a17e2452c641114945263249254a1930ef48644f53a2923d4a4dac5eb25bd26ce2f292d4936311fc93949af80664a024d6c3c3251926861e592a0933f0ef4932496183e625824cdc6af24b926662f2922e93230714903498987d247ba4bdc03b244125663249238840f07cc103494d808201e20d4c82f03510b360fc82cc840307cc10043d9877a0f62152c3c3054909e60fb827884fb07dc13e427b83ee09ea22dc3eb08b525160f091d28bf7178c2fd441b87d2106a210c3e908410c4e1e08312843307d410c421583ea085210bc1f5042d084e0fa8212854f0f0c15342a387860a8a18ac3c106290c3e1e0830e861b0f04186436b877e0daa154c3c3055109de0fb827685a707e416942cf83f20b3a474c3bd23690f561de83d487a70ef41e943d1877a0f42282c3ed0a0910761f4841c883f0fa420f442387d2108a280c3ed0a0114261f685088a070fb428145798bca15e2251c5e909452216474888491cf23a447348d791d2235a463c8e9118d22ce47488b290db23a443641bd92b206f243ec95910f9245e4ac89169243256449048db92b22512435c95910d5225e46d889690c3236c43048c191b62302006c94d0019252e4a6894a92532534494497992f625e248fc97b123d24164bd8904916325ec458492f932224ba49ac9911269240e4c88902930726844cf493f934224fa496c9a1125924464d08910919f26844674963935a258a429c9ad10a524f64d6893c926326b44984919935a2462466c9ad1199230e4d688c292e725cc4c1494992e6252246cc97311b123264b988c89217262448548b7931222da45ac99b116925764cc895c908b266442249239332248a3ffc9b10ffd26ae4da87fe92cf26bc3ff496593661ffa4b1c9ab0ffd186e4b1861a92bf257c30d495d92ba186a445c9670c3522264b2861a837b22240de4887910e06f2442c88b0379220644281bc90a722040de400d90a60032427c84f00192126424800c908b2114006420983e6190410453058096152c2064371877e0dc21b4c3bf06d10db61df836c86df0efc1b745778bca15da2aec5e70ab9157e2f3855e894317a425044a58bd21292283c3ed0a0d4c0e2f185f88beb178c2fa45f78bc617da970c1e525c14b4e1e392d288170fbc2055295878a4a521f1c1f107c54ac62f592b0a54b07ec95251b987de46e293ac5ef24e94ade0fe92b6a52f0f1c94b52ab87ea4aaa980c34d251d4bfe3278ff4a4a719d492952fd83c6498a4b5c82d12d549be357926ea49b0fcc92652578e46495a90dc3f3243547d632291f490bb07ac42e48f5877e23d28e8c3f323a121461f4885088130fbc204520b87de482a902c3cb240947562e691d485630f2c15842b787960ada260c5f109814bee1f991b88b1b17b42c6440787de101a206c3ef081910161f7840488db0fcc236446787e6119a232c3f308c912ee2f884ba897317c425c44bf8be212fa193c3c9064d0cae1e4832a865b0f24196451787ea145a1c3c3c7070d0e061e3838086ff0f1c1bf423383f608ca117c1fb045d08d60fd82348a3f0fd428f451987ea1462116c1fb045910c61f884308ae317bc2b8456f8bde15ba2b6c5ef0ad90c961e4832486530f2419451cf8162473a170c1ff05c10a360fe828c88670fc4219442f87e210ba215c3f1085510b61f8842c88d30fcc234446b87e611aa28ec3f50a3915a62f785688ad717bc2b543dd878a0f721efc3c507bd0f6e1e283da8c1317ac30445958bda16522c8c5ed0b21163e2f6858e8b2717b42c951cb87e6472a303c5eb0c0d18162f586048c1717ac30552f986924b8a934c1e924d1487e2f7921ea4770f2491d52f7809247aa384c1fb0e11153e025854ea5eb018c11842b3845a08cc33782b29107220c0de52f3807a1002451c991114524e64ac8938918b264446252f180c6075a977c6d70e013dfe06c88ae9ef33de47bf52ed83da0f82975c8731309))) (q (ReplayFast.packedGroup 6 0x640515517a81605e2a8ac64f2609544e2539200aa23196c20d550f8af6486aa86c0610861542e9089238aa0f1944a8355098e2e1d4aa83c549237154161e383c92a0703c439182e0aa03193c8dc54ff90ee05f2a7ed2590d8553ee000800304fa22f416954f98af61772a7bc0fd25d61cbaa7ac0fd242e081a210c43f0cb6015c21054f38ca2102aa78c03b29df03f490b8204a9db10dc32d868aa9d719a421854e9900e20443cd54e792e6224aa72c04523c9538e327840aa9c31c5c95554df86aa04540a454dd87920f2ca6dc05f0459515e3649456a80b13aca0254d9877e1e9c4b154d790560784163937aa9ab07f40fd82b0a9a720fc9c654d1906e1a6c380471d8e421c72a67cbe509ca2f72a66c7a70fa550ce01492e72865532e01d820090b30b0442c54c9813a076c0bd54c78ca2482aa62d1ff056a0a0c10f8634a98707bc0958609100615baa60c7590ef952fe36484e705821bdaa5ec12b028d52ee4128780a973200c4078700a8a3078c05694510bf924de05689371262247c4a784a50fe25272a5bc1ed07b552d601882510c9252ce039884d909a0812a58c16b0f761642983c81f260d52be41c879aa95b174441c932ca9574d141ec54a982aa529e3d3836ca94b0e9494554a3903e16742fd517b8b36114c263917aa94320e42779202a93f20b4a4ec1e309ca17f2a4dc75f02460c4a83ac35920e952662db817a9f9316fc7e45497912e222aa4ac2cb0e4e0bfaa49d0c31dd2093480d537584a23f4a83ac83b246d3f261c793749d133a247e48fe3049a41d27e4c25b04aa3f22744ce891d4a093c72f5491a3b200a416b8328a91f476c2b74927810a07f4493548d83be055c2cf933fa67e4c0a93ec75b062546de29f8594936349f44d891b7228151960aa838f0f4e5192a45c1350ae152263ac878081df03bc07581d6a90f14442ed548596162d749de8a6aa90746147af847922ad2b462d985b50b362b42a40c50b0ad151fe2858556a8fb1b048d5547ba36e454aa3cc5b30b6a16b4562547782be0e7c0cf547583d617443035473878e057c0eb547190021c12a37c10f028d51b61a8923ca8d71b8405c84bea753048c9d4546986de4fc646788de874f0e9c9f8546798d6310c2668c4ca68307949a05465919a0dba9b6c7a926d9501e0f0926b1056492446e83d88d4f076c40e809d280d1a96352861d0d4d48d60ed886b10fa48d2a31c09d03b6137c9e29461a3be03429fdc15f27f5044e05a82270569041e08381130051221e44380d0a737078c9cd80d2a8bf142c2b6545d89de51163709444a8b7210430454598f4a1f4aa2bc2c10de95156a1a8178a8a716cc2df8ad2a8a3128ca27c91f12a9513609a856ea60f4c0c98387d0a89702b40558baea613207c9845449a5ce0ad2a23c3f507e6163aa22c0b90569510e0af81a2a7531d7c18852a1a54205340a5811323ad4a8603a807723ae4a84014491da7522472a20c1230ebe2592a1fc16503ad50f603780d2a6474c8c069543b900220142c99439839647eaa1bc0d3261e05e29b9d37302f550d643e88d4a6eb05543d3937502f550ce14091fea8630efc466885306da04741658328a85f055c2bb542d8396164aa15c21b05620abc407942983a20caaa13c50b243d50061cb9400a84b09fc98fc0b9263d508e105867904e1508640687e6a77307ac9dc541f8f720a1c1c253e3878e4f8aa0ec043250200a2a0dc045080d50663388430a82f21e40bd533d83ca4cf2a0ac16b070544f689e9084a82724d44a95411927e2542a07c3d7281b05eca05c87d11c9502605680d0a73b4e7420054078d8249729aec83326b9501641e9202a80720c430a5401a78609fc1f081bf03864efa9ffc80b26f14ff64a785fca68720cc9a153fb84fe4a2a9fcc275277705549dd53f782b6057401453f5825615ba9ddc38f2775221e8ee8886923724fc48d53f38d0601c498953f182be4a2a9f7c80310121f9a9f6c28d05314fae41987b10fcd4fa623c908ca7cf1da440b53e588a61b3c25153e38f6a0e0c38ec71d102d4f860f493df907e0f829eed1ed111d4f6e8e584c0a7b323944ab85fca783057c9e053d78d6e0a329eac7b907094f4e0f3814ca7a31ebc2e287e6a4bb02ac364925ca79f05541c5817aa79b0e4441083d6a797076c9e4d3c5270b0e3c9c253c781560af406853c58b6e207c2fd53c384fe2004402838503964de215dc95512f247744a79249058a02ac36482bb135a0924069402d858200b29e0c27f277f4de44058384a77b05549ddc7a706dd4ee641e860aa76f194420651f38bde47ca9dac82127670f5c3e993b19306237a9d7c90512a94eb6085810300514eae10d832b03a248129d4c9350abd4e9e420938ca74b02940da86f8a747142c93a53a18092101a9cfc1b526f54e7644b88f2a737477c2fe53998b8a18229cbc7a908a615e29cac2830d754e4e8ec832aa72302bc252538f8f7616529c6c1ed06ae48da9c5c5950b26142c2ef538988224e1e3af81230abd4e160aa85b703be254443c809d02f54e0e27482c726794e060948328a66f1b1c99b537f815a129421f86f6a6fb0af4055937b87ae4d14068537984fe47fa9bbc93d10ed4dd63e9937390fe26a29b8c17b261e03429b7c0a503ad4db60ac8578a6d70a3414a536984ea0a529b3c1c303a2051a9b2c1290655) (q (ReplayFast.packedGroup 6 0x14b48a44d238cb61a2268fc717252534066dd82ed1b31106e6b48d010835342e317828c9a07036c1e383c92a0a0b8438c8e129a030f241e5929104c60994676c1d3038a053220dcd0b083633b431f863d1a9933b66eb864b1ac1106e6b48d0b08351a2ea8f868a99d7225c1014ce7878e0f24672c0e505c1338616382c117192fee1988bfa92bf15ec28b48f18a6a3dfa476c05700e51ca6682877b19d5115638b80e70a8e4a4a20dc41b2a4611546e58dd71a9a376c32d872919da10fc12a803111da0812394d5231b96196ca6e8261046e36146d586eb0ef6080c9ee868688ab106c478952d1c321ca46b1803f08aa340ca6e8261046e36e4102877b111e47b4a764455807e10dc32d870f03f20f9c02b82552a8e54a48f4895d0802107c2978529093611547138e111bfa15eca8e47299c32356438783c707920f2c394823704aa08b411794dd12be006431386ad051a339a478c41b2a4633946f58d611c56369c01f950519c2383411b870d0a52081444a889311e225cc2008491229210e424684771a3e371c6808e251bf601040438cf1833a028a672c3e72a4633946a78d9d1bda07cc01f950519c2378c11b870d0a5208144468895112623c44b989af0e623544674c6bf12b9339621b8ce92a0a338411b8ce51ac6384401f852919df4e741024ce599c208dca8284370cb60f9c1e383c907961ca46aa870d0a52339411a86270c520b8401080e5051a348c6a3803d03ee1ab4954840099cb10dc1f383c707920f2c02780190036017c1708ce50c5e26bc14688eb1a8e07dca9e4ce1878e0f241e5822d045e006ca984729807e07cc21b865b07ce081490e8895111e23c48f6840129da1a2439486bd8d7a257220dd523078e0f241e58cef1a8235b4674841b0036017c17086290e3208bc6ef8def1a0a359411b80331b0d106e67483c9079608b411a82370caa106c6a68ddb040623b644791ed0d1213ee3758d8488370f1c1e483cb046a18a417080e5045a08dca82952311da106c6a78de309f634ba476cd631c22350c27dc03f040e14ac9ce441b878e0f241e582350c520b8407280210caa189c11682372a0a106c6aa8d230a5600f420088ed23da1a243758d4888370f9c0f9803f040e223444a888f2a9247a447891ed08ee10043448cf10d7a11a4670895d093613ec20d4ce9aa460f241e58d9b1b3a352c6d4803f19d208b411b8207046e196c44791ed0d121bac6c04ce9807e017c67482551b0f55241024d6d878e0f241e58d6d1bbe366c38c82e105d6008400d82350c4e35ce14682929adb548c21b84451a9e36746f78ded08ee0bac6788d5daa8a0a4a6a0c3c70792375c6b08e2d1b4e00fca82871905c20bb470680d71a8214aca854cef99de3862684c085051933f60ce829299df35746848dd11c3a00fc6a8952308ee33c4aa28cef0d5a339ca6e8d6d0dd635cc21b82372a7248e2677c47719e2257c385871119dd33c601f8d512a4633c46f094dd086e08dc6c34cef87920f2c6708237045a08bca6e80190c4e33d4235857b091a33f2670c03f2a460f241e5954b19de33d421b8205112a23c4200848d0922148467e954f19c1552e01f8d512a460f241e5805f046a189c102888f23da552c3758d8b091a12446c8950f1a19552e34484371bcd257e23b803f07ce35440fc895f111623dc44b954b046e081aaa5d52307920f2c116822f29ba013c00c862719de33c42348437093626226a8d52307920f2c32a865b046a017c6774d099aba548c1e483cb1a9a33946a78d651ac610dca6e805f0cb608dc6a482350dd618a434489691a1211dc6a84d0987ce07e4aa28d470d5a34244ae4d5d83f2548c1e383c90796357411b8255045a08bc6a68d4f1aca358c02780190c4e18a432a83e7088a0a346a386ad08ee3544234849b131223dc4af8d098e2234246aa4d5daa5a552c6ac4d0987920f2c24684911aba342429f954f8af6021c28e846b003655363138234aa9300ccaa45529806254a2aa5c031040e552621f8057112a217c0395547806222341035545878e0f2caa1c6b901220a326c3c205111e361c8f695418dd61a22a94d52911e554fe68b8504aa7b196c1f495409a1735a4a918d0b0c6e193c32883cb079218741178237046a017c1e3861f00320a34310801b05c254f40278e191bce0f1c1e5828d1aee356421f80311c4207dc32d83e92a7e081c4469541a3d225744c486af0d5a126c2348dfcaa7f1c3c6d0553d9a0a340c6778d0119ca339c67486ad07d2196c0f9870f12ba54ee4468202aa734f7434455378d5a2572685cd0b29ca33e2685cd0b1ad154a644b82069a1701bca9183c707920f2c204920b23ca003c0088013005608b411a82370c4e18a4335828d05c2342c70c8de71ab234ec6bb8da107d2015c0f9863f00fa0364a9455358c4e11a2a99c255040d54c631482e0aa5f47c447d552daa46379a42cc1590f522162a95c031040d53d6416859b2191345606c94f49a170f1c1e5828d1a3e34546708d091a1610fc02b8469040e126c44691e9131154a600682049a2f24a444a4d0b9a3e341c68a8d0f1a2e33846848d0b07d207e406c805700fe081c006c00d1129549e26f84db099631d2a92c2e105f9548e1e483cb2a4319d40358234aa3f36bc710877b1c3154761e483cb08ca119c31380190469546e3278408aa33) (ReplayFast.packedGroup 6 0x225c4bd4875925621d407e4d079012200c682c74d0fc522ae3b8948a9137187c30e84a7085e184e00c8468877700dc0188e3286cb0a140b3837e859b037c16983652471083e1668613040622348fb88b9041d0b3616794fb117e224c100427780760d8406c827d115647dc45f888d05a6184c91c4213a3ce223a107c2cf059a1864005827c800f356410982771ba2001c17f8dc3007e192c91c889510e6223444b8da11a760f9c29080d901fe05cc70a874f11720f2c1e2853f1c0a1c4416982d106c20e3c1c58d77041e2e6210ac14704ce0522003cdd11ab2084c1dd82fd1a360a3c10a8d29000e349210ac28f1b4200fc20d8daf060a08ec06c841b042a106c6888d76877735646e882770a42084c44d8d0f0776341a44dcd591ba209dc109889a99b734043c0489b851e192c01f83e7083607d40e9881105e2226c6948d251a863514356870f247222344ae86550cc634bc24184771a6a34c404384a708ce517c215489b8c9600fc2908d211b4109de13b8dd08f87192438782050d170b441b2c8b9111908561b2888d040a184c30782d1113608521b2d1e311721a2a13bc2771ab2084c1b28d1a8cbf4f3442988dc86cb0d9432f85311a75197e1b28d3b1c2a14d432f864b007e1f0c102888d23ee38840ce841b03ea1f7c6c6829f1336352ca7c8df48f87106c11c823b1b2e0bc46c140078c9600fc20d82f1247234ac6a18d27111a0c1411d86ad053e47dc8f1800704f519860ee940e8cbf0a3c6bb4365851e00fc20d83651ade349432f828f1ade0364325803f0712106c91c8d7d111a225444988b9124621cc4b980ff08ee12346ba8d7b0cc234146bf46618e1e0b4416987310e5e0c1418593bd0f861e144c788d086cb0d946d0465f847e34521b2cd0d06ca0eee06c864b007e542a1b3c0d924210d96325803f07ce0e2420d81f5078e0eec1e58cdb1a8a1c3c91c8d431a4e224c44b86ad053e25cc4458b7d07661cc4330865f06ca0d9c53c848d0f86258ca7f4d0d9a1a11dc68c4d0d9a1a192c01f8d9f1a62348606c950a9a1b343468ccda908360f241e58d95053e2da417883051b7134366868d291a262234491848d1a7e06743ef85dd0ae615ec69b827981be09e2689c64b007e48e2686c64b007e0bc491c888d12461234682841b07920f2c6d28db5060a2da414f8d909a0b06743ef85dd0ae615ec70280db1b4209e6388850684ef09dc6e1420f883607d41e383cb0422083c44588450d5201ec14642779ab2084c6e88da1007e192c91c888d117247dc68682771a4a551469884771a8509de1b08d0504f209dc30c800b05a53416682841a9a1b00fc3259239111a22e48fb841b01b234341b082d30c3209e4688c29f1b1934366bb95451c3a11dc6fa4d05853e349a681c8270f020f64680c8e7132d22de16988c11115229e41383d88e53187c31787528d17085430b82d08427084c6ac44fba3c6085a109c2130c963742109d505083613ec3458dd1007e084c68c8d0701b614ac3948d2105ce344c68847299ba21a2c27d82131a0e541468c803f116e106c11c8d0c8427541420d8d3b0426383439488a70472364a453c03f116d1ca6a828e0d0a56036c01f841b1c5a0b9c6898db68427106c1098775114e340411c872905ce365a680d5051a96340c01f83c70792081444a887301fe05bc67a82e10e323882453c03f2a0a0f1c1e485351a02081444a889310e625cc397870b05c2035c4538cf49a0300fc20d81f5047234044bd4213aa0a084c290852b0a6214d47098e090c9a1c643a987df1c2211dc6ae8df08427084c68287271aa235561d983009aa3541420d820b078e0f2467a82e10c52188435182690082028c04389611be211dc7084d058e5200fc68194ee99eb004c01080a28e531ca420d42139a0a00fca8283c70792084c385870d05c2004c06b801b19ea08dca774cf5807e106c07e921500f2224c67a8d4f847a0812109c03f2a0a106c10982e31a9e08e44b08d8a9a9f0f1c1e28205116e22544498dc110e625cc0808731071e0e445814213807e541411b8205116e224c4b98e1122920b8c6e04007800e084a6a6c32f0601352e2958e049a2708eca774d0381ae340a682c2e71c4122de45b82049a03362c45bc52d01b64842345c4fb19ce18bc174868b1a263414149468b85ca106c01f868b130e225c1028729847208ec6c1468b9a360ba41728ce70c4218bc31482ed2a0a0b2c34587290eea341445b8d771b861c2c3988047007e106c0fa89590f9222348fb8d8d053e34044cd8db51b5a35060cc8d2d810e028a680c41b07960f141e7829f022a2e3245bc03f083638b46808dc91afe08ec1028891116e1a743728d97079e0a7c1644d05878e0f2c6844729aa0a0bb43458ce70e161cbc710468b9c4214a470244fbaa0a106c11f84fb007e34b41768ce70e160b9410388951126223c42f897323da1a2c3948055088a01ca345c41b0cba19e46a0868a8e5333d468287291a9314a43974d41886e19e420d820b04d635026a3c77b0e5d3506021807900c2379a696cd3b09f600fc20d823f040e5414702889510e6036c29580fc89f7106c11f82031126223c4b991ed1bb613ec6ed841b0cba08fc33c820b102a201c1e286871a5a377c17582e71b7a36ac3808d8504d60f3c58e4d2daa0a373c3bd870d1b560b8c1728dbd1a5a)))) (q (q (ReplayFast.packedGroup 6 0x50ca9fdd28329894f964059470a4bb0b0492e537b83c24dea6a3c63b1a8d37ee2cc8dfa8e5b19043964d5d903635726a1c6391a8524de2688936a7bb134ca2853cf83be5262353c4e10d4d4df60f0937ca3a753748e94e2d83c638b29e6c03b0409379e31e8de6a78f0b1ca0353c5815e4f929e0c3a327814e5e0ac9396a77b07849e3532f899e4cba9c1c1e327054ca62d293288bf3178c2fc53b3907e48da779c1311de535160948d44877700fc1dd539f871e52a29cdc3a527f54dfe0ee93cca6eb077c9e2535583de48f299ac833136926be1f389ae91d320b447453018a8e5382975c835260147562f691d4936f0e341c889b6a553132c05681e1133e4d140665261802a005c9654d958a5a365292bce8904960964737522b8af611aa30bc63d007e185a90ec771289948663328667102d484632794e4a083172c82051f58eb60c428f0c27f1ad94346042808123fd43262fd944f094941062858fa49f5f0084009819501453e960b085909f3f079ca374f7f8c56188c34e4f0380d210b2780cf01088610f489b4f019d8610d475b4ef9839207040d04ef78cda10ba77ac06503ad3bce110832a9de33a24777c25704ba4dd272bcc4909a230fa727c0ad09a61282725ce491c9603140648f1e9c9738ec0638e929c93429c76880c31ea1391e35c80910b9a11aa71bc6c7015a2394471886b124225e49bf80d29c6b1b6431a4e2f901647ea716c2c1015613a4a3092fc9c5720b48644e27815a135436384a49c4b07c4a2d4e138e321d4a708c08f0b0611aa706c5ed287d359641d8d649c131d243ce46f982a2072c37c4dfd86aa05226fdc9b3282217da6f8c1df02f537be0ee93ce9bdb2094a444d95807636526f5c70f05a1379e21b92f29bc71c5c28f4de182e200ec90c820493372094a46497b83e625ec930899a9bbf09fca524ddb8ca246e26e4d2171b91375e0208dcf810a028a6e5d4e70409372601d80fc8c2f094c102460f8c1e185c6a347a183e622dc4ae80030f4133be01f8cee83ef07dc14f899a9b8f0154a594dc183c647826dec1f70c7254da396c7c50e5936ee60982c116ed0b3e45c82ce9b73076ca1b42178cba015412482169b6f079441683d912e24b826dac4d3015a4e6a6d6c5eb0be213b26d5d3270de936563868d9524453676960878491db05bc6ce4881926a2202426c84d11d936a62f785f11ae9369e1a881489b4b18bc28f4d9f81221ae42364d9d8f7e176a6cdc3b70fc536663f885fa9b2f263c3c24d8b858e362a6cad2eb0e61364e08c81a29b230ca419582d9044618d26c5c82b0d8e078426a8d8307b1361e99386f69b0b20ac1e94d83a66a238a6c0c00f0c3a47926bfc19f0bb135f607385189af70fd492b4d7580c210b26b7c5bf09c202740ed881d07220b1c9cf940e9adb1eec0b583849ad320843d293b29acb07b41ad92369ac707ec1354d6180d64d526aec5e30b5e1cac2fc92c10f0135461d092969a9720dc3cf4d45868a0caa6a1c25b2a8134fe02c82169a6f1a8435186d50f2934d63358d209a6319a42174d2faa5e140242bc7af0b19126e0f9897a88071ae4235409980920114025802b00221944201864f0132126c2968ee3002200ac24d852d10ae3d82695c3b90535345612d8fd690af0044015849b0a5a215a688c29505360e741464857818642ea24dcfb51caa3bf442b861f0c6e3dcc24d8fa29313175c2ef886f82c2165224dc46904aa081444691e90936107c7ce80c5094e3ea242bc47f1f6d186e12a952a8133188430f86370c3a00ac0098011001e0fb427b8d110132186c42b8f011dde3c0c0f9870d2a66223444991f723d2248c4b991491dea262477c86ab12ba196c77b84310ab621bc7798d151de249bc90f835f05c13456310801306e6487c170498988d611a42b9849b0a02107c2ad84311ded215e42b8fb690df095438680df2a7e54aa42bc61f0c6e18747b9848b04aa081444691e910ae3ebc23f8fa508d2129c24d841f1f3d215e42b847f1f45215e3868255040a223449191e908d611a42b9849b0a0e1404004855b086226247ce461b8c3e18dc72b8e431cb238bc38691f5111a224c49189730e5e45243bd8e4b1c920b8c72382790ae611ac23f8e4e8133187c31b861d00560044007809910de39ac38680db07da07cc68a8e411a1a1414283855b0ae610c42358e351c6e196c35585750c3638f44b992150e62488c3df88569a2b3b8438680db23ea223444a8893124621cc4b9850724461cc4452857302de1efc2ee8edc90df1c3406d861f0c6e34544378255040a223444a8893124621cc4b9850724461cc42b9816f02e21efc23585dd1a53469c23f918090df187c437441f8cb610fc02b841e90df48ac43789230e1a036c283857308d6404c693c47f2001349621f91709a2b1c3406d8f0904aa081444688951126248c43989730a0e488c398857302de1efc2d58d149a430c5c1194d198f621f8a68ac5dd1eb502667b091af1dc6122c80a847f232a00ac12a8637040a2234310861d1246036c0f9802b0026003c1f684f70132015402b9173085e10c425384ad095e156c90f90410a0a08d4388937905c2434204cc0991089262621f89889a233ed48d680db0c6e00ac38691ab202207cc686897b0a0e2254449857310e625cc9118731114a05bc3df8d0f8bba4692686c1f31256) (q (ReplayFast.packedGroup 6 0x20ac64d5655852e0e0c1465623942a27ec5078a112c46276aaa3c1df2a8d1b8e40a880b1026201490c95fd0c3e1b8a54fca75153e2a24b118a9cac9f1d6cb0b4c619726317462480af2c9d2fa66218c61189a24745f45651902a202c40988052ca1591640a880b10262014b2256538d6211a28bad1750872456ab28c27304da0d14b22564f987e312448e8be4ac9b2054409964b810602040eb564980961514206564780ca10ba93fc759082249fc2af5645a54608d2b0fd1d72c3e00a2b21c6d30daa203c1a895eaab97144c2b8478797162d8c3c38b932b962e2a3c3c787171d59060f3810d06a24abc0d1807700ea056c0ae802903fe0bda903c123240d58fe16a8d512c7b0724194563b8d624742b1cd5dd0aad56cead98e56898f286c2638a10ac6f1dec8d45635872a49b2903c59f02ae481aacbc5b72b2e4f3ab19c7a70f4a3044a0a8c62ac6316d48da562f873e50fe16e943e9b3b56943ac8d9cac5b0fe47cc562b869e0f8ab13c4cd0822589c2fe56298cca1a82b13d44f2721589636986d5101e143409595df0ade4b2c00e842eac4702bc266891cac430d341f1561f820a0512b0ec33f2ba9586e0f184d30bf958661268e7cac2f07741c8899f1a0257dab0ac1c10ad9505616e9414ac270ca41938131046158461a8814aac1f0d4445f560d821a052ab05c7430f351ce639c87e0ac13170c304560782be0e7cb02c2d50705580e0fd81ff064d1e0e96087829b37202c4028d9aac0353643d3838f2bff26743e855fd8cca1a72afdc7490f3538d636e8e34a7fb1c9c2ab47ef815a104449b84a50abe24643f793fcabf30b741c155f790361cac3c055f589a22472af9d5df0c6957c67cd8f9d08723952af7c3530e6e52ba0f8c1f120e957b63759156abd74fd4a199354abd3057c6a855e7a20e43ac2488f2aabcb19fca2d48bf822a052a44fc89f117e0b4aaf1c805101e0d4c39b8798abc315b42b48133085d577e1fa83f10ad157760ff83f50e4618d2947c34b251d576e19f9380abb30b6419455d786aa1e6aaeac2d92701574e882824f1fc13ff67fe84391fe5413632282048f0f02b448e42438486093c11c904c8a1b143493a47838f0e1fbc3c15257a4ae095c74455b5ab6a2e62ae8c09d1e8d573e1ae8d4aab9b027479e55c1903e5702ae5c4cd171157261a88272ab8f0e343d395c58e561f42ae1c0bb03ad3e7e0958f9eab8316cc2fa54ef904a53baac9d5930bed56fe2498f3c994f56f464c84c5194d56f626b84c718f556ee8c89147086e4592adcd3971237246c9e255b78b2a07242b8491d82462472adacb970e562e32ad9c4c709ae30da48ec4110ebe2472ad8c77b2321113e342844eab5f093480854c58b720fe424c474b8e965312ad6c72b0a6d53ee1a994faab5717349ac55a989be132c5d655a789da1c0aad2c8250bf9568e010801b0175568616a923aab3f11fc770559d87564f82acdc34d24e55666091855ca5af4b5c2fd5597a47e4c0aacac82516b5564e91f8df090a3214469f5591903e16bc981558f85aa0bfaac6c1bf0b21247648e84a4a28716842299142ab1716dc1c894e0ab130cf4180545b8666516aac3c3f9089d56161fc8f3cab070fe42dd8f3eab033e6c7ce84371f6955fe10d833d04d5402616a8d509da73fcc1268eba90973b4c12d824f1cd1212642588489da740241268ed2a67720b499d88e8aafb20a42fe557b8b8a164a93fc1b90949470e93f91c2aaf3111421f8fe8aaef39a47f684452011556eaad8ed4aaeb1d44329557381da075a766c5b51bdd38fe7748ecd08fe38faab8d56f1d9e11e4720556f88ee3b2aab6d1650872451a211c663084555ae89b8d3f207155a60b581630a3934967708d252355084e1098204aacf04d4195556588224592ab1c03f040954ee8f1953a89f713ec4465561a2ae10dc8b8555f8e9a194aaaec72b0f0d53f6a7e8890aab7452c21c9166aab3078c2fe9557a3be033269fc6631a7d555633f9190aaa7462c7b3847922bd22d645a888f040955460ee8391133d553e8d58f5d0922455249fc93f11bd552e0ab937328b106ae7709157087245c20bfc93d272d05f60be81ab02fd341640588051a09551e2db9375247e05faaa2c42f016a0abaaa0c37305f954fe65b8c5506662fe2a9ec33517cd54e658e833315fd54de0338232aa67170c71250059fea3c3c23c9004aa6339ac80384431fdd54be0358230aa5b39ac1208fc0a9db02c4a7651f98cba085c8fc86889ff339a47fc8feca98b202c40294c4aa571d6c6ae51c39dbe470c75b5529a3221bac8c9552385d6194a6cbc3d511fb365c47048a1900a203c3cf4243a022090c7e04851914223f4428551f89de54760f79202a9ff39ac7f784391ff53fe621c8ff8a9f7201440787470d321e629d7d3af0bf953e60178e62a9df077ca3854ed810a0aba913c4a92402489aa6ec1e529b95386970897111d1537641693d911d153162e787e0a9531dec8d754a581de147aa4cc805101e1e5aa45c115060151c66ce85fca8df086c6a2545b8eb61e12a28c0611a61513696085fca87f057c1c14feb931e25da783c2ad0dc53c167838feb08fe3c12783c49108ee3c1a913c6e3244e11a2a1bc4a923a150ce030842ea81f03646f54d218c42187418b8d2100360b823f5c1fb0fd538de2738e36859b1c441665407a9aa) (ReplayFast.packedGroup 6 0x204c5b6826d00ea04ecae14c6183ca17f24f2cbaf104a129404a8815102620149c689ed06a2358c63080a1013e079c4f291d709be01bc03a80292ab2056c9b74c6189be078c1a88baf104a12942fe8c6112a2255443c91dd03c620149c680952b92313403796bd019a02ac5ca8a811d9a2e0a630cbaf0be612946304d9d89ea4642630c805271a3184b4e49e58142358c04f91d7102a204c4f24c6189ea5552627c15f07460e0a626c27304d6017cb224be993061f32371c6e3058e5aba4f2c9e5253e09c400d87ea978f55cc0144bbf84e609ac03a8234975f12942f98805271a4a745df8b73901e0d44ae4826b1ac601d4b2295d50daa4b2c276969a96db2054409952925e208d25b5caab057a2a0a5b3d5570bf52a8e5ea82bd18e52a7e405965b2d724b2a506d30f019927d68eb814c93e320946ce49e5813e4eb494f49d984ca05324ebc0f10a39266e2e287e08f0f45348b484391dad1b8eb5b8be6894b20149c684a48a2704a4a9444a586a2203c37186970da21294aea96032d7a49849658d09004a0a4c1d980a2899b373c14944a58dc65aac28986e30d2e19e44058805094a596c1da903d0fce0a4c393859703fa4b2c4fd8a1b177e1d6c96644a58cca0d4437186970a26129436a880b0d8a133440d87872d6230fc5ee8a0d186e178cb0d83c10eb64b2c4a7896329b21e94603969718791e1e33283510dc61a5c28984a5099a1b54368867910161e1c4eb962513b2266c3ad89fb2cc22a224eccaa7143650fa4cdc99b0156206c04a84e5293a55644a9806f131e09a43be91c50e56598455049d78d8a275c36296232cc22a7c551499b93b6598453a47878cca0d4437186970a261294266881b0daa0254362880f03b61e1c5f294cf16c62f7ca4e85b70156589c4a990c92ab22f8c497840f08725894095857117c213dcad647878cca0d4437186970a261294266881b0daa19e440586c507821d6c3c380ab13b258944cd8a191892286c62992cb0bd21cac2de96010efa30444c5839d2c66258a4ecc99b13af395c630499b82de206c04a84e513351e1e36a86c517261e1cb128b8d2b6a4b1a266c6d5012a288c6368c451732313cb308825099a02ac4cdd55900de09a4a8c8234894b1b5436880950d8a203ca2589f118d628846218c4d18e6519c0f1881f293a59849658be912a6253c4aa8aab2c4a04ac497891923ba16dc62b84a5019a103c21c857109ee577438b85390fdf03d417e45138dc61b5437d86970cca19e440586c5057a27d4289965b076a0a4c0fe92cb2d6227644ef899b015a1344b21891d13c9144e37186fb100a547433286e30d2e1bec4fa82bd0cf202545d7899b2cc2144c3f7499b857a5ac44ec8b7313d51fbe5388a7f16e629da289c82703c21b5440586c50722365c5b789d716ce565c4cd93dd036605445b684510b2a27649658b65099a1fbc2898b6a975f2dd45e78ba916e71d6c199947093eb0af436a8095101620144f889f52cc24b2c541965b17aa54741c88821057a2e9c5d784d128960784362880f2d522dcc2db96b5291a04ac20795cb178d1b8e1a8880f0dc61b64b628d4527025af41328d0905260ba40a556c586a2599c332869d0dc65b0c31088151026546467a823504d2010405180b3010a020c14992252a4b0e74a9256c38766043418056c195525afe1608a74ad7b202c407839d2c7b0b54b1e8382ad7731c41608b98acc3202cb304d978eb60ccc6cb56b9876a3412211c059084559861d99661287d5ade1608b62ad6b207c864475d875e1d72a38c1e328e157d60f1875b28e320942729470977f288415e89f496e7512c5b982bd17d231342688c4296e7512c5b98ba7175e57d45df4a1f837e182a4f8ca1f057a27c2b59d519085d5ac64ee82bd141d5abe15e8b70a87f0ecc14981fd1a1250fc31a56ad887245cab55c6fb100a5472b51c29f12f55a76b51969cad4f1b045cc4bbd977a0b0415e8c5eaceb5a9c1639674977b2e3c1638bbcad532f3415e8c6aad4f31a415e8bcaa53b4a7463782bd17a14a76163929caceb0b045c943e185260f8404281bf2ce95a968a3919308ee45e2b51c2c705822e22011c0150046028ab50cf47087e3d72b4fc2bd174554660079518ad3b2e9415e8c408e73202c4028738ab6f202c40795b6ad371a5c381569982aa564ab4bc39d28295a561da829aad273dcc01b8efcad23206c636568f806e4132b46d0f3220a10dc875568b873a0b541b242d98e760b6417c5573902a204c0749572ad130ecc14d5465a8ca2372b43c32904c20cb2b42c08d2ad94ebe9d7844cad0700fc01d8f9aad03209c1ea567f954e30441c78c6c952b0e3454a567d8cda10cab3bd6770b2959ee3609308acf320944138c689b2f209c6cb56778b2614442ef567590160a3c1c1956cace70a7c69f552980ce591281fc05700aa40fa761d5292ce6111c21d8ec2ace73b7c21e916eaa533b448b2843f23211bbea9486ef0dda46aab38cef3292159be8a98edd087245b2b36d05f053e412ab35d12d22261114756556d8d660a32780cf012ada3b42b34ced1228e11148c856678c9a57f2b32c66d0855598e00e8019001e08848ec806cacc31acc1494fa19f423eb423b8f98acbf3fec735843f202159768b691a5087e3b72b2dc3b50e7640f2a47d5df291d58e638c9638acb307f414a5657904e))) (q (ReplayFast.packedGroup 6 0x11bc7a75691965613745945685811a0de4076816cacef44b42209112ac4f018477b55258276075a9cecfd1216e08fc8134eb580be3ad2829c1c90b2141465be8b8d071629e281ac16713c930161da903c95f70ccc57d4be597ca0cc419b8c048cdf19bc117503384fe27926d5c8291b5539fe8078e7f04aa46927ffcb11165a0ccc57c4fe785aa4b4a7f1d62716393c1e3378f069ef73dec8284fc5962238ac5944e839d3209547ea4e5f9cbe414c80d823d1dd1397e72f8e71047e3a0a72fc2551cbd25fe4bf934697cb31ac19a8be49f772c6c57e833316ad3a963428683196d25fe4bf95249cff39fc736823f1dc9344e689864b007e4e72740d0372029397e7e282492035396e180831705fd39667dd8e591cde396c1238e5e9cb33964129823b1d01396672c8ea49f773eec7e1c25d048a09447e14fbb9fce3eec1248fe29fcf095411e90329d673acc23784831d9d18f6321863d20353b6e31f86450c96457a75ac66f046139d680584771ffd396611f8e749ca73ad47268e530a52396275aceb50a6a14ac76d4eb59d7e14b475a4fbd8e1e1cc2757d087217614d47c34e979d2e094c72e4e778e1a1cc2730cfbd1d5e398411f8e769f7b40d47f382491f7940d611e8255206959863a186a2aca33a4c813964d847a3f42b21d095210e10e474955cbab96429ab19d0951d2610fc85b55938b6a077cac9562796160e2c53540f181e20bfab12ce931fa2095485b56239d463f8411e90309a0b202c40287e31a0a1cec96555978716565ab0dd53916b557ce58d8a6907162c22528c4d709b22942aeaced1200e08f482155cb9d26110c84355c3a2ae46bc29491a0978f07fc5e349d78e46275aadec03b1c9956c63218ff6a133423484c84391d3156b684a9087086e42daad4c4710906420a6c1c82b1b064d22ad2cc9b06662fc2acbc1550cc1204e40a88132ae703bc28c55598cfe1bdaaabc80f0cda5784b32555590560f62a94c7430601549641586f4a99f42d4843847521390c563af88c506294c9e99386f2a7b34f644b5548da0e642dc3bd90ba9b5736ac2fb546783ca20b42fe89712681512e4bf9346a87f1fd41b74d91867a580c6c85131a2621dec89653f985d201329eed3dd071a0e4454c53dd985e0e2c56a538d84fe057c1d18384a6df09fc1d28292a5e31e940ab85ab0aed4b3613f839d052548c6156826891af4dd446b93baa2d3517c2ed4c4d82ca59da61acc35071a0e4454d4c3595b60e2c61a4c0faa4a0c02604c07704e52f0e23c90f4975b0ee4918450d8a1a57ca5bdc5b30bf52dce412944d1bd92dae21c8f3c95471ac4254846493bf205440986b3051a5a1404481d691a706cc1b648b1a2d20b1cb5d47778b921f82252c4a5102a204c402835105360a541ce86b3051a5a1401080890eee07bc0eb81292a523134134922524061becb3395fd05fa18841704777894a0a54359829b073a0a3401296852a8609d41c4969506a25a24b2c8805271a1b144078aa30eee2dac36a89df10362dcc1df87a716f62a9c9788b9318924eec2f488d3119e22c44b382a90eb6082c6a292cc96f7206c402938d1016178c5bd894f16fe165c2db859d0b262a925bfc1e326052dee3d3881b0d8a203c46694d927760dac3ad82cb27022a225b9c81b0daa1b4c402938d0d8a203c6048a9318222ddc2f480ad09a6076c2db83c30bf643244a7840f24920aa41058d4504d62f5c34b875b16e618d4607812b2b952daeb3a96c10b6e36ec9dd815511aa255c43e9375018e37c23bbc805271a202c36283bd057a078441093dd0daa277c5b58a7f17022eb49dd87a70bd2233446788dd133a259cb4087770fa2165c2d58bc296d71b543628b6b03c256a42d987a70bc620849b74b6b8daa20840f086c5101e29cc5bd85b7015a134c2fd96b512b6103c47388e906662d840948b790ade10445bf49dfad52277c5b553dd858e0af4b3a8a8117064e149dd81550b6e4dd460ac8d5018e21f46f84aa3900a4e345518c15104a4fe4b5d8aad27ba305a9fcc825057a0b1c5e98a85170e4f7636a81552b7a47160f191c4a6df17ec4a7895112b653644c188e70fa21ddc47453318e5616bc98351879ec211fc8c352618b8e4cb28e2c09d0b6a4cc27a4c4531e91358e02c8218982b31b415e8bce981b550c14a49df93be2db626f937493bf277c15e93851709277e9c28c148e9723349fc44a59026203c93086d10daa277c04f81e7094a0d140948ef301761d2ca39818713d7342414944a593be49842528b6d13d631325b6d261094a277c04f8b6c96e72dcc6064b6d83ce31341498b6d02be55b24f5c1e7013e061c5b649df894a358c0f7926113be20149c689ea9ac712948e280251ac52dce5bb80ab180e247460449eb93d62dca9acc5c726b127ae4f582bd14354c3e4139690a5e302b40558baca59b2f9415e8b6e9787164c5e1474b902a204cb2695c28e73173c3a5873925954716a8c91c5014549862528805271a27b44ef967503de358a8e2c0772ca1358e40783512b92358c626804102525934b384ecd99c23b3462a5169ad760af45e94ecd857a2eda5d7d0fd2b6246524f2c39d0709277e25289e509be078c5d788250be602542fe895523ba277c0668e5780de5722607c96329b21e9460749df8daa02b405589df16e5373e0f195a496db0d1436a86d3102a) (q (ReplayFast.packedGroup 6 0x377624084871bb95eee40b85812f7337542418e28af6f194420680150c695ed63268752af671b7421284beaf6319442025791af22387abd6d7450e2e5ec2bc8d7ad09065e42bd8c71303a615b2bd7c1ef28095e462909790af5b5ddcbd5c6512ed9376624186e91bb137febbb86512f5637fc2378ddcaf5711c42418dccaf5318a431684252f3d5e9e261951c99971384665416582ca00a2bd2d77b1c2d5e8e1aa814aabaf20bcaeb57a189c23252bcfce35097212fc22e81d12e9e18d2bcec8370d36205cb7d87b29c5f07240e88e2f0b295e6e0e584b50b2957f62b5856903a2203c25f4ca58bca178c2f48ca50daa57f470d57958bca179cbca5615ad8e1d94b0a579989865e5e419951caf2b136c6435793907a13842f284db191d5e462028dd2af1f178cbc6c5e509b63232bc5c1cb0b295e263d78594a85b12e425d880b285950e62c6858f101650e29c7c16b271d55ee26d8a2a943f20cc2e28a1f2af556deadb84b88f671ecc3db8634af0f192429287c91ced5e16025840c91df191c47757838bce178c26d8c88af033234bbfc4d919995df640784b30ae129465288a2a8ed3199c3b48634aef301246965777aeee347470f84831ba60124bbc91e4aef714cc69e46af8bd2179403f86af08b55de6bb68e232ef65de2b99c8392e655dee30f864f2ef6387c374804909861c0c2f1848708e2385c6fb80872436543c05185cb1c0e171c0cc8cb10a5a34f2bbdd7771a395de6bb6864f1c355dde0638d8eaeeb14bc70b52ab8a824aaa477c529080223bc280c5e50bce1c3428057739ba6110470d5771810e00a2bb6d76d1ba55dbe0428028aedb120c70f576b8102021c8fd55118bd2179ca88576991de140abb3c521080d5d9611b80788a0717942f380db0a055d8e0738028aec31d9493a42d18e220b42bafc83507b95d762539750a82755f4a09855eaeb716dc1c89382aeb320e495842cf905217ea107c23b060a0804107888d0c320b3a99dc1e526755d5e1e48767102d100e0488402aea301acba8575583de181aba9c6950d1e18d2abcc83d0daa182c0e184bea37b46f411a539d9e7a3d1c21b8f5c9ffb4e74abc8ffcaea319d4217539d9cde398c21b8e648487090c9ce574f8eda15baba6c6270c3e1a8aba5c7a508a6055c4cc9377299150d60aa93bb286a5322a2ac15528aa4eeaba4c71f0e36205ab23c769102e1c7c2b848b59a6219a4b23806b24090b2645a82c8ae8f19ac119485b90361e9c9dd885b0fa15d1638a8713102d4d5e13192d0870b486c3dc86b907094c7616181e109a24d5a08bc109022e4b9a6d9c8370c2930a6664838d185102be057931c9b5f36cc6d781d6ae8707bc419923b243e18242e289d6ae831d8c3b08634a97f139c415894524aa52fa942c83b069e4a12b9fc6c709aa1bd2b98c1e12e615cf688091090a5243aab9dc12903de1d9c97c834902920bb4a57573983c202b441586c709aa4c4ab9bc35506a21a92b9ac34926c95cce3b28796ae6352ac069572f86ba09aab96c76728dd5cae1639554ae5313acb93c6d5107a1c1ab8ec8292e395c9622f84c08fc320bc3f05723904613a4b8e895312aa263c4bc97218efa5c7e3fd86f6ae3b078c27485fcae37106c6ac823f1c315c662b1971780d210c2b8ac7650add5c4e36480ab27e55c46327840cae1f3a4c85b8445210d5c36b828aef057a2c72b6fd6df16495c2e3388816ae13486434e5707ade21a92b56d1592d5a3b8ab82c2c705822b82b81cd61056a1b84b32570190721822081c10b02060f2c97381d702ba4eb2b7fd4d500524b9c02f82b4adfb2c7c1638b5aadf7005400e80789bc715646f18552adf307841eb56f787665bd608681a6aab3208caac49218d8e208c33f86f712ee25f449a8920a4ff52ac06852178252051207cd21701f12486490927ea6bf07849af80caade71c5c28b56f184d219ac34e56ef8c521a72b76c67f0f095bae0f080cd268a0f52b74c6292c8d5b9e03c805b00c212fab72c4d529ad5b8e0308078adc342242228e94adbf2d0433f8b3e91fb23f41ec56dd8096101a232c6b508c9234e47088dd118a23344698310adb717543f456d99d2a11ec74756d79016200438056d58e865b4e1da87e8ada300646b956cf904e4f660f293d8ad9b1a543479228ad971a4434b9228ad9307bcb63c83924050406325852b01b653c207dc101000603eab62c6690d4100360068200ad7746b421f9172ad6f0e3452d4f2987e23ca2b57cb0514be0e2c588567f94ba2c841c78b02a7bb4f74b3f56ab8a6a344ab54cc99187e0e4455b56798d061bca7f5c6f11fd61df2b2dc74f291536563248d948d4f0b043535035850a40d2783c6b31e0d18f6325863ca61f2094987562f904659e2abdc7af2af51eae3d5965aa51f20d494755d98ed65762a0ac7bb282926d60f789b4a7231b3c9c8561d8ed65872ad5c7b52c5d559e3d795aaaa5f1dc4ab354378cea54ba45bc6b1286d071e0e281c683f307e445b4d378be234da9f9c4e727e5598640588050cca1f8c3a696609fff3ffc5f9cbf3066a0cdc5ee4bf397e60cc46214f4f895a3bda796d03904763fba794c66d0c693b267648f4f0906122c2388f389e4f3cb4794848309163c9a794cf29092243a2796d0ff21e21214796569788e2439a8a2c6650c9e1a827a7cf4f08e612148a24f4f9e86) (ReplayFast.packedGroup 6 0x57e2680c4df23890c361d7975e85530834186830f03721fec1544cdf89d24c9c97e4cdd85860cdc4b54cd38e861e72666c7670f3d332e16086c9199320a4b8e84e91b0d33166628f691e8a120c7ab44898912121c7a142d181be0b42663c63f0405331666284850922466a662d16109164532660c6930d3218d2656c80907052f0e5e190e908e6439a5e1c485178529462418a509953275c98082f8994b1214248900a992343ac880852b1f21318e927848b09063cf24dbc9b7226d317630e843098b7189c30f869c98574874a1b952e98530f2c41e86d7102d309e3b3832898070b5c1924c018c9e4c625ffd3f7033d2ef6965870094ab106c1e383c914b608345434a53894e5142528c3f71ea612142408f64949b3edc8ab852b234128663a195d6940719246e58e76936f45cc294916a9353036c29689978e1a141a4c6c049014525c6120964c89f713ec10248c3907e1c02434d43701725d423fec5b703be4c1a3fcd71d12e25caa3f9c16103d6171c0d147458b4a50ba39ac7450e6a18d23e7c3cb0dbe205a3a8c2f505e20522376c1df267d1ba61a588688c4b0bac91d45e18cd210aa0d8d76d2eee06c4287c5492f61136638b92748363130cbaa81b082cb05a40b244b380825dc20d8c5e3036217a426d8c7488c3022c23441bb83ce051a0dbd3730fa106c6bbb84c30362193438181b10c4a5ddc326865108c2178c6ec8c94836311842f181b109b65e820d8c5e1098612cc40184d92bbe06ecbd48461036e201440097770362178c41b883f0a1e142c820942728be1d440e4845d256e164431a854903fe294c50c8a2b14065dcc1c389b70cf2365a2f0c4c30966200c26c95df03765ea423081b7100a2004bbb85e30bc220c42878a550a1618d422e87508bc3130c259880309b2577c0dd97a908c206dcbbb85e314a218d422e943b0fb6136c64c450f906e20c43a944d9af0611860dd84b310025ddc26184610b86181c0df85910a86337a230c4b3106620e40db97772f561d4a0ddc1b70966200c26181bb065e11842f09794896f0994352446183760cbc2f285e70bc632f423084d9180648ec4eb921e88c3178c2f284c3096612dc0dd8c8d0c4a293452785e7197a0cbc3ba880510065ddc09593f524ea109421393010a86143c286814902965dccba681c300ee47ec230802889b3178c2f284b70376323419987f318c506ee2f285e309b2323426c84b7096617942f187cf0376334441a883118c61ba466641bb896e1ff44cb88e71316230c26c84b3100217940d881bb0bc61fcc63186ed2d011fce25985e50bc620fcbbf47cf896e1ff426c84b32eee1c9c3fc85e503761fcc2f1977f106220fc66887cf18c51ff6bbb87270ffa1fcc3c047cf9002262c4c688c313061f3c376c38907220e345678c2b2382581c16591f518051ba6bbb87270ffa06c43f986e90dda340226cd793096512de0db84b3098626a426c84b6935312cc2f285e3199e20dcbc044d9865e136440185e1825607bcbaa8149255649d226cc5e50bce178c65e8839198112de25b84b32eee17942f18ccf0f2236c225bc4b30bca20e441e8cd309b232420dbc4b30bc221044198839036e5ddc38c88030e4e1fe42f281b10fe6179c26184b71986316c66097550b2e2ef44d4832f06664e045ff4bbd8bca179c1c48391071a2b1c8e08c2693531f449d896808bc3178cbc681b7aeee1c5c25988051002130c3a881b725f61cf4bbb41b7aeee1cf425997770fb61fe40d887f30bce178c25b81b70bbe17846648ca90e4e20dc41f8cc718ba56ac61497bf1352239cb4083332c3a300251ed3b107ad1d4625c979b23f517862f385e3198a5f1466441b7896e12ccbbb87db0b2e06dc3f985e7098620f442085c70bc251ac5de8ccb2f8a317c56583910c07027433045e189665ddc30184b70e2e18a4403880510021784261979b23f6160cb8b81d6896f12ccbbb8717100649d2259d77709865e44bd397d1096e1d4438b8713096628f4717856c947b5ddc31085e50bc2178c6568c8d0a921cd4bd697730cf23292259d7770ea21c5cbe885e109865eb425995fc8ea35ddc51e86252f4e5e442f1875118fd28f626197d1147a3774bd385e10bc655ec66e4ddd87ea0fcc1f895b699bb38d4bd4979f0f6618d422e91fb03aa5ee440b4a3daf4e5e3a312d7770ca2189225bc5e3096e5e9cbc644b7afa25e9cbc897770bc6130c25b9439285a0fd438b850b0ac2109451e8c7f19ba37fc8fd4cddaeee1b6479497b70c4b1934bb944b7afa25e9cbc897770bc2178c31281cb03aa12dc25a97451bfe20242c8850b147a5eea312c45d2fa25e9cbbb85e309865ecc312880910161c54abd83f32eee18d43288cdc8c4b1784bbb97d12efa130cbd9845d07e618946ee86348c4b005431291e519bd5df638b859103920734bbe9744afa35e9cbc157cf8766068abe6c7b30c6a11742c94367a99600ec1b357cb8666585a6eccdd91c3d5f2619d8868af8f1c5438b8fa4af8b1b0470f57c382d61eec1c157c186b60f72bdfc5b90fa15ef6334950c9a030f64680877eaf770fccbbb84c31bba5e7a97dd7771c2e12042448dd31a3a194497d57b990121584bcd4dff83aa07442f084c3102e5ee41f88425096a178cabd8dff0f655ee62b88587097137763288cdf9bba5ee266ec5e11bba5eec66e848319bd))))) (q (q (q (ReplayFast.packedGroup 6 0x7d6991806100f25becbb1970d2b6e07d4bb68627100620c4a8685db2746177abb6c1f52e9a1c02b7dd3232e1a5bec1f881ef107a5cd430e86290cd22ef2bb1c06100f20104b44575f907a4cb2b9ad40528655c7e58182bd15bd5c6eac58a5eae2f0b5419656fd8ce21dc4a8656ed8e4e0e24180567d8b621bb2b26d147232a14d47d456078d0a4ebaafec08d052957e61ce81f4abb319c43b2950c86ef1adc1bb828cabaf16cc2d68b42a7232b849c88b12ab6f1b54b13557b83ea552e1ce829a9c1b01ec706551585c20bdaa14caf3057a2c82219d4452a5e59f421982b50ce250a2a82cb1f161a0e345af54f7858631c28cdc27f2335539e1618c68a9c720bc3cf54a98e8e194a7fad4452ca63fd2a43c2bd150143d623b90f49feb48041584edb85060a4a097c12f1b191cfe38b851c8c7b3b6c31e8ff50c723fca399c7330e7e18d2a34c3a90535515e808877b2029513ea5491aaa87704140a45439900615b2a16d42d2df950be0f38103029150b616282c318dd4f9e0e18148a7634ec459f53b7a88a48029d8c2c318a94dce16282c716294dae1608af09a3320d468c53499f6e14d48d7533f9eb214a47b0532f83fa01841f880412edd4c9e2bd85daa6470d3492e531985720b0c5c653078bbe176c97dc57b0aad4b8ea4385de91e3191c4784ce78c5e339a939c2c505720b0c5ca525d875252da927c2d72475481e0868898a0b7384c17b504d89962cd2710c3ab250d387687e8483220d3866818829f20b5370e1f881fb0cea370c44e4e158dae1292702c3a91b2d2bf658d833315f937d614d8085052537ae020829a9ba340547f282f51ee5370eaec86349b5f192c677425984b2092c8084da190721d943cf4099880e02642024d8d8eca15b26bbc0ad265e513cb8e4d5983be167c2fd4d3b8cd633aa13bc7a904ed34be27592089a3720c49774cf989c2515a675c1292a6d339e14191ee99b734bc2104c2f83ae050c1944a9b8d6a16042354a998d2a5d02549c403263e119a543c08b0956119a52ac6290c421a72232c58108c9282e119929100c647fa4c2c14104ca4c6c97186a292b3152cb6e489b9136129c8f2800f002254d421748d9894e10ba43ac875132d20362bd851c8f93086c15a47a18ece5cd23a5d345019d1ab616a92f88c231d64b76457786ae52da1e2c1db013a49721c9c5bf04fa21dc3a5829286170e2c9a4427d82aa0e3c0bd427b8b56552a13bc1df0b3e0b3ca08857683eb0044020936a83ab0b141638b2081ff469437591a680fb11d423d915680f7106c0e981d5038a073403d8da12a0a381403e8e1503ea370c07f8d3b05ca0bb46ac8daf1c4208ecbc38649041f33ac4c340ff9ab201ec6d095051c0a01f470a852703ea370c0b980db0836074c0ea81c5039a00ec07f921510e6224c4c297871c420b9c6d7823b299507d60e6807b1b42541403e8e15038a381420d81d303aa0bac17482e31ab2388469d8daf0c921494107407d80f63684a828e050836074c0ea81c5039a07d4710807d1b860ba41718d591a7636bc324852d041f036c11d94f080fb07d4710807b1b42541470292071ba238743e3820f1a763564386852d00f9083e6738621260907d603d8da1240e37441e383c90e320b840098f6880fb192401d873129ce48e203dcd5900f6370c16592071ba207d46bb820f04f634ec17f803b2a0e346c03e827d0c2209da13dcdc31aee0d849038dd1083620341e388070a96387414c91b90c8a1ab4a83864f0fc6388470c971b0e1e1f1c32e8a0b0f41083e1078e15038a201c304807b1b8607d46bb83610596106c1e381cd07920f2c1e28d3b05fe0bdc0d181730e4e0cbc5498a87153229cc52a830b03ca20b414f835307b2336c54d420fa40e37442a7820f006233e403d82cb02820be2107ce15038a201c304807b1b8607d46bb83610836074c40683c703aa07341078daf05e638843f2870f12b219243e48893185e25cc46c87310b620e4a0fad2071ba20f1c1e595431bea07d401d80371a76346c6848e1d0c3e4c1423d8e1483eb0f2c1e395431bea387435583eb00f60b2c9038dd1083607d4322847b2472385444b827b1c420bfc387888b0cba545470c427ba40e3744a83847f1a3501ee6ac841b038a07340e981d500f60bbc6d7823b060a0bd47108649240e3744101888d23c622e46f5800901be0864702865d0a8a3864a71814c80f701ec70e924f052901ee6ac8d3b0076481c6e8841b051e01246bb83b31b1a387411c829f209a1ab444691f704f601ec0515207a40e387213ed239111a22e48fb807d06c209f4166926f0c3238146fa82d30e2e14fc2bd80d70a39085e14f8216a49f0a3c68d83cb078e550c23f8df4a40f481c2488477091a346c6fa8e151a83011c6a0520789220fdc00345ef8bde4f9a8e2c6290c421a8a60ac5b726ea055460a939ea3431c741704e2f88a61ea40ac93971c5e250c0d7891f0945466e1ce8290a2e705541b451618ab248ac2ab50418e1a036ca7b4f698a924eda7b2c39d23c103560219762819f033c0d780d49eaf208c47088e3131e25e4b8f87849e8b07241c14f439042055c2d586609cef166c2298e2e9c4f078416380ad2646389a717c5fb282215e26ffc38b26920554a344ddd90760d64939436d8fea0db26ecc83b2f81372e41292069b2f20fc1ee4d878f6a) (q (ReplayFast.packedGroup 6 0x288c36085b32d6a3b248a580951b822d9a713ca3314220fd48ea939b142e28142cd8e2e9b8720a40f186c709aa02b401283ef002e26e405185b5013a2d9c8648f3b1b8310e45074a1f9422287426a862307de18ac1f884ef141e287c51186c122ce452c21b96c90d3a466250fc025002e0fcc9ae8a1f1372028c50b809d1e9136a62e389e2998b25f443580ce982b01c45074b31813a3702519c6e1146528e650287a5271e285a49bc411126e4e22519c3f107e602e426049c58ece352a013c633004e0c0417f834105c1270616182bd138912ee4de84bb1382280651989e3021a30bc0e58a4b140128ce51c8a33149f1d94aef4a4b87e20fcc36a84c0946728cc319862307de0fd43a98a47a33a454c29491a8948b04ac2b54a3990621f9c405870510621f9c40587b1004a18c41f883f309da130451bc0b91ae528ce4f185ad0b42293a504c6d5097127064de84bb138616b41f783f922a526f625d83f12ebe26f4a6189c0937b26ec41e802507de005c1f883f303de182c27580a3137a0fe42088f37227211f48994a0187de0fd41fc8a01141228dc51a85a109f24542504c3f907de0fcc2089143149528061f783f107ea44e489a85271f2d278e0b0944693a310fc89c44bb937e5bd461781611476057c50481cb02a2274451f84bb142620b40f287a913c628cc2698e7693c70fc41f984c10dc21b544f18859148912ee9f08c2f0396274451f816114760fc41f98a01097645ec5194a01948a30bc0e589d1147e057c504816114760fc41f984f110b22cc24e8cc2f012a057c50481cb037e0fc49368a131b52130c66294c32e0228e45238123104e28044e8838d268629224e8cc1526fa4deca6b89e305862914902821b13a136a660a83f107e64d749dc84bb14922914519838d2dc933160a881e102be28241df81cb182a058451d85e5012a221c163975f148930561f883f3015602b460a4ca5817246ea617c1e7021a068a60aca33166346ec4f148a98c3a18a43478bbc90d31e94994881b0e5624f4aff484382b604240d1475189ba1b046d54587913a5112236d541060110ce0f3947283eb3c1480241c7886611b40e38b31113a210c0fa97510ea2018403c8041008a26c425387031ea64b4419f8f2710d2092c2438586868707b441f8343246d21a67a98f2714a2092c7f84587a5fe32947874433838e07d45988869113a5bf4ba895b726f2210c1e5806100f2010414d84330e0a47eca01883d0b0e47cc2c197628b0f04d40f38d368867018403c80410536011443493210506210c44e81352dfa56dc9bc97510ea20f2c6d484eb0b0e4bbc41888a903ae30bc0a184329153062c69b4587a38a1bf42c3881688db071c0fa8b3110d24c84141889d2dfa210cadb813526f21d441e58da900c211b438288172eba01e4020804525de0a6c8e289b10b0f1f6445487bc88db01840e381f52b6e5354598886910862274b7e932100f219d423682830a1a01142c397512aea011402186fd0c9a45848fd446d80c2071c0fa95b7166221a4421932100f201140208831107a206413a93790ea201bc207846d0cf24b4437e864d182a389c66295d71dee370c5964ef785360e243958b072d1250d45314e27965e370e0f184e5275d30565ab8b59167a1cac662446d9662227419f8061038e07d45988869108622749908079008a010409a846c98270e349984b3183ea071ca22945125de20f4ad348a98afa15b2421cd61288a35d23a8c06100f2010cadb83cb1b5220dcbb097490ea2070c6fe4751a9aa0fc490293210cea227414183492ea655ec31a458780225b8a0fac1c703ea514498f9445263619a4a8686a5068248ec16b932f0596568413a829b2d125a541c483a92e761d442c381d5058e2c445818a5d1636139446b458796162d54535858716b91d4616294f729ce0b0c6098aa90b0f4e1460a446d886648ea0fac1c700c207d4a22931f0cea227467596fd067e4e0403c8041008a10ce1418dc32a460a6a0fac1c703ea36a4030840f1aea10bcba88ef70ce245a415881cb038602c4219932308d910ce19f843288db0f2c9958043008a0104009806f04fe37f4313812b0ada0524197858728be11b43e79695115111b6236969510860a6c3a8925b0bfe3b222c3c62904fe0b8430e851d0b0e5a54a1688430ea60bfc1d9976d098617fcb278b311622389c5914b318cfe4b3c5988d8b1629593e58e8aff276229acb278b5caedb5d542bd8ec88b0f18a428e83cb0f9e161c2be89b09bfb04ac6fe5763802600440c5816cad23136cb4855f9858e2c6a8b4d4451dee0ad22c3c8170b0e5d8a69bd1690bbd07d61218d61113a04d4b7e856d038e5d4498f867510d207ec1e58da900c20fc40fa814327020a0c69b95dcaaf71d1c3ce4d3784b2001213bc15504ed07d60eb808d01aa0cfc0a441c783ea071c9919272838f07d4a1b824300c201e402081c72e9a55ea0e3c07b1a6e19a4a86812b2b6e018403c80430082004c6d483f12bb21a54bb088372f3a5d2428e8149038e0a5269bc07b00c201e433494510082004414d829506ee34dc30f95f883eb018403c8043008200446d481f52bb23594b8688372b6e0a6c14a8377102e07140e98dfcab3720fcacd5763ae9214720fac06100f20104aa581f4adf72c4415e8ae283eb018403c8045008207d414a95431361) (ReplayFast.packedGroup 6 0x270c24e8a1b103e078c2fd895523ba05fc4ed80ab0972131c39386f9137202540cc819d01a20ae44e58351060112e63e984b91387127450d86f91372165c2ce8e2e8fa7127450d860b898613a42698a1d0c162842263c49d1436207c37c89b9147205fc4ed84c714261f4c77b809503c638b42fd8a1d12a2260c3e883891402283a3e9c4c7093a286c40f8a390f7e05fc012863107e60fd40f185fb12a2260c3e883890bae4e3c6b944c7804e1be44dc84b90d8228742e58a17093a286c40f8a3902fe276c1f981e30bf6253c4a8891913064f143e88a110712292c0e581c3098e067c2a69186898f127450d86f9137212e42e58a1702fe276c40f81e30bf6253c48c93c51422009c3608a1d0daa283c52581d112a6263c055809503322d9c03780711396534494f8a21065e22ac3c044b9893a286c40f817f13b60fbc1f88ef7012a02ac0f18b6700de59bc50740278972287424e80270986182c2634027893a286c2d984b9143a207c37c89b9147205fc4ed802713c6285c4e1894f12a224644c193c50fa628441c48a4b141e072c0e18d930975182e1f883f31411009e3df849d004e15cc2eb86f91372270c08c860a93871274ae08a1a8c17127450d85b3103e28e41f783f512a2260c9fe87cc804f127450d85b3103e1be44dc8a3907e60fd450b938f0b96284c30585fb261225441c489830f9a1c9c3958a2105360664013460b893a286c2d9881f1472076450785f512a224444c194c50fa6025437c89b902c20e24086819e8973127450d860b0b2e12e2305c49d14361be44dc89e3142e167425cc17f13b61b2437289ed03c613a46d5449d8df226e46d48a17093a174450984b9182a284422989c289731be44dc849d0ba228743608a130df226e41f783f307ea29340cc9482893b1be44dc849d2ebe28743608ef7012a130c37c89b91b52285c2d3817f13b60fcc8c484531422305450e89ed141e207467c8e771989127637c89b91b52285c2d381eb07e20fcc30593b9100a287425c86c122ee28448cb849d2311215e08e885694730fcc1fa87a7147128fe2db81df103e4ca4a0893028df31be450d81df103e16fc0b787bf004a0fbc00b83f307ea028c26f89b10bf6176c4a8938f10f23b0450246f9947e287460a8a1102de00941f7801707e6028c507809d13621be42298a170b8656145094c1587e20fcc36a84eb097128fe0bf86a713b5270e1f783f31386283a50fc5c50bd9270e1fc9140937b208c4de49bfa3ba25542fd49bd815a135436382c50d024c4a1d5c3ab069a4a1a0bfd32302fd221604a827c90af0fc41fa856a8fe30fcc1fa8a07271e28a21d8c1bf07bd07a60f483b1252917b61f983f510ad127e24f85bd0b6e28fa24fc9bf0b5e270a0bfc17f0dae287a0bfca3314220fcc1fa849f140a4e3c50b845302fe1be404e89b90746370a0bfca331422287c0bf8a1b093e28142f683f507e64e3c50b8453004a0fbc00b83f101464de42e8938d03a2284c4048571142a13e489f83f9141d1be61f98f4a8bdb3bdc01280172ebe028a24fc17f1436287c24f85ed14461be44dc883d077221744de46f9941e20f401283ef002e05bc04e80a32b0626d450945ed893e05fc50d8a331422287c012801707e61e9cbaf89b90146076c04e85bf071e3b047a6887708a6233437c9447142d127e0bf8a1b146628441f783f107e60fd42508a23093e076c4dc8da90ba2285c5098a0f08a60fe48998411148a2852250c02507de005c1f985d30b8a173c4dc80a3142e284c507809d08a60fe479c449f8b2e0efc5198a11099602b42f483f107e60fd43d3849f137202740aa838f286a3b0413a887710f6233449e885323ba4e5c08e80cd142e1be41588595101215c450a812313f6086c60a89ca893f165c1df8a331422132c05685e907e20fd46d48a1708a64e5c0ac8943128e221448f811d0942283c2b58411142905fe5198a11099618cc31183ef07e20fcc1fa81e31e0a165c0bf8a17271e28143f885ed1446207c3d385fb12a221e44c18d99093e393c5108ec11372172c50987530e561f3423b913a9d83027413e4e4f8fe228cc5088d99093e17cc2658a1f003e005c1f88e4f0d36283c27689cb00f201c47604e4f9b82287a6cccf050b2e28cc50884cb03c617b4511881f0bf6253c1fa83f302fe285c9c78a05015a17a4b5a94d91b3228542088a0e9b8320dc9774d998eaa577a455c3f107ea1d6c3ac89fb115628522f6c3f507e605fc50b938f140a0efc2f68f050b2e078c5198a110996287c05685e9079620c48ea87af1372205c2ca809d02aa06fc0e48d99144220945b391b500de03d40a34d99aeae1d944fd8a1502464a342fb47f19e0a165c0f18a331422132c0568d990fe2128c48c894f0bed36665198a1109963c142cb80ad03c6366478784950bf62d9c4a789191b82393a787ca330be60fbc1f980951e1d36664878915123225546cc84a282ff28cc2f983ef07e605fc787c4ed1d9105fe0f185f3146628442658a1f004a005c051817f09da1852782ca331422009400b83f31dee028c4f18a170b36114c8c0417f8b3628cc5088819100217ec9c6894f02fe281277bc3ef07e626c273bc3ef07e245dc21c915c9c5f278c50b4e2785aa0be26e1c27f0521287e50e8a3314221b1c26a80ad07de0fcc50f8a1b09e2078c4148dc31c4e))) (q (ReplayFast.packedGroup 6 0x29240df88010c12127a4ddc24b210d26e608a85528c6307c41f783f1201e454c8b68437234a0fbc8a9803f0c960fc48b6807f003e0094318801700f208dc1338265040a440c85a904b111a016433184fb23c60a74b368219051a0c1486b83730c1644aa4b8ce1d21d5174ea4185d3228211fc79e42bb80fe0fd488081411f6100b601684e90575182e1e794b7004d07c61f981f10c16400423b90129157099497247f1804a005c919460b83e2344c30583ef07e6174ca41460b804a0fbc00b83f50146182c3f884771499182e30583f3033221368c08477234d1fc61f983f522fe14ac7d145d388ee25c20f8c3ef210e0fbc1f99141004a005c0f8847108fe174a0f8c3ef22ad05fe19783ef1156444a03fc3ef07e605fc8a083f1226e2134311862b0fe2470c0f881ab08fe3cf403f86a3149e26e41f883ef0fe205fc75b884d049a53fa4dcc025002e274c20889cf1466028c4e0959d004d01fe0bf83ef07e645041f887f103e206ac23f8f3d004a005c11b807f222626e49f080a280ff05fc1f783f322820fc43f881ab08fe3cf475b913700ae0fd48a783e5051e53fc82e81f30062191403f8205111a211406f80db219a0ba47cd49b9804e0fc41f787f1238608dc1f9817f228206ac3558eb7226e0fd48a7884d07ca0f3c875826329fe40e40f980310c8a198c102888d12ba1c34388915905ce43320f8c3f107de1fc48e18f01109a188c31586a11efe13d427781f1146627b2437c66309f51fc61f7817f1d6e0fcc8a0884d004a005c06480c30ba7451c79e80a30ba628cc4ee96b10582567451745d3944a13b42298da9145105fe426886f0ba605fc01389dd13720b044e694d3145d174e43785d31376272c1c587f1140d272e4ed802507de005c1f989fa8fe321bc2e989db079a213401280170146370cb5845d38ba60f34437884d07e6559c9a18a29145a20b40f2859b2606253c49e87f1140e4e6cb5847f1a72e289451996b08ba7276c4e5823710de28c45008a050fe228a41c689e30b2e174a502c86f146228044ed89cb046e0f3442685a70ba60e3450396b107e60fd4519938d144a202422995df22fe400451384f91b5d174e1f783f307ea3f9488f91292256192c2e9819919de14ac7ca4a0193b621bc01283ef002e0fcc4dd839113f7447c05185d293b721bc4ed83b31375276e012801707e605bc4ed80a32ae1276e0b789cb046e21bc4268025002e0fd405180c31e123d643258cef0a564cfc17a8efc939721bc42682c31399270e7f2824d1d5926e616182b902fe27724b8c4911e9520ee1c483cf004e0f7641d83dc9157365c1e78026910f10e423b916290df0fcc43784391d960fc41f78477035521be1f883f322c611dc8b8485985aa0c9c19288091e8921367e88e9307de0fc4b218859046e421c01990950c96213242cc01f0c4618ac4e68fd112e209541289027216e41cc119834125a1215ea9682392c311f4e75b8ecb08ee3b8237cc64b0409182e1f983f508ea148c8bf45d3a38e3cca2d0d08708ee4272263c80910021e6a25dc82f2c1512e63318d6289430fbc1fa83a7a06e45647dc852b2345066e40487e2804f009c511819b14360e9c01280172686028a0cdc027144612842f68a17074e02540bf819b143a276c2cd8e2c89430e9c04a819b143a05fc4ed8597097238b450d43a7804e288c1d38a1b09763bdc2e984a08977009c51183a71436287c50b817f033627b41f983f509763c642ba8f1c89770e9c50d84b902fe066c4f68f208973009c5118a1f142e17940bf819b13da28744ed80ab0786165c2e985cf1372284c27081db02ae0344443886310ca215c924893d10f22854935817b1366048c13a8389140a3f9c4fd43a7833628740bf89db1dee165c716802714460fd41d38a1723aa12821d3c4b90ae605fc4ed819b143a165c97e894f249249ac13a85f3004e288c2ec8859074e281225cc02714461754250c09d1371066e0138a23033612e42cb84a11436078c30584bb1422292c0e581c303a2283c2fb895110f2168450b84c7142617544dc809d02ae37c41c4829a8b430fcc1fa9788898f009c5118a1b0b2e182c0f185f712a624bc1fc84c70a420fc41fa8a170bb21be40cf85a101ea202429c857109f2285237cc5d9004e0edc51145a1804e40f451144c78a42165c1f983f50e4e1f543ef853b0b2a03d46bf44bb8942286c30581e30972165c0cd8027144620c40bf89db0976285c9e295b9123228144a787b1074a17ec3f188250e86288225dc0271446182c0f1859702fe009431883f307ea4e3c8ea828d140a26e404e829707125a62250c4b9004e288c60a84a1142112e677b819b804e288c012801701460ee40cd8a130baa12763a787e88337009c51183b902de066c29084bb141d066e0cd8a2111560fcc0138a232ace285c2d083b9106205fc4ed85d30332286c41281e30c1617ec4a78919278a284436a87010cf2283c96294710e4e35320cdc027144605fc4ed83ef07ea5b543a181991b3653444e582b91f1d009e0bf89db07e60fd437c89b9093a286c40f80270fa6270c26387c70972066c43785cb1016284c39586c10bea288450e895529a20ecc8ee89cb239202ac0f182b901a1066e50084b9004e1f4c4e184c70f8e1c9c24e86f913721efc1f783f50bae28e40cd8556947347247994a018fa6) (q (ReplayFast.packedGroup 6 0x28ee41f861494730784b954a358bd630a2096c12d180528ce275957894630e847f341b183623802517c00100464b9a516c1df25ad28a60f18b66944f18a4b1c4a2587ee3aca511c8272bc9288641095c6943f206caae4a1d8ec257ba50dc69b2b9d285e413945a942b0af41ec4a1382aa5322508c83327a1283e9a0924b054d0f4647283d0940f20f4a8e4a05821a4912500c83d10b927ee0b085cb269d27b626f94610bf50f7e0b081e71b250f760e083de86b30d641ee49e3847a3a2a4eec2451f81276e095971493a716dc99e49cf8a3e155237cc1e110561be24c2c0ad130926ce2d289b293770e34b7c40239376008cb2c49bb876626ea4e6c7af0fc9272e26e89c18b6a4cf24ddc1fd05250db61b683109373045417e49b583fe07f41d092d2930b209cb9843b19012200c1ca83b10705198e331949e92bb19ac13292a492670d2c7104929810e4912486cd6112135bf49b248c18ec619da45ed6dd028d22ee02280789157028c92280412979224600087b50f725d4a444c4eb2d9121260ef85b509be02745b3483ba4e65c322c7c5950b1e1ebc2ef47f19e32420c24890a28e5f4dcc9d846f99c6e5caa361c5ad1c551aae41693d889431d7c25046338d9218ca331d1df1289197e15e80ae8c67082c1534631877a055c32f462b8ece0caa311c81f2605182e1ca94b68bdb1ec41d2903c8aeb1d6c19987808a1320243f244ff8f4e079460944fd909201ca25cc3b50601128627c9598893f3ae476284371dc9116e342833528e1116636a8700882f20cc4da44159c2a1c02209c1e325a90ff61ce82d505ed0fd616293f287e70d44b61439f873e510a1f8c38f12650fbe5f48950802f1c4400b43e583ce067c1e2c1c902910d8641582bf0ded0c9e27083c485a7545cb7c42bb813a38b210cc453248505e60ee815702f107c63d288210fa1073e9f8939e82ff073c40b407f8c96558a01cc6470e1e0b4446089871a91009e3b38326803f0c1416888bb23ce12e200bc0df06c20b4c45e926e8007446c21b912c800301fc1fa81f1057600040018017043208dc00f8437004e44047f08f2b0fe204041fe4027846e01fc1f883f504ce05040bf919f02023ed200fc07f07e20fd48b58ffb21e605040808f9c802f00041f9801708f2400200bc07f003e005cbb2800107ca00e403f801f002e1be444691e300f20d4400b81f1003e01fc03c800307de0fc4b46826520e640c40138d3e87fb3e441338fb487cb000c03f801f002e0fc4879827986a201e2012d5bb086a11048b740038002000c01282bb07ea3f448588219046e04047c387f108f23c7a10cc07f003e005c03c417f9ff610dc808402587e64272001c32f00060094000817f08ee44ba0bfc17f0575009615d8025002e0fcc88f8cf107de0fcc2e9417f804a0fbc00b83f319e2174a013c01f002e0af403c802704d635940f693b31efd01662f385e50a11002e0be81db1419000e1c4860a800301641fa83ef229e000427e82191fde07cc1f9914103e201fc1f283f122ae04dc0a086450d5615ac875817f12ba223441d400184320fbc7f7805903e60fd48a783f322820fc489b81f100fe0f948ab86450d56000c13c8001026e15ac0bf800b111224a448685090822116a005c70d0e22002a13cc3ef03e23fbc8ab864504320f941f883f322820fd48a7807f2472223409b856b02fe0ffc1fe870d00174334176915880071aac322800b000613fc91c83ff111a104c484845a84330fbc8ab805909420fbc7f79683057614841f991410c66188c01280170c8a1aac91c889124b208643a987bf08e21b0c2e991470dca4a24051421983e20fbc1f9914107ea453c7f780592d0612841f28a4f02fe0ffc38890cd05ce0bac648849f222505fe1f783f1226e01fc20984150cc6196c51a903922aa28cc455405987de3fbc2f683f507de453c0bf80df0e223fbc0f983f322820fc489b81f107ca0164b419239111a248c13c8505082a105c22c895c80b30fbc318915907ea453c0bf871105963fbc0f983f322820fc489b807f0c460f94315857521d601644c291550cb6094c1018219111901667f790391e5a54ec02c463187ea0fbc8a7817f05963fbc1f9914107e244dc0f8807f0c460f9431586490c623e6c2ba90eb0e5e080c1298f2d130a4552397c3f507de453c38882cb00fe188c315888d112622e44b982d11a8e0c148aa8985207115d60a0807e82ff0fbc1f281f107e244dc1f9914107ea453c7f790cd0aea45643188f9b07ea0fbc8a7870d0c920ba417290eb02fe1cbc4c38897107726ec101417f87de1dd43bd915502fe3dfa318c70d0c9207cc01d849b01b6223444b89230a0a141c20a84171116116622c88448aeb0fbc7f782ed2d063e6c2ba83ef07ea453c06d950a8aeb0fbc2f6417f82fe421a24fc83b210d0ffe0f986450d56525c91c42bb8c620aec1f783f300fb01f48a043fd83e60fd41f7914f07e645041f2871104332574355915680b301643318219060a0bb486642bb802e07c400f807f00f208dc31883ef07e20fd424f92a70a4614bc29883fd07fe45ac8d18fb10576081421b888d233e478c132904700b2198c10c830505da435224fc63107e60fd424f847522fd127e31883f3093e12348c2449f8c6215d424f83f507de26e22f6c64522ad127e1f983f5147617b4a2389e30b1a) (ReplayFast.packedGroup 6 0x20ea49dc2bd15d124c69b287a10cce1a8a00ec01b003a00643478f4a85f7045417d491d8f66164a463c2b905862e3a448c6a32e9a48641e3828c91030f1c44888168d9b16dc2ce8ab482cf059c0b180288d9713442728b348acf159ca0c467d808e04dc09e92a52626028c0c0925686c7150cbd84311a27a56a4851846f211907e627286aa81bb1d64413891d11024e2419981230d9a1b2c49d8931118e239c4c583112d0252243c2870f01ba0d8c33e81f8a6530f2409481d693b30d7441c81ef0ece04a43d089d90f3d4c9641281e300e2581a081c3cb0256079c08191f3028a01dc77b531d820a0444517531b8ed2523a3dbc45d0f6e5e2c26050c5867e4f4a1d8c2d5072a0ec2145c28b02ce4efa775d0c5049a093c775531380464a940238da901454c2641993988afb15842be857f261122f6a0d88bca613205c77a8f4e910317a41e0812311024e22981c5bd250d4bfea9c83372a794bd60f792f382560522973c06700c6075a972c44504aa36ba96fc53f2de5146e964952f0a354b5e32392f2a5ab02340eb47fd8f4e0e3c3fe52d386a61e721fac0ad0d8e0fd2862cfd7218a095474d4e3586ba052a38ac33d1c691c4e3a992d30e261c5437d86fd102d4b4eb778752a59f152498a45eb8c8a080a1c3c5eb070d3bd62f58ef49e6f17ac79b4f2d8bd63cb28e3c5eb238d10ce2f58432800317ac00051a18bd646823e7c5eb0f9d4b2e2f59572a58b17acb2352a78bd65c22081c5eb02054a962f5964aa54717acba452a18bd65d128dec5eb23794a562f5932aa51b17acbab52258bd6489290cc5eb24311c762f5871c924f17ac49340ef8bd603ba6c9c5eb1b254a062f593e2a4af17ac940520d8bd64a8a8e9c5eb23a51fae2f587ea8f2b17ac3ca4d4d8bd63532811c5eb241921c62f588709ddf17ac81140e18bd6038240bc5eb102d075e2f581d69d2f0cbc77792571d2d4a1e40d95c4a50705543d381b6a4df079c77c8148a4d717acba494a4a4bf3acc3cd525b8bd63bd42174e038c521c6c196968726c536b602f826526c1348e31486210d4117c644791ed1a4517ae6d685eb0be2549c7014dc7806208f46e348af8c8e22ba92cc01108cd36f63868dbc9a6b098c69a42d1860a0b42925c66b0d41490e2ce8a669f7b19247de52378042147a919c67f0d0629b254aca9515792fee19b8bfaa45325548ee913e9a7f006403c490f901e534244fc3c70bd620cc3d88f2c8af3055c2298495121e246449e84a30fee15e22afc75f27520f742af8711113e34fa907c5b31c5547be05686cf057a0a9271fc25304a238fa8f3d69b1ae61c128edc8310e09476640788050dba1b648ebd17b0f3547560ab85e5015a483c10c4a95952a2a72312c2f10c4947266cc8f1c87bb1d7cacc43b186760ec4b1e832910020f728e3c08d028654928ddc1152f4546262d9933aa2f71d1c39b8634a2ef20c454f8704a2e30af41618aeca2d302cc05b8106a2cf124c846516389be16cc99e51518eca1e6a8a5c4f5097d450e0f3934f021e0f1289fc1e301a144e6037814aa26b02ac7ac4f958b563e52760c1db0b7e3b0215dc5b5057544ce285856a9237246c10c512f99e2051a77ac0691de944ae414934aa253027491a511f82d61eec1ce9604906b05ac3dd94b10a360e0a3f2c8350e9e0eb43f250d79dee0682864c46b0d6a1f9a841c1e72566067a823c0b7005140de19f9338a00b0edc0b085cd185d40060f193309fe3079c08681469fcf0cccb4043a187420a1c6838634870f0e1c0eb82ab25e90f7e2e583de9fcb028404f8cee9f2f55a494b4f9582ae4c3449f95509eff50dc25e97509eb313a40f192de841f1924129820f1a8d141e06d85069e9b3b848ab844323253d2e34a88910f6605b27a4c7af0fc53d1640e86c128b1188e3d2859d12c6253c31145418a824a62006c1f300193d0e2e186090382517a3a8c5b30ea13cee99295589e730ee40d34f378cd607ec326878f241a5d1435b86349e5b19b4b854001800250ba399c0010e6522a600088a89e3b0004a244a9980022a62673c00119cd035600080d499830004660473580021cd2259c00109653c3e00097cc8f6700043d9476980021da25dec00117790596000816497ff00045ff4f0580025bfa77bc00127ed3bc600096ca9d8b0004b664eb380025d0208bc001022d040e00081029cef00049c94e4f80025d4a4fac00113e92f1e0008bc69a0b00046824d918002364239cc0010e712a7e0008a9e9c6f0004b314e35800259c2717c0012c3d38b600096409c3b000471a4e018002501a6f8c00127f5370e00094909b5300049d641078002041a493c001124d366600092829b270004a0e4d7f80024a826b9c0012595358e00091ee8fd700043f54d4d8002497a6a4c001245133e600091d899e300048eb4cef8002476a014c001005118d60008634998b19fca6046f18de21fec3be436d91c2237446288cd06d9318638f857d0a3d30a601d950a8d170364387868a804f07fc0fd8341004d30560e8810d029105fe0e6817e944f18845134a1583c2285237cc2c70df126ee41089ba8433169c10c43618d920d8222dc75b08b5304e1c88f4294a3130c5284611904618423bbc7af0eed1fe60f287f898070b1cb9c4be9815a4c725b3c4172e85293e1629704949701bc7784a49905a31823e4c6d70f91)))) (q (q (ReplayFast.packedGroup 6 0xae41618b88af4301040518d3f802234fab86c7192e19131658c8ae11606131458950a9891a42a2bcfc24d1da127c65c789f1172d4c3e987881f18e556bead78edeaf3b20dc37d801d102d131626295b8a6675e7479293331e355e76bce9085092242b2bcec48b090a42327efc24b1d253a86750824d1fbd5e6e00c8230af2b0a541b9829aaf2708a490257919dba42d412d91a4a30f461c8d7519d8b2a150448e4e77ac0639da107d19d234a46a4807870d041d5e3e2ca853d12395e360619072af171944a725789996a2b542dc8abe95f72d0457d8b14af0f0ed49ec50f988ee43e2bc1c0ed03ad475e347883723ad5e069008294aeff4fc414a577d906e1e6abbbc39d2a85475e54c91d6aee7297c597839116212a26555833515115ade00294e4961f2c3cb5b577196062bd41998b0cacff52e43cf4b0facfe0e441c58b0ead6f29bcb5b8a5c996b16ec2df8cb4aedf0b6c1bf576da81605f2693cd271e113d263f48f490bb14ebe00393aeaecb55b400c9644aec7025440a92f7000d5816b029542aeaf4cec54a83912ea70e2c60f55cf9ae6573aba7c0231d8a1e4c81e574996222e241068bdc9d9f124423c8eceae8b02341465061876641822a9c55301de378ab0cd6190ab15d0e23b847f22a64bdc7ad5499906e5262ba0c6b70f2b01ec3ca5499a9321c021f7c81f07de17eab9ccef1102d5cae3d98d73102d5906b20952e8bdf17bc40b571b9d8a1e52454c83711515c5e41887e693c73f2c4f19020ae1b1c5c0794467811e119aa38d47105c15c2e9738230adeb5bd483957099dba403c12690b4944b289475b565190ae5942b82c25b049e39aab7fceaf1fa2344c84356f59d4609347f050ef849e344c87754dd87225372b77c1dd07b15b9603d9022adab202c3f34f31a24a3cc42489110930320244c056cd822204140144f2f8906122c79754998da21b4ca4c56cb8e3235ca7f4c43d1fd15ad6a7e9238ad63094411d8e7cad43082c117920d88364832b4ccf2d2a750ffe1f583fead0f2cbc59485b714bd576e2cd85b514cd10ee2d9843aab770b54aed45ad8b6a16b453152c59d2e3a2289bd2a10ea510ee2df8a68804b56ec012913708764552817d2c52e9e18d27eec76d0ced3efe8178fdd047e43ba129c24704a63efa75ac6d71d6959c60a78e8c8e67008c39987e2acdf29b452c833314b959b630e86290ea55716ae289f499df33bc67c960aacc72c8c19b8c78acb333c401480e10291593e588946716511e6641b88a929721c043cc86d122f5592e32891e4ac8f1d24bd85641aea248726c0c22f1b0208b2b1cc1152db92c065808b2106662d7ab0fc1350ee25c5ab0ccc610aad582e3338772ac0f56b47ff90729e2f3c8c78a84371e2d58166c392b6abff42dc22090868e431c8417c4de181b237829f3c1d127cd57bebb58d30abcb071c90e895cabc313d4a355599a566485cacc52c3904a4b0ca4e55df8812052aae7c6bb0c69074e0e281d30289571eacc8268ab8b011c0a555c180f6205a325c8230f09191e323864b2b62407aad3c0870981566633591bc9c5f0444717558586662d927a3d2a12546155a5b5ce3b16d63d1aac1c475230955e63b284baaaef203c402879a8f6b1ed43dc8cc09ba33fbc6e88529201955ce334974ea8e30f1c40b887190e251c24c0c6bb0ed122964c088a4aacf01ec92d55639012558aab0d5612355558e35d876aaabb20c438055598ec608d2aa0d23b1ac154f69519292aa773bd421855398eb65f2a3eec7d90fb947f60e1931d23f90e1e16a8386aa5b0d048bd8798aa4b0f2c15891ff00c6520aa91c06304654ee600c93b8aa2f041c0a3550b8c524a4aa6bcb11165e5c6c59454cb962253745945499a2f65262a52cee122ae11148d554978dae008c1e588371d66205aa48c3332b15520e90682328af316a42bc547386a2501aa38c7b50c694ee600793b88bdf17bc3b68634a8c306d4424545b83c640043fa8d5ca8b35a8471d5449a546511e07792928fbb1f7440b54438a6a14cc8a9542f9e5a10ba3b5c76f0ed618d2a0ec6b5102d506608c96dc8f2345ec17e478b8f161e4440b5119a0223fbc21b8ffaa21b39ac80884451fdd3aa688c910d1d5210d4753510d887a110c88654119de21f9a9fec80f100a4ff2a03c1c303a24c740a253fd8db6475a2b3c0690acd41860f3819e902b201c40a87009d0b3a14830844520b94fee03d81d6a2632284a6850e1a26243829fbd2011d913aae7558f30a7e74f6440494e2a7e348042e94eab818e030c75553e38046072c0e18117033d4f8601188311a0a1c029ecc74327a320bc3f153bf84663bdc67c81d6a773006c78253b38396070c0d14e6faaee39bc73184471fe539be22084431cdd4ec60ca818903ad4ebe950871d05fd4eb626f8c3ea737079c8f9539987960ab43359398a2334464755843922214e6634e8d4d9d663532130c26126c54e4e0a1813b25494e360a1813b03ad4d7619e9520a69f2284383534ba41a08d29a0cef703ad4cfe0728028a663072c0e880f2913333c444c4dc99b92532a2c6c7b30b194cbe401880f0e094cae09280f2a627540c17e462b8c560cac333869ca27b0a541ba829aa12719249e64f4b857a30ea5f7cc3f06662fba59ac6b91a212ba63b295e087d30fa41f690928e6b1cd492f408b811e022c912498b9aca) (q (ReplayFast.packedGroup 6 0x205c4a887a310f20fc4c1d8b0f161a4004583583b821a0444c1d577193ba052c086811101ea48f4a9781d92cde3eec58085b716da254443c83f12ee260ee1ce983098c760dc0a5810d0222381499793651ffe3c046318f4cb0730a1c31a5837b06a052c08a8105261648147028ced21d641cc7519109000a449c294982d22021bf4a9e812b2ae61a8ac1ac14b3067043408882f53063133414d4ce585f23394180582f85d60a4ab65c695004622a441b8db3265e1c1494896132d961e6ac0fc8370046131c3cd928d1532607c117524180f620dc01192a12482393ac16c0c921f9490603d8789269a4902c15c28f10b23422648d0eb220e3f7c64847eb82121faa2d0c5a1217160a61748df4b04f2c7c15e8af0b04b021c14486ba99233f84af38daf08ee123487b9103249a35042bd8c90b03b1b5c089981cb047092c12b8e68b04301ac73b581f8506282ac0ecd0500423802af7c6d719cd318e63195192bde028ac0dcc3f30330cdc64b57858c9e5e12b4bca7f17020e2c5c954fd86460bda826c4df209943d6a7e8204a1d343d4878969721d149ae2ab95e52b4649aac0bc6b70f79511e906970a8acb1594a234e7daea239f2817cd6110b140866e3902089b304ac2f7902f101e136479458158ace1302c09c05509f5603e0fe93d922f55cae41b980ea603008c41b814b025648f43b28d8d22a2071438b972b2601604640487612b9d52d68138fd1217641cc749805529694c2e0e1930ab01f4be43b382ed0f356036334953aadeb4e145b656b19cba344c7464fdfadea3f7cb7a82572d61602e2488eb6ac4712fcafdc0b726c141c67e78e9104a241c295ec7652bf53f0e90c863493bb2774b114f038c9e4af2195c76b065539f6a97842b1e0619c41954247848e3f0c73e58058dc26012c04c4df1651601e3b28430acd359a4c038edf08823adac03c44708864552123c247048a3b7a735ce6b087e3feac02c0b9056d4f569ea8634b007155c2ac85611a6d282e3358a0ab003584c948469f8c9a1a7a9ecc6b30d6e408a25dd3d9101212ea7acc0e905c116762ce94a31eb2253c0da893d26195ac674982511fa12776b5889dcafff4b9c9b057fd8cfe42dabfdd21f113a15a42b586732a6d3f7e7ef8e6a93bb277473557f99ada486abf9c4931dc15e0e2748b56ab1f55541ec8cd5ac5e33522c4c5890aa945762429116a1ab036406d90d4984b310c3408c40952f309454b8c59071e302a7a9cb2f16220e345824be7965e0e4452f4a5197ce2c741068b9489133d4c5288488984b2a5c1c8838b18493cfe1ce958e891312248ae848b1e7d4c968068f730a5a40520cbc1c92649062e0cb818b03ad15fe2ac857f0aad5cfe0b2859481c301ec07041938e9215620c3c193030e075aab1c80f2ac55c4e85c90870906429a074c0e92f0550763698676a7d30ed43a78300999b20e4666522bae265fca406d22b0c5e20326d2c5570ab245842bd8da48aff15fc28f5167a69a11aa790d2552e7d3c567908f1522ce4222790cf21091a123c7924f21a17e124479047f1a7d21fc297dd2fb0ab14d36358941ca1374a34a41478b8d6e1acc3c5502fa69a40ba78dd0b9213a11fc78f4f19a14e42e42458f1e88e73c6c78c84731e493c6624584711e313c6e78d909b08fe42b2239c47321455fde95b85d2afeb16d455e57138d0a5c4c63757f3ae262c729dac7f7276954d6253953528655fc641c8796a8ff177ca3f85daafdf070c26057e79fea5f4a9f4d7e727d23c92bf3c4772fcd5fb62c3946aafd74a4c1d357e98bba35ec2ab57e788fe3c52bf2d0871e3e124485c4d0b86f2342c17057e391ae2c0ab01c2832c055f863b38d04a6c71dbc9b157df81220a5abeed57b0f3a1d2420557db8c4e187c35057d9a2f655daaffd5ff214d5f5e8aa8fb50a6a46b2beac15f2e89367e6cf9542afa7100cbe195429b3f5f0c6cf51a38a46468abe6d6a90d562a72562c391180d2a5e54b8ac5071a2a82ae9d1a522a610dc8b65233a4662b5c3428a6aa6d75f349b5425984b2574abe8ca6d16ae2d7c46b8b0caf9b0b1415c8bd0a6d74dac5ad57cb9c3a12fabe2cd9905695f060898e00ae271a0c33f8b1eac0708a431a55e58ab2155c2e1851ea933008ca4c54d5ad2600d478453258382067a6a7c0311a9d220641b88808c6307743184bff80462ffa7a2c2652bc9380e27293248e471c8c7014f1d8b4e3d122bac8270ae933164118cc499cf535478e49218c3e339a267c4cf1241370e2df8dc2944f18bc5134df1804637c26b1c0231ac51ede36c87b6851702c414550c58252431295fc825257d4cde26a9336a8ab15ec29e861f08d60084310851ca883008c31a520d84164832820c5e728810b4e0ed82d28c63179431848698a5a41022d2c5a510d1372e1e08dca90b70e3c42d5435858a5c4a8fcc38f28a9370e1c79434849309248fc4d05ac06370a65ac0231a092afea3c8cb5157d5efe05d81d6a1ff318c8ab8f5f090a464a87ad0ff090643d287fd0fb08de43fabddc11924895ee60f3904911313e6e04f80288a67454c8ac85331f355edea8182872bb9573e01195ce97f72fec5f0833518ad471e04491c6af67455c8a3848722a55eb64ae97aba40a5ea698e93e6a24f4c648935177804645da331c4e50cc5449ebd48b149f27449c88885351f255ea615e8ae6af4f) (ReplayFast.packedGroup 6 0x2f9e7088be6832306440c281d6a57b30b4635838b15a513ee32e84faa53f138464e4a478b7616e453745258a4a291a8d1d753188914968d1852f0a49468e8d191588e3f35b44eb838106fe1c7cab4526b8d021bca92dcb3d162a2cfc26e86aaa4870274067524190021822408c809101e20442f75125b00a227465245258a4a453a88ec09d15a5444616a95bb10120e02887cda9253d062e0c585de915b22b475e84931c6538167029082a217439c38150fb872a376287cca63167a2d0c9e58b06a1e30af452b50ed96522c1459788d714bd2fbe5f78c9697f7120c238910e95132a24b374afb97f62bea873c45909d92fae63c833317d5425e55b84d3155d2a3e04e8a5c95132a2419b8331151d41ee54583331575314e0f7883d0c112fde6298bf7066632ca834c825289a4026412877c99db4a04c1c8cec9d8f5464a754e199d8e38627f4d0891d2a10e484b4f5383de485a789cd490fc53aae77a81d724b602cc0144e319d56031c0648e30996b20c465a87049d173c4c83d80c51d1538661d98e1880db33c40364ec7821a3812744c76b26c939969c38b1695f32c445968af9165e297ca9c8b249c5f0f1ca9e938e9c3304348414e058142027c6e8ccf1253d34ee04492d499db4a049ea4435886a3fa47314435886a110c7324c91886254ec00c816c8c2710ac21686270c25318e01194108e6b3a8c39a90ea8d1b1d3c3464c278ec6601a5f3c4ab03ad2bf659086ab16b12ba61bd9816939f1d8cc0849b7a69a486a49dd111223a11dc8924927886a3b1a390c72119c924862488eb8923b0204ad348919caa14d477148159d6e030c79e47d981225f9a01cc26900711cd621c90f28bef16cc1f74541af66120424191a688c7477c2fb411b88c6046c24690f888c743c4885847521f5092658a8db71679091e2db9242807300e4123820b083652e4b6b917d0a823814985814b22fa00e4a5c8d4b0e06130cb6b824704924bbc990883105021cd42318d6123863ffc088981c8493052c8be94372386199c83990b71d263ffcb06825d022a092239ace89220a3a8c875844529960e249e18f528a8320f40f78a35288d118e105841b00465fec9fa939b00d62274bae810727024e2c4eb42499622297c5928b2925b62f9c80496ae848f00e4a5c96d7102a352c8be814b261638149b29205049258347ff81152e1e091c8e1966f081e609c1688463107a07bc9aa969888c7449c38184c315fa4afc2d8894f12324e4436a870110620fe42ef915285a30af41998adc849300e43729073220a579c7519107206243ac31c844504920a7470c8667051e365a0e2c5570ac6600a08dd0ed08f6439a049d2a50145012e0118d49180900e602585410d1e1a5401c883d0126082c20d96cb0df6607c3c48f372542282c14982eb184e584c0e882d08127150401c9759023600e42a0868f004645f40a5930b19da07bcb64814d0df6049c63194af098e2a64011810d1c5e30142ee8289304a118c049411b807215043478695107a008c39a862f2f5e4af42f081c50c1206fc0e081c300da1d240c9855101ce046c014851f08c624720e2c039107a150434a868f00461cd449092bd0da21c14bd7862f0c02170c0e294e9022a49aa0e2c7490a81012e01c8541262a4bdc34a91e5052a012c009868f107a008c39a862f0da25ebc35c86b7251a1f644488609037e0714bc793d9139d22462878c0e8fb31d945748543295d199ebd396fa8a8300e42a0864f107a008cba691c50d464b446b98667080a482c8f28dd100220a5414d83771121160649d8b168a8300e42a083cb22fa4c2c0f781d71a7648122a0cc9100720f8c41e80232e9a47149aa917d02964c2c67681ef140e18240a69329301a5ffc37d81272c16205c08a8e2f1ffe06ac2a089dd29fe37d42f5839d05ea1f6444687bd23c61604b2185d3224e249c1fc89b720ba59cc81c4c91800a00e4bb884eb0d4619a475190eb21e610e46484dd1907a48843e782b504fe070c30493350b861ef2294cb2714be2c4459796fb1825145e951851685934a84bda403982964c2c67680390cd60b24b9596cb045e1bec990980f303d0eee35c82948593052c08881152e22052c0828111007219ac675814d03ce076407a8e05261614a431b861f0c42193400282c90d9608c400c80a31a210b26372889d045e3ffc14e9321259a53fc780827519ca130c1da828f07763f7cb2197d12cde3eec58082c9066616dc8fc8af48d971b5cbe04529a5a200e2168c0232c064c8201cc14b0d961a54204814b022a008c36588a90d2a4c048be8e0526164814b95852923ae043431781052526277436888370eea03d46768c63098e5e1c88091a1161e490401c91272b863744ad88203111a0fe445c9039219a0b448a74039a04e42ec834908721620c1401c5241adf652d2880c28713c9318e17a980f052514a601186cb11521a54980930b240a38140a5810523ae045431786d1252643ac83991072202449c920852922111b2e0a58111022a5c440a581152616481470289dd18c6203c37d86d526ca5dc47ff95cb0d96449c1fc9146aee341ccc168ea298c760d40a5810d022a318c41883b51e91318e0a5930b240a60acc1b89dd1c0a33b463186fd2ee260eac15d74d25920ba4149982b053560ee8e2810d022a03d4b378fbb1602582c0ed85b716da))) (q (q (ReplayFast.packedGroup 6 0x6016c028666a283004c00d8078a0bb456482e91412d4640e205dc05b01754e7604e939cb03f0af45d44f4b9e8e57925cfcf4b173d60161fc9126afc72c1452f8dc3165d41b684f8abc9f8f0af45dd839114f13a1e8368e8704aa3f1a6f0c3c1077a2f72324c6491bc10c7e18f822eae0b076c04e81769ccb399457b56e9963a36dc5aa542194ba5f8c5904fbb8f4e3eea0faceb104aa07d29a5c817063e4d2a84fc5bf0b4e2ad262ecc5d23c911c6238909ea6935f5ca1086eb26910a2e1458028adbf42d478f849321712ba638e8ae9102d1dce97d84028e371584338871b0ee559c66d48148ac4b1874b125665900a202c3f1543b824a50eaa05d40b02ed4d8e19293632701571e2018292aae30bd414d519da33a17727f6c7b110661f8a796cf2d086139d673a8fec9d6355c47585569b03e29b2079d6f301e54b0666c95688c974b04325458b880619ba0bfc4c1011e162c0bf4ea5adbe3a94b744cbbab8e09ca5fecc5917fa0ccc65d4bed98722fb41998c829fef327c622833317e9191e3238ff6ac4b082c20d9217256646f22c5c58b08d54a2e94582e0abff2adca338a9cabdb03a41bc91a08ae320442b85583aa1256c2a10d5ed22a9201e4039420a2bf59a4a758f00a2b7590ca75970ea07708ac31a4f67891a560a7b1d5ff038e009211dc23b2075119e2c18466856f358415b98052cc93d068ad8f411ece12347b1515ba2b6457c24791b0a2b7124c248915aa2bb33c48ae55afa06e05240928c0ea2bb041c0a44f57ac4a5c14ad74f358cfe3d5a612d22b18493cbe59586c1165d33e62d585b716990cb61438292863b008c67c831d06591206240908c9da73cbc7694e418906390273cd671029e398c11c8e789da7457479a4cd999b23b4a758cebd1d6211fc7194fd7a11e36bc7eb582b84365112c11ceaf29692b562d98ad4a46f48dc23542b1a642548c15857e1822a04342ef57c59d9a22c4395929caf3b01ec9505071a0e23a86c118ea0a8c3518468052a385722e5a8bcc2bd2451416e03d92a299a3206c3e64c679f5245e48a3852b23192b562cd8c66887710ec82d8a6e95a301ec89b4acf99a22b4456a85a7159d584e8e89612a9570784a5580caaf1f5ea49904139827e011c09c810d0125205640a9086a8a73ab4896825b20f9335ea298adb0b6a335a864cedd01863d6a82dc5b516b13fe641d90a690bf416c180400990be002403941d39b5a074a013c02721911436408850c886b10d47fc50cdaa324332668c5b519a1342e0468d0aaeaf0d04bf0574380465f12b9ac1ef2e694406031978e9fbb1b747ee4d198f7244021cdc39b1a3122a631688a8a67f165c4d841ff83fe4cfaaccc5970911157e091855e805b20a4016552d879a5d5a1c3c3c9070d4efe0fd93bea73311ecba1519d8f6646729b8c1fb273147560ed93709e77139c79d46238bca188a4c0c80f130107360e6979c83a7074cacc50c98ece54b2389c64d0e2541060ed91d4936b021c86443a1936a0e827ddc3c120811cce417873297cb2f947dd581f96a2167c5ab536ba8024daa28fc1a302b6058428f49cd906617144e6581d868a485ac0bca2f302336648ff58078226089c4078e76999f412405088989023200c4084b3195a616a46674abf948e2afa561c5b516612a365468ac306662a826c8c1290ed63642c01c129257533462df8cd0af7f102420285d1034d2a96bdf8aa51559429689488e49b2b365485256bf858e5afabffc05f11755f9e01080f30a2211aabe8c1ef01d119be44e8ca50cdd5efe2d485bf18cd5eceb4890a6954b169c55251bf89b646fabd3c1ef297953de0ea94f716b95e3e155822caee345a425f56bbad763b8ab57c21d2d5d5d4e10e8e00ae57132485351139c0208d20c7c07b2431000e00191128307063c0c1925693bf277c260571180f603ba005c09d00155c0e82384beadf70a04157530180c23d3a0e2c1c50bbd45e6980900688eb463c8a3847522f115f603d857cadd332043408c82adc301ec79650cf86a24e1a866c02319ea12ca74fce9f219a10e486756cb9ac65482aa2c2632495358e98f8d62aa135c0c05a80b9085942f6b7090bc9ac7358cba8861d2a8940ae29f95089d373f5c815823d1d3551363b493f4a76f070c304501d87163082745c35b06ae1a92668c5a919a138c67188e8a9dd7513415a49c3938641f2036c06d005139ce9db95429a2b3bac80e8d151ce536ae3fb8daa855f28bc15756af855a3802b39c1df0bf946fe27091beacdf358ca1b5613a4020a42914c09d14ad17d691485f4ac1b0aec57855c3813a29b2a8bc1ef2a2d513698e936699b3096c1278e6298e733641638c72a70f4e1ca2655b1a63e100c65255a798720b1c6404e43806600f47214d4d83fa087c1568d4caad33f3484582551d1953a604f80a1005152d68438daf1fa1504604f80a128211fae105841b0fd54d769ae9436a89b2c441638b2aa823079c6d4912ea7ab358490f9520863b4b9c18e97bea70f0b141618c409ac74c7cba88d632dd20aba8d1c21b04d942ae0e581c3033d0d1e13683472379212e4258fcf215609547484ac5945e47fa54aca9523462b141af838f15294cd66208c9d07222ae2337d437045a19bc03184c0a08f02cc82353019b5e451a96dce1d1fb94b5607491a08a13200c2844e7f913a39fa7eec4251fb9) (ReplayFast.packedGroup 6 0x5f4c2ed98548fff5a743338a1b1c2a012c382883d187e49ec8ed8c4510362e2405580232d120254514806f06a23862025c667143649ecb4e8e151712008c26187ff188a20c4b4a83b50f5637d43808c630cf21a5c34880070b2e491c0258635153a5d8c393874f226e0cb461c8755180e4b1c61f84eb1c2630dcadc8c3c8fff130c50d927b17120f0c333969d103634bc61f876909d630f461b85e50f4a169c36793c52b72247c603985d0ffe2f743ac833d2b422e7a697ca1b24f6206c2618667171202ac0118d2f07660d44716810d1c320f942cb806f23cf02545144d2f953a5a742619375270a301c1ce85b7143649ec40d86671c2a2e24055802305360a4c04a8a2900de479c6978c38a3cf1efc2908351073a0f1c13996db0dfa1a5c3898ced1c4e0be40df81cb2bd934be69791e7187d34be5c4969d107a34bc3b4885d186e30f448d8a9ca3cf199c5c480ab24f6078c6e7895523ba583c03780cd012a5a2414d8a9d073a21569c28c068ed35a7441e876907120ecc1ce890f153a301c2df8ec10f4e21f44d38a1b24f64a1c4f58c388ed3243cb4e866711a61da40ed91e715391da641e8023053602543b48c070726498454e47699c2a20f442a816b223e505468c84150d2e1da4b0551e7821a1fca487d69d107a199c01182bd143638547098ba9036e2de43dd816b073a346494091e709d607bcb099359121d384e1da8a109437199c469969c93d707bcb04490f86a20f1c3dd816b223e0e7481a8cbb2f86211cbca48d3921e286a1e4c10d05930cf46aa82f707fa384c30f89eb2d1106de333969d071a1e9c93d882703c20af40118351036e2d943ad83332d022394469887d05963b0453b810d07660bda0dbc35103de1e9c3df83c902520b2453b85bf013a05546e181b704ea1cac14a8b9d254a35fa164c3c91c2a21741f982c90829618e381969b0d2218d2c30c0071062442ac2fc6d509d961761e0881b0eb61ffa4ccc0ad02ae114cb828877123224f425187f71331616e08788989e0f208c40e8c9e84e33c1c1385859806200ec7285857b0ae20944138c3eb0af325c4168c42b0ab137c90584749fe730fc2748c40847708ec7f953dda7ba139454a57eb8a425faa13cc04104f1614eb6683009f5f0bf423695028a3b0cfc17e40efaa1e15ec3178a870a3a3ebc07757f5810e008c02090cd19e24ec28b5c05f00f13b668b58ed9087e467a20ac83d0829106e20d85bf0b662ada20dd7f51931019e105841b2a32018c03393b0b03f09ac9068bbeaa470e34c0f432983a20ca4a9142b3a6420accb6d8234b0a304c41924fc38db63f0ac27d51926c119f603d867caac7558c9c0554d810e54d2744d54d0519088e1118e88a823008ca08584d87664122c25c1e7021a0d540a481e700460e8ca3b9049014233c29ffc59b0b4e2d62129c2531f7d3d660b2851c9e6308cc3148f588ed7341c3b54ed39da63cc218fc8091006483418f53f3a7fe268247ec827066e0b0c47e4a37946e4fcac24c355097520be4178743153e30147628700b08f025413a8298b08b49e4450909ab087070c0e8983ab0834d9c25f4c7f89be31fa2a8c55108121552b6dc69104e54b5e29a92d68203094408053958d4a4b4401c52a184ca4a2602f894c8be318fc12a861b087e17c28acc63f04aa10fc02b94b2a07b5ea415a4ee39dc6456422291aca0474b9cba3474b858e1d2c51c4fc38f5a4e52403cfc31a5619443a788069fcb3664ab64fc387720a6c1dc96db27413ce61dc80071e275994aae4bad994a346c27841d785560a4a003c3b9000e1fa4b6d81d726860a4c7239289262a46fcb524a37804620bc34986991e25001e3a180072d2926d603d8816800f075cb338c5b0c9a008c04a92f7136a06640038816936b4d0c0eb91bf09ea4bdc2cf419b9006066a40bc7db0faa4a847e1480781421032065c1e10195075e9a181d709da0ee465a41d787720a6c40389b50baa4c5436a88310772008c04a80a1013e065400381d7207a486440b90230c9a4a8467782150d45075e40389b50baa4c5404a8007032a062404f86d50772008c3d887ad153628dc0eb84c11fca60324dac6d510622eb41dc80230fd21f9c79c864d1a9226d433493b30981201e41883b900466114c21854f100e1f9c6318ec5053602840c68181252a6102c22c3b90fd2066414d5843833234aac20c64d25a20bcc01c583f9d8a5b5a87ac64521e90ade15b8ca4b07b193c925417b80824a5205ec1b5017a05eac0ac1d130295286a5084f2b077010c0a45839838e32922b2c56503ad60de29092930a4944de32688171de244da6dec3ed1b795b563038609107a13ba500c4ed140213baadfc6c12171565610594449e6b0b1c79a8a38a66f114c99b514f87f213e48a7547b868a1f2610d87c9025a47f4a25c077145d009e42c963d0f72088c40087b5004d4f669ec88292b294f665aa882316ad073e0e7937e857f0afca258360a4a30a3c67247778e9e1dda247c48f28f533e603d93d8968b2014b6a448f891e56fc8ab459fa4a2464a123c24714d22d645a2850b19f1091e12385b70b3e2d2c2858b52848f2994537850b048d60d68ef80ceab1b0ed49f050e78e0620dc873448f891e12347af48d98cd223627a1c5c30a163d0c30488092b191e0e39587832b2160b6949929901d60522a59c0312965)) (q (ReplayFast.packedGroup 6 0x4242c3ad87517122e3c5c98937171561d6c3b987516262c6c49b8b10b0eb0ae4c3a5877962e231cc3ac20d204961ce030894cb0e301ec0c08da9031a3bd2c37ccaf197231546098ac0b0db01ec1568f36921f4714bda41fd83fa0214922890f03fb02140fe80a130d7043444c55c580825712c34c5b703be4dd491f827cac7b14c4b1e586780f634ec146586584ca3c02982c1ef000a3a8c0a5814d26aa4c1409390eb088a10e488294eb21e5618e08683e4b0bf1a9c6b78ae0af0f1ec4bc3585d9f8a2cbc2d98b28a45719f41394c25984a48ac5884871901221c2c2cc07b027a364a9c9c07b2726211ac2ac01100425d4ac0bccf126815bee00896fa89f718fc27d43a387460dfaa1fc8e111ba2314466943f0625605634b8414a62f254443c894f119a4c5c13e58118e7660063a68634aff31facb4457d380465b329a0c07b03ce4d02b7dc0212df55f4603d814b00ee59626bfc1ef1afd235e0f38e190766235aa94c3b52a515d4eba98ce6a8df5ea46f8544ba8de086c4078269056a04b4a2556f18046043470c83b32de15f3633f92c2af7f09fc14957b98c9e4b42bb7d6cd02955d960948000aec701ec177813905355d2e9b39204ae7307bc81b5725907a27aab78c0772d3956ae1ce829b1bea0cb431a873d05ba56ac92282fea70352e4b6d51bd86a23024b368bbf29724e0438a82eb1be91eae03d83b307e604340f38ef72cda0b248de43c790625b6c3d583b527c25a5440497171bea0f1c0038cf5248e211c17b826906460b82b77c8552d165b32b6dc07b10625ce43805317a62e4eeab62c69b2261009e1a9839d004d184e25386128b1301ec02294e5283634fc94a861f0ca211ac7088588ad3f045495d49dfaa86277ab4ec0232f715a6e31791d72389588e36a946b2c45590601c883aac7b14bc7dc56138c9e5b12013c0230ece009ab04c0750289580e163937e91fb1a1447e55ff874a3fb29f9cc590d8231521bfc27f06fe072c9f955ed80f65f42a2bd4571fc1024e03d8049012556e603a807702cd0abe10e82aeab1f37d4423829aaab35fe414c5523a43a56849ae961ea187191431f90c2a8ab0b04055913ea887617c27a4dbd8cba36f292bc07500ee00a290cc7d50fb648328d6c66b3001467e90c879e9e4b20acb7740c59e4a03148564f55818603247aa518386065d1a8b7c4a723a121d606d8874964b30e41618b24a1e30ae45cb8b6308b62e4a849cb9905722c827b8c2c321e139a60ee88a69a9314cca2185312351351e03d9256935301ec049402fb0b23dc40178e68908b1b24153480d876a0a5a282d3b900f1115e314961d046510663868d46881b35243f343ff92e645221f5d4550a7a103400880131019013e8c1847f1eba460c23b804f22a9002601d909329e2002444a404faa46013c4ac8fb4809f548ca8391ad009e467c29e93a0809f40448c189a90a5a115c38680db007607cc1f5849b07fe223432a8923108a1414027855b083210c48b75523a30611ec8d24d0d8baa17344eb48ab82564a9445549a99a1a26a2697c7431a5d3f960fe8fe4856f02e415b4eef80f63bbaa48c3cd0095266e419899aa78b203cc0a5377855a5d92685c0b32e49058e0b1976e81db03b46855227846618a40fd861d302208b21a3c34704e543bebe695fe8abf157ca4d4d4d849643ba016c1e3005925ae4b5958e8b3b13a42ce46b18d62489a1e5c3cb1a990b4619b82d099db008c6764623903e188a963c023302d4a1e90597bea50307f4b01527b82d61eec4f251c189c2132c63b47e18e821f8289bc33d2c813646b78827293371ebc4cd4d2f86a60ed451b48178ec61e7a333c8390f3e3334aac404bad3a199c469804a836f008c6c8404b80960af4b4e88171062199c0258023175206dc1c49523072237d414d8b7914ee02848e082db00520d4403a8e18836f5a7440b88311752200c333804b036e5a7c93d80231a5e29dc1d996891bea028438a84df2b0a4622697c8171002200c3338d2f16f20e7489b8b65067a58f289bc04b036e5a7cb4e881710622ea4a48927a9a5f012c0db969f24f6209c5d0c1551a01205e333804b036e5a7c93d88272d3a385401182bd102e29dc3808ba117520f1c5bc8c6382aa0e2c6804ba18cce5a7470a87010d2e012c15e881714ee1c1426181b72d3e49ec01183910b6e4dd499d938506662de45b2839d065a36425cfc1b51a01205e02583b3057a5a743338e1500461c045cf8b7902be205a5cfc04b036e5a7c15e969d30c22ea43338e150e0a5a2405083b31bea130c93d80232a4613fc8c48b9d065e616a46bc0772092616a442d37511ae254413a8879110a0a52487cdd702951da61fe968b10b20884b6641b78ed25a743338e15107a012c01182bd14ee4d0c5d481b707662de40af8415102f1a5c3488cec8ed35a743338e15107a1c14275804b00461da415e890f013a2e6c5d08ba90b52114c20a83c716f237bc9bb936c878f1a5c1e383a50bda318c19688168ed3012c3b485bf07220af45cd974b1741286e0378e1890ab0cf41fe47ff90aa2db2025d69d0cce286c70a804b23b61c1441e8c3f173e137c3ff4b9f987e16cc62247ffad3a199c50d8e1500961c1441e8c3f03c649ec8ed8c45103617ec4a888790ffe2a7461f81e3188a5a6c011809d04fa301c1ce832d05360a4cc3182dd282a) (ReplayFast.packedGroup 6 0x5b0c17c8a79073a3b045be42d387922b9c00592790df2200c16946f98792449c5738b9d0016352c5db8683216d0b4e3b382d2899f002c25dc3b509750f2600583c92d8a2eda1e4c00b1aca2e340f08ce107922ed441c97590b2e133c53c984b268649844e68bbb17661b046b444cf801635945c68d6f099d0f260058d65171a36cc1e4984b14f25d6c267cd2f1775104609581e7268260ec91e43c996fa002c6b28b8d071a41445dd874307e50d5e005833116d21d9c97c91cd2b7628641658a7916fa073c5dd42d3ad42090a164ce150e0907e61da961d22220e84add41858b6e4c5a005c2c917562e742688bb90046002c5da882503c617f44ad88e7030a566c5c68cdd15ce07e470a82d317760d441ab8a7907e604341d991bd0d2e217a1abc351004653749e5833316fa2da41ce876885a72e745da802327025b6c33c8ef10eaa4b0c3938c0483f32e34268882503c617f44aa91dd015a07e489f8db5066601bc5b490c5013a29e20c2cbb9173a2ed40f1882505922eac5db83c907ea0d5c57340dd83c223f2005c00b17720b2450b959b09dd002e1648bb9030a449c76684a5302a20f40058a7926862b441f9400b97720b245c68185224e2e745d584d1015a07bc76696d50b2e002c06e8bb10256129401182d317764c249c08bb3042a03d44cc42d3813a07bc1c892a900de51b206ec1e1175602b45ce84d113c2104416980dd16d10b4e1a28e7d21e5002e1978333079e2da481b810d025203d453c814d00de002a0c2cb8d104e07bc5d58b9d099e20f4304818517621044169832f06662da481b810d1cfa04a40888a7913525742169c1e1015a13441ec973111c201bc0388935260a2b9c9c4834516d1061641381e1175602b45ce84d1025622f416983d92e622394037886b297a034404e8a79030a590cb878ef51a610b4e19b833305a5133e5c68bab176e1be433f84cf065e300c5d8806f26a9285e5d58b9d0c1a281c7668b8d0df22edc267833706662ec4169cae7226e2da2164cb9d17720b4c5da882509ca52744a98955120647744bc82c9176e0f241ab8ae7058a01c4b3c80cf0922113a474c3a906010d5e1ab925c87932edc33f8825293a256c473895512f2254c4c784e51d9a2e34a3397230de6337451183890e4e1f1c5738b691776066cadd83f320a10b261698bb5173a2ee4412949d12b6239c4a9898f09ca008c36a959b171a337457382c916d20ccc50b85752d9e23a433c872727020fcc7e342c9976a2e745dc8825293a256c473959b171a337457382c907922094a4e895b11ce2e3466e8ae7068a01bc272802328ce030c70c83c72b9229e45dd86972796564c0db8b7d02a23462164cbb517722e3466e8ae7104a008c1a283c928c229e408683c707660b221e4c34500460f2453c8391078e2eea1e4c38930c20f224e6cb8d16fa41441c6934317750b4e16997af176d1eae36a883d0e090b4e5ce82d3171a4e9c57382c50dca1a94bfe8bb885a72e742738bb91046008c1e682c71e6a0cbc19b833303de2b9c5b4812921c21eac9e9981d14f20444082904726520b4c11098511c6e10a416582d505da0ba46488b7d039e27345dd42d382a2044401180f514f20f340b3816520a22ecc2d482d28f572ee41e68b9d09ce3cd4197833715ce0ccc5b490e1025207bc011807700ea24346c193432682411c3d5812c9b07139c79a833715ce01d403b833316d20cbc33f8a7902520b1c1e68023029250ecb6690472d16022c82884c10d8a360a870d2f526aa548ca97923b05d20434132905105da4382b8dc67904855c2e3a6873b1be13f2640e8fc8ad334a9c97353ed9ebe469c23e91848f5b1eb43eb93eca9c74fbc33b840c8df32e345db86f917553efe1a994e284a703d497a423b9f7e094c11d48ab8e4e1fa203dc07b115503be03d80eea33f01ec8cf538d80f64e32798c07b1e610ace03d82b2acb301ecbfa408b80f6022a0c1c07b0305159603d85649a7701ec69d417b80f605eaab2c07b3089408e03d90229e5b01ec7964f4b80f63d2a9a5c07b269504e603d813895d301ec5744cbb80f632eaa9ec07b2e150c7603d831c831701ec0c5419180f6064296ac07b25a92f9e03d8be6868f01ec1a3451780f6145a4dbc07b136d324603d8c90a76301ec9d84eab80f63aaaa23c07b288d54ee03d953ca90701ecc06545f80f6603a8b3c07b22cd03a603d80e88f1701ec3c5418780f6061a9a6c07b2699426e03d909aa8a301ecb8d455380f6154a2f7c07b0bdd512603d9698a85f01ecb2c47dd80f61f727a3c07b1e8d4efe03d953aa73701eca1752e780f6520a965c07b27354a9e03d92e6a54b01ec9df471380f61c4a77ac07b1de93cde03d8f36a38f01ec8e351a180f6468294ac07b2595489603d92a6a3e701ec952509180f64a52829c07b23e5409603d92248e3b01ec38e4d9380f6364a748c07b289136ce16384e928cd2f8ea2f850b20a5136641b920909b22f7e26d85e1899630da26cc83724121c0c6d9869b2d922f7c3818db30d363a4426c8ae100e23b4226cce910e0620dc382920927ca2f8c34d8b1309b21784ab28b1689b301ec01186950da220dc26c835522a13a4601187030d2a20dc3828d731b661a6c9f2804b2c3a5a84ba4902497c70ae40388e9097bf51446d689db0f4261d457b8be316c62f745ef82b90822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194400b83632372150c703401786c600cca638dd306c600cc1dd852b0a4634f470b82ed05ea368c6e292471a8202146fb80171af10eee1dd850300b200cc69e82ed1b450eee49288f700ae108c4f0836319f635ac9508e1a86c70d8c1dd8d1c8ad71d942be44659e86200c2b5441f88ce119430085ff1dea4e6a1ddc4911c3d0d8e1b18dd3083e34740d880330ca210142a494e519f6385c70d847d087e37dc44d8de886c716341dd80331ba619442c6840506c615248f5801108d652c414a8e730cd61cf495b458d9ba634742c68d892422030c679458d8066143c23e847f1c5115ae4008be2886f193437e96e5031e1a8a20fcdd30362107c01985e90bca179c2f18651086e16342cb856b0b22323463a8c8914565f1c0b08f0f1c3a068421297ee8b2310dc77c81eb0342058401986510bca179c643840506c650e442e456b886e165c77c80330bca179c44d859103d606840b08c8706c615aa2c8c89b086e165c77c80330ca217942f385e3080a32348998c888b1b00cc2878e16886f347401986510a1e10148f28363002a10dc69e81711c2d10de019850f0ca217a42f285e70bc62abc55b8ab3156a2b1c212889b0b19107e019854f1ba5016638880df00b1026621b8a791bcd00ce04c8d1d00660124bb380330092101c2c880331c4617942f186af0a7a172c69e8e1f1c2e11ec3e28df7083e33ec86688ef1ab5107e0d88033113637a432d8e1f0bd2107c21f91e912d2350c6c748ef82de252c24d46af9c0e16447118b8d1a79164633e86af0a42164467d46afa74200ca2c8c5cb0066388c2f285e70842381c386859119b637a22e5c03325ee386a2c8c0330362226c4ac8df71c2e11ec70f40338066374c70f857b891a385a019c0331ba5140604380850d5d00ce28081b11c46164467d8033133634f42b485cb11de4b5c70388eb0af647a49268057094e37a22e5c439088a37a42e58e1a9337387c23b8d411bed24ae019803d19c5172e25388d908ce13b43008ef48b2314040d8852f0ad3387c23b8df68a5f4334b2c80b7095613b2280cd1d013306c470f84911c3e02645be8e170926387a210c5452db902666e98b690a5e387c71180991be614044958897092637e44ac8d330936354a04ccdd316d214bc70f8e2311362b9c5228099084215a42498e170bce178c2e58ac88ad3381c2b58569171a0724404859112b234f2210c89b158e266a04cc5e7262a506c04c8e0f084233da563d48110063d0a4cdc99b1c3e0254bc084eb158e179c04e8acd0d822b2a563c5c703d649047d24a458bd217942f385e3148a32f465184eb197e1b0404e8cc3100e2b1a522c89b14892e36280892b112e126c6ad4ae791fe23ec44b91f10a02124c5738e0b0936256469c4ac9813a2b225b4c47f1c3d14be71185210a5e2da4bba97a52dba37525b4ce1f16d212445becdd307d611fc6fb4b6996d212446e94b698a42026470344238bd2179c211442188423792297ce230a5e1484bbd96dd1ba52b9e6a98d5f07d6355a357cd710d5e3732568c0231d6529e69169510929722544a585c0943320e48a84a178cfa4bd24f0c4372a21277e33a93f4883b45c458d82b91725015e2f485e700ae10e420e49cdae9a471401197b50c9a59844da407d9ece01f2426c84d22a515f693a93f503de20e4bac857d2d91266633e80a12d3912d621884b520a5146602791988a2f1c7417e44b1a52a145c25884ef0dae1462409c80b116e4d6228cc8132b46146247ec1e70046412489740f9807603e491c44cf83c249fa085c023145e0a0426740b7876612cc0f380b70216064414d4609994a277a0c8c04103124242085c3510215056e67e8294821f20f4380410b83ce30540f384b3016e043c08581490392056c020906082b702dc08784b303ce042c0a4812500466134014410f8046003c00c81270322226205bc023016e043c007801930d5043e25981e72daa02dc059802302160524937812500823e6a085c023021604dc9a040b383ce008c0e8805b016659c205bc1e70966050405b81cb00b609e40d040b7896604ec0a0975503ce5b54bac975f016e4d0c9c6815b02c2043c25391cb0806530c30f862f18b6154c3a997eb0ed23a943048f408ed3008c03b8075268118260c38292821f12cc09d975503ce182440296d5016e13043b48041136102de25981e728360114a0c85d128ea217408796d5100a04ec3b488fd00ea02dc2c484c091fb079c259941b0ba25064022810f004609e486b4769804612bc03093408df3079c0119411013e028477a8181225d133e67893fa896704340dd812724e2079c1d99411033d043e01181e70ba2217408792f322862004402814b02920104093812522ba12cc9ac8de32daa317448e4357869e0c32169c7272e65002e0058355001635941698357099d0f2669187612ef90d5e1e49127171a2b9c005833106ae2da46d687a0899f0b4c33c8b8d099e2eec41081e10792449c5ce8ae700e2002c01183d911c2239446f88a310d6260c12f8be904162eac3d091d90df21c9c39b96e50f461da453c984b03ce04341d9943b2a291da6410800b07221f442cb85b72eb22ed237ccb8d0792449c2678bbb05a61be4005977d295e5b0c5db8bb52eb629e237cc82103c20f24573800b0ece1d943c48b6917620cc41ec88e111ca231443e93a90596) (q (ReplayFast.packedGroup 6 0x163414a846d1ce5163634d96950e2515f616487052c760c422bdc5bf21e90ace15982952b360454bc2857b05660a6c0828111073a5abcaa1804b0fe115ee08a9785056609942e98e4b102a5d740d5849116d515a60f79328856715a4a8c8569248a1a6c34b935704ca008c0408085010e0accc1495628ad306340c092a70d2e008c6d48199010e102403e4565801e47aa2a6d82705864a8a120c24d04823daa2a3d7bf107505ce7538eb902e6393218dc31b064609a2299c64d031e1a82298d20d046114ae3b493d28a4f033c8ef971c895b02ac267442b895a10aa284c0231ae512060118d9888474abc95693b30ed1005e00b89648777005cb0043b7802e53621a3c0172861098600b8882837b005c0de4249802e214a115c0171355085600b89668347005c4b14195a9fa09a2084c73b0e9a3872017c75b03c2340a003c02324d24d0c0b783b9100e001c0d1802f02123024135827300be618431e829b1bea0a4c11584f5237e48ac67880290baa391c9d880d71cea0aac07c8ecd2c5a012a084c1e70346001c1dc9269053602840848b450456557441d884319cd04261dc829b014200bc0cc969c81e7470c025402f805e0edc3ea87db0baa17340d180070772008c934829b1bea02840cc81890212065410a861d0c522ef441d87cf239233c4173876d01e508561db83b9053606240cc80a1052637d4017802319e24ec410a8283068e28ba10ac3b924d206540d1800727c220ea0cac3b9052600bc1db87d50fb6165c19781a3000e1c9c93493430492065410a84a52aba5704b3a929d0eaa52ecb17899512ae2dfa10ac78b0e65065612483b91bea008c14d80a1076e06240ca8007021209b46a380290526189c10a828c8493001c084826d076e0ee414d819901420a4c01787d50fb617542e680230506098430e86290dbe17bc17396f3049109861db8109005e0ee414982831bea008c14d80a1031206546a38029033209840e88347ae1a6002130c0231a8e00a415a8bc72e224caa084c3b707720a6c0ca818901420a4c6fa802f0faa1f6c0d180072432019c13082ab2e160422130c23104c24d2c1a384a484570ee414d80a1100e0eec01187eb19e24ecc11593408777027cbef89b0876f001c1dc8b452aba068c01792690e761d3417993b3076e5d0c1a8883a876f0ee414d80a1005e0bcc95693b305261d3439d8007168a55740d1802324d238b49a0883b050640ea1b1c363215a120485f436386c64214243908886c7120c85441a387720a6c1dc829303461ae440385a08457017c47e41a380460ee40f3810d20920284678802f0e761d3431a8363168a4ecc0d18843073e4d04ba2822b19cd0d8e011802f0e761d3431a90050806001c1dc81e7021a41240508cf1100e4d0c3ed87d52dc20d8c17395e906222eb4c33436380460ee40f3810d199d00be1f9802e863b0edc71641a183ce068477c81cb0ed24aca124cdf126625d4a084c2ab2549018ec1f928c805f34ac0508f3924d20edc0318109021a0bfc9098189032a4d0c19785d50526201c003955f06c6191c04f819b1b3634342cb80230f7e05bc67893b12202090c017883b1f1e0922017c2432d22008c14e8283288a18d427886550cee0c7439781c71ef23a04729802f30250d8e3178d8705be042c684431d9f9e3e146ca90ae821304341db969c80c70edc0118363014204241808081076e06646d4850900c639da084c0a106c602040e181cb076e008c1dd819902120b9408b8509208e0c721ddc32f01420d8c0e181cb076e49a49a182ff1cb6068c16b8d0d0baa28bc40380071e26090c41d83a724b50d8e0118363014204a49a04363876e003c00c81312762142419f83010fd639da10ac2db2bd106c62998d492c7a3eca080c4db18fd01f603e884c80ff0c5cb504059a762176a019c64d2f3a18d200bc4230066005c1b181b10a4e385c70f84771bee2364a89815b2a3100ce0d883bb0a5601bc0198423042a36c46ad92c51c0e040469e82ed1b4601fc68b8058842b00cc21185311c2e14fc10a45318846149e2468e1e8a03036c29394f08777108c0d8852b0066386c6ad83bb1c0e140429843bb80660eec298c2f31a790eee1dd92e4802f005c6f4452b99f6108c1b181b1002e37a4aa68568884700cc6e986510845148eaa096ca8a0314acbb489ae88470d8c9058dd2880322644234099804661c202bc0690036011c0c0818d1d55005e00b857d00ae00cc70d8d3d13c223fc6ad889705e6185c6d840178afa015c00b8e070362386c04c83bb8a4214c410ac58d08ee387a02bce1f002e381c0d880330e2e015c011864d081e0d8c1dd821519ea43346eb929313024fd210ac363081e00cc38b84010846347c075914103ce0852211c3630846020404192ca8847008c1b1804100661934207948f2636001c3b287288803008c02092991dde03549228181031a523c02d85648777015c1b192a1006614fc2bd80330a7e1484011836300820eec2f285e31ace375421188fb11f225244858501108e05bc50085c108f61f2c6e68dbf095633c40c34057877606c42c88dd30c8612342908523002e00cc2a3892b080223ac8f4805719ee14fc67f4547806615342a38e0a8b230eec6e98477091a005c703858d86c6385c0778df68afb0eec6e945238776374c21c8cfa8a074a2412143bb8066) (ReplayFast.packedGroup 6 0x356011812b247a49d40a480611a7e0352138c6e11ac6589c1384193803260820c6c7f10d624cca0c3d8351b9d06062d98b4c80af015c00f913106a6015a0afd4ff007657c2099c4ed00cf34fc05b884680af0d5402b8837004622a43cc869525ee1bec033891d23ae5a6c0998039008219f4200413381e24d3435a84ab256e1d9c8ff96a081e3130465295fa80cf008c1aa879909da1bec97b8695105e22a403380f128be10dc3d980b709da1bec97b95190bba2534b6a8039038647fc9b040f180461e6441b94af0ece03c4900924d14164984866803880cf0d5402b88370e92526497b86fb00ce13b4a5694af19ea0f248a880f112525792033c023123a019c01c804130b6211a033c91d2f761d2441b81930f36131c033876725cd04be1ce82dd05fd03c634a80230ec22a643b3878d139e0a1c92840e1844e5d5a034c7672d41016641384ce80af016433e8837025e011c078801f0df601a402b81330145015e07880590d1e008c0c6818100ae559c25780e129d103c641b805901e21e5c1798d4a81e3008c3b180f0825f008c97b920b0a9e18743cb80f188da015ca8c4065a3420bfa02cc8a900ca0164a5684eb2d6501664548065106e008ca2184ed22165344257869525ee61cc034879328a21e542ac85570f665c6402c4069906e00e418d806b1012426a032c06519ea006c00993a107665264a75840901e204ba032c065106e11b4034815f0f2e0bc46a5415f80ca20dc2368f4f2b8201a414784ad2742008c00f868f0d2a34c44a68ec50f660c6c6b197af0bae0d3c3c981b1224e533a034c065106e11b47a793a1004601a400f8881129a0c6c1e391a10f260bfa034c83700ca3d3c380406580d2546403293b1106e061c030806b274200e4996834100460254a2184ed275e10a428382ff2342057c68c8ced1c9e194a283d3a1007220dc3c9910a8a03008c6b99470895b4d348b74409906e1024011801f0d2a1e4c3c496e31ae60c6a236c8090eca3cb2204d79d0e2e1b54aab43c78ece0d0418dc695003e20dc01c879b1e6e59ba164c05b09810ace2568ba284033dcc29a901481f75dc4c20401f803e03ec85c90b5091a124c84381f7a5ee3c7a07dc1f701f6170c10081f7003e42e4bf297af1e3e11fc8f59259213908060fb801f0d2e482c2d097af249903ee0fb801f0d361a4411b8023262a5c4c2d097e52f5e03ec926852f1a821714b218713304507de00f86970d361a4411b80230dca07dc905857d2e26168484390b91fa21bf4276803f091a12ac25390b52cb23504b21982300661aa487a94b50f7e148438941f7803e1a5c11b90b91e3e3f44bf2847f092600dcb478409262a427485a888d112a3e1c29083eb0a92248c43990b10a0e42ea0e2d13d02d9007e1a8801e832b5ebc0e2413385de37d207dc61311b2129c007801b026613b423386011d55007e07d869b1c2a1a5c00f91db03ee40ac0fb869b003e0b2441e8e1523b64f9418d81950d2e482c07d869104020acc18082fd051e1aecaee42b3a64e1dcc0ad41f78d36007c164883d1c2a476c18d81950d2e482c07d81f70aae08066aa85de83ef1a6c00f82c9107a38548ed831b032a03ec34b8691040207dc2ef819d10bd07de04381f684030b2441e8e1523b64f9401189890e7a18d4c1281f78046052c46b8846803f1a6c70a80230dfa07dcbce83c7003d07de34d8e1500460f1c18d86fd032a1a6c70a8517003d065634b920b056619f401c401f81f60c6c280846d0dfa1a5c905869b1c2a1a4411b80230c6a150ca8c8cf5032a1aec3d988710bb61774bd786010a4234c42a880390cfa40dc17081f71fc240347e08fd9003e3fea0fbd683040222348fb81f721aa37220fbcf811f4607dc7be455184ca17922a1c0230a85140601185010a870664050809f1131140634d8e150dfa11b428080230d221a5c82d863519ea065435d87b318c24aac97a85da832b5464042828f0d6e0a0c6eb92472b8209a40ca82348a03008c1e3446d9a8214bc0a5431b86360a5407d869b1c2a1a5c34896952d12177c280846d022a3d1cbfb446d80461a4434b80fb0bb61ecc2ef88030dfa3b24993846d256e0acc39e8a270e491406b4a831b01f65a242ef92112c1d0c6e14a80fb0d36385434b883d2d2a14042e18543242247ac20492cf00260bf42c8831b15d1150ebd7977e8a035ebc14a9201262a174a236c0230b8103ee11b846d24224bdc34b840923d600ac98a85210a021a44011855101f6098c2bd80110dca4e642a191811fea0a54ad595428a87150c24982010c8a3d8444987c512e63ef42f1457b85360b8c86c8fb72026469c7af8649235d03ee20486e505fa577435490c90a8603ec7db84931df903ee07d85e68a87404c2498f0881f7080444a8873018603ec2bd8f5e8a0311b498a869708124bdc34882370a861cf42c685008bcf5fcc71d4501a7da4e64693864522fe46042808fa288db0d4423645e58566052a236c46d056600e433e848e88db052c03b802308da01f48668087113115f634d88050df61b542be45e3a1ea186435487312bba436a283c70d0a0e280c911857311d9173601895bc887b453489d843d1d7d172e050804c818b3d5406245c1ab5639ca2c8d795234111b634d8e1524221a5c34890ff0ba61bf42368f470b1b4adc14a446da42243fc13385d304ca))) (q (ReplayFast.packedGroup 6 0xf24607401d803e010c0a0813d00f2351c00e83c9021a05b40c14287850e0e020c1c07900be1e8467282f902d65a1414c416d873a007c02196e3028200741e49141026e5c5409e94df25261a54011883724be34fc08680791a8e05b43db92112efd007600f804300f204f46a381410d2a1a3c41b878911d618bc67c934d2b9e00740c1986291d7008c8eb48d786aa3822460c08b2d992256bac84f490eb20e427a4459906e116201bd047005221d48fd4035806a00ec01b8efe806b3c2c01a8f7491075a4c01d94d48b3f1b5c36986d52f36594a2a0c5410b3d21d604793fa90e7570493c945f0f3521c65aa8b1d1fc6538242fc32b1b59214e26191bf1412549a426c9572945105600f841483e3208451e81f087c320141f0482f891a3a6240ad2010d722f9a403ca0319d222323e7c8a111811f1632686348e37203c38d84c08593018416447b5802257123ccc12b01aa15ba1f2c14b00460f9402088988f2f45a49f3478b80d634d23c3c6690c691db6379925524851cce64d82c718851cc60f181db154d1a862ab8d7b05fd00b6016971c8a5f504c20795e08873017c925832b26c1001621c8ea3000a5394af3910721d610e4751848d08ee14bc4b8465d90725592297d0f70a5e440a2f1d6c9099110e63b690eb0e621974882806f000a441c24190fd0872007c2f14439800a01bc32e91050eda5c1c8759107090643f423b90f7087243cc334975d04d21a8221ccfe10eda43ac883848321fa10e4398865d220a11dc24690f72206021c45b8d4115363e44b7296ab2211197688380050cba43f42458f2b0906482c875465da20e1974818867900de3f84962861b0eda43acaa484770e651db6002920b0e611cce879975d21ed197632e8733220d197632e80c920e5197687b865d21fa1db483991070c72350c4b788971a9e3f823b6c43f088a43cc44d90ea8e6701bc23b90eb000a482c7518731af1a3caa34ec28f0601198e335863483f7004c9b041c18e1219ac67581c9038209940948cbb003e07440fd86630c9a37c4317917b0d39198e384866b19d607240e08265025232ec3318e35024a55dc08897528cc719ac38480050c69074e24091fe825b32dc62a8023065e0cdca9f8b3f0252198c65881ef0d6a074c6a292c9025a203c16a826900ee01d4673802930ce47cc14a41d38252008c10d822103a65b34394d1f30e3b34ec14a4663aa7e315465b8337167e0cbca25953f196e31540948337167e0cbc0f0882700163b3405586632b764d94610820b04ca4f4c560838b02aa1abc50788dd0fee0d1a331cecd001632dca9f8c55066e2cfc19782230252008c4018809101e320435a922509ca198c019946700de0e249e98d071c4e2a5a38bc4df19611c4601f8e42807b00f401d94f88d7741e483b847721011ade056861688cb170c23246b58c4e187c31a443d887a1e1a358c2751b851abe15e96f8831f063c31a437786ee1a8e32794e52bbd0dde32791e500224bdc351863526ae189c1bb945d1a210dde2a8864f0d4618d437e818f0cca4d5c8f2801129ca4bdc14a8eeb06ed1a8e32791e500224bdc14d82950d461e5437d835322891a8e1bb82b12a8a517234dc5310485045e3f58117056906069ff818116a51a5e02791b081d30c0417f80e906320b82348d5d716b216e459e46558caa16a48364655a13e324a324ce5f1dda407c8d990c720ca41540188055053e13ea321cb5f16ae462458f463ba80e0ad231ac6a3003e1a721e3c04909990cae36b8013003e48449dc832b1c02010414a833f2e8e51149f8432b803e4502009d7ab2f521b5c19593b90026200c37e9321050225749088d05008243fa195c013106220fc37e801f0dae4c2c902932126f219ac675814d03ce392c1478fdf161e3ab483e80c92245004e00f86d70656004c02185048027007c195801305620f1c9859205264219acbdc8ceb050205340f781e7248a0a6c4dc83b50bbe123a1e3c64d0a9e4e52195c01305fa007c15886d70c9a4b449f382b48027007c36b832b2f5a0f1c009801b2e8e47ac01c43c78e3a4b34170432b8dae1c7430a801f0562008c089832b242214144a681292eca5d348a0802b008605240e181ef13224c84bc98323006657041bd96950f7a18d49d183c68c6b007cba695c10f7a15cc96891412422130c31a93f51e8a294c3f84635803e5faca9d90f9000a18d412597e48c6b3dcc806887520290cae00f82b10dae008cba68635056a00e40e8864f065518d600f82b10dae4b44bdc864d05ae5f04bc786350536011c72d4635851e4fe230bc155037a23541b7461387820ef41df8bd685630d546e0868f003e0ac43b3977d28be4c84910982f06510ac66e086950d1e007c36b82b128be131c14194968bd30e444e945e79df63e642488fac8bcb08dcbff82428bc7015c9ca4223804618743138222886f007c21b45d787f257322e0d79f200d16462df976d26fd083610689ad0ff60c4a2c6c7c71fa905fe0e5817e8afb1e249a68032887b10f422189268af70eccb448df501421c522a8d2f7053514d63ea87db2b81145e11098508a1b007c1374261a82e0982283c01f0e0512b63da927888db13bcb64442981724de2204c4e71e69100604e84ce878f0454b0c43c5837e0f121a7c0230a1a19a4a2640098c7609540044341803e09b218dd2270485) (q (ReplayFast.packedGroup 6 0x59e1ce82d510aa5a2c28b804702ce32b468249ab8b7e55441c8940c92433a0c12d824f1ce122b64568e3d12423b9a4cdc2b10095264635a824291fb5ffc44e8024873f0e7c0c89476832f04340f3814711fa02840cb498989da00924bfc0d729e125aea27800492c720b498741f983f256ea295c3510a5502ce059930a91d3003cc03487b869623a2426c4e928a91ee600f96228ec70d4ca94466d824e5822157c00f055d18b63b1919e8b9b136c8e04537803e5632191c62d0a6d03ae0758322850f1ee4143442b8cda10aa0c9c00f032500fe01f85cc84470d141114247848e2afa3f2c2c322f11dbe1e6896a8b3b078c2ce476b80461daa27dc64d136902f60ed80bc847f08fc27d45cf82524d8a2c5cf632cd109061208f768ac7008c8e445378c3a4b6a28ac4db253d13e616a832486ff115c3a9432789b66022191c5632a165c6215dc3b307bd077e97a92df0a7e347c28a982c83a34c7c2c59444828b2cac7978a5f1e0e0c9c57140b1828a2d5cb1080b1285a074458f80b116b620ac0a28b5705764d0c53681dd06fe0f5c47281df0b2e44a20efc37f028a2d5c15d934314da077c5968323168216ec1fc91152f621fa21bfc14516ae0aec9a18a6d03be2c7c1c58b0d27d60aec0a28b57268629b458f838b161a1ec459681d101622d6c2cb85cf0b8a2d045a883f902ae570c1bf970501ea1dbc43391dd125e238c51c832f2bfe4bd43938b4909f214da3b7d3bd019e2bc4037927120650dfe0e8814516ae0aec9a18a6d163e0e2c58685970b9e2d042e28b512b862cb41fc80b116b621dc43d88791232477448a88df266e4ef4067849514722ce4578806f08a20cbc13f9355056d077e058814516ae0ed40ef433b8d8216e49da897e8647051420b8b56857702c40a28b5703bf02dc4b141d181622d6c2738b2c816305145ab80b1016e29b2058cb1f02de077c5af83912b860aec36b833b016202d40e880a5104205145ab89d5165a136c19181072a2e4aec037832f2dd50cee9bc91ff0d622c3215dc1df16be05bcae18b1f07222084578937d09b62cb20efc16f163e05145ab95c303be0aec59c80ad0676173c2e28b4116a215e41fc8b2c867705146298b568577077c0b795c3028a2d5c41e84eb2e52500c57893bd10ca21e4302814516ae165c2e78def161a0e944e685ec83bf05145ab84cb2f5e2ce20a2c37f14da0514586815503be2d7c1c7881f1a0105160a28af103be2d7c1bf8a6d057602ac5ad94632b3615320a2c1df16be207c1bf8a6d13aa500413f8b1f12c60e4498f93211672070c0e880b50162134ca6e832f0646041c0a2806f28c1077e1bf8a6d0be61dbc5ad93d903be0e94bc1833b0fca2c7c4268ddf23c205440df81c916a255a46ac8e2b12a22554197887923ba490cb82806f24c921363b78b5b06fe583453647e583be1dbc5ad837f14da5004b06433ba6d650b20efc37f14da0cec5a085b1161a1dbc5ad81df24c6254443c95c31bde4bac58f433b961a17cc3b78b5b109a2c7cbc1837f14da0aec2da8af12256253c186893d06761f945a8936d272e114459c89818cde5112426c37f14da05542f9876f27b22d6c1c584dd0b6a28b499d80f5065e4fa23b7c37f14da566c58f882d109a1dbc3a785ec92df055c680476fab362c7c1bf8a6d105a275454f955d0ede21366318b0c8edf0ed42f687b1139a5c5a0fcc76f03f11f963d785c90fc9147642688d486ff4c8c58f896f000e2d7c28e8af106fe458a28ed323163e07944b7851d16b6001c5af89718d921d424b7c51d264650b24b4c5b32cf5147628e896783ce0ecc0868965b09a0f921bfc9d5071254141bf93c105b602d4a7493e28c87207c5bd451dab3a001c5af84df0be60cbc58f8643241e0e24a82854d06fe09fc36b919b05b6028456243239682259453685bd165a02e459c84d1016202d40e181cb014a0fe4ae1857916a2566c58f83911042076c36b89d52d9a3d9458687a727963b0494181551b862d5c43b872704ea043c9109023067e1474191834692cb02d4b44894d2821258e5af8a6d16b635bc58f494b98163d9462847478e6e1d1c6f8494980de032a498c4ef214d0e8604a969485b30ed416c963f14621dbc1d0492b89ea429a493d41b124d10160f796dd2c4a1012493d6dd0295017641e941b1176017495d854b25611a8e35196470f3924961a88584883f129c20f84ec92171b047e448ff908e020c040938d000923ee14e93608e7f14fc39f44378df610da47cc0ab0c67332cb8e86790c66253a15fc0ab03c220acb7c82bf11ba19e4319d2490c6609ba422c6c910c621ac924897d108a508c37b48f787ae4d1c66a48ef89e65caa44ac8951e290f261e491c483f707ec01c48ed9f9a39742228fd291d71accba04895a66620543f8487596060b1c58547bdab420e748174585803e09ca00ac00f002a0044b66453380264bba21cd52101e50df641d827304d219ac11a43738046450469f985883075b240b6c01d10ea0d5400e97db1a7e05b43a3962924960dcc9f3818286e70074691914102da008cbed87430a6634fc09e8d93052a0df43de8585112905b61aa801d2fb634fc8a08023098e55dc946895d02da04f46c981cb03070ad4688416d86aa55dc263928d22820bf418091a106e60a5200ec355052a1a5400f8439126200748a0868f28be) (ReplayFast.packedGroup 6 0x4a0c4d588770e4e0cbc466939f059626e220ac00714d5102e41685f303ba0f34b48933d0bf620ec4a8936f10f2284c58543c1927e4dfa185c83b163a208415d860284e332cc19b8b3c830b0c2c138818517ee02dc54681db15f60cbc04e83c12a7e102c9668c0b12162ff41da841528e628bcae44415830a2fdc1e0953f016e2a340ed809d061609c420592cd1816242c5fe83b52b1d102e1e0953f061609c462b818517ee02dc54681db00163b3451e80ab0d9201bc79d8bec878306145fb80b7151a0274205800b015606145fb883d15f6007c185827117c20f0462b875b016e2a340ed8023065e5ca449283f3188e607c0378bfd0d9e1e8c066881b10da08aa205c18517ee20f457d8405803e4bba185c4db17d909c6138818517ee2bec16384152a7d09c6138806f030a2fdc57d89252a7e28c405b8a8d1ade5a545fe427197da06145fb80b7151a2bec19782710616007c492826b2e525d44a0d809d1e2d0c2e138953f030a2fdc05b8a8d03b635bc9218bfd10c6477492488e306164d1c51683b52a7e008c57d87b1259a40d4005840524ae02ac36482a504ea058a138cafb030a2fdc05b8a8d00460cbc04a80cf23ba238c9bf8bfd076a0fcca9f8a310cfa211c67a830105ee020c042873b2515063e2cb8389267906164228afb0be6008c197807517da06141da83f32a7e063c138985530a61c9cb8580b911de0b1c62b8be10eb65f32138cafb004606141f9953f17da139403781e300163b3405586c901a63cec8ee8c5712aa14320c7cafb030a2fb42f9832f100a202cb5c818f0816202c402802307e6607c13886e109e600921f9c01f153e4e020c2cafb17da139403b807500de17cc0118963109a0fcc36b985519e25f4c0c283b30a5638b4424c59710a906161f98bfd17da1394546937503c64b340c28c0b1456308a1f9cafb109a007c2f9896300de0cbc0058bbf015659b41f98849151921365fe81e32a7e21340058ecd12e12136a9f8bed09ca17cc42682c71255213657d85f312c62ff45f684e500ea008c1978c5717c2252c3ad867f0782373c961894f0e4e068c1f986c50d8e2a34c2a8c470b6e614ca128389144d211657d8023065e38644928a8d2a7e21145fe85b7109a4b3454b8a26909b0cbc426484595f62494a9f832f108a21360058ecd11f121161da8925065e51cc139936f145d1436a4f8bec880b002c0558afb065e10145fb84df148a1434a9f8ecd105221144264a4580460cbc04e8e19151914361978afb0a1a548400f945917d9101657d832f26aa28f4a9f801f0a1a2fb46b08405238528f605b8a8d013a076c00580ab15f60cbc67084e101a22114411882b18ad28c6163882b15f60cbc04a8a31001602ac2708a3b908a4ef2518c023065e38645468afb0dca51cc13992cd1ade2ff41da8a2fae1629546724a2da53628ae1998bda92971e943d3894a857f239415f886b2879289e0ed92fd270631640c28c0a941f4924c2382a48e4b1d843924a0b98860e4455d4a09a5b248fc9704a05ad825afca434a03858e0af45c149c3a7ee0a523dcc01f286e1ee2437c86f09da09e41588293138609fc00f944526ae348417f49c3853622066fa8a0490df21bc00f833f2fd921be00f8279053a22d419588812ca241348ca90071da2410c8b291930c8200c481f886e91030cac45a82b126ae193c78086152786007c6908a3b04f21e2c19782ff021a535c54a89c284f3193436b82b126ae481405a829b04f23baa3c5d17709da001c14d8df5078e4914149974f0d6a20c4440864d0bda3d243b98d09194a51143c582fe91031ad40c793570f625114684478d80461e34440495d92ba5592500d3fb2e223d624b5c96b0f3a02c24f0c4df28cd275631f8c28937f38cc7208e38927716fc89447e1937e490a2d3c5a72169157e20f85a087bb4ea41ee80df0abd1a36a3c97888c23076c2d6c09d121511be49d8bfb224211bc88b42bb8876001c21d82bb016e1a422d4c1e7206d0aee2d4843b057606022d4c0b708771f842d6843b0b2e16a453785a70c22299a2d4c7e10b5a16fc2d4868d16a51f862d68a4714c616fc5a1468d8b5a10ec2cb868d0c23389452e81e10ae62784bac81ef2e4a02c453582c7022a40dc544955511c2263c3088a5e8d1b16b421d96210b5a16fc21d857313aa165c590975903de5c9408a80b1206e2d74a7b8b011e4a23844c78611165d16b61da868d0b5a1f842cb85bb093a2cf23f0c5ad14d21a362cb92b48b5b165caed85ad0f5e1a342da8a5f0b6a165c2f995db0b5a137c3f092330d4a36723f0c7af0fc12786532846514cd27565a98465169515a68be930b0ad124fe49f9352939f207c5cf94629323055c0ee85971ade0274a648c13135621dc15e832f127a4c349a9821909ee11444c88b3715ca14ce41e853293235ebc57780b90dc2329415a97fb2a11150e0868e0486370cfc1fe409f816e027c58d831b09b30ecc716431b816e027c58d83510a865a220ddc2370635027e05b809f09b630fa04fc9cf046e02dc26c90a7083a1b5c0119689013e0284678810d0a0a06ea26cd689014208dc05b84d903ce510c27684b3212201e494482c91322472a4e7c0b718d20b14270892a89b302dc61f84d918d2139c4da8b1b058a24aa4dac3b3021a0d744d7c1e712c91366b44805709b1215605291e72155)))) (q (q (ReplayFast.packedGroup 6 0x211c8668a171a7e53b4bde8181123a199436c97d90949060602584ef09b65a920adc0f9011a042c33e8023242202dc0f78a1727ce50ec86690372f7a0c4427784c10cca1b64bec8a552cce303a085c0b72725023607c921103120994085815b288a023425286650319056e0ad8294811b042c35a80f903120a5413281ef288a34440488089011a0602085c0f903120a5413381ef016e008c41c86990d26064c439945f0ec24adcb4a810a83271a4c14a86b32fb106260c186a48303130482997bc82b713bc9fb410ba95e576450c80232e025b1c27784c103964f9c3cb919c81f34c8c0c091bf09ea48440c9864d01f2099c0cf867d0d3903e627a91bf214e064c30f86370302010490896e3107651ac33e91d11f4211d473a97a102de056c0f381890216035c07c41938326060427a91bf2422067e14983b3219a5a920c9c4f5237e429c0c08041032601e441d96292771064e0c0808504ce211c1478998830313d4063d21121fd02d60c08b3f018e29ac05b8b55016a2d3c2cc81e3021a064c58e819f16ba06a405885f909fe1cac4a98b0b131e15d418d8afe8353031c535984b161602d45a780b716aa078c0f3810d03022cfcb488dfb1bfa2d1a0cfc0c70829064e06383ab14d502d60638a6b016a0eac58e40b5818e29ac05b8b5503c604340f3800716ba05840c996910c8625548ee819f012a207c0c08b3f0b5e008c9de8aef23c241240508b0b19e20e349fd933b10aa02d4197806f221d064e06383b314d5031e0b780c703522c2c0aa819316aa4f64b7a8b5d25d63f8c680419383522c2c0c98b47018e02c43ac8181167e05bcb108fe303da0cbcb0d812906162d3c0d680f525750c2e18580c72c4202c458e882702de06a47f18b0b03b6060459f8e1316ba0e1e2de809d25050c2e06380b103022cfc3958b5d1c26031c0588181167e58840f6961b02de06a47f181ef1616064c5a38759169e06b407a903683db031c0589621163a209c0b781a91fc62c2c0c98b470eb2060459f81db07aa585c4728b5d11b6384c4d98b4e8353064c5a380c701621d640c08b3f03b607b45ae830b16aa28fc6ae8b4f065e06a2185c1ed16ba064c5a380c701621d640c08b3f03de588458e961707220cbcb0d85a5025256ec27c8b4f101219cc0b5838683db07b45aa92eb163a064c5a380c701621d640ed81f90746586c68187272bfd07b69758181167e031c2f985b103f20e8cb0d96e8818f064c5a38181167e07b45aa85b10616031c87d86ad163a2bfc9708953126a12845a78f6510765eca063cb0b02aa0c2c0c08b3f03da2d542d8816f2dea2d743a192eb163a3f8c41692dd14121bb406380f5012a0ed4718941b1f250c2e27a81ed83262d1cb9d8aff02460ec419781ef2876588458e88392d920f6c5ae839103022cfc59584c32eb205bc011892709de07b42eb91d9036a54643da8e0106150f6e5a38181167e2cac0f79309124e2d3c258914e83db027458e83bd0b2e076c0b781810f7e20841c885dd26f607b413043b186aa00120f6c15510763d94585419383da07bc0c9876506af0d543cc419383da58840f7812b0302008c0588357065e586c97a921d2c3a1dc4615921f0326044498e8a0086af0ec40f69621163a0d5c5ae8181167e16f41c8955111ca21f404e817c876307b4b108b1d06ae2d740c08b3f01ea4bd419f953915fd0d5e0f681ef013a05bc03d9621076a3ccc7f183a31e3d07b60f68b5d25d62c740c08b3f16aa16c40ed816f25c2256c47383572af20ec4b0d876f074621c21d8c1ed16ba2d549758b1d105a05bc0fc8b0b1fc62e821d1d36f10750d5e9758b1d16aa060459f83b50b624b844ad88e703b605bc19783550ede151c43841ed96aa2db44ad88e703da0cbc1a69551163907b65aa81db2dea2c2c0c08b3f2b422bfc0f684f72ec202c4a95860b2c3507b65b6894f127a4bc45a781a98c16060459f85b1163a0e4420592b883030d5c19783a303da14345aa81a916ba0604b7a8b0b072a0f6a1abc3a303da14345aa81a916ba06045b68953131e23141ab80b12dea04541a68b0b25e60ec41ca8b4715fe37b4a4a93a8874706040d48b5d163a0e442868b550b6e0d5c5b6958b2572586c41d938516160e7413f9110830329ac0f3810d035214341d9984d07be5a440c083a3065e0f921d1c3ab163a06a45ae850d16aa008c99d920f071a20ec58583a3278251dc16d80b529d10d5e0d48b5d0a1a2d540f196910576190c4a8895b10f2239c1ab8a6b1d822c2c6b28b1d0c064dfc5a7840b9eca20ea1d7c0f522710d5e2868b5503522d74b489285163a04340f3984b16160e348c4832f076625920d4c50d16aa0ebc58e882d03520e241dc83a50f4629aa0d4c50d16aa0ebc58e882d06ae102c0d487af0f62001c5a78fe312de29aa1d7c3af1bb2102a1abc50d16aa102c3a085d514d617245a7815706ae29ac58e882d1a020e247f187b127a11e8e5d08b0a881714345aa8b2b27b252744aa91dd2d220aec9758b1d000e29ac04e840b277a3f8c9b78aee8a1b0aec05b841714d658843018b4f0b862d74b1086030a1a2d3a301cb1d16ba0e440b781570616532443b88cd127a086459b80b90dc24c7c9bc827529091436b108b1d072214343018b0b1eca20ec83f4603813a076c1c9450d813a2c741c8882103b60e7458581551d82) (q (ReplayFast.packedGroup 6 0x315439787171c5506ce08f8cb7001a04b465c881b01fa2b040f7962118aa1cbc0d9839126fe239443e809d0cc205f40da80f526be0a8e03794bc84234c8c5fc811f196e04b465c881b001a03f45608c550e5e06cc108959730de447c610427d80de3d4a108c0fd013a2b020d9c0fd0b7e2b02096c11f001a4bac62a872f196e04b464080fd1582003405a83371cd223944358071248504b626184df2f2e32c208fcc8101fa2b0408f8cb10b6a137c00680b50962076c03884632485047e00680b5190201c425897592d92165c2618121197203f4560809d248621948ee887911c6047a090c3550975047e07e8ac103b609f49bf8c212c6a315204bc5b50be900360068c55012e4a3c65c4097801a31540d980fd15824e9c2bb8cb1072e4f2c610400d81fa2b04006812d012e32ac4ed830d19720e44410811f11aa2394357800b1ac609d413f93bb1841047e1868cb92ec213dc07e8ac112ae236c9788caf0ad603f45608cb10e2e4dd204bc3cd012e32c4416811f1d9a04844728957293a3202090c00d025a03f4560937f1a5e32e208fc0971962156c006812d2e5a2fe46409509126e57846504097801a04b419783bd01fa2b040ed89d917f2048c04b8a1d023e06f44728121062607b634c957a82430034096832f079a03f45608ecd26fe12ec65c411f801a04b419780fd1582008c0a8815502ae30846578d191eca3304108400d824232dc413811f11c2263c1538cab29121c9c3ac87850cf2231407e8ac106a200341518cb927520ed40f6431386ba2874a3742a781fa2b04153976109ee0c3465c83131f2a32c42b58cae862732e407e958b15810c361ae9578854f03f456081db196e209c08f88e512ae0a9c0f78cb10e2e16d42fd42a7854e04ac0118351020a05343949256854f04ac6d3411f904e0f3407e8ac103b639a4aa883d51d9a047c65c40fd81fa001c65c83ab18aa078441080b7054e32c42cb85fb12b6239c27f83d907aa3b341c692cd18410c1e1c484d4854f0a9c1d58c54854f02dc658810d079a137c1538caf0b36001c65c83070e5e0c3499d832f0766108a186c3cd016e32c40038cb9060e1cbc1c48e2c860f137c27f920e854f04340f381612f9d06ce9ad8716835f207c2d989ec82430d4c002411fa6de407207ec4db1901026e04e89aa812f02ac00580ad19424c7c13a94450416509461081b5035e025c560809b18aa0d2c1f1830d19625bd465c409b835e06d4055800b015a3284a128c21288a082c98f8275012e2b0410e86e130aa029418180230716026c197812d0e8e5b3417e8faf0ec60b2cbb08cb9294e32ac18a88d0813750fc4cf9681197234bc65b409789fe001c4998cb918aa20841c6943f07a90036413955111c22314151800d0eb606e405580ad0626002caca8ca0801b554447088c5104e0a8c00681b302aa055c8fa8c21195e0b2c1ce97c2801b209c151955111ca21f41c881e1077a08dc0de8121023e048c655800d02ea4f3c07a92f5196100365208a430136025c427800d242a3f6c07e8f9105ea515a090c12105470a9c5fc4211846e1dd46ee8cd318aa3b3465c81e1060e08444108c2107b20e3447288dd10fa0a8c1d98ec115810a8e8728fdb198e18fc44791ed0d0e196432b83b684230c1c1e68ecd19a632e43ba800b015608dc013839d17f2612c560839121ca3f6c663863f111e0a8c8f6902d04221a1a183c32f09fe04b45608cd31972002c05583cd1d9a0cbc09684f917f207849bf8391060e2394610886b073a0a8c137806f2836034cb3b8c8085474dfc46e924900162fe410595210546276c13a8cab24f6048c3188cae89f30f34b9687a10ade002c766851a825b13fc56083cd065e32dc096953f104e0a9eabf8129079a002c76682a71972146c96484f90596166228dccb926fe237492488e510fa02ac10582a304ea146c1ce83468a3732e49bf88e510fa44441a3cec118410a9e05581e1076a07e4610838b02aa5be447288dd10fa21ac92488cd0b4a328428d820b05460a9c13a87f705320d1c04a93ef0b2e37ba28dc22326ca54bc964851b04de1dac165950d0f6e23d465745a5815647bc32f827504160a641378095129116660e78c208adf1d9c7df450da9f61202183d37f11ba07741de81cf02aa0c1c12444ff8766135619780f8896b1fb43fb86f68963359439744159aea009211fc21f2889015602a823e881746fc85343e59eda09547c543db80c23cb21d8d40f1d0d0e8e3278786868304340f3866d210601dc5ff431b874a2682185c5dd2eb1099ec2a975324ae04443da804c83db0b2c17c41c58ee215ba0d6c4d5245d00ce019878f0f8906a60d481ad0e0506a63818351035106b6276810f0da21b4c41e92ef03de02dc95889590a1e49c40a395670a26090c1a081ad078e0e2441e92b10b2e043c36892ef2dae02dcacd8c05073a06b404a93a12e4a14a4b1984c5057a3dc4579899115d506b614a8d11002209d4b6b870309da043c0f7883d016e566c01184070e725c94958859712b214f4938912f2aae511c14282432fc65164b1987e5098906a627681ef016e34fc8a08133008a506c84897250389022604480910981067e13f93c3263e13b438341939dea12d20c0c1cb27b5056ea86917d277d042e264847481f304344d7408d81f2023408592a1004648441f1815b016e) (ReplayFast.packedGroup 6 0x94c64a40c1879a1dbc2b1809d058e0c3c64e87170e0e1cb43d3876b270e524401180c1015a61a463b8c95288a1b8411f931f043a61549d282832d9a35fc46687912b4e267498187328d6f086cc15942b064a31dc13a811d0d6d1dbe1e68761270d1d0616383cd270e5244091874117e10c3e1e693871a5e0f340038563270e5244187836c8ed70e341c58c9d000e2ae23b1c27528c91d861a883b306811d1e8bd92d2855f006c03a975324620aba145c9db1915058e1e68733002a03d49c394910046058c38381e1058e5694086856307160554b4088e510fa02740ba416384fe0e740b182af05150db61da835105f20bdc98e970a861f0f3439982c729224e1c3a08bf10eb656940f082bd05860b2c9b783b506a21c1c0aa838b2d02238446e836d118a2334091830f22e6214413a8d6321b91d061a2944a8e5b0b2c1c5872982aa529c46a887d1d811c5e1ce97bf29211c1e60382c718351906046826a8a370d4400f932300961b5caae932300961b5c00f810f2646012c28d819f8dae007c1ce819e8a37146c991804b0dae007c011850709da02e4a22821d30aa0ecc1398deb302d146e283801f2646012cabf84c30c8200145f781e30dee3fdc9e4851a8def301c60e833317b11906991899a89e7190436c826509e6052a320c01f2e6d13ce00a801f09e6132432083f7138604341fb8929099a11d41da97e08db3007c359c08d04d1080634e82010d66093475746b391223ada34ec69d04021accbeb824f1d5d1ace7bd885f01191abe3e384b08bc7130c2f1469d840208e4757420184023fba1f7cdab07dd1a2e20f91c28ce73a544178e8c8ccb1dec05846639242524a330c67f0d0602c20fac1f5009e554a32fc04f23551906b1c91468a971bbc05a4305a28e1704182854f05de4654b6e85210a9615148c7918d0e1a197c8c9872d130e225c8ca91930c82080c803465f8eea2ebc31fc64f0cc5159613980b0860b17048a3854f01be0bbc3ce8baf04d602c206fc6790c9e0bbc17a82e925ee484482180051da2465486990071e1a0c143e180df2c924632194c5650745074e3c4873730da0ca40e945c1a14e17048a39007214e484412791908c6b429c1268237109641c4aea8e5100564a4476b8303062e126c3458e9c83ff04440ff4631838e50dcb204603aa863b222fdd42f002a052a2f6c4cb2811175e26f86aa8acb584c2b28c272ef917260aa809a8b4b1d4c3ed87d51e59166e801901708fe3c2a190c2fd0642303a2ccc403052915be5018dba834304340d0456395720b1c54e455385b61ec481a925680db008c0078019003601d4985806c8a9313bcbcb453f827a010c0a08023011612aca174529813a146e83d8a9c8977010c0a092eb0a3614a40a084ba8a5301e402f8d3f22821a9412183b50162523441d96651e09146e021807900be5b8c8a081410a9e0bb4c2887430e9a1cec97586a50486158c05a8a4f2c0d13e601f923889ab0f1c14d446f811a00ac235c64d2e0d0d9e41580ab14750d3e36085b319bd021e87480871e4d0b360558a15099e283c46e4279803e00ac01c801323590846b739843097d00aeb9b821105e60bc400f87930c9a00ac13c81e72dee30bc95693b325ee058431a890f2ae6154a13cc79305e20b9c17982110056193400f890f0d6a0d3c31a8669059a0a4c6fa827905190b3635a97c306ca11ac1668a07159e214c8c742cd86ee135414d402b803e1e4c17889cd0a42193431a86650cd211bc9ab86b509f2084481582f305ce566c149829b2b1e37d43ec8095099a3bac146938f00560d7c16696510a510b360d594ff2c863a7caf8864506ce0b3411c824d1cf513e600f81e7032312cc0c8968887a344a41e842118e9e0bc400f8793139a084226ad7c319ea378a258c6452d6911be2a489cc88c700f47b7445b992e310c60e92dd1575108e45885bf140903be29f80ee868f19ac1a3863488174804085c4f10215039ec1b852501ce06c21a3c3b5041a188430f96650336102c131829b052637d46848ce502260d1a205c40b0fd20a6c6fa924705fd102e0cd820d0c42187c6908ce505360a4c6fa8d09044e0d1e15381111a0908369b7820d073657fc2f6804b062b13d4205420dabfe17b427a820c861b1d9c948420d8cd606b4106864f307a34bc31a420d835a0834131830d062a086c9b78d6305064dc431083b519c90c56186820d076a098ca908a3705360a4c35a87bd1a110c36c32820d835a02340d68f011ac222747bf8135076a5f6c35287e91b1a543c14d41ad835a45da06ec75b01b906b6031801f0df6001cb4a81ad041a4d5c335864d2a3208cc9b090d1248a0a9e1da8e5a841b06b403186b50df6008c10684fb086e1f5c108d2b50f150836b4a81ad0366018c35a86fb0bda0ed41498eeb1a1106ce0039392835b5a5497b8007003e06b4bd08038835b5a540098007003e613a031c6fb004620c400f805700c60ac4a28816d025b4a441bb803880f707bc03d411f9da6486c23740fd9e4206b2006c211036632ac091811f196e003405a8335025a32e4153872f01fa2b0462a937f11c2231446e9249041a002c472887d061a3d941a3430d801a04b4153872f01fa2b0404e986e854f588408f8cb7001a02d41088cb108b632020d9d32301fa2b040968cb9036632c42db811f196e003405a8211066a))) (q (ReplayFast.packedGroup 6 0x8c7ff832f002e2e241068ff7054a310400f86d7021e2fbc0cf8a9d021a079c0d7866d014a02b42958103264230dc09295090112495c2c2419f9882007c38184c30dae043c9e5819f180d0a9600b8b89259a08347fb82a5061e2a742d686f6854b1b9410680171712310c5ee875b00463ffc197809f016e04340f381af03c613a433680a5037202b40818c370a5e30ea106cfff002e2e24152820d18810a9600f8d1a841b1b9400b8b891ffe0cbc02584e1126202e43708023076a5114c2a970b043a614a0d7cff71ffe078c02581ae802f3ffc02580ab002e027c00381e31fee06be0d780950ec1005e7ff820d1882008c1f98a9d061e3ffc1068c41003e02ac6218bdd0eb637840258ff710360c1c61f9729186e1b3c00b8c3d2e4a061439585bd0bc214a41dd80d1180e218c3dd816b24920a9413a89e4860f2a747fb804b0156518a115c1e3009602540d7420d8d92083404f822b000e30f40f18c4317ba1d6c6f086231fed08ae0f186c9009640143a88ff6841b2a741158c07073a08343538ff6802f1e940ab80168457012c6f08bdd18861d6c41186c9061e2a740aa80170f4e311419783b50456596c0c2422b81561b24621882317ba1d6c6f08fff065e012c1878a9d02aa005c3d48c3d14222fbc2d8913500de18ca00bc0ab0456005c4598309135908367ff832f066a008c1f995c904d23644326820c82eb3ffc011832f00960ccc0ba8389060e2a2c1c8838b1fee2f641f995a5066a0d9c9b78b64866b008cadc8553252d0c1e1838175866627f44ff882703c22fcc02583d726f623940da80a70152255c43e886b019e01bc05f84fd02ea29245f74175865e02dc45f8a8b030a03dc0ba418f9ffe0cbc02580b7068206840c78bee861f076c0f08a9c8523127c8ba844513a10a2e02590a684b34e745444253815602b45cd4135a75604d4391921e816702cc208423f9ac209aa0cbc0250095048e1aa86a28233050c2c440c180420044673404b8182566c12c81190182012c36b851b02460a6c0cb833f1dd6094caae823e84a75464ba3423f8182012c36b82590246146c0cb8119065e043c7ab94d682470ecc1c4804b01820ac412c8119065e1b5c28d83b51dd60bbc9b39321051e048c31f8703021e130c7ab94ca8247012c060825926ce4c8414092cd0046013489781ef04a608fc091425982320cbc060804b0dae146c0a081c722824ee4282832b008a25346f58703021e52e414a838909864fd4a65824305564e3417884570d3a15fc59242538182146c59482c3187d08fe060851b02c60b0c52f96f51609058e3ff8a9c8247030428d8b2f0586311208cc0c10a36008c09181190042006c8a0976e82470304299804a8233012c06082b10a3604647ff80048233030428d80130e06130c36b955d00461b2c08981112eca4f9c990937904ea0964876411780261c0c26186d72aba0ac40118b111886311461f811717ba1b2c08981112eca4f9c54e93792796301a08bc3350009030601180c1022e4c8c025938702322f7409187331046058c9668c072f525bc42b181db02aa08fc61f8ff3042a4f2410e8c45076a0db4b85834719ca0c0460495c905be5f4c77796af052108fe02597a9259a301c0f7943b047e087c10e825330aa495c2fd4253901e1b143708c370a9257ac0568c451f7630ea11fd6fb24ae09a20ebc3b503ae5c2a10ac6d904d506f60118d7f239e547a0b1d323219d048e991938706a64c8c0608163180e045c0918007021a02dc04f8c451fe6078c3d386c112d25bb42fb4123a64603040b18c0702322f7402581170ac6076c0aa81bd0246358c98f89db186e30ec05686c719a6311440e8fba82474c8c9c3804b0246087c0de828300461d1a0dec0c12646158c0ed8163180e048c9c3804b04ca1a64a3983131be230fc7f984f30c5e4f2498f83cb1889058e99192cd0095048e99193872e5e4c8c9c383530d650466991804b270e086cabf833d0d65045e06093231881030601183cd29224e1c0f082c70e2e1c1c3b5830f193a20843d380c1012a094c08b88d5119a233c43588dd133e058c08c827518ee02b43b581e1077a008ca258bf12b4a048c2f18ab91436033208ccc77015a07841de942b037a569410a85e30d8a03348ff806f28e5045e12982c7079a4e1ca4880230232045c36d86df047e50acbec95a4847f48c41568640837b358ca158bf12b4a1d7c1454117804652441e682c70182094c38b87070ed60c3c64e81172f5247fa08bc7a704ea0a3c9dd836b15720b2c08b82f682c75114370823f30564c7c10e98552b4a0a0c14796cd22f60c0208cc3cd0e2e1c1c163830f193a1e9c3b5949102320dbc13a931f18ee02b4a4883cd270e094c38b8707058e1dac1878c9d0f4e04641b7827528564c7c6b194a70596078441083d511ca0ef40de87411916276c0b182f725ea0ecc64a84c929ba158a08cc253058e0f3438b87070ed6055408c8ab9192a0ecc26f84f521bd046612982c7061e32741e687170e0e1dac0aa81591572323c1d985c70fe6438c08c85b92b4d094e1e690ce81830b1c1878c9d10420f3438b87070ed607843b7856301820cbc14a876307a903061e6876f0ac60274163830f193a1c5c383872d0f4e1dac0f0938729220ef435b8bf101824da4091c1550f4e4eec30b88d5024621f464593cf02ea) (q (ReplayFast.packedGroup 6 0x2cc0b180b5013a595c0ee804b011e06d44d58c9d082e00342dd9597284a306a047c09d03de05bc011804b030e133ca5584c300de12f4a22821d043e35840c9812b00f6023ca8b88bd2665058e0f7965719360f3411b833702c602e40e781b502a2061c9948586839f02740ee804b1356327420b800d0b76565c9b78c1a835f02742f64187809651ac261840082c7326c62081dd00960cdc45388e1118a08dc35296570486082ca1b8163063e4fd4645949b067e2fc20b1cc41066e02745d280ab1882012c52594aa82271e9c98140d183c202ac15f83d68167000419780b30ad2034400080b3002e1a940b186e123fa04a419793d300464c7ca22811326f23a5c13a8283050208a4b4890ed30225b341534163802e012c47740b381a2005c000804b00de34fc0c382272fa602cc0b180b711dd058e00b816318862c446208c37061e26f20b1c01700020cbc02580cb2cae07840b183fd04420e2c1eb88e510d648bcb3140b381a234fc0008187044e5f4cb9c80d11a7e00040c382272fa6005c011832f0096073cad0820d0456509c0598c251886310461c97230e4e1cac1538c4481670004a13832f019602cc0d7422b81a200041978187039e089c01180b3041a000419795a1002e487c27b822b18822a7461e8c071fe609da115c20d0096032c110816304370e2c4e0420db0362ca20e7c6e10172005c000832f121a452a0c3c001065e4d94407903c81a30cbc000821b002e09a4046957e814b0294000821b0be6005c025944511dd02962f9985700020cbc0258b890196519c0948389014a04349e987691c5a01bc42440a59712067c53b838b05b22de200bc001065e02bc00b80d10f922e2406587c91712078c094802300962924a338955124a477403780d3014a14ac0e740d1802e06e4057800128f62e8a00bc0af002e02ac0dc9857000204a4197804b041a30fc0f185fd12aa477406980d100de4f4c0c3420d8372000405781e10156615c025820d2df2239443580d300de2492106c92500de25148ee89551492007c01183f3297215ecb5441cf87e6067a0dcc0b703de000409480af003e008c1978c0929721c544d4871c830f027454e40af800202bc08bc10d0b5102be0578001065e045cad0822124760b2c0258163039e061c413985716ce327a0c3c0af00020cbc08b95a10442058c0aa838b24760b2c02596f911ba23341b48275030e30ac9859320835f08840b1838b009606bc19b964e830f02bc000832f022e5684110923b05960e2c0aa804b2df22374466836904ea54bc9448294822f06e40378117015e0834261832f0096061c64b946714920e244aa91dd019e025404e98631575061e08b81b900de02bc10684c3065e012c19b817516520e240c3809530c602740b141b9815e0004094832f27a6058c08b9857041a02740dc8115256608ac21d85b5303108ae000804b2b2e0884add82d5073a32b2110cb05066e30720dcc4ed28860cbc025814b124e4c2c01c8d61098224a478f4117815e0834000832f016e058c08b856882c7297c19b8aba822f130c037804b2486219443c84eb228234fc01181ef206e5b5407a98590b2e0544b8240af841a00040948023065e02bc0f784eb0ad234fc8a0813300ba4aecc2c96d508ce174a057cb1100020cbc08b80af1ac2243401c83a31cb102be61f81e3041a130cc2b8c43022e17f44aa91dd12a2244443c8953126a30ec0008b11015e1b54094832f0096058c9038a9c82c71d640f1809d0b6a490c068825d014a06d40dc906909825c142ae845101b614b44578494822f0004197921d24760b5ca978117286d02be61b80ad03c604a4197804b0bfa36d44a7895500de091492491dd27a602bc0688b89012a466c0b196951889083614580cb140e4eb20d7c04b08b6320a0bac04b2c9d032e05e80cb09be325a065c0bd01960cdc19340cb817a005c8df40bdaf3205d40009799017a032a0cfc389152a063e42c822102fb008cb7740bd816e05f405e84c30b2e5d520bec4c309c2132c55c8aaf003e5c9a05ec0b7098602f41c88a952b764cbc28a40bd83c2209c197804b07ae239443e886b0179032e05b979900020cbc0258175066e2cbc52f977326fe239443e886b0b7e02f604e80bd02fa032c07a827c82eb327c05b8abb098635bc2658c9b0f5631e200bc4c30a0d00067ff8017000205d4261818f17de20cc27084cb2b4a2fac00f86fe831f130c27484d32b4a2fac00f88310dfd05d6000801702ea001c83d4175833e05bc0c78001002e008c7ff832f009614a41f995a52cae565c37b936f066a0d9c0ba419f876a00020c7c001002e3ffc2cb818f063a41ea0c7c0010b6a16ec5f784170309000600b8ff7000205d4055804b020641ec9bf88e510d60e4419785290b220ebc0654175ab0a2e9a081c017016e2fbc08184df031d040e7ff832f03ce043433680230206067c2954103816e2fbc052822a8003008c7ff832f02ea04340f3866d000205d400b81032b4a02dc5f784e9031e3ffc19781e7021a19b4011819f824a53a20bac017020656942708017020656940ba8d6f157505d600b852902e9040e00b8fff0096007c36b8703021e130c5f78103033e0ccc2f48a8a833f012c50589d31575040e7ff801f0dae043c38184c3002e0cbc0c784ed0dae43440f3810d0cda008c05c97d0802f) (ReplayFast.packedGroup 6 0x5ca40d081351042130c04a91d1040e0ecc9be8a76840f20f402586bb274221741e341e9834204d441085070986234c1e68017009607a404a8207259a1aac105c04b0565081e09a81a1040e141c26188d3079a005c0258221071a082a110c1351042141c26188d3079a005c00f82370dca012c1e99081225a3f2c46e86390bd6223c8f686890cb2195c1db820ba41e3062103c507098614dc4698135079a005c02583b321dd07a628384c30a6e234c09a83cd002e012cb4490ee834304d428384c300964dfc4728391127504d629b94d302362a7404e8c450b7e007c02585072dae52e4261813507120e744e78c07187e0554b948a3504a6475209ac01f0236563cae4411b87660a4cb44835103f9041e0f1830f016e30fa081d08d0f8e423a06bc4c30e05023e0478d65017a023cb6484c3016e2ae40258c4101ae3274083937f1276239206bc121011d02f68df80bc811f040c55c80d7011e310206bd6210236003464d81031572325406b92eb193a1cac3fe860b1835040e64d80b7020604d41038c950096068209ac11b001a02dc64a838928b604d2081c0d7020632740f4820b0001040e08d800d193602dc64a804b0b5e040c1c4900125721e9c62083991835040e06b820b296e040a105c0d7044d081e06b94b68343175c62040d7865e0d341aa8c411936035c0f0804b114e23944ab811b001a02dc64a9591026b001c64e411b823613d408d8c950096137c853411b8236105c64e411bac4231040d08ab90236323c02585ab026906860259343193a174408d85a7191d04d60ee8c1307820e4423f8d688237046c2e197592a6602dc06b8c408237325426f80bc820f0e246ec933481af023c55c40838e9e53ca01acb2916225a1cbb9933c805300d40d08023003e52e4283805d28865b6c0cc96d7006a01dc03a823712ce177c2ed820b0a4215cc0b28d0b19e200a408380d7189a4b8c22e97e701064beca728637023625fc1018fb9111a248c4cb8fb08237515c4418f73201a21a480a408385d6563a01ad5b7010600d46b082208107007caae403580ba066401a84a70a0d00d603b807512ce017401180350bbe176c0b293a310124e2a01ac05d0332109401a80770106539432881990046101c3cb812b003e52e45df856d264210847d7408380ba066421280352b6e01dc03a8967136233d48898220806b01740cc801f2b6e259c094890d2dfa557438184a71a6e00d4b5b811a806b56dc00f89092aba259c02e81990e06129c48696d7004612bc92792570f925bf4041938b24764f544eb8521159e04a469b8135204a37d41118303006a375cae786372aea007c11b86e5298e1a5cb1b83391192232c449896d130e331c343860f203100d6181801f046e00d431286970b36081c44988c92c6e0ce2041c0832bf9089e0f3810d2671088600f826a834301740cc86d5003e141c0118075034248ac29f84c113621e5ca0d41a180ee01740cc86d500464f9c26081a1044e101c110422780ba066436a93e70982008c03b81a1219a0884a7282950ca2022420185550a22495a0d0c1a1123a2262110d0cd091d082e02e81990daa2474423867d0082008c44c419d80821b5428396e681ab01740cc86d501aa067400f805700825b9a0cec01d01a90666a9384ed01890356873805d940e20f406a805d080a0ddc380826b03de314c2898959029103561f1883d000a035400f94b90e02352c9808e152b5a005a06ac4eb026634fc06a816d0d6a11a42e940d5816e03542758133000a0f8c41e94b90e02352c75a936504b2005a08fc07703de01d4a1740df809601bc75a824301622c8c4c28b1081ab07bc27597351aea19c406a40c7838e065a062c703018e0664062802b01be052c020969d0999031606387030aa24cbc9f280c70e0603140ce8293023e082c68488eb0d69082e51a886e823f031c149827f0a0e429c8a38703018e0664acd9805033a012c1fc83fb018a4cbc3728293065a0bfc16d8379023e54649c9820b274653ac21a843d2ab6064c754420b818a082c063838508ea281c2ed411fa28e0fe41fd80c5018e008c37294e903ce0f7c6a38ef5023e10f4aad81930869082e0638cb4833b031c1808199818e066414d40c5818a451a0ccc19d0332011c06384cc833b463c28382bb0b82123480585070576170424685970415031e063819d07ee1502105d0a70e06141c8cb82bb049a08e476a885f2089067628385c1018e0aec8c740c7818e067410580c71f520fdc6a096a48417031c105819d860a3ea2063c5070442031c0ce97a0844303d43818e49033a429c9f2932f200e052c01582210b8218d412683f7280628d49838a2484431c0c07a819d2a32052c0158221228e59346d781ad1e02457c334842f2f5e51fa110d2f70e05083629e950084170fdc062c0c71ea238e424880c4818f031c38142098c7e5d2a0e7c83d0c29037e14d81cf05d6429c0158ea1003e004c9978279235a037c0a541cf85360a54015801324225ddc764419384121abc449861907fd058e2848704817b012c495408f879a05bc025808f192a46fc4e085b507164cd47158c1b03f20002047d657013a0f340b7804b017a058c1c59335183607e400084cf0156023a0b1c0bd2cae0274025937d26f6023e5d280ad011e31da05ec3cd017a17340b180b5030f0d44002408f879a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4c177828f2a3200f48e18ec32ef226340248f692742482c04096bb0a4214f430e86370cbe39ac0f98d251db21bac1f6870d016a015c99080b1046219ec018803b100e4f3201ec28f05de4e4c0d88d63286e00f4018ce551ee63e047be8fb500620a7c02a403d83760a3c6b19437036208f407f93932a3200f4bbc80491ed24e8462e853d0cbe081432490632026413cb519184840b1bac05a94b924e900f66b194370c7a00f4886858b1d0a081420f888d23c61f4c32f8445042e40e211ed3931ead06ee02581b1836206ec177823d04824e4cb87424185e2608a11ecfd10376430c0d880ff05de0a3c0248f69047a09049d0853d1f0e4f3444690bb204e42e482b90b71b7a42c2120cd63286d08f60dd93932c6606c4197820d873a0ea41da8a5f165e2c14588830f0b9106ee97b93930376590c0d882ef041906ee0d882ef01fe4e4c0dd820d8056608a0ddc1bb1d323a342418477047a429a0ddd0870886157c85341b19fa203fc9c982ef051e33d4a8c814f036226341d781bb1c8a090410683e4875f345474d820d841a0eba0ddc0810936223445c81bb041a59441d7c64f00924d8469a974721a21b2c963880b0e4a3c0a0ddc24303760c0c18b83b083630bbc9c980ff029e06c211ec41f1d1d06c6b7f97130b42107cb21414f80563d5a07fd39305de0a3ca8c80ff0362053cbbc8fd105e20eec12a823d07820ebc7c643c1809e0ddc853848708e10eeeb6c8e98875f431c82c8663214640a447d897a829f0ebc9608e79005634d40a743afa16a123485c41b1887642d407fd39305de0a3c1d782f103625de44c6808107764bdc34b80ff016a4c848c0905f1dba3ecc80791a92d4617c4825943722d90eee97b979083630bc41d7939305de5c242ac81b114c6076c197839d07525b4c5838b150b922d0a1dbcedd234a012c2229152875f4e4c21d83af0056198c246847b19b25de41db804e875f0ea421d9393051e0bbcb6983af2ef24bdc331804f08f60ede12d824f1ccd0ebe21d82010ab21cbc3469319264220f49db4363865e078ca7085f91642297498b8b02848b13bc98f883a829f533c1b18673029e431c84690bf1f1a3f5421d96ab0cc6236484c414f848a053c7c4848d1f050916847848d2181053e0a7908920d623c47f488d92179053e21d848d029e4b04833974706060912011c02327f9047e011811e8733008cbb743858046495a019c0230065099e011826686df008cc0841678046059a1b6c023118100de011803686d7008c2564369804615f207dc02301f50d9e01194e28693008c2a14109804604221a3c0230f210d060118dd08673008cbe8431f804635fa18ec02308190c3601184fa8613008c2b8430780465cfa182c0232e050bae011904685b3008c40842cd80465f2a15fc0230bdd0ace0118cee8553008c8bd42a780463302152c0231779059601181648517008c77b427d80463ca213cc02313e909de011873884a7008c67842518daa230a122c70f114a503a11fcb3314c22cec6098b12847341bc7e682511d1908aeb538b94839b59fc15888a906ee007c01c953d03f64a443b381cc844f46dc2c94223af7a08fa0e9c2070cd6074a110c135011d081e18691ac80d320dc6a5927925de01a20f4c1ad2b1905b6b6b869a80cb04e403240af809e3ba2031c063067e089a031c063026a566c0b680ae80c7045c1a18063187e2a740f491dd12aa05b4c2b967282db04d40628767069205b20f4c063153a07a40378c3f0096031404e913f036a081cc2b963101ea0cfc0a5420780ae0d2478841e98096490a031c33f00c604d41e68775040d018e1108063018a04d4111816d80ae20dc3cf816d00ae07a2113c05d0ad1088e0948c9703de01740a64221826a0f343b38207815e0012031c04b0d56081c1e68135018a0cbc05780631389081e10384ff00961aaa103c20700960f3409a80af0d55081e1e6804b105a068410386cd267a1ab454a4207840e0cbc062804b105a06842f481350be6008c27f82230ece0882111c3cd009600d41988a8a844320dc3cf977d0d2a1a3c37d87b32dc9081e41681a10096483a0f4d77d2ae2052a0d0c1e9040e0314b6481a0840f130c0f48135165e0f340258207065e0cc406a8bf523765cec35690c50d1a326454a933c840f07a402b84c303c2012c1ec88e510d6088464c82070d8638ac6498c8513f6106a110c04b111202dc63d81af1579081e0258c99034253d20f4c1e9026a0f34057804b016e32640d086aa83d307840258135079a02bc1ec88e510d62af40d78c7b03d2081c2cb841b0b7628ccb9484eb190a30042328ec72b31081e0258abd013a565c60f839d03d207840258135079a02bc1ec88dd249223844628b2f2f8647846b682cb175209d4154911f17e907a602581e1026a0f3405783d911ca21ac55e81af18f61b5404e86552b2e307c0f48429175107a69de84c3140e068626f8c98826b14dc0d08135012a5a2404e8abc826b14dc4698c9f026a0f3400b804b03c2229c472886b0a0e130c00f8e57019d068600f94b92dae04d441081a103d2043c51a86c5040e0e2405b85070986234c09a83cd002e012c1668a76840f007ca5c96d703d228d4b9481a1026a208446983cd002e012c1e988dd2492081cb44829514ee2abc13a91ee840f007c0f4810f0da252e4b6b8a350a0e) (q (ReplayFast.packedGroup 6 0x1fc07040c98aa21ad401c929126c2389cb6840af813637ac4b3983080ff026c07c403d832a566c01e807f2e36090c05781e30be60b0c04d801101920cbc1498df500961ad487884e5051a587c4f840c9819200f403f8243015e17cc161809b0022012c35a8d3f21e20a4c42c828c819300f44ee807f815e065401e8011286e01fc948936102620d0c0b6867903c60b0c12b80c9038a27c20b6c03d0586026c0ca807f25220d0c6d6816d03760d2453a41bb813601fc6d68ead007a0b0c008819525220d0c0b681e9212619ac057838f16ee568416a911f118e2e4451f87c505f6002a0b6c07f067e4a4203fc195007a026cb6b81bb107e56749ef8d97118605b40df807f0da20064a8c9654837700442a6803d0136012c03886851dbe37ac8b540af832a00f404d8011037649b42a681c903a6043c75a804b0b3e01c434280ae83a7072401e82c3013606ec9369361013e0746a8c829a839300f4b8d82430586026c0dd926d032a5ebc5c580ad013e29d402581db00e213440d69093013a03344338863120624f4ac3821900165c945c841bb832a566c20e4195a64620ea01ed323007a2bb40ca84e5009506560dd8a57032a50a4570803d15da078c00880b10096527c4a9895b126a231447381e7021a045c56e82d11fce54ac1c6800b15be0f741cf8f9f0b0106ee0ca942915c200f457680110162026c9e594dd15be0cbc16895bb05aa20241c185cf22f9065641d816f813606b49f0403d813649b441d97af15ca02b441e804b032a00f40038a11036203849148aeb04ee60142bc403d813649b4a14809b24da20ec41e804b032a02dc91480e12f5e2b940568ae1002202c40b78adf007a449cc0285792a722bac88f8adc807b026c93680b701c207bc57081e11076004405881152e4a40dc57582d1007905be0f08392813700441c481bb016207440e9816f02aa07241df81db07520ed441d8ae12852209c0eb8aed2f5e2b9405692290576026c1309283065e047439581d9ad3e002a0ebc1bb07520ed4a1481d32dea07420e4c3a903a2074c0e482bd076a424a0e9c1bb07520ecc07041d1875206ec1ce971e839306ec16080b52b360724b7a841c839306ec16080b52b360d7c0ed816f002202c440d82bd07125ebc02582bb098a2a3cb9292830e56449a0ddc3a924e60ecc1ce83b505720b0c53a909316ee5bd420e97af171602b40dd81db009602747608071141906ee268804a836306b4aae41978f4e0f0c46681a305424eea070ca57057a2972008c01113160d54070412d825a02d2070c197263e51140d881bb01c25fb20ddc28304520aa2070c0e1032e51140dd801109e906ee41c92b1199a547493c81230cde474c345804a832f06c407088a124f2065c41c8ccd0c5a549414182a8832f004427880e11142065c0e3930b2ea20ad20cbc0e10d46065a0d8c79d01c303840d882e9052603840d882e905da0044140827f03fe23a46918ce483675fe426641b180220234bd140e181c206c417e40e181c206c6326873703a6120481e40e18362038417c828f076633d400a9577158906c63a183b505f10386008808d05360bd407095770c75038614a828104ea5a248cd80151aca004433580e12a6e46ec0a680f503b207bc7ef94f7016a21d455f91f9025b0b1c52e4011856206c402b8295293206c437d812d0f1a1e549eb80112a861a5402b91e50ba504b602b86fb0366007441b84c7025906ce454945f052902ee09d8143238e619c05d8375271904b6946812c8363031426d804a832b130c268861524122b920afc6e519965784570410b818a023207fc0ff137e122c75e40ff937e121471c40f18d823c744ba926a810b0aac6f8407d806203c49a1958f01e24d0ca8c8833006228443a78ddb0e861cec3a6808503d201f490186050386169416685cd249a5a9203ec0f100622844ae380f10e9e4d0c07f8ddb005602143a6873b0e86546403e91c30096168203ec4a70b4a01f207fc1e909dd03c63a78ddb0e760bcc042802b03d206cc27a9669237e212c8c99147091a463c633895f2d4902160038084807f1c4401f8462810b00c4149810b2a321d3c6ed873b0e9a00ac0f48031010a211c7f280ff0faa1f6c29a82bf0ee20a0c35c80f100f617640af9267037e163c2b080bc82bf20ec18a40ff810a211c085874f1bb600ac0f4803102be20049eb87af00f64fbc04291670e9a1cec7f2874f1bb607a407f840b2502075c0e8415fa7de1cec3a6802b0eba1f9c419840b02be06544ef92b6832b46fc27a847482bf09b473994451076533a085c74f1bb60b9c39d874d005607a40188d510f623e5cbe1838106360a1c0e4830908060dbc16c935d04fa3f7444f8535021503fe0f4853506ce0c7421294c7021503c6ac78df505263a2413640bda38602f2040c2c529cd00c61d9803080ab470c025403d82ae026a018c35100624bdc1da83a9051e06c4040803d2726091402a4081806200f40d880ff27260bbc14795190102015c07884eb00961ad417194ff02be474474f8195049a1f4a0cad5f101b200acb56819523061f0a0cac1ab0fa6221c82e40f18df600ac2cb930709da03c498f8857083a0e24058839d06c502069c980559e02012a01ec031005606c407f82ef051e546497b8d3129d6358c01e83a9107500f60f48194806306c40dd823d01fe) (ReplayFast.packedGroup 6 0x9e408a81bf0ad20534b1c93550116038c043883d280a566c21680c10372470c00f81fa818300e439a81c1026a4bbc1164087806e04540f7811104f2022c07181bf0ad258e49aa80c10c1a457c0008086818300dc08a81ef022209e404580e30b2e15a48be814d2c724d5407a80b70bfe13bc08f80c125d64c246be80ed23860154000973d190630e45588c7d1cd2077404e8157281503b621594490ace1f743d88720818313bc08f8037022a07bc08882790116038c05b81bf2c724d542ee81690856358413581ef006e044413c9639016e090c06080ed028905a622f8569016e470c6858ca5015e09ac1218144823f00dc08a81ef022209e404580e3016e06fc9aa8a5529d660b408f85dd1a16117c4058306823f1a940df935529d607bc08882790ad245f408f86e11975047e52a960b123a02243ee829681c74d540f780b710725b240ad9577039a13bc68581210bb9022e17a803703de04446fa8278806f07bc05b81410086017401b8d47204a0454a1d97a906da0bac27796d508da1524306951d0bba200c400830701161154b3695ea811713bc2e6808d175e4a7485340378282017433e8043016e00dca8e92b109de256404584bb022a01e402f96e3011a17742c182c9194a228436e816d0319022e01b92b10282072c33e80b7023e05a408a96950bb900de07181cb0282017404681370cfa010c0f780b710062014420883903ae00dc0ff84c1011614fc1c2805f26ca58e40028259000107fe08a804303de04dc07188050282075c01b84a70bfe19f4b6e89b0806f0c14030803683af20e44208833100619f4021805d011a07bc05b84ef0b9a5b547a8895908ce04542ee816500c2017c5e1802526ca14a20adc15b0cd219c43cf41d38d26205a0e4c00312cd0716664957d0ff6192a0dfc00f003207bc13c41bb835a023427a8e38835f16ec8944159a7ce05620d3c2c52bf106760ed81ae82270e3c08940cb879a032a0b3c33d02cd041e0f08106832b02dc03d4191ab363a2a0b7c011285905b6252803282bb0c9cc2e41598cda0ce20a8c4dd12d104ce3c78368826304341a0411786a20d341aa833f00065cdc05b84f5237e3fe41d9831505265fb4025942d2402146434286610169000e00181e706a2064201dd5ad04863f12001c11706aa000c1d984c3185e04340d380b7033206749384003ab3613641d98c2f02ba05840f480b7007600cc001809f15aa42d201dc19915262602001c0c5021a566c26c83b3034e0254372832f016e00cc355803b0142066400196e30df1000e05b810d2886069c61781810d52187c35a920b000500eec2b820a8007000cac091192ac2574c01d87cb096104be7a893a1228d03ce0f0873081db00ccb8740e189d2104cb8e40c9a36a06d42fa40af8dc2591204dd48d258a02c2011c6df004500f66fa81fe806700cc19f809b006602bc064819501e600f40708242807b026c01980af01920654079803d01c3536c21c403d807a03240ca82bd013600cc05780f301c21b4c087841d0c3a18a415288190e06130ca5c8677081e012ca4e8953129e24d448c8e6506464e42070c033013602bc064819501e604cc14d809527c21c0c26196d7007a08bc1219429057a206c57b80ed025e313cbe1838301c22c640a881bf0b56056420e91b501ea04c20acc03d0192065415e870309865ebc48d8b128263026c019819501924f8405780f3285216ac099881b007a02ac14d80950e06130c6e58a2905461602097c09b006602bc064819501e604cc9f09429103600f405582bd0536025414982751bea1c0c261832f2ada043c20e81e3284254ac086912705fe1c9c2d98b73145216040378f9e81db00f40648195045e090c15e809b00664f8405780f328520a4c13a8df50e06130cb6b82cb05ce03b432997b72c0a165458c87a5025e55b4b8f810f02b210741b881e30a3904be6c38d19288103ce14d8df5052652e441f88c306861b4c1f0956d05ce0b6c16e86530a0103260ca80c9013637d414d92452b3603cc019802b01360a4c14d8d09025e012c17f82db1e7e07a406480af0262449c0b6816f00f657920b7c0c901c250a4099867900660cbc20e958b2bea2bda0b6c2b9007904c6079804b02621bec26d80c4826304cc019802b0022026c149829b1a1204bc02582ff06f63cfc0648679015e0cbc09884c30dfa57043aa960b04020384a77807b083904ce008854c82630314382883d09ca1072079c0110d6903a607493fa819300cc015809b002203241498df5021a0bfc07981e701f35a24050825327f61ad468482db05d602dc0cc40f38d6a5f52064c3ab107502be04d829b25ee02bc04d829b019256741e340c9813602bc93684f501923d5c2a540c9813602bc019829b009204ec0a183ab135102be019809b053601246fa82931076094c97b8703015e22ec33e83c7038e050c02d8589026610cc30440af81360a6c03fc0491bea094c7f883c68067026c14d803300fe0f1a019c0af007a0ae404d82c1016a365c019863101e500ce008803d057202c415e809b058202d46cb80f9065a00cc57b875b052604c406482f9060203b41b94131809600f415c82c1016a05bc33c809b1b2e00440588727121e4b0c08a841d00ba052a019d6bd1c4e2164335803281f3026c01e82b9058202d414982751b2e05bca14971f1b86))) (q (ReplayFast.packedGroup 6 0x740cc81c9006a0114017802900761fc4c1c80328077072401a8045005e43fc0e48035008a00ec35c813b028600bc045848e807700bc14a401d803a00a4bd7883d039200d40228d3f005e043c977965300661fc200ed7af005e007435a829b0656010201ac02900f2017cb7191412b3657bc019803b0e06090ca5c84c3283a00fc02b81992216510c22c82c9106202c401a805b291a050408c405b805200ccad640578e06130ca5c80292b360174275810f2fe20cbc0d480eb01bd00fe01d8703005201e402f91412bde00cc02d96e3005e592c01f883d00ba13ac958938d08ce1fc201fc7030986090cacd8029221620c4ad68034807700a403c805f228257bc01996e31a7e00bc00e921100761f1401586d300ba06641648211086e2a6c78a403b805e4844014807900be4504af78033266600a401f802f003a1ad414d807900be4504af7803b09d6010605d829480771bf437d8029007e050403c805b271a00bc00e86b52422017c8a095ef00665b8c0cc82c902fe3844859803a807f00bc00e86b5242200a403c805f228257bc0198d3f04a65b8c02e81990daa0b2418281ad007604f40458f14807700bc9838f14805f00a401780411a7e0724051402f80f60194017803b0dfa1bec97b805700d200ac0f48029238a1ad401f84eb23a200c417f800319ea49c49b38195256207bc0748e2f2fd100fe034800300d200c4017803b00ae1ad401491c500f6019437e86fb25ee01a401581e9052621bc01f82ff1a123cfc1bd95c12c1651fc34690b480f704e4034406580d200bc015803b25ee1bf437d807b006221bc275885d259a22d409c8cf500ca48747a5407b80d200c4017803b00d200ac97b86fd0df6026c42e813919ea01ec7a5409b805e00ec02b806900564bdc35a82931a1237d401491c50dfa1bec0f484ed02721dcc2ac855705fe3cfc1bc837b2b821c6cb0581c301f251fa01dc069006200ec0178029013603649b09437001e47ac780409b813603660e7806910de00ba04dc03b00d200a40179291062e1ee41498d9f00964bdc188403bab3601a401880c500d200bc0f48a07022e00fc01d93dd20f901666228c99105a068201fc02910de00ca01dc131005e01a41aa92f7022e281c0f4803b0056191c33c832f0e0a572c40c8059007e068462240599d5a40847e5403f81e600a450581032d525dcc3c18e9b1a26163201dc0c500521b5c36a816d2b96413465395b3212e0e444f1402f80d200c400183c700d2000c0a3833f2b360cbc0178703098622dc01f841f0d16165ca8c81e900962a54014810f00764b34116403f805e1c0c45b803f00d2000c018959b065e07a4014810f0526544c02c815d08365e4202cd63305223ff412682ba807f01a40018147027200c419f83552b3607a40148ee100b2026c01f870281373ae40b982bb0f962ab45488adb01ba2af201fc069027201647268ebb028e000c0178ee1007e1b9404d852102c5026e731819313aa3afc06d80d905ce03bc865405980d2000c0178ee100b2026c025848d09060314bc881630a425ac20b1c8b703d2043c2ef409b805e01a419f8029091a120c04d868b018901660f480692b36051c001802f1dc20d5419780292ee601643e581631cda3ff420f8e6e82c7051c0f480692b3604e4001802f1dc20cbc1aa80590f8e1f2c0148b0f026202c440d97730c7a02540f984f9112e1afc26d80c5019e219c4c781630d163b920b1c3e70cf6222c3ab8780805f01a400181472b3607a4014802f02c62c3c0988e8d2ade3a620b1c02f0cc6058c027824f258211dc74741639cce11dc7314059805202c4bb98b0f14de2c8426d813124864d14734402f80d20cbcacd8355067e051c0018163005e07a4014805900d2566c0a3800302c60cbc1aa833f005e46aa02cc2552ee611148ab402f83d200a4027825522b202c4bb98b0f088e04c402c87c702ca29740178a5882cb076c0b2405983d202540148b2115fa0164b9480ad1675059640d87c707222bdc3ad8781132a255c49c86431cca065458d416380d2000ca8c814700620cfcacd81e902c6090c0348003028e566c0f480292ee62c3c09888ec82c700a444e822d1ffa4bbc9e18a94828f01a4018945300d2051c018959b065e07a4014815d2cd601a40188003078d0576025815c828f01a4018912d1d5a04e419f83552b3607a404a8029107a02dcb94819503de546421692ef045a00cc73081632e4a051c11f811d02ca10fc88d4165805237845978a5f20822c9a0b1d3a123862be2098c029259a00ca04dce7f052101a604d8057106e4d3c04d805700d24bdc01c4069906e00a430a80690d2a4a4410387670f361c640b1409b917e052c08681650052026c97b984f0071026e44082f5026200a404d41658dae07f4a0391fe826300a40198013005200cc36b90d1000a04c4088810f03d23a5c34880490b96177c1db41318262028a0a6cd291eb505160b28226826b027c553411f813e29d2014c3510051030628794c7018100a6014858481db553c866865e81d756b4a19970e81cf22b412e800481c73b2cacf8e3a8183013c7ae869708fa462a045ce1117ce11849fd4087aec6007eb1c8115006e4d540f7814d22fa15a400f975918a64ad4baa8e25000a0614000808723864efc075966d0a49021e52a871301cd007e0f780370222) (q (ReplayFast.packedGroup 6 0xd20dcd31f00c906c60188f22835b286439f8d8c835346ec00988d68343198405a4003800611aa0ccc0030455023e001808e832b000c0de4193800611ba0c6c0030add062e00184228313000c0c4400d8006003205ac0030169060600197c482ff000c47b4175800621d20b9c003294105be001837c82d3000cb83416580061a7a0b1c0030a8d057600193f2829b000c2e64147800628120a2c00329ed02060018080827f000c52a41398006309209ac003116104ce00191be8263000c28a412d800631ca08cc00314a1043e001872e8207000c3154101800612da07dc00302dd03e6001973681df000c37140eb80063b32074c0032ce9039e001962e81c7000c94e40df80064bfa06ec0030d49036e0018c3081b3000c5ca40d78006312a06ac003155103160018c6e8183000c63440bd8006319205dc00317a1028e0018b828137000c5e5409180062a02046c00316e1022e0018c5e80f7000c56c406980062b5a032c00309dd018e00184f480bb000c638405b800630ca02cc00317a5013e0018bc4809b000c02784f1094e001c02687df09aa0a4cac786b9061a02f2027c7df0b8a571a026c00309522a8c2e284f0807f42e4027805d009a00fc02c805b091611fc853909d21760fac44d83e921624254386806500c63f42032c0031d265394277861f095638449c6406383e6196c31c861b0be21af4446405b807e013c02d8f1e80bb143c01f405baa0e012202cd0b7009f0ddc853848b03ed00fe01f8377214e121c85a403f807e531c024403f807e3c7a024c04d0006012418a840723ca04e4018861f0c420f1c2e893b3255a07ac42e85552daa4fec28f88050516109c0c0404d800652343ce804f008a016407a82fd27ce005c058826b062a479402692ba80b3013c7c381152835013e3ce8041a91a0102026c6212bda0c82020d2c50ac900fe24990b4806b000c18a402f805e000c16282c3155100be001812c8053000c00886a4803b0d543ce4017a4221792009c08d0007005c01f804d005200bc14d8013000606a436a955d003a00ccbd787030986566c1c4829504ea0cfc1ce8d8104860aec01a8040803b004c00e8029067e2602026d6d72972004c001959b005e0a5413a801d00524cfc3f881f5006600440588d1b04fe28d402d8040807f00bc00e85d3003a00bc01483772a3611cc0198011041100ee00f814a8027001400e8013005e174a009c03b002600741bb803f04ba00a415d802f009a143c0a6404d805e00a48c3879d0cc900fe0098377002e007401780290182013c80d8e3f12d500ee00e8017005e038a01cc79d19a649e42ef81450bb5004e00e802f00521c0c009803308e5007600e803f0076005c0148013006600e43dc9291286e130c1bb964300c500e600e803f0076005c36a802900720ddc062804d097e070ca0289dd064d013633483a302660ca200ec01d005e0a6a00ec03f002e0e2402c801d0e064b14345804c803b00fc00b8059003a01641c4803b2e52005c0148327018a129c8e1804d80765ca401482510099016601f801700524b14002814b124e0aec4ac854f0a8a1484107404d864e05d201fc03f01ae00ec01f8251009a5ca4197802f00060174032806900b20a6c02580f307120e7403d808b07a230fa045c04b139d01ee54e952d156d01a601d803f0daa5572032c59708365b4c3a797b080bb00ec06284a7002e00fcb2f802f28b2013469284932cba143c1f589592d763b644b08fb51caa45647ce405b961e0d8a026c03b007e5ca436a802f009a129c001955d05360a5402d85df022a0bc43b9405b802e00bc8e1804b1e290136381803f807e0ddc00b802f053601341da805a809b00bc14d82ef0099016e017859900ba00a401d805b238a117c159803b005600fc275837700b61ad4017829b091e12ac0c58be7027e458202ec02f007e0ddc37e803b0daa570414a8091153600bc247405b80761b54017878d0562303201fc03b007e20dc904403f8076005c36a803f262a0e8c07d403f805e00ec062803f053600a419391c50006005c36a82ef0d6a00ac9b38201097e04043b992fb0ab2155c14c85db246e15843ee403faf5e00ee0179780806b4cf452e89cf1641007601780e71e81005e00e80052b36007402e81990daa03540e48035008a010c0148d3f005e005c01d803f17ca04d41fe8c1103620a543588c6c807f135c062803f00b600bc3f88b350529016e01787f12a6a004cad6403f89ae1b5401780290066071c0d88295233609d4a10824b0026446201dc01d01aa005c0e4805d01e6066436a8035008a010c00780291a7e4504037802f007620b426b803f066e0aec2fe89511306016c01981c7079e06c465295b1233651845448a6f14b604a43d38a210fa243e439391331b49016e0e4803b13c20e24ac740578b6a1f8201fc05d00de00fc1ce958e807f00a405884d7005e0b0c01f883103760ed412192ef06021eb4298403f986a335c99e403b803a035402e81990daa072401a8043005e00a401f803b006606c414a919b04ea0b0c020ca6916b2370c584403f97ca00fc19b83fd2be500fe1fe92bc807700a400e805d01aa2f9400b81c901e600d4021806f0076136c569924323ba238c1eb8819223a00a41fe8c2d02aa4c442dd8b3119ae1ddc138403b81e60cdc4138327057629a485283d6803b) (ReplayFast.packedGroup 6 0x19e00684e100ba019c008804d015a032c08386c1013e1bcc54e897d295a21ac46d8c39019e034c2dc8479036a02ac9a88b89014230f2056c00d00ba004402680ad013e0062056c05d00ce0fe40068011009a00b40568013017a52b40ae90b8817b13841fb804d155a1b04b3c81ab1e9a25f4032886b094e3b3c06740ad80ba019c1fc80b711ae2a8204fc4e10d821db202ec0cd00ba02dc09c80dd07ee03b2045c0650829019e0338011007d019e02e80111d190176016805d1072048cb9d801300ce050493c91d30475019eb9d883903de00b41aa812324f208ec1e2969880bb00b400b813901ba4552006c05d011e027c00683f9005a01c405b80d50246027479e80671d6d0176026805d013e00342dc808f07f2136c0168071018a04e440d872b2b0e2404482892d132614ec50f94c101ea0cbc97a808a813f027c05e804d00ba170c05680dd027202dc06a85bf234902b604f80bd0b865d6204fc08f09b602b409c80c503de02dc2b9802d011e01c40268087013e035c01995b12b06071ca5e40d781aa0174016924310ce218c451893d26a640dc22880df0cde097ca228118815b02dc06a8157009a01742d581db015a00342b9802d011e01c400896c90246130c04380d7013a4c441c487490d41035ea5680d502ae013402e85ab09b60274921886310ca24f443c92f102ee1d2427b80f52e6658541bb8556819b037409c8ede815b14842b9804d016e0c2c026805d0b4614842b9813901ba02dc0268d0e813f2f7c55280d500ba035c05e80c5013a076c40d80ad0432055c22989411286251c4c791dd122a247c43f819d019a125c25194c904ae096c3fd87c70efd00b60168775027202d458884e701ba46440708b17016a00b43ba81391622027c590804d1636332c57084e71b9e254c48180dd09da057c2078427084a129c2248fc307ee557ca2084572889038605a802d0eea04e4588809f1642013458d8ccb15c235dc58986e10172156c15a8d610125027e05a802d0eea04e406e947c805b02c404f80e100de46ec05881211642027c0c18b1701c201bc2598a5d016a2c5451f8b19005a1844581402d938e272405a8f65073a00b4570409f81622c6cb64804d1642027c52e81db03de02d40b9809d30be242c05c86e126f22c0a0c1c0b10eca02d40c1892f12a65c740c8418381621d940c18191963607bc1ab418381625d8427b812b0ab602d42f981e32e3a253c4a8893d10f20384090806f16423fc452e824725e22c642858b15032214e41f881831606332c7b28ae0832303d4058819101c201bcbd1419196360d5497a418396221114070cb110162048459080fb016a13a40f180e113b65d8420784f70b3a2c642858b152b22254c48181830895038658880b101f602d441485f3162e52746bb80e112a62c4c055893515c2024c2078d610f4239920c1c121164202d4bb084f70b3a2c6428583f91629057e0af89db0161057e58885f302b6057a0bdd5e30a190586031802482b71dd40ad4149888a149a097c7592bed049e2cb88aa821f0e5c2bb40a78192029c05480bf01ee13f41fc8063025d025e04e809682130d64008409380c651aa026c087009a049c1da92b52f2e0424026860110664d0c17f8fed2cca0a6c67a809306324682084d797256a17143008833268604241d697c907360bfc3f1966525d24b5467a8a870ba50426084841710664d0c1da82ff0fc6052408796952b1233d49744149a56a17141da819b10665a544db85a082134ad42e284170211013602684b882130e9c4eb83b505fd013695a9797009a180403281090a6a4f140a4415b8d0a06820acd3130aa9049e03e9694823b3a4452640a18b8e07ac30381610b8e07ac1d981a510861fcc05087eb1026339a03dc28f0c05016e68a8fd6806f4e7c1f882cb0fdd00661aa80cb00b600640f797592d9220e4b9d80b7287601ec0ad80d1006e05241e2812702f625740c187cf0f3a382415481df00ca1edc2ee403783de006401b80d18296044413c40198022048c00c80211a7e01ec8ad405b807607bc02d803702b1016e0f7907500b501eebac856b025606b202dca1d004201bcb9d81c305c2016c1c4801f05ed016e0f78021026204d4b9d81c30c265d642cb96c9098602dc02d8b99155a305c05581db02aa0474069405b83de008409881c32eb2165cb6484c303de02dc0f080d100b201ec02d80ab128a055408ecdb910c603d4124811d029103460f097590b2e5b2426180b7058e20ac9a380d111ca44a4542413182460722065c04b011e06f464c80b703de0644622882b036204c4065819f2e76048c5fa8331165e50ec0e0838503862a540688ba90393008c13341c386d640d20e0c1bd193206c401d400f801e006403a8278833f06f464c8191188a04c406581b1011e20ac05b804b193e000419b8b2f01662ea40cf80d08197130cb6480ca826304c40c88c45011e28e4472886b036206f464c80b7157a012c0439139248506c60478355193e06c43408351165d06fe04e9243099e029c05480bf09f906c6025813103223114047832f1472238c4bc81bd193202dc55e8d8b06c212d463d8ba9263e09d413f8dff183d064604781bf165e07041ad8c9f0d0206440de8c99108202dc55e804b013a06c497641c1837a0f8c64c41bf837a4e9c64c41bd8be6012c01a41bb816e)))) (q (q (ReplayFast.packedGroup 6 0x27c04d80b7012202ec0948345018a013c0ec40c5805a02ac03a87bf0182027c04d80b701220e44051808d02520d1441081e1079a05f4b4f8057001606041c340c1805a02ac051808d068a1efcb9d876701363bcc0be80368147028c05d8333005a061c05540a3860600b4055835d014620e40f781d3001e08d410a40bf86ba50ec0e1838501a1028e3df802d01560d7404d803701270e7414981fd0535013e9bf88df1306078404981132a72013c051911f011900de0398057006e04d45cc80bf03762a1205fc05909d2086a01bc09f00ae030405f807303c6015c3d3802d015613a40628a75071e16dc9ba894f12a20d744668879130600dc3939276818b1e9c1c681508183027c056c02d136a02aa039cd6500e6030404fc09f0159030601680ab00ae4e9c1d58073179e026c3088a7e817f5bd404840b3934a25e44d1898f0cfe139c378405780ae2e14059809f170202fc05b8a72817f028c0598b87017e35bc5bb40bf80ae2e14059809f170200b49d380aa8167015c5c2804d00062e0202bc05702422e1a02bc0a301662e0401680ab017e015c08d8a72817f06341d48108816701345c3962b16ee06340598a73295a002c0f080a309c20cec1c4802d01562de41fc835303da4a1c84340b396ee35bc05140ad80e22f52053d849014b013401680bb13de27cc03980e3014a002c0038a83012f16c42748829013a2b0c0538096814b00b405580a515060ee42ea8e2c814b00b405580a507120d44b2d40a580e6038c5cb89cb017501ce016928f0155000e001809f076a0302001c09f076a001c05088250e4e1d3c00580030122036495f8953131e15d404681f901460e840594003813e1d3c0058727005a02ac1a880a12e3a02fc4a985b1131e0014056938300062e3c66280a48007027c050802d01560d443938005015a5c744a9898f076a1d3409580a50cfe5c8c896807301de000c1328102815b0e2405680c19bea00b405583510602027c00392452d2a027a056c3891bea00b405583510712028404f80ad05ee1c9cb8e8953131e03041c280a505ae19fcb91807301dd030601680ab0142027cb0880ad805a02ac1c4835105da02b41b28335050e5f4c134822506dd02b6412874f00160e2405f85b101ea0bb43a684e9005a02ac1a880c116ee0b1c05680c916c202540db8517101a0a24be940c1ae3a254443c81552e0902fe3938007028e5c8c33f8a76813f0284038802d01562e6402c87f91b660cbc1998b75017a2a1408693e7013d02f61c4802d01560e2c0c78b86814300b4055834b1c4200b405080aa81670e2c0aa86ed2cfa165c24e800a815b07943ad83331a06049c6db407180e202a6016811b0155027e08681e702521da490b407180e22a0c991809109d200b40558a752d7e027c0058a772d9e19fc1998db32e4629c41c48727022a562204fc3bd09d2078c40f872b2b2216bc3558db307de5c8c4a787790f821b9c0d140738eb615d480480d90cfe012a038c4df013a61a40388073058e027a050c34b28d20ea46fa92452b1e21ec0c98272813f00b4055932316ee0d441ce8df52b1e0a6ca8c839880e7028c01680ab073a563c14d951902ce4c8c1a8816e80e3137c01685e900ae4c8c06c405789be207c02b9463017e02a404e85b70192078c321895112221b041a783ef0932052496b88f310c201ca016c237264600b201fc013048500b605080b70142013400680ab006600b401f8058805b02ac04f868309ce01c4050804d001a00cc85c86c1150a02743a58337003200b204fc0a1009a0034047809f175235bc53b409f816e028201fd0b9007e02449bf8391013a16fc4729235098656a42418f19219a41dc018809e815702ac576804d15e602d401995be815717cc050c0330069027e85c84830471024e9bf88e511b621f41c885bd0f4a07c40bc852d0e89019e033951b24225e8a040c6c10195019e327921101f205a202ec2c3058e02d2016ca8317aa01c404f400d805a0044006405783c6015a006c00d006900b6006802d00ba019c07d8c6b018a310c55580711585019e006805d01e604e40338c3f275a012c04781c5199602cc5c44067801a017409c802d00ce2a9c049840f0182139c0408071089a241c436924281270034033802d00ba03cc07380c107ea3124a1a80931725019e00680dd005a380c20784e500e2373c4a98903089e0fdc0b0405d822e259a006c02d00ba01c403380b700ba01bc006804d01962a7461c80a110725b2409180ab0d4e2e22055c1ef010e019436097a726ce1b8408e40a1809a032c0338c39016e2a74025805d00de00340168c43010e138436086a72f4e49ac5c48c3b12ee02cc4c7812e80cf02dc02680670142032c2df8a9c81430174038802c80cf0174016807100ba01bc006804d019646ec06e813900ce138436091990bfe46c2033c00d00ba01bc8dd8c43016e2a74025804d019607bc01689eb2a3a30f42618065010e03c43539271206e0e2454a8b891a3209fcaac912480bb0174008800d009a00b427080670cf21a0c0658107103a1b0407e8c37015652b454e809d24861a9c30885bf014102ae016800d00ce1a0c02680cb0d82207402e8011020e03f461b867909c230e42dc80b7153a027492186a70c220286432886b1712301c488898312fa09fc24b86f508a21fdc15b82d30f99) (q (ReplayFast.packedGroup 6 0x45c69f800d065e01bcac7820d034223f401794451fea053428c4019ad06084cab540018002011400c81ef29ca592c31095ae800300640098017016e4bd40008d3f2f4200dc010802500ca0a6c1ce801d01620f8c006914125ea02dc026806f052a09d4bf1815b005e5114ac1805f0466115c30e8c0f06fe170c7a0402f816a52fc001402180c2542421886271a2100760f780b72d925d64704957b003a077c017400180324bd405b83e3002601d41358223006e010c000954b0041000647f88470002022c057891c80434bd4111826b00ea07bc012806500920084092803901723834ac1404980ea02bc1c280890529010e0f7943b0262199a01bd73900310096012803680733a2414a40378096023c27090a6805f01946d08839009a177493c879f07b61edc5684019802600e402294e52c96188418082fd1aaa0e741d483b5003233d4bd080372afe0b8200cc0170072539431b8203112625cc022964b06020ed41d4839d1aaa0bf4a0d8521000a04cc0318013006a0a548ca802f003209acabf96af2a0625fc7d584191f4d00e60998063002600d402580c7004a09ac03b807502365d44ac78043051e211c696803f2ed611d401c816c80870e748a3804b07f2004c063863d002e0a542f3807b12fe5aba01bc04906020e7401b403fa63e358c4c4402f81e602d419381a7005e05d49e48144806f03a409a81472dea0632016c28104d60e1416f8084804f03cc0748135028e22140c64019860203a46aa839d076a078c0a3818d279204d200bc017264600d411b82c30019005e01f805f046e01e4021802d300600fc02f823700f2010c01692f51ac200640c481ef004e4c8c00b94db046e08cc314861d2202013432e827f1e620bf43a98521006e092cb468d4c806f56b40008004805b08dc991800d05860064013813b0286005c44a4027852a006611b80130a05002e53780b5057613848944003805a02ac00c800300e60e543744003800600640268b99004e002c02795b501b213840cc80370be6047c04e8b890b720fe4a62853b125e244a027c003005a02ac00c804d173203642f9811f0c22026a01bc0031712009c0058003003201345cc802d015616e40cc8037172e03d406c881d00b2013c393835306020e241ce94cd00ad0166013800b00060fe400c804d173216e406c84e1033217cc4d389170932027408f404f804e002c001802d015600640268b990b7203640cc8037172e20743e687a7013500de013800b0006036400c804d173220743958b890cfe139c0cc80b30b7233443fa87f71fd5009e00180190be6047c0ed80d9009a2e6440e802d0156009c5c88199013a184413d805707120d4418f82850525009e00180190be6047c2e18003003201345cc81990b7e469a00cc0030032009c1c4803701b220a4027809f07720e9453a8ba100ad013e0018037009e04845cc404f80320164013403780e60e54013c019005a02ac027807106b2006402787bf006e01c4c25804f0032000c06c84e914ea4dd44a98935005a02ac038829b06a61efc01b81fd005a02ac00180bb0016009c5b1927b0e3e2e44bb084a1171d013e00c8003009e02345cc404f805a02ac1ac80a0803300b405580031726043c0394003805a02ac00c80a506a2024404b83b52cb600640528091012e028c00180a914fe0f3407489e713d2013c415802d0016029cb4b81f916de0ccc51c88e111ca263c43e886b144613842dd81bf02a603dcb8240a7803202940518003009e0f3407480a914fe002c0f0817f11ca13840d74091814a00640518003009e02a404840a5814a029c026804f016e07bc08a9037017e02b406580bd16e902fe0278a7714e202f61998408815b35bc02740a5816e0292053c00b009e02f420480a70e560f3401680ab0096041c05b83511a0602b43ad8b64817b0ccc00580a70032013c1e680bf000202dc33f8a711056580c1c880bc817f0cbc00580a7009e02dc16380ac817b1cac47088df131e260c3be87f5260502b601680ab017a26ec05640bd8e56013c41588e111c6263c4bc80bd14ee19fc2739720817b237c4c1802d0156044c056c05705aa145c0be40a7809a013c1e6802d015604d405b835103c22a1406584e708120ccc5ba80bd268e06bc47240a5809a00640278a831ade2f52051cbcd014a027a04bc09f179d00660568019014e5e1c04b80a30b662a12051c0190b6a025e05f801903ca013c05184e3059e256c47385f3014e5e1c01680ab270628e41c4832f004e025c53e87bb02d65f0ca0a9035283e0b6c1c282a7237609bca9089db0bbe20d204bc0a7005a02ac02782c7003217ccbc3975b13f227dc5e487bb2f8640d416d83852376025c00540bf8032079402780a309c60b3c053802d01565e1c013839d017e002c01680ab06a615cc4a98935014e031453884a1018229ea062c04f0032002c01680ab06a615cc4a989352eb62dd42508bc101835d844eb8ca9078a0dac1c140bf805a02ac05dc3530e92522a053c019011a00da051c1bd0033013c1638035003206a400540198032013c27082c703c200b4055833b071a026e02b81ef017d00660908019179d02466b78a7e80b31efc1ce8036809f013c02c804d0136023601680ab076a34bc00180a6809f1efc01680ab014602341a280c1013e026c2b4802d0156028c04687bf0182) (ReplayFast.packedGroup 5 0xd34010400b801600240009763001a053c17f400daec6002c01883b505e20e741d98295001a019c78d8f192dbe39cc98386010e122052006c0011ead002e00a834d001a0d5419f90b90c8a02d4197800900025d8c005829b05260bfc03e8275005628e49e388e111ba000c46292cd007a5c3c2598b0f002e3ab2005c015069a003485c80b5065e0e241da83b31b0a2394360800a802f371c1de8015016252cc028805303c249f41248af502aa296200ac351000209a400b8009002a011c17b401586a200041398067002e00541d9803312521f4a00bc01b06a20064000826900ce005400b975d1d61006e00a801900ce000402281ab30162daa00ac351000200cc00d826905ea00540d980388037006c1a8800900020be401c828f0a4609a200dc01b003e00040d580448073007c85c80c31ebd007e1a88033003e00e40008269008f011c0d940398536007e00f83b50102088200fc01b06a200240008039051e09a42918f010372006c0008351007209a4004828f0a463c042619643006602541da83b307520e2407a8135028e551c00f80e880730e7400d8351000209a414a8039043a0ab4c2a83988073550c2e9403386a20092004c009006600e401ec00100fd00ce01c829a8037019c00cc0012b91002600480390066006407c801a801300e4019801900360b9c17282370002090c004925300a9006e11b8001258a2774335804f1bea0a6c149801b30da059200dd2450601006602680f90032013401980390002501c0a5811101ca0bb406e83c92aee5f049bc8ce4803300f4173864700660134131833d06a60b949669503074e00cca22829d000204fc170801b1a6200640248d12807b01340198039000209a410f803d0e32193476d9440807b00e4180803900660004134821d0079013601c804d016a015c172833f069a0b9c00481632692540c2ab937280af013401c8001029652dc176800d0f3a0174020404d80664b34000827305ca0b9c01991a32a060e9c31e84f9112625cc329826d00720a4c042870b008a59ac7719149294900ce02682e705ca015c01980f900133abc000970f0002344cb58805b1f060024845405786a201360268039009f00041a4404180020102026c0250072074401e403985d200e2024c0651e010116025808f006a42e4026808080730b8c012403782b603ea017c24b00090096000814a802f03fc71c4001800258e400b401d9dde1c7200bc0010cfa021c03196952fc21222000c00106a20d3400b83550276050c1978013022e007401090b92726563cb6f8295041a205478f81a108fe4282010c05d001900760098001067e0d541a8834d002e))) (q (q (ReplayFast.packedGroup 4 0x5c001800506020bf46aa805107120e741da82cb005e04b401e9503000206140ac800f0dde01a439480da801f018c2ff92f513d6012402e4003802201141a980270076000c349869900aa00d41348021001e044408280232225003e01380030d32015401a97a28007009c604826b04e6000c02d801f001e5f7402994a9007e5f4c016801b068d009e0138067002645f4014802b00be018a00ec13d026e0074be9402781260484135800f02363594013403584ca00e427695270215009e26d803500ae009a007c1ef001e010a02fc1ef26aa520a008c011002d000e0bd8002807f00fc0014027853a009a016c02d0005008e011800280030004992405d832a000a02dc2af0005016614e818c80af0a740c540558626000a029d855000501460009456809f5bec001404d853a051a024d5830005011e14e81348083000488c403daafe000a01dd72d000500e6a22800280670a740774031853a03aa017c29d01c500ae000953080530004a7f40259be2000a010c21d0005007e10f800280370a0c001401980023dca00bc0011fa100560008fee801b0004808400b8002401a004cf09000300540058009000200a401d803480130024c19800b00490026005801500120be4006802f076a0ea405a896b0d820752006c00b0f3a0102005c0150016) (ReplayFast.packedGroup 3 0x19c080802880170004b1c804080130004002800900ce005c0258029026e0504001838905d20ecc1ce83a9064a002c027806d2fa5002e02c802f008e013401987a710361d6c0cb899d26060454018400980020bbc1354005800a19d46b0806b0002044417482ef073a148c91d9377020a444a002c00105de09a4030801c80030d440a580132b920d44000801700960014bc5800b001a110400a40058002005c0258005298e010411192f500c500160008727002e000ca3480050ca253cc041829b2d120a5439e93e7073a09d4012802f008e013402c885b003205c4004400584d6005c02580412eba174a000c35110f6)) (q (ReplayFast.packedGroup 1 0x444b4a83b5099900160058067002e012c002800102220024014829b1bea0264266400bab92002600280010cfa0a6a002c009000a005c025800b0006) (ReplayFast.packedGroup 0 0x280030002037400640058002005c0259323006d000600280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40484 : (runProg 6 (evenMask 217) (s40484,get4 s40484 0) p40484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40484 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3248 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u1 Z4 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4444,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1736,Z5639,Z1736,Z1736⟩,⟨Z2495,(R (R Z6635 u44 44) u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R (R Z7520 u88 88) u118 118),(R u65 Z221 65)⟩,⟨(R u86 Z1052 86),Z5099,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z1935 38),(R Z5771 u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2665,Z6776,Z2665,Z2665⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3653,(R (R Z7673 u44 44) u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5246,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2104,Z6018,Z2104,Z2104⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6899 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z702,Z3842,(R (R Z7808 u44 44) u108 108),Z702⟩,⟨Z1495,Z5450,Z1495,Z1495⟩,⟨Z2329,(R Z6350 u88 88),Z2329,Z2329⟩,⟨(R Z3094 u44 44),(R (R Z7077 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3268 63),(R Z7309 u88 88),(R u65 Z28 65)⟩,⟨Z951,Z4548,Z951,Z951⟩,⟨Z1789,Z5690,Z1789,Z1789⟩,⟨(R u113 Z2527 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3505,(R Z7543 u88 88),(R u86 Z290 86)⟩,⟨Z1133,Z5141,Z1133,Z1133⟩,⟨Z1999,Z5820,Z1999,Z1999⟩,⟨(R Z2696 u100 100),Z6822,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u15 Z529 15),Z3686,(R Z7710 u118 118),(R u15 Z529 15)⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨Z2136,Z6098,Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R Z6955 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z719,Z3875,(R (R (R Z7835 u44 44) u108 108) u118 118),Z719⟩,⟨(R u90 Z1533 90),(R Z5468 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u38 Z2353 38),(R (R Z6430 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3123 u108 108),Z7145,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3300 127),Z7376,(R u65 Z62 65)⟩,⟨Z976,Z4661,Z976,Z976⟩,⟨Z1830,(R Z5714 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2546 49),(R Z6729 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3561,(R Z7563 u88 88),(R u8 Z363 8)⟩,⟨(R u8 Z1192 8),Z5175,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2029,Z5855,Z2029,Z2029⟩,⟨(R u38 Z2767 38),Z6849,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u76 Z605 76),Z3737,(R (R Z7743 u44 44) u108 108),(R u76 Z605 76)⟩,⟨(R u90 Z1424 90),Z5296,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2169,Z6158,Z2169,Z2169⟩,⟨Z3003,Z6998,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z743 79),Z4168,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5498,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2371,Z6510,Z2371,Z2371⟩,⟨Z3186,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,(R (R Z7480 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1004,Z5065,Z1004,Z1004⟩,⟨Z1913,Z5741,Z1913,Z1913⟩,⟨(R u49 Z2609 49),(R Z6753 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R (R Z7638 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1287,Z5211,Z1287,Z1287⟩,⟨(R u38 (R u8 Z2046 8) 38),Z5954,(R u38 (R u8 Z2046 8) 38),(R u38 (R u8 Z2046 8) 38)⟩,⟨(R u127 Z2852 127),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3769,(R Z7768 u118 118),(R u79 Z648 79)⟩,⟨Z1452,Z5431,Z1452,Z1452⟩,⟨Z2229,(R Z6222 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z4343,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R Z1656 u88 88),Z5601,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,⟨(R Z3224 u118 118),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3253 127),(R Z7275 u82 82),(R u1 Z9 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4488,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5655,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2503 u108 108),Z6658,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7527 u88 88),(R u65 Z232 65)⟩,⟨(R u86 Z1059 86),Z5116,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z1939 38),(R Z5775 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2670,(R Z6794 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u90 Z491 90),Z3661,(R (R Z7681 u44 44) u108 108),(R u90 Z491 90)⟩,⟨Z1349,Z5254,Z1349,Z1349⟩,⟨Z2109,(R Z6034 u82 82),Z2109,Z2109⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R (R Z6912 u44 44) u82 82) u108 108),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z706,Z3854,(R Z7813 u118 118),Z706⟩,⟨Z1500,(R Z5454 u100 100),Z1500,Z1500⟩,⟨Z2339,(R Z6371 u88 88),Z2339,Z2339⟩,⟨Z3099,(R Z7091 u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3272 63),(R (R Z7318 u88 88) u118 118),(R u65 Z34 65)⟩,⟨Z961,(R Z4572 u100 100),Z961,Z961⟩,⟨Z1810,Z5694,Z1810,Z1810⟩,⟨(R u113 Z2531 113),(R Z6695 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3521,(R Z7548 u88 88),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1155,Z5145,Z1155,Z1155⟩,⟨Z2006,Z5839,Z2006,Z2006⟩,⟨Z2700,Z6830,Z2700,Z2700⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3704,(R (R Z7718 u44 44) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,(R Z5273 u100 100),Z1390,Z1390⟩,⟨Z2144,Z6118,Z2144,Z2144⟩,⟨Z2968,Z6975,Z2968,Z2968⟩⟩,⟨⟨Z723,Z3879,(R (R Z7845 u44 44) u108 108),Z723⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5472 u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u38 Z2357 38),(R Z6442 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3140 63),(R (R Z7153 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,Z7387,(R u65 Z68 65)⟩,⟨Z980,Z4672,Z980,Z980⟩,⟨(R Z1839 u44 44),Z5728,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2550 49),Z6736,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3585,(R (R Z7573 u44 44) u108 108),(R u8 Z372 8)⟩,⟨(R Z1204 u22 22),Z5179,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u38 Z2033 38),Z5859,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z2815 63),Z6856,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3746,Z7750,(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z1430 76),Z5301,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2179,(R (R Z6178 u82 82) u88 88),Z2179,Z2179⟩,⟨(R u90 Z3007 90),Z7009,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z747 79),Z4211,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5502,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2380,Z6530,Z2380,Z2380⟩,⟨Z3196,(R (R Z7203 u82 82) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5069,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1920 u102 102),Z5747,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2623 113),(R Z6757 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3620,Z7645,(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),Z5216,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u8 Z2050 8),Z5978,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2871,(R Z6881 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z659 79),Z3793,Z7781,(R u79 Z659 79)⟩,⟨Z1468,Z5436,Z1468,Z1468⟩,⟨(R Z2236 u108 108),(R (R Z6274 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7036 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4355,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6583 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u118 118),(R Z7248 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3259 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u65 Z20 65)⟩,⟨Z935,Z4524,Z935,Z935⟩,⟨Z1770,Z5659,Z1770,Z1770⟩,⟨(R u49 Z2510 49),(R Z6666 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3491,(R Z7532 u88 88),(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5126,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u38 Z1943 38),(R Z5781 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2680,(R Z6799 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3672,Z7690,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1364,(R Z5258 u100 100),Z1364,Z1364⟩,⟨Z2116,Z6054,Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R Z6947 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z710,Z3861,(R (R Z7824 u44 44) u108 108),Z710⟩,⟨Z1516,Z5459,Z1516,Z1516⟩,⟨Z2344,(R Z6386 u88 88),Z2344,Z2344⟩,⟨Z3110,(R (R Z7113 u44 44) u108 108),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3292 127),(R (R Z7338 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z966,(R Z4588 u100 100),Z966,Z966⟩,⟨(R Z1815 u100 100),Z5705,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2535 113),Z6720,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3540,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z5150 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2013,Z5847,Z2013,Z2013⟩,⟨(R u113 Z2738 113),Z6840,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3716,(R (R Z7726 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1399,Z5285,Z1399,Z1399⟩,⟨Z2154,Z6138,Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z6985,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z730 15),Z3884,(R Z7849 u118 118),(R u15 Z730 15)⟩,⟨Z1542,Z5488,Z1542,Z1542⟩,⟨Z2361,(R (R Z6475 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u127 Z3154 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3324,(R (R Z7391 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z984,Z4710,Z984,Z984⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z6741,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u8 Z377 8),Z3593,Z7611,(R u8 Z377 8)⟩,⟨(R Z1259 u26 26),Z5186,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u8 Z2037 8),Z5865,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u127 Z2834 127),(R (R Z6864 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z618,Z3759,Z7755,Z618⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5305,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R Z2183 u108 108),(R Z6202 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3011 90),(R (R Z7017 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z751 79),Z4228,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1627,Z5506,Z1627,Z1627⟩,⟨Z2387,(R (R Z6550 u44 44) u108 108),Z2387,Z2387⟩,⟨Z3200,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3417,(R Z7505 u88 88),(R u8 Z160 8)⟩,⟨(R Z1021 u88 88),Z5089,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1927 38),Z5751,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2634 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3639,(R Z7650 u118 118),(R u65 Z452 65)⟩,⟨(R u90 Z1327 90),Z5220,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5998,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2880,Z6886,Z2880,Z2880⟩⟩,⟨⟨Z689,Z3813,(R (R (R Z7789 u44 44) u108 108) u118 118),Z689⟩,⟨Z1473,Z5440,Z1473,Z1473⟩,⟨Z2241,Z6311,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z7046 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4362,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5614 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6606,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7253 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,(R Z7289 u82 82),(R u65 Z24 65)⟩,⟨Z941,Z4538,Z941,Z941⟩,⟨Z1785,(R Z5668 u100 100),Z1785,Z1785⟩,⟨(R u49 Z2518 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z3498,(R (R Z7537 u88 88) u118 118),(R u38 (R u8 Z251 8) 38)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5134,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u38 Z1950 38),(R Z5785 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2688,(R (R Z6804 u88 88) u118 118),Z2688,Z2688⟩⟩,⟨⟨(R u90 Z504 90),Z3680,Z7698,(R u90 Z504 90)⟩,⟨Z1370,Z5263,Z1370,Z1370⟩,⟨Z2131,Z6078,Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R Z6951 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z715,Z3866,(R Z7830 u118 118),Z715⟩,⟨Z1529,Z5463,Z1529,Z1529⟩,⟨Z2349,Z6402,Z2349,Z2349⟩,⟨Z3119,Z7130,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3296 127),(R (R Z7357 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z971,Z4652,Z971,Z971⟩,⟨Z1822,(R Z5710 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2542 49),Z6724,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3553,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R u79 Z346 79)⟩,⟨(R u8 Z1188 8),(R Z5154 u100 100),(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨Z2024,Z5851,Z2024,Z2024⟩,⟨(R u113 Z2745 113),Z6844,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3722,Z7737,(R u76 Z594 76)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5290,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2158 u44 44),Z6147,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2997,Z6993,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z735 15),Z4148,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u86 Z1546 86),Z5492,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u38 Z2365 38),(R Z6486 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3165 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,(R (R Z7409 u88 88) u118 118),(R u1 Z104 1)⟩,⟨Z988,Z5060,Z988,Z988⟩,⟨Z1891,Z5737,Z1891,Z1891⟩,⟨(R u49 Z2596 49),Z6747,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3602,(R (R (R Z7625 u44 44) u108 108) u118 118),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),Z5191,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2042 38),Z5872,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2846 127),(R (R Z6869 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3763,(R (R Z7762 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1438,Z5309,Z1438,Z1438⟩,⟨(R Z2188 u108 108),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z758,Z4320,Z758,Z758⟩,⟨Z1631,(R Z5588 u100 100),Z1631,Z1631⟩,⟨(R Z2396 u102 102),Z6559,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3213,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3452,(R Z7514 u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1045 u22 22),Z5095,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z1931 38),(R Z5766 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2647,Z6769,Z2647,Z2647⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3645,Z7663,(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5237 u100 100),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2084,(R (R Z6010 u44 44) u108 108),Z2084,Z2084⟩,⟨Z2885,Z6893,Z2885,Z2885⟩⟩,⟨⟨Z694,Z3829,(R (R Z7798 u44 44) u108 108),Z694⟩,⟨Z1490,(R Z5444 u100 100),Z1490,Z1490⟩,⟨Z2319,(R (R Z6331 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3080,Z7058,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4367,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1723 38),Z5635,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2477 u44 44),Z6615,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),(R Z7258 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3249 127),(R Z7268 u82 82),(R u1 Z5 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4454,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1758,Z5643,Z1758,Z1758⟩,⟨Z2496,(R (R Z6636 u44 44) u108 108),Z2496,Z2496⟩⟩,⟨⟨(R u65 Z225 65),Z3462,(R Z7523 u88 88),(R u65 Z225 65)⟩,⟨(R u86 Z1053 86),Z5100,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z1936 38),(R Z5772 u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2666,(R Z6777 u118 118),Z2666,Z2666⟩⟩,⟨⟨(R u76 Z486 76),Z3654,(R (R Z7678 u44 44) u108 108),(R u76 Z486 76)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨Z2105,(R Z6022 u118 118),Z2105,Z2105⟩,⟨(R (R Z2908 u88 88) u118 118),Z6900,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z703,Z3847,(R (R Z7809 u44 44) u108 108),Z703⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨Z2330,(R Z6354 u88 88),Z2330,Z2330⟩,⟨(R Z3095 u44 44),(R Z7085 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3269 63),(R Z7310 u88 88),(R u65 Z29 65)⟩,⟨Z952,Z4552,Z952,Z952⟩,⟨Z1791,Z5691,Z1791,Z1791⟩,⟨(R u113 Z2528 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3510,(R (R Z7544 u88 88) u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨Z1150,Z5142,Z1150,Z1150⟩,⟨Z2001,Z5823,Z2001,Z2001⟩,⟨(R Z2697 u100 100),(R (R Z6824 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z531 15),Z3697,(R (R Z7713 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1382,(R Z5269 u100 100),Z1382,Z1382⟩,⟨Z2141,(R Z6102 u82 82),Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R Z6956 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z720,Z3876,(R (R Z7836 u44 44) u108 108),Z720⟩,⟨(R u86 Z1534 86),(R Z5469 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2354,(R (R Z6431 u44 44) u108 108),Z2354,Z2354⟩,⟨Z3124,(R (R Z7147 u44 44) u108 108),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3316,(R (R Z7378 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z977,Z4663,Z977,Z977⟩,⟨Z1831,(R Z5715 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2547 49),(R Z6731 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3572,(R (R Z7564 u88 88) u118 118),(R u8 Z365 8)⟩,⟨(R u8 Z1199 8),Z5176,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,⟨(R Z2775 u22 22),(R (R Z6851 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u76 Z608 76),Z3738,Z7744,(R u76 Z608 76)⟩,⟨(R u76 Z1426 76),Z5297,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2170,(R Z6162 u118 118),Z2170,Z2170⟩,⟨(R u90 Z3004 90),(R Z6999 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z744 79),Z4176,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5499,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2375,(R (R Z6514 u44 44) u108 108),Z2375,Z2375⟩,⟨Z3188,(R Z7185 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R (R (R Z7481 u44 44) u108 108) u118 118),(R u65 Z126 65)⟩,⟨Z1005,Z5066,Z1005,Z1005⟩,⟨Z1917,Z5743,Z1917,Z1917⟩,⟨(R u49 Z2610 49),(R Z6754 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3617,Z7639,(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),(R Z5212 u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2047,Z5959,Z2047,Z2047⟩,⟨Z2855,(R (R Z6877 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z656 79),Z3771,(R (R Z7771 u44 44) u108 108),(R u79 Z656 79)⟩,⟨Z1453,Z5432,Z1453,Z1453⟩,⟨Z2230,(R (R Z6226 u82 82) u118 118),Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z7031,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z4344,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨(R Z1657 u88 88),Z5602,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6578,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u118 118),(R Z7235 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3254 127),(R (R Z7276 u82 82) u118 118),(R u1 Z12 1)⟩,⟨Z917,Z4511,Z917,Z917⟩,⟨(R Z1762 u100 100),Z5656,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2504,Z6659,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z233 65),Z3467,(R Z7528 u88 88),(R u65 Z233 65)⟩,⟨Z1063,(R Z5117 u100 100),Z1063,Z1063⟩,⟨(R u38 Z1940 38),(R Z5776 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2671,(R Z6795 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u76 Z496 76),Z3665,(R Z7683 u118 118),(R u76 Z496 76)⟩,⟨Z1356,Z5255,Z1356,Z1356⟩,⟨Z2110,Z6042,Z2110,Z2110⟩,⟨Z2912,(R Z6913 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z707,Z3858,(R Z7815 u118 118),Z707⟩,⟨Z1503,Z5456,Z1503,Z1503⟩,⟨Z2341,(R Z6378 u88 88),Z2341,Z2341⟩,⟨Z3101,(R Z7092 u88 88),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3273 63),(R Z7319 u88 88),Z35⟩,⟨Z962,(R Z4574 u100 100),Z962,Z962⟩,⟨(R Z1812 u100 100),Z5698,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2532 113),(R Z6702 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3522,(R Z7549 u88 88),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1167,Z5146,Z1167,Z1167⟩,⟨Z2007,Z5840,Z2007,Z2007⟩,⟨(R u49 Z2706 49),Z6832,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3706,(R (R Z7723 u44 44) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1392,(R Z5274 u100 100),Z1392,Z1392⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨Z2977,(R (R Z6977 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z726 15),Z3880,(R (R (R Z7846 u44 44) u108 108) u118 118),(R u15 Z726 15)⟩,⟨(R u90 Z1538 90),Z5481,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2358,Z6454,Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z7155,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R (R Z7388 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z981,Z4676,Z981,Z981⟩,⟨(R Z1840 u44 44),Z5729,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2551 49),Z6737,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u8 Z374 8),Z3587,Z7591,(R u8 Z374 8)⟩,⟨Z1235,Z5180,Z1235,Z1235⟩,⟨(R u38 (R u8 Z2034 8) 38),Z5861,(R u38 (R u8 Z2034 8) 38),(R u38 (R u8 Z2034 8) 38)⟩,⟨(R u63 Z2820 63),(R (R Z6858 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3747,(R Z7752 u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨(R u90 Z1431 90),Z5302,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2180,(R Z6182 u82 82),Z2180,Z2180⟩,⟨Z3008,(R (R Z7011 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z748 79),Z4212,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5503,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2381,Z6534,Z2381,Z2381⟩,⟨Z3197,(R (R Z7204 u82 82) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3397,(R Z7497 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5070,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1922 u102 102),Z5748,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2624 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3632,(R (R Z7647 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),Z5217,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2064,Z5982,Z2064,Z2064⟩,⟨Z2872,Z6882,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z660 79),Z3794,(R (R Z7782 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1469,Z5437,Z1469,Z1469⟩,⟨(R Z2237 u108 108),(R (R Z6275 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7037 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4356,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5609 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6590,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u118 118),(R Z7249 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3260 127),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u65 Z21 65)⟩,⟨Z938,Z4528,Z938,Z938⟩,⟨Z1771,Z5660,Z1771,Z1771⟩,⟨(R u49 Z2511 49),Z6670,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z244,Z3493,(R Z7533 u88 88),Z244⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5127,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u38 Z1944 38),(R Z5782 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2682,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u76 Z500 76),Z3674,(R (R Z7692 u44 44) u108 108),(R u76 Z500 76)⟩,⟨Z1366,Z5260,Z1366,Z1366⟩,⟨Z2121,Z6062,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z6948 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z711,Z3862,(R (R (R Z7825 u44 44) u108 108) u118 118),Z711⟩,⟨(R (R Z1525 u22 22) u26 26),Z5460,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2345,(R Z6390 u88 88),Z2345,Z2345⟩,⟨Z3112,Z7121,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3293 127),Z7340,(R u1 Z39 1)⟩,⟨Z967,Z4624,Z967,Z967⟩,⟨Z1817,Z5706,Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z6721,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3543,(R Z7556 u88 88),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R Z5151 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2015,Z5848,Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z6841,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3718,Z7733,(R u79 Z556 79)⟩,⟨Z1401,Z5287,Z1401,Z1401⟩,⟨Z2155,Z6139,Z2155,Z2155⟩,⟨Z2992,(R (R Z6987 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z731 15),Z3885,(R Z7852 u118 118),(R u15 Z731 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5489,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u38 Z2362 38),(R (R Z6476 u44 44) u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3162 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,(R Z7395 u118 118),(R u1 Z90 1)⟩,⟨Z985,Z4714,Z985,Z985⟩,⟨(R u38 Z1873 38),Z5734,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6742,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u8 Z378 8),Z3594,(R (R Z7613 u44 44) u108 108),(R u8 Z378 8)⟩,⟨(R Z1260 u26 26),Z5188,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u8 Z2039 8),Z5866,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u127 Z2837 127),Z6866,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3760,(R (R Z7759 u44 44) u108 108),(R u15 Z619 15)⟩,⟨(R u90 Z1435 90),Z5306,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2184 u108 108),(R Z6203 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3012,Z7018,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z752 79),Z4232,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1628,Z5507,Z1628,Z1628⟩,⟨Z2390,(R (R Z6551 u44 44) u108 108),Z2390,Z2390⟩,⟨Z3201,(R (R Z7212 u82 82) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3418,(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z165 u12 12)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5090,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1928 38),Z5752,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2635 113),(R Z6763 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z455,Z3641,(R (R Z7655 u44 44) u108 108),Z455⟩,⟨(R u90 Z1330 90),Z5221,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5999,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2882,Z6888,Z2882,Z2882⟩⟩,⟨⟨Z690,Z3823,(R (R Z7790 u44 44) u108 108),Z690⟩,⟨Z1478,Z5441,Z1478,Z1478⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨Z3068,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4363,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5615 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,Z6607,Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R Z7254 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),(R (R Z7290 u82 82) u118 118),(R u65 Z25 65)⟩,⟨Z948,Z4540,Z948,Z948⟩,⟨Z1786,(R Z5669 u100 100),Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3500,(R Z7539 u88 88),(R u8 Z258 8)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5136,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z1977,(R Z5786 u100 100),Z1977,Z1977⟩,⟨Z2691,(R Z6805 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u90 Z505 90),Z3682,(R (R Z7700 u44 44) u108 108),(R u90 Z505 90)⟩,⟨Z1371,Z5264,Z1371,Z1371⟩,⟨Z2133,(R (R Z6082 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R Z6952 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z716,Z3868,(R Z7832 u118 118),Z716⟩,⟨Z1530,(R Z5465 u100 100),Z1530,Z1530⟩,⟨(R u38 Z2350 38),Z6410,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3120 u108 108),(R (R Z7132 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3297 127),Z7359,(R u1 Z43 1)⟩,⟨Z972,Z4656,Z972,Z972⟩,⟨Z1824,(R Z5711 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2543 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3555,(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z349 u72 72)⟩,⟨Z1189,(R Z5155 u100 100),Z1189,Z1189⟩,⟨Z2025,Z5852,Z2025,Z2025⟩,⟨(R Z2750 u118 118),Z6845,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u76 Z599 76),Z3724,Z7740,(R u76 Z599 76)⟩,⟨(R u90 Z1421 90),Z5291,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2162 u44 44),(R (R Z6150 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u90 Z2998 90),Z6994,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4152 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1553,Z5493,Z1553,Z1553⟩,⟨(R u38 Z2366 38),Z6490,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3166 127),(R Z7176 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3341,(R (R Z7429 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z989,Z5061,Z989,Z989⟩,⟨Z1897,Z5738,Z1897,Z1897⟩,⟨(R u49 Z2597 49),(R Z6748 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3613,(R (R Z7626 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),Z5192,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u38 (R u8 Z2043 8) 38),Z5883,(R u38 (R u8 Z2043 8) 38),(R u38 (R u8 Z2043 8) 38)⟩,⟨(R u127 Z2847 127),Z6873,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3764,Z7763,(R u79 Z645 79)⟩,⟨(R u76 Z1439 76),Z5310,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2189,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4328,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R Z1653 u88 88),Z5591,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2398 u102 102),(R Z6562 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,(R Z7227 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z194,Z3455,(R Z7515 u88 88),Z194⟩,⟨(R Z1046 u22 22),Z5096,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z1932 38),(R Z5767 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2655,Z6773,Z2655,Z2655⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3647,(R Z7665 u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1337 90),Z5240,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,(R (R Z6011 u44 44) u108 108),Z2086,Z2086⟩,⟨Z2891,Z6894,Z2891,Z2891⟩⟩,⟨⟨Z695,Z3830,Z7799,Z695⟩,⟨Z1491,Z5446,Z1491,Z1491⟩,⟨Z2326,Z6334,Z2326,Z2326⟩,⟨Z3086,Z7062,Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4428,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1725 38),Z5636,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2478,Z6618,Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3250 127),(R (R Z7270 u82 82) u118 118),(R u1 Z6 1)⟩,⟨(R Z887 u22 22),Z4472,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5648,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2501 u108 108),(R (R Z6654 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3463,(R Z7524 u88 88),(R u65 Z226 65)⟩,⟨(R u86 Z1057 86),Z5101,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z1937 38),(R Z5773 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2667,(R (R Z6788 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3656,(R (R Z7679 u44 44) u108 108),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1343,(R Z5248 u100 100),Z1343,Z1343⟩,⟨Z2107,Z6026,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6907 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z704,Z3848,(R (R (R Z7810 u44 44) u108 108) u118 118),Z704⟩,⟨Z1497,Z5452,Z1497,Z1497⟩,⟨Z2331,(R Z6362 u88 88),Z2331,Z2331⟩,⟨(R Z3096 u44 44),(R Z7088 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3270 63),(R Z7313 u88 88),(R u65 Z30 65)⟩,⟨Z953,(R Z4560 u100 100),Z953,Z953⟩,⟨Z1808,Z5692,Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6690,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z300,Z3517,(R Z7546 u88 88),Z300⟩,⟨Z1153,Z5143,Z1153,Z1153⟩,⟨Z2002,Z5828,Z2002,Z2002⟩,⟨(R Z2698 u100 100),Z6826,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3699,(R Z7716 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,(R Z5270 u100 100),Z1388,Z1388⟩,⟨Z2142,Z6110,Z2142,Z2142⟩,⟨Z2961,(R (R Z6957 u88 88) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z721,Z3877,(R (R Z7843 u44 44) u108 108),Z721⟩,⟨(R u86 Z1535 86),(R Z5470 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2355,Z6434,Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z7151,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R Z7381 u118 118),(R u65 Z65 65)⟩,⟨Z978,Z4664,Z978,Z978⟩,⟨Z1834,(R Z5716 u100 100),Z1834,Z1834⟩,⟨(R u49 Z2548 49),(R Z6734 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3575,(R Z7565 u88 88),(R u8 Z366 8)⟩,⟨(R u8 Z1201 8),Z5177,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨(R u38 Z2031 38),Z5857,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2806,Z6852,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z612 76),Z3739,(R Z7746 u118 118),(R u76 Z612 76)⟩,⟨(R u76 Z1428 76),Z5299,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2171,Z6166,Z2171,Z2171⟩,⟨Z3005,Z7000,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z745 79),Z4196,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5500,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2377,(R (R Z6515 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3194,(R (R Z7186 u82 82) u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R Z7488 u118 118),(R u65 Z127 65)⟩,⟨Z1006,Z5067,Z1006,Z1006⟩,⟨(R Z1918 u102 102),Z5744,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2621 113),(R Z6755 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3618,Z7640,(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),Z5214,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u8 Z2048 8),(R Z5962 u82 82),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2859,Z6878,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z657 79),Z3773,(R (R Z7777 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1464,(R Z5433 u100 100),Z1464,Z1464⟩,⟨Z2231,(R Z6230 u82 82),Z2231,Z2231⟩,⟨(R u127 Z3050 127),(R Z7032 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4348,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1659,Z5604,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6579,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3256 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u1 Z18 1)⟩,⟨Z922,(R Z4514 u100 100),Z922,Z922⟩,⟨(R Z1763 u102 102),Z5657,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2505 u108 108),Z6662,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R (R Z7529 u88 88) u118 118),(R u65 Z237 65)⟩,⟨Z1075,Z5120,Z1075,Z1075⟩,⟨(R u38 Z1941 38),(R Z5779 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2673,(R Z6796 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3668,Z7688,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1362,Z5256,Z1362,Z1362⟩,⟨Z2112,(R Z6046 u88 88),Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R Z6914 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z708,Z3859,(R (R Z7818 u44 44) u108 108),Z708⟩,⟨Z1504,Z5457,Z1504,Z1504⟩,⟨Z2342,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2342,Z2342⟩,⟨Z3106,(R (R Z7093 u88 88) u118 118),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3274 63),Z7332,(R u1 Z36 1)⟩,⟨Z964,(R Z4576 u100 100),Z964,Z964⟩,⟨(R Z1813 u100 100),Z5703,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2533 113),Z6706,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3524,(R (R Z7550 u88 88) u118 118),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1168,Z5147,Z1168,Z1168⟩,⟨Z2009,Z5843,Z2009,Z2009⟩,⟨(R u49 Z2707 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3708,(R (R Z7724 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1393,(R Z5275 u100 100),Z1393,Z1393⟩,⟨Z2146,Z6130,Z2146,Z2146⟩,⟨Z2986,(R Z6980 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z727 15),Z3881,(R (R Z7847 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u90 Z1539 90),Z5484,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u38 Z2359 38),Z6462,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3152 127),(R Z7156 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3322,(R (R Z7389 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z982,Z4694,Z982,Z982⟩,⟨(R Z1843 u44 44),Z5730,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u8 Z375 8),Z3589,(R (R Z7592 u44 44) u108 108),(R u8 Z375 8)⟩,⟨(R Z1256 u26 26),Z5182,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2035,Z5863,Z2035,Z2035⟩,⟨(R u63 Z2823 63),Z6860,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3756,Z7753,(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5303,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2181,(R Z6194 u82 82),Z2181,Z2181⟩,⟨(R u90 Z3009 90),Z7012,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4216 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨Z2384,Z6539,Z2384,Z2384⟩,⟨Z3198,(R (R Z7205 u82 82) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z139,Z3399,(R Z7498 u88 88),Z139⟩,⟨(R (R Z1019 u82 82) u88 88),Z5071,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨(R u113 Z2632 113),(R Z6760 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3633,Z7648,(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),Z5218,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5990,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2875,(R Z6883 u118 118),Z2875,Z2875⟩⟩,⟨⟨Z669,Z3797,(R (R Z7787 u44 44) u108 108),Z669⟩,⟨Z1470,Z5438,Z1470,Z1470⟩,⟨(R Z2238 u108 108),(R Z6294 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4360,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5610 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7250 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3261 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u65 Z22 65)⟩,⟨Z939,Z4532,Z939,Z939⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨(R u49 Z2514 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z247,Z3495,(R (R (R Z7534 u44 44) u88 88) u108 108),Z247⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5128 u100 100),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u38 Z1946 38),(R Z5783 u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2684,(R Z6802 u88 88),Z2684,Z2684⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3675,Z7693,(R u90 (R u76 Z501 76) 90)⟩,⟨Z1367,Z5261,Z1367,Z1367⟩,⟨Z2128,Z6066,Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R Z6949 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z712,Z3863,(R (R Z7826 u44 44) u108 108),Z712⟩,⟨(R u90 Z1527 90),Z5461,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2347,(R (R Z6394 u88 88) u118 118),Z2347,Z2347⟩,⟨Z3115,(R (R Z7123 u44 44) u108 108),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3294 127),Z7350,(R u1 Z40 1)⟩,⟨Z969,Z4628,Z969,Z969⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨(R u113 Z2540 113),Z6722,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3546,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5152 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2016,Z5849,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6842,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3719,Z7735,(R u79 Z557 79)⟩,⟨Z1403,Z5288,Z1403,Z1403⟩,⟨Z2156,Z6142,Z2156,Z2156⟩,⟨Z2994,(R Z6990 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z732 15),Z3886,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5490,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u38 Z2363 38),Z6478,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3163 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R Z7397 u118 118),(R u1 Z91 1)⟩,⟨Z986,Z4718,Z986,Z986⟩,⟨(R u38 Z1874 38),Z5735,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2594,(R (R Z6743 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z379 8),Z3595,(R (R Z7618 u44 44) u108 108),(R u8 Z379 8)⟩,⟨(R u90 Z1262 90),Z5189,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u8 Z2040 8),Z5869,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u127 Z2840 127),(R Z6867 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3761,(R (R Z7760 u44 44) u108 108),(R u15 Z621 15)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5307,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2185 u108 108),(R Z6210 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z7020 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z754 79),Z4246,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1629,Z5508,Z1629,Z1629⟩,⟨Z2393,Z6555,Z2393,Z2393⟩,⟨Z3209,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3420,(R Z7509 u88 88),(R u76 Z175 76)⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨(R u38 Z1929 38),(R Z5764 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2636 113),Z6767,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z459,Z3642,Z7660,Z459⟩,⟨(R u90 Z1333 90),Z5235,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6006,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2883,Z6890,Z2883,Z2883⟩⟩,⟨⟨Z692,Z3827,Z7791,Z692⟩,⟨Z1481,Z5442,Z1481,Z1481⟩,⟨Z2300,Z6318,Z2300,Z2300⟩,⟨Z3071,(R Z7049 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4364,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5616 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u44 44),(R (R Z6610 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3266 63),(R Z7291 u82 82),(R u65 Z26 65)⟩,⟨Z949,Z4544,Z949,Z949⟩,⟨Z1787,(R Z5670 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z3501,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1129,(R Z5138 u100 100),Z1129,Z1129⟩,⟨Z1978,(R Z5787 u100 100),Z1978,Z1978⟩,⟨(R Z2694 u100 100),Z6811,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z512,Z3683,Z7705,Z512⟩,⟨Z1375,Z5265,Z1375,Z1375⟩,⟨Z2134,(R (R Z6083 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R Z6953 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z717,Z3873,(R (R Z7833 u44 44) u108 108),Z717⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5466 u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2351,Z6414,Z2351,Z2351⟩,⟨(R Z3121 u108 108),(R (R Z7140 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3298 127),Z7361,(R u1 Z44 1)⟩,⟨Z973,Z4658,Z973,Z973⟩,⟨Z1825,(R Z5712 u100 100),Z1825,Z1825⟩,⟨(R u49 Z2544 49),Z6727,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3557,(R Z7561 u88 88),(R u8 Z357 8)⟩,⟨(R u8 Z1190 8),(R Z5156 u100 100),(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨Z2027,Z5853,Z2027,Z2027⟩,⟨(R u38 Z2756 38),(R Z6846 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u76 Z602 76),Z3733,Z7741,(R u76 Z602 76)⟩,⟨(R u90 Z1422 90),Z5294,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2167,(R (R Z6151 u44 44) u108 108),Z2167,Z2167⟩,⟨(R u90 Z3001 90),(R (R Z6996 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z741 15),Z4160,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5496,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2367,Z6494,Z2367,Z2367⟩,⟨Z3175,(R Z7177 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R (R Z7448 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z990,Z5062,Z990,Z990⟩,⟨Z1911,Z5739,Z1911,Z1911⟩,⟨(R u49 Z2598 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3614,Z7634,(R u1 Z423 1)⟩,⟨(R u90 Z1268 90),Z5209,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u38 Z2044 38),Z5915,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2849 127),(R (R Z6874 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3765,(R Z7764 u118 118),(R u79 Z646 79)⟩,⟨(R u76 Z1440 76),Z5311,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2212 u44 44),(R Z6218 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3031 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4332 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),(R Z5598 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2399 u102 102),(R Z6563 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3219,(R Z7228 u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3456,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),Z5097,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z1933 38),(R Z5769 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2661,(R (R Z6774 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3649,(R (R Z7668 u44 44) u108 108),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5243,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2089,Z6014,Z2089,Z2089⟩,⟨Z2902,(R (R Z6896 u44 44) u108 108),Z2902,Z2902⟩⟩,⟨⟨Z696,Z3831,(R Z7801 u118 118),Z696⟩,⟨Z1493,Z5447,Z1493,Z1493⟩,⟨Z2327,(R Z6342 u118 118),Z2327,Z2327⟩,⟨(R Z3092 u44 44),(R (R Z7063 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4429 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1726,Z5637,Z1726,Z1726⟩,⟨(R Z2479 u44 44),(R Z6622 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3242 63),(R Z7262 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3252 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u1 Z8 1)⟩,⟨(R Z888 u26 26),(R Z4476 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5653 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2502 u108 108),(R (R Z6655 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3464,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z227 65)⟩,⟨(R u86 Z1058 86),Z5115,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z1938 38),(R Z5774 u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2669,(R Z6793 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z489 76),Z3660,(R (R (R Z7680 u44 44) u108 108) u118 118),(R u76 Z489 76)⟩,⟨Z1344,Z5251,Z1344,Z1344⟩,⟨Z2108,Z6030,Z2108,Z2108⟩,⟨(R Z2910 u88 88),(R Z6909 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z705,Z3849,(R (R Z7811 u44 44) u108 108),Z705⟩,⟨Z1499,Z5453,Z1499,Z1499⟩,⟨Z2338,(R Z6370 u88 88),Z2338,Z2338⟩,⟨(R Z3097 u44 44),(R (R (R Z7090 u44 44) u88 88) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3271 63),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z32 65)⟩,⟨Z960,(R Z4568 u100 100),Z960,Z960⟩,⟨Z1809,Z5693,Z1809,Z1809⟩,⟨(R u113 Z2530 113),(R Z6694 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3519,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1154,Z5144,Z1154,Z1154⟩,⟨Z2004,Z5834,Z2004,Z2004⟩,⟨(R Z2699 u100 100),Z6829,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3703,Z7717,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,(R Z5272 u100 100),Z1389,Z1389⟩,⟨Z2143,(R Z6114 u88 88),Z2143,Z2143⟩,⟨Z2965,Z6972,Z2965,Z2965⟩⟩,⟨⟨Z722,Z3878,(R (R (R Z7844 u44 44) u108 108) u118 118),Z722⟩,⟨Z1536,(R Z5471 u100 100),Z1536,Z1536⟩,⟨(R u38 Z2356 38),Z6438,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3128 63),Z7152,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R (R Z7383 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z979,Z4668,Z979,Z979⟩,⟨Z1837,Z5725,Z1837,Z1837⟩,⟨(R u49 Z2549 49),Z6735,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3579,(R (R Z7566 u88 88) u118 118),(R u8 Z369 8)⟩,⟨(R u8 Z1202 8),Z5178,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u38 Z2032 38),Z5858,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z2814 63),Z6855,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3741,(R (R Z7749 u44 44) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1429,Z5300,Z1429,Z1429⟩,⟨Z2172,(R Z6174 u82 82),Z2172,Z2172⟩,⟨(R u90 Z3006 90),(R (R Z7004 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z746 79),Z4209,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5501,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2378,Z6522,Z2378,Z2378⟩,⟨Z3195,(R (R Z7202 u82 82) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,(R Z7491 u88 88),(R u65 Z128 65)⟩,⟨Z1016,Z5068,Z1016,Z1016⟩,⟨(R Z1919 u102 102),Z5746,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2622 113),(R Z6756 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3619,Z7644,(R u65 Z441 65)⟩,⟨(R u90 Z1318 90),Z5215,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u8 Z2049 8),Z5970,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2860,(R Z6879 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z658 79),Z3774,(R Z7780 u118 118),(R u79 Z658 79)⟩,⟨Z1465,Z5435,Z1465,Z1465⟩,⟨Z2235,Z6255,Z2235,Z2235⟩,⟨(R u127 Z3051 127),(R Z7034 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4353,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5605,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6582 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7245 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3257 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z19 65)⟩,⟨Z934,(R Z4516 u100 100),Z934,Z934⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u49 Z2509 49),Z6663,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3489,(R Z7530 u88 88),(R u65 Z238 65)⟩,⟨(R u86 Z1110 86),Z5125,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z1942 38),(R Z5780 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2678,(R Z6798 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z498 76),Z3671,Z7689,(R u76 Z498 76)⟩,⟨Z1363,Z5257,Z1363,Z1363⟩,⟨Z2113,Z6050,Z2113,Z2113⟩,⟨(R u49 Z2921 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z709,Z3860,(R (R Z7823 u44 44) u108 108),Z709⟩,⟨Z1510,Z5458,Z1510,Z1510⟩,⟨Z2343,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2343,Z2343⟩,⟨Z3108,(R Z7094 u88 88),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3291 127),Z7333,(R u1 Z37 1)⟩,⟨Z965,(R Z4580 u100 100),Z965,Z965⟩,⟨(R Z1814 u100 100),Z5704,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2534 113),Z6713,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3536,(R Z7551 u88 88),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z5149 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2010,Z5844,Z2010,Z2010⟩,⟨(R u49 Z2719 49),Z6836,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3710,(R (R (R Z7725 u44 44) u108 108) u118 118),(R u79 Z551 79)⟩,⟨Z1394,(R Z5276 u100 100),Z1394,Z1394⟩,⟨Z2153,Z6134,Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z6982,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z728 15),Z3882,(R (R (R Z7848 u44 44) u108 108) u118 118),(R u15 Z728 15)⟩,⟨(R u86 Z1541 86),Z5486,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2360,(R (R Z6474 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z7157,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R (R (R Z7390 u44 44) u108 108) u118 118),Z88⟩,⟨Z983,Z4696,Z983,Z983⟩,⟨(R Z1844 u44 44),Z5731,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2570 113),Z6740,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3591,(R (R Z7600 u44 44) u108 108),(R u8 Z376 8)⟩,⟨(R Z1257 u26 26),Z5183,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2036,Z5864,Z2036,Z2036⟩,⟨(R u63 Z2826 63),(R Z6861 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3758,(R (R Z7754 u44 44) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u90 Z1433 90),Z5304,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2182,(R Z6198 u82 82),Z2182,Z2182⟩,⟨(R u90 Z3010 90),(R Z7014 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z750 79),Z4224,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1617,Z5505,Z1617,Z1617⟩,⟨Z2386,Z6546,Z2386,Z2386⟩,⟨Z3199,(R (R Z7208 u82 82) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z141,Z3412,(R Z7502 u88 88),Z141⟩,⟨(R Z1020 u82 82),Z5072,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u38 Z1925 38),Z5750,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2633 113),(R Z6761 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3637,Z7649,(R u65 Z450 65)⟩,⟨(R u90 Z1326 90),Z5219,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5994,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2878,(R Z6884 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z671,Z3800,(R (R Z7788 u44 44) u108 108),Z671⟩,⟨Z1471,Z5439,Z1471,Z1471⟩,⟨(R Z2240 u108 108),Z6298,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7043 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4361,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5613 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6598,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3263 127),(R (R Z7288 u82 82) u118 118),(R u65 Z23 65)⟩,⟨Z940,Z4536,Z940,Z940⟩,⟨Z1774,Z5662,Z1774,Z1774⟩,⟨(R u49 Z2515 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3496,(R Z7535 u88 88),(R u8 Z249 8)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5131,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u38 Z1948 38),(R Z5784 u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2686,(R Z6803 u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u90 Z502 90),Z3677,(R Z7695 u118 118),(R u90 Z502 90)⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨Z2130,Z6070,Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R Z6950 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z713,Z3864,(R Z7828 u118 118),Z713⟩,⟨(R u86 Z1528 86),Z5462,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2348,(R Z6398 u88 88),Z2348,Z2348⟩,⟨(R Z3118 u108 108),Z7128,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3295 127),Z7356,(R u1 Z41 1)⟩,⟨Z970,Z4632,Z970,Z970⟩,⟨Z1821,(R Z5709 u100 100),Z1821,Z1821⟩,⟨Z2541,Z6723,Z2541,Z2541⟩⟩,⟨⟨(R u79 Z344 79),Z3547,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u79 Z344 79)⟩,⟨Z1181,(R Z5153 u100 100),Z1181,Z1181⟩,⟨Z2019,Z5850,Z2019,Z2019⟩,⟨(R u113 Z2744 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3721,(R (R Z7736 u44 44) u108 108),(R u76 Z593 76)⟩,⟨Z1412,Z5289,Z1412,Z1412⟩,⟨(R Z2157 u44 44),Z6146,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u90 Z2995 90),Z6992,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z734 15),Z4142,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u90 Z1545 90),Z5491,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2364,Z6482,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u1 Z92 1)⟩,⟨Z987,Z5058,Z987,Z987⟩,⟨(R u38 Z1880 38),Z5736,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2595 49),(R Z6746 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z406,Z3596,(R (R Z7623 u44 44) u108 108),Z406⟩,⟨(R u90 Z1264 90),Z5190,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2041 38),Z5871,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2841 127),Z6868,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3762,(R (R (R Z7761 u44 44) u108 108) u118 118),(R u15 Z622 15)⟩,⟨(R u76 Z1437 76),Z5308,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2186 u108 108),(R Z6211 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3019 63),Z7021,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4318,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1630,Z5587,Z1630,Z1630⟩,⟨(R Z2395 u102 102),Z6558,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3210,(R (R Z7214 u82 82) u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3451,(R Z7512 u88 88),(R u76 Z181 76)⟩,⟨(R Z1044 u22 22),(R Z5092 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z1930 38),(R Z5765 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2645,Z6768,Z2645,Z2645⟩⟩,⟨⟨Z466,Z3644,(R (R Z7662 u44 44) u108 108),Z466⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5236,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2083,Z6007,Z2083,Z2083⟩,⟨Z2884,Z6892,Z2884,Z2884⟩⟩,⟨⟨Z693,Z3828,(R Z7792 u118 118),Z693⟩,⟨Z1482,Z5443,Z1482,Z1482⟩,⟨Z2318,(R (R Z6330 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3075,(R Z7054 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4365,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z5634,Z1712,Z1712⟩,⟨(R Z2476 u44 44),(R (R Z6611 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3238 63),(R Z7256 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3267 63),(R (R Z7292 u82 82) u118 118),(R u65 Z27 65)⟩,⟨Z950,Z4546,Z950,Z950⟩,⟨Z1788,(R Z5671 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3503,(R Z7542 u88 88),(R u86 Z281 86)⟩,⟨Z1130,Z5140,Z1130,Z1130⟩,⟨Z1989,(R Z5788 u100 100),Z1989,Z1989⟩,⟨Z2695,(R (R Z6813 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u15 Z524 15),Z3684,(R (R Z7707 u44 44) u108 108),(R u15 Z524 15)⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2135,Z6090,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z718,Z3874,(R (R Z7834 u44 44) u108 108),Z718⟩,⟨(R u90 Z1532 90),(R Z5467 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2352,Z6418,Z2352,Z2352⟩,⟨(R Z3122 u108 108),Z7144,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3299 127),(R (R Z7365 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z974,Z4660,Z974,Z974⟩,⟨Z1828,(R Z5713 u100 100),Z1828,Z1828⟩,⟨(R u49 Z2545 49),Z6728,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3559,(R (R Z7562 u88 88) u118 118),(R u8 Z359 8)⟩,⟨Z1191,Z5174,Z1191,Z1191⟩,⟨Z2028,Z5854,Z2028,Z2028⟩,⟨(R u38 Z2761 38),Z6847,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u76 Z603 76),Z3735,Z7742,(R u76 Z603 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5295,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2168,Z6154,Z2168,Z2168⟩,⟨Z3002,Z6997,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z742 79),Z4164,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5497,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2368 38),Z6495,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3177,(R Z7178 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R (R Z7479 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z995,(R Z5063 u100 100),Z995,Z995⟩,⟨Z1912,Z5740,Z1912,Z1912⟩,⟨(R u49 Z2607 49),(R Z6752 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3615,Z7636,(R u1 Z426 1)⟩,⟨(R u90 Z1271 90),Z5210,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u38 (R u8 Z2045 8) 38),(R Z5947 u118 118),(R u38 (R u8 Z2045 8) 38),(R u38 (R u8 Z2045 8) 38)⟩,⟨(R u127 Z2850 127),(R (R Z6875 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3767,(R Z7766 u118 118),(R u79 Z647 79)⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨(R Z2214 u44 44),(R Z6219 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4340,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1655,Z5600,Z1655,Z1655⟩,⟨(R Z2400 u102 102),Z6566,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3222,(R Z7231 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3458,(R Z7518 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1051 86),Z5098,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z1934 38),(R Z5770 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2664,Z6775,Z2664,Z2664⟩⟩,⟨⟨(R Z484 u26 26),Z3651,(R Z7671 u118 118),(R Z484 u26 26)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5244,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2093,Z6015,Z2093,Z2093⟩,⟨(R Z2906 u118 118),Z6897,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z697,Z3832,(R (R Z7803 u44 44) u108 108),Z697⟩,⟨Z1494,Z5448,Z1494,Z1494⟩,⟨Z2328,Z6346,Z2328,Z2328⟩,⟨Z3093,Z7067,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4431 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1727,Z5638,Z1727,Z1727⟩,⟨Z2494,(R Z6623 u118 118),Z2494,Z2494⟩,⟨(R u63 Z3247 63),(R Z7265 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40484 ok40484)
