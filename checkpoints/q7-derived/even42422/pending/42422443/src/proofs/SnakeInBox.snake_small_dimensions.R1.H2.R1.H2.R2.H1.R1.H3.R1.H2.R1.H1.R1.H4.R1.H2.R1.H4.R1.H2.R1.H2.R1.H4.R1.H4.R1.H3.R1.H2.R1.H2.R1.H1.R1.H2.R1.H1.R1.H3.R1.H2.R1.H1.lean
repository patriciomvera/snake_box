import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s26554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 9002839868166017318962) (lf 57349)) (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 122608163455012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 9002902895471056437256) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3473789) (lf 8117513256112264724548) (lf 1138699)) (node (lf 96218744414351) (lf 119861129461846) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 122609103093808) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 891789699013197836) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 9298239990318203011150) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 122608700686404) (lf 991319) (lf 991319)) (node (lf 16846119099) (lf 8707809040083765051412) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 954876376337989656) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 1004400582834143244) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 8117197971152999383048) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 91266444820518) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3539279) (lf 990889781536456754) (lf 1204363)) (node (lf 1384489) (lf 8855301938875533361192) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 14966128676) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091621) (lf 7748299120674179547148) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206973497100812292) (lf 136350381572120) (lf 9003002015344788996178) (lf 1206973497100812292)) (node (lf 62126769446953) (lf 954858784151732270) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995624981) (lf 891817741525762098) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 765693303735009300) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840616371656237074) (lf 1134992876326060056) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 1117012562409160794) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278171) (lf 1062958376529264710) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527069) (lf 97859890708516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615890572) (lf 136347495694360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551351550138) (lf 1062954524816015372) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 74770012209160) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 828760191729549360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 8707746009480191049784) (lf 10000343173)) (node (lf 31339370061833) (lf 105564793733166) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613965) (lf 909832139229970470) (lf 1613965) (lf 1613965)) (node (lf 16040943791) (lf 801717702841729036) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 1080969474624847936) (lf 5301723143) (lf 5301723143)) (node (lf 133603213598867) (lf 102261024309300) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785941) (lf 105015709335608) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 801722104512135188) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 12885426200) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 1004393985495842824) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 990907379560972370) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 1062947375842476068) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 131951865233436) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 860288693830090772) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564517) (lf 846751500763267080) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 1098979471933243440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 8117450201319434911804) (lf 11208417415)) (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714383) (lf 891817740988891178) (lf 16040714383) (lf 16040714383)) (node (lf 140753663541484) (lf 6936804511016068513804) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035244966473436872716) (lf 6420223621556246741008) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 33538930286629) (lf 954865382027067450) (lf 33538930286629) (lf 33538930286629)) (node (lf 7986667603) (lf 1098983325056270396) (lf 7986667603) (lf 7986667603)) (node (lf 1153058410315284664) (lf 846758100785922068) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 116553870114840) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 122604674154504) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 129749620686943) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 107759119400996) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813393) (lf 954848889352650780) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 105013293416468) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 8117396129536604045320) (lf 7047258153) (lf 7047258153)) (node (lf 3227955) (lf 990902974870536240) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 9002857882564526833714) (lf 548869)) (node (lf 100617059377319) (lf 8855220874082240544808) (lf 100617059377319) (lf 100617059377319)) (node (lf 860231) (lf 108864469516324) (lf 860231) (lf 860231)) (node (lf 16846250155) (lf 8707854069482969071624) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3383707) (lf 1062957271447568452) (lf 2885902347)) (node (lf 855780147877691534) (lf 14630518874) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 129755190755376) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 9003074034455920082956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 864770297587728400) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 981901273442500692) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967253) (lf 1098986074036666436) (lf 8120967253) (lf 8120967253)) (node (lf 68727329366109) (lf 1062930883168501780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521223348365) (lf 116554675683352) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 882810539720867852) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 666607514057605128) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 846767996390572070) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3342675) (lf 1098976173398753330) (lf 1089541)) (node (lf 57727112241189) (lf 954855486422417448) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 134153237332004) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 9002677717688710758412) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 11275624488) (lf 1099008059235991656) (lf 86321394720907)) (node (lf 11216124835161333678120) (lf 927837187193028654) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241820741) (lf 1004423675128807474) (lf 6241820741) (lf 6241820741)) (node (lf 1117027414004498644) (lf 846758097833033748) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 117108525670547) (lf 819747494782369816) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136281) (lf 122608163479612) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139035) (lf 945866978798223434) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131228) (lf 108856349163556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 92369446043676) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 1099000914021089292) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 882780298319003656) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 945853783786012720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 8117477220718175928376) (lf 13221666949)) (node (lf 101716168335497) (lf 136351119769646) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611397) (lf 105014501376038) (lf 15906611397) (lf 15906611397)) (node (lf 8855513644349823500462) (lf 891789696731316236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 981901273039798307) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 1135012667535654964) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206597) (lf 882808887433527356) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 7231952420594004721684) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 786456) (lf 3825410069) (lf 3825410069)) (node (lf 1116998273120780456) (lf 882810539452432392) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057749) (lf 122609640210514) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 909828284765110308) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 837755296490618908) (lf 1826967) (lf 1826967)) (node (lf 1153027620231151800) (lf 882810540257738772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 990866690986606600) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 1062952873400696880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3178869) (lf 8117459208518689669180) (lf 1677860873)) (node (lf 1053944579064422562) (lf 116561118134336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1974417) (lf 105015306240048) (lf 1974417) (lf 1974417)) (node (lf 7986896947) (lf 7748461250260765179916) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956873) (lf 7895963147455695224848) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 9150548936441364922432) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 1004411581708681284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 7748515297854340235284) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477269) (lf 131948911951896) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001394393243) (lf 1098953083654496264) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 134155384815720) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 1098987168514752548) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 9298140883638609985564) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 1062972117538930708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 7305757404690416893960) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408183) (lf 1098993765584617520) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 891810589734125618) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 92365419610152) (lf 127005875314855) (lf 127005875314855)) (node (lf 565257) (lf 111057050353700) (lf 565257) (lf 565257)) (node (lf 13429788193594314408036) (lf 666609713080860684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 92369915805720) (lf 1062958370959196230) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 16643981408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 134148203995184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 846758097832935444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161436819) (lf 10469212184) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 1135023662652194900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868889) (lf 1004413780866187334) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419772) (lf 828753594659684388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572181645) (lf 117654187327512) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 909832137485139980) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 6936642379230459625480) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 945847188192903206) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 7453331383668640809016) (lf 4630585349)) (node (lf 57728185999399) (lf 9298122875837170237480) (lf 57728185999399) (lf 57728185999399)) (node (lf 1941707) (lf 105014500917286) (lf 1941707) (lf 1941707)) (node (lf 7584210991) (lf 846753699786424332) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 1080956280485314600) (lf 9731940485) (lf 9731940485)) (node (lf 63225878454323) (lf 981880382721572910) (lf 63225878454323) (lf 63225878454323)) (node (lf 5704818709) (lf 1098976173398417458) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 945837291111579668) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 92365419511832) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339638497305) (lf 860264503768612872) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675210) (lf 111063493050442) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 6979715108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664369572614215221262) (lf 756690505747988508) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 860278798225293332) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1062924286098178056) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 846777889042399280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 945857083797553208) (lf 4764803079)) (node (lf 101166412513416) (lf 14227767348) (lf 101166412513416) (lf 101166412513416)) (node (lf 1062970471896088716) (lf 1098969576328912934) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722695729) (lf 76972793659404) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222791) (lf 117660831187030) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 136347495694388) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 1004413780195098684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131065) (lf 828743702276407316) (lf 8121131065) (lf 8121131065))) (node (node (lf 3959644179) (lf 954858784151683096) (lf 3959644179) (lf 3959644179)) (node (lf 136352328261800) (lf 1004411577682149384) (lf 136352328261800) (lf 136352328261800)) (node (lf 12839492374438441861204) (lf 120959097700444) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023663) (lf 1062950674377408548) (lf 2023663) (lf 2023663))) (node (node (lf 2214830105) (lf 7084369465202851627036) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 1004411578487455764) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7231925392399170682888) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 945863679390810160) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 945859282820808764) (lf 92918464454791)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 63228026200147) (lf 105015977410608) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 9002839847275296391180) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715081) (lf 95667175669776) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299797) (lf 8043735292514105196622) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 945863686705791044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 9002893894868871446548) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 100062001020952) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 76972189581324) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 630578717038575624) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 1062964968028782628) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 11274715176) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 91265840758820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 846751503716155400) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 129749620686896) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 8707773027779420438578) (lf 1335429)) (node (lf 8486322024707362447522) (lf 9150404808059149271080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519692063694914) (lf 120952655151140) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 6789068428839538032652) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624500363) (lf 117658683621400) (lf 990902975675990090) (lf 13624500363)) (node (lf 35737416622097) (lf 138555109113976) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433491) (lf 1004406082942500914) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 1062930883167944724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190542357) (lf 954848888546885656) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 1117010363385905238) (lf 35737953558581) (lf 35737953558581)) (node (lf 991257) (lf 1004423676470984774) (lf 991257) (lf 991257)) (node (lf 139105067180221) (lf 91266444738596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 119853210615832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472891) (lf 990868890211549196) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 666607518621007880) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 828755793683021866) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7305793459875714990136) (lf 2483200005)) (node (lf 57727649128485) (lf 1134999473396383784) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832722061) (lf 860290894061338662) (lf 14832722061) (lf 14832722061)) (node (lf 16175194343) (lf 1098955282677268492) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 1597536) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 100062001020980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 882810542673657912) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 6936777493816350752788) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 11677319192) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 1004384089891045384) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 1062960569982378058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 846774590507466788) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 105563585773596) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 81370236190740) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 747672311913824264) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 945857082320945200) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3260781) (lf 9003002001051137835064) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 16912449588) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339913230) (lf 860290894329774122) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323209264) (lf 7453286323483111211020) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1187857) (lf 1117024657037197347) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 927841585239539766) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 1004423675799896124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 7305757411287486660628) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698127515) (lf 100059182432280) (lf 14698127515) (lf 14698127515)) (node (lf 67623924949035) (lf 990866691188293640) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853205) (lf 1062972122370768988) (lf 14832853205) (lf 14832853205)) (node (lf 1958079) (lf 103361072824356) (lf 1958079) (lf 1958079))) (node (node (lf 4362346521) (lf 8043645193033766928412) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 1004418175557320724) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 9002812823478508863496) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 1098986069003108400) (lf 3211569) (lf 3211569)))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 1098981670956892220) (lf 756683911430455428)) (node (lf 25841409253391) (lf 14227865684) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 122608700391472) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 8707709956493916209164) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 119856431841296) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 981897974907617358) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167513) (lf 990899676537126980) (lf 5839167513) (lf 5839167513)) (node (lf 16846315739) (lf 909808495569223700) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 963875879145439256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 860280996711710732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 6789032397843495747592) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 134148204068900) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348927599102173218) (lf 113260972589096) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1035945575865442498) (lf 105015306240036) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 109412288176133265261412394) (lf 9002893888271801679880) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3350935) (lf 7453313365971596410930) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 7231970451485188653106) (lf 90117)) (node (lf 30239724216359) (lf 136350717116456) (lf 30239724216359) (lf 30239724216359)) (node (lf 581701) (lf 107764957872164) (lf 581701) (lf 581701)) (node (lf 16040943819) (lf 909801898499457032) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3506557) (lf 9002956971651933814852) (lf 1006739467)) (node (lf 131403384971431) (lf 14362083414) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 122609640030256) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329415221) (lf 990868890815528972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10403094675) (lf 783705503489703952) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 8043744303011894837332) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 1062957277017636932) (lf 712729) (lf 712729)) (node (lf 9298289549712696230074) (lf 990873288862040084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 113256140750872) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 860288693293219852) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 630578721601978376) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 801732000116785190) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3162451) (lf 8707854092572713254962) (lf 1335435)) (node (lf 26940786663461) (lf 9150449844055423057960) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 129755190755364) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 8117234002149041668108) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094371930122) (lf 136352529055768) (lf 1062964968028962898) (lf 1206980094371930122)) (node (lf 62125695639569) (lf 95663954493486) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158341) (lf 909832140035276850) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 6936741465019331723284) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83418980840614172431630340) (lf 11274616856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023607) (lf 1135026961187078234) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 1062958370959122502) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 101158828245028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 138546787385368) (lf 270363) (lf 270363)) (node (lf 1135012671898730652) (lf 1062926485121916940) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 801715503818375176) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 846774590507466800) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 8117459206319666413624) (lf 13221568645)) (node (lf 57728186064937) (lf 116559910174766) (lf 57728186064937) (lf 57728186064937)) (node (lf 1941725) (lf 1004413778718703654) (lf 1941725) (lf 1941725)) (node (lf 16040911055) (lf 828739301008605196) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 113260637192270) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 1135009369000722484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 122607895380024) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 8707664924895688933396) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 14227767320) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 105012487651336) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 990907373118521426) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 1098976173398310948) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 106115557171361) (lf 860290892853379092) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 882780298319101960) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 882808885621522480) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 882808888037507132) (lf 13355901063)) (node (lf 129204361715851) (lf 12483035194) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 990885382885965866) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 7231952416195958210572) (lf 1990771) (lf 1990771))) (node (node (lf 10035244966473436872712) (lf 756683905725431824) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 33538930286613) (lf 1135009369001033786) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839151127) (lf 1099000917242314812) (lf 5839151127) (lf 5839151127)) (node (lf 136905708437688) (lf 8707709960891962720276) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698373275) (lf 117653515960344) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 1062954524547579912) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 129757338239080) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 1062957271447273508) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329821) (lf 9298113862040845713436) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 122605479460884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 828737105206640648) (lf 8121098345) (lf 8121098345)) (node (lf 3375413) (lf 111057654333488) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 882803390479368242) (lf 90119)) (node (lf 96218610196615) (lf 819747494782468136) (lf 96218610196615) (lf 96218610196615)) (node (lf 581641) (lf 108858027065380) (lf 581641) (lf 581641)) (node (lf 15772246187) (lf 1062924286098735112) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3473791) (lf 1098986069003403332) (lf 5033517067)) (node (lf 1071961176664260774) (lf 131956025983066) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 129749620613168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 81367081975828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 8855301925681393827856) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9298140914424935563348) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 1098986069003329604) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366077) (lf 1098959680724336660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914654638229) (lf 1117009263874179096) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 882782499154460684) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 666607514862911496) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 882796793409601574) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3391835) (lf 9003074055346641010738) (lf 872488965)) (node (lf 31339370061863) (lf 8855392010868080934952) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 134148203995172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 747674506507878412) (lf 1957999) (lf 1957999))) (node (node (lf 9731940491) (lf 783718705078321192) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 954858784957300782) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7852499029) (lf 105015306682418) (lf 7852499029) (lf 7852499029)) (node (lf 1135041812513980628) (lf 882786895388868628) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670533) (lf 837761893560287256) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542185) (lf 107764958093380) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 111055640854564) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 7822176177757792567324) (lf 778267) (lf 778267)) (node (lf 532543) (lf 105013292859412) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 891787497707962376) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 990889780730806320) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3309923) (lf 8707773031077955321912) (lf 882786900221427845)) (node (lf 101166412513416) (lf 138550143057966) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832672909) (lf 122606687420454) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 909804095509233676) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 116554675683363) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 113256140750900) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 1004410481660166204) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393785) (lf 7305739396888977145876) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84626873552489231146975240) (lf 16107044888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136352328261814) (lf 882780300131205128) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555767837) (lf 1062972121699680338) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 945857082320945188) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 864776894657495068) (lf 1564815) (lf 1564815)) (node (lf 9445602264933595545760) (lf 882786897200971796) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134156258156740) (lf 74773770403848) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162407) (lf 1098981670956531760) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751602697) (lf 3277173) (lf 891816087292264508) (lf 2751602697)) (node (lf 1053937981793255562) (lf 12885688384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16107815056) (lf 122607492284464) (lf 16107815056) (lf 16107815056)) (node (lf 8255332403) (lf 8117396131735627300876) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520417976457) (lf 756683908678221840) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 9298140903429819285568) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 909834889686761540) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 8117450179329202356244) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521685) (lf 136347495333912) (lf 51129505521685) (lf 51129505521685)) (node (lf 102816351084699) (lf 860268902083624972) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 1099008059235991647) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 111057654333476) (lf 8657969249) (lf 8657969249))) (node (node (lf 319523) (lf 1134992876326617116) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1098983322371915796) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 7453331357280361742344) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 120953259130928) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 9002902918560800620594) (lf 1106053)) (node (lf 127005875364007) (lf 1080956277062271016) (lf 127005875364007) (lf 127005875364007)) (node (lf 7046995977) (lf 122609103093796) (lf 7046995977) (lf 7046995977)) (node (lf 1639371844329750628) (lf 6124985642184786214924) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476787339) (lf 1335320) (lf 1098987168515031110) (lf 11476787339)) (node (lf 35737416622121) (lf 16912449632) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 134155384815664) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 882786895388770324) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7748434236364146507923) (lf 85765396856856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 981902372954128470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991329) (lf 945864786217418822) (lf 991329) (lf 991329)) (node (lf 114852675792889672658288700) (lf 846767993437601828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730837) (lf 1080981565829988376) (lf 121508719730837) (lf 121508719730837)) (node (lf 11658900736126696767540) (lf 909804096918732812) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925349) (lf 7231790284410349322248) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 990883184466690086) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 8117414170323392626744) (lf 1409392645)) (node (lf 57727112241161) (lf 981877084186689576) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663117) (lf 122606686961702) (lf 1663117) (lf 1663117)) (node (lf 7449960527) (lf 882782497342259212) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537279629) (lf 12886237248) (lf 10537279629) (lf 10537279629)) (node (lf 63225878470707) (lf 1116988373153349678) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433429) (lf 1098983324385181746) (lf 7852433429) (lf 7852433429)) (node (lf 7986798647) (lf 990873288056373268) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558232961156) (lf 1080956277062172696) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279119913) (lf 630578720997998600) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191345281055680184474) (lf 111057654505546) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 129749620228132) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319067) (lf 9297915703657241051164) (lf 1319067) (lf 1319067)) (node (lf 1581247) (lf 860280997248581652) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1098953083654012936) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 882806686598234160) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3506539) (lf 8707809059874974351416) (lf 4765048839)) (node (lf 12349415560) (lf 14630469684) (lf 12349415560) (lf 12349415560)) (node (lf 1695823) (lf 105014769352746) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 1062926485121531916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 1080981565829988387) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 138546787385396) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 1004418178241675324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926621024313) (lf 8707691946493453205524) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537361555) (lf 963865983540641816) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 909801897895477256) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 122610311299164) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023647) (lf 1098979471933243428) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 7084387479601361141788) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 909808494965243924) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 7305712368694143107080) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 990899676335603760) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 990895279094595644) (lf 92918464454789)) (node (lf 26941189349415) (lf 13825212494) (lf 26941189349415) (lf 26941189349415)) (node (lf 63228026216531) (lf 122608163455024) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 7453331359479384997900) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 9664102416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987297813) (lf 954876377143345230) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272597) (lf 945863680263340100) (lf 6510272597) (lf 6510272597)) (node (lf 16980599019) (lf 891794097059708948) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 1116992771199516696) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 122604942032908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 6124949611188743929864) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 120953259130916) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 100066832859176) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 105014769303588) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 8707709954294892953608) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 134148204068912) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 9002920932959310135346) (lf 1138823)) (node (lf 8486285992611741450374) (lf 7822257249148155150376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175256455500754599946) (lf 122610311200804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 6936642381429482881036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 117660831105048) (lf 1062960569982451786) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 819750793317351470) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933397) (lf 882810542271004722) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028069) (lf 1098959680723779604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46732801155093) (lf 963856087935844376) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 9150666042126304673878) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 108864469794886) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 1062940778772611108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939732) (lf 1117012562409111576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 105012756545548) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 8707529810309797806088) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 882798990016774186) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 7453367412465659838520) (lf 4630683653)) (node (lf 31338833158153) (lf 11677368366) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906463885) (lf 882810541465698342) (lf 15906463885) (lf 15906463885)) (node (lf 16175194319) (lf 747674507178983436) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 16107462768) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 1116992771199516724) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 882806688410271800) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 7231925398996240449556) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 426008) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 105012487553032) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 882803388063301668) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 116558702215196) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 122605479002132) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 9002758780282980319240) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 990893079265738800) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 1098979471933636664) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 105565330604086) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 882810541734133802) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188991536) (lf 801717706465624076) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 26939175854093) (lf 756683904919994384) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 9298140897932261146678) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 105015977771068) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283577) (lf 7453331363877431509012) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 102258474123288) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 1004423672310235144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 1098999268176199772) (lf 139103053766869) (lf 139103053766869)) (node (lf 1827007) (lf 1062952873400696868) (lf 1827007) (lf 1827007))) (node (node (lf 4362346513) (lf 9298023790048298139676) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 990896931314827284) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 6936804508817045258248) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 909835981346619440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92368171745412) (lf 3375485) (lf 9003074060844199149628) (lf 92368171745412)) (node (lf 61026049810471) (lf 131955623329876) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 108864469516336) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 7305793435686459179020) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 9664462864) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 1080977167783559246) (lf 30239992635415) (lf 30239992635415)) (node (lf 794711) (lf 1004423676336767044) (lf 794711) (lf 794711)) (node (lf 16846315707) (lf 8707773011286746021908) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 105559559241752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 105012756086796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 6936606350433440595976) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 1099008059235991588) (lf 17248952513) (lf 17248952513))) (node (node (lf 10773348921001831055364) (lf 116559507521576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 963883583311200390) (lf 122607492284452) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 7453376393276635529224) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 8117396152626348228658) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 846774593460338738) (lf 155653)) (node (lf 56628540203047) (lf 783718697629237288) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047012421) (lf 107758515421220) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 8707773004689676255240) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3539325) (lf 990899677141106756) (lf 2885787659)) (node (lf 131403384971407) (lf 131955757547606) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 120959097602096) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 8707854071681992327180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 7084333429808762830864) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 963886874932985940) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885273) (lf 1062957271447494724) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 8707854076080038838292) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 1135020364117164056) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 860290892316508172) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 8707493781512778776584) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 9002812839971183280166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3227987) (lf 9003001997752602951730) (lf 1335443)) (node (lf 31338833174565) (lf 7822347321140702724136) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772377291) (lf 129749620613156) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 666609717644263436) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094170578948) (lf 138546786885656) (lf 1062970465587101788) (lf 1206980094170578948)) (node (lf 62126769446929) (lf 1135002771930906670) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 1004413779524010034) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 801722100888240148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980840616371454885892) (lf 783718697226534936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772715033) (lf 1117024657037197408) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 1062972120894373958) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 103358119936036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 1117024657037197336) (lf 270359) (lf 270359)) (node (lf 138551150198940) (lf 1062972117002059788) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 828737101985251336) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 882803388063301680) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 891813888269008952) (lf 10000375941)) (node (lf 57727649128457) (lf 11677728814) (lf 57727649128457) (lf 57727649128457)) (node (lf 1810573) (lf 945860936248999974) (lf 1810573) (lf 1810573)) (node (lf 16040911023) (lf 846753699786522636) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 963886879429279828) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 105559559241780) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 1098983324787834936) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 9002812830075578630164) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 14362001432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184553) (lf 1004400582565707784) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398294557) (lf 1004423677276291154) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 846777889042399268) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 783712100559470620) (lf 1237135) (lf 1237135)) (node (lf 141300197728441) (lf 846758100181942292) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 891787497708060680) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 990895278289027120) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 8707746011679214305340) (lf 13356032135)) (node (lf 129205167022219) (lf 131953878499386) (lf 129205167022219) (lf 129205167022219)) (node (lf 1974479) (lf 1004423674591936554) (lf 1974479) (lf 1974479)) (node (lf 7852679251) (lf 7305739392490930634764) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 7084306408210998558736) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524332597) (lf 927847082797678656) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 891820491177246788) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477880) (lf 9002857866071852417044) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8043618171440365453450) (lf 119852807651352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 1062924286098661384) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353237) (lf 134153237332072) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 1098986069003108388) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329809) (lf 963856088607408156) (lf 12953329809) (lf 12953329809)) (node (lf 15369674949) (lf 1062954525352886292) (lf 15369674949) (lf 15369674949)) (node (lf 7584161833) (lf 8707691939896383438856) (lf 7584161833) (lf 7584161833)) (node (lf 3391797) (lf 1098989367538040880) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 8707746006181656166450) (lf 155655)) (node (lf 127005338443943) (lf 864783491727261736) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047012361) (lf 122608834625572) (lf 7047012361) (lf 7047012361)) (node (lf 9224444023324234301610) (lf 1098953083654569992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3506559) (lf 9003074065242245660740) (lf 9597722763)) (node (lf 1071961176664260750) (lf 138553095848026) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 129757338239024) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 801722100888141844) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 954842292282884112) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 1080980466318442580) (lf 135801968418983) (lf 135801968418983)) (node (lf 991317) (lf 1099000917779185732) (lf 991317) (lf 991317)) (node (lf 68727329235005) (lf 9003074038853966594068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 1135023662652096536) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 1004410478438940684) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 6567707497755597504520) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 891803992664358950) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 7231970454783723536440) (lf 1409359877)) (node (lf 26940786663433) (lf 9298113868637915480104) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663173) (lf 134155384815652) (lf 1663173) (lf 1663173)) (node (lf 7584211047) (lf 76969035464716) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246859) (lf 864783498371137576) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 963865984212058158) (lf 1466419) (lf 1466419)) (node (lf 6241820693) (lf 122607492726834) (lf 6241820693) (lf 6241820693)) (node (lf 1135043461982748884) (lf 891794094777827348) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85771907383428) (lf 864783491727163416) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542169) (lf 122609103093823) (lf 35737953542169) (lf 35737953542169)) (node (lf 120410684874907) (lf 990902975072010314) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 115454224236580) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778263) (lf 7895963154052764991516) (lf 778263) (lf 778263)) (node (lf 516155) (lf 81370236092436) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 990866690986508296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 97863514603568) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3342691) (lf 9002920936257845018680) (lf 1105927)) (node (lf 12349415590) (lf 12482723892) (lf 12349415590) (lf 12349415590)) (node (lf 15906414733) (lf 1062954526560845862) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 945832893065068556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 1080980466318344227) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 117654187327540) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 909832140706365500) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440295481) (lf 7453313349478921994260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959660571) (lf 16643981336) (lf 3959660571) (lf 3959660571)) (node (lf 136351858475176) (lf 1004410478170505224) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 1098993770618060882) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 990893079265738788) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 954848888547082268) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151776) (lf 1004410478975811604) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 1062924286098276360) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 891820483057057840) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751668233) (lf 3309941) (lf 8117477222917199183932) (lf 2751668233)) (node (lf 1053944578863022218) (lf 131954281152576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 105015708942384) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 828739304229896204) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940489) (lf 8855193839290336739344) (lf 9731940489) (lf 9731940489)) (node (lf 33538661720085) (lf 1116998268757999680) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 909834883244310596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 882786897804951572) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521677) (lf 138546787024920) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001260109995) (lf 666609717040283660) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763703452) (lf 1099008066416705644) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 1062960569982205988) (lf 8657969217) (lf 8657969217))) (node (node (lf 352291) (lf 9298239962830412316700) (lf 352291) (lf 352291)) (node (lf 5839118407) (lf 1099000914557960212) (lf 5839118407) (lf 5839118407)) (node (lf 7449976939) (lf 7748479262460251439112) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 1062970465587003440) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 8117477217419641045042) (lf 1138821)) (node (lf 127005338427527) (lf 7084369471799921393704) (lf 127005338427527) (lf 127005338427527)) (node (lf 860169) (lf 115461539381284) (lf 860169) (lf 860169)) (node (lf 1639378441600868458) (lf 666609713886167052) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476885643) (lf 1597464) (lf 9003074066341757288518) (lf 11476885643)) (node (lf 26941189333009) (lf 136355548954736) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820755) (lf 860288695843356722) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028083) (lf 891794094777729044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 819740897712504856) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9150566962934502342742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794649) (lf 1004418178912763974) (lf 794649) (lf 794649)) (node (lf 139105067245805) (lf 882796790993436708) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730829) (lf 1117010363385823256) (lf 121508719730829) (lf 121508719730829)) (node (lf 11658900734477227950108) (lf 945832893937762316) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990885) (lf 7305577260705321746440) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 1062940778773151782) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 846777891995222072) (lf 2483134469)) (node (lf 31339370061861) (lf 9298140890235679752232) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832722117) (lf 860285396503117862) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 76972793561100) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 14362632278) (lf 10537246853) (lf 10537246853)) (node (lf 92484965266054652776169490) (lf 864791188308672564) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045637) (lf 1098976173398679602) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 81370840170516) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 1116985074618007576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119897) (lf 1004379691844468744) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 122609103339594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 134148203610148) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 95667980976156) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 1004396185324437524) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 747672308155727880) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 891813885987192880) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 990893080071340088) (lf 9597689991)) (node (lf 1400875) (lf 786484) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 860285396771553322) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13577312605488510992432) (lf 1098955282677366796) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892968591) (lf 136350381572192) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834789) (lf 864791190456238134) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364884) (lf 990896933999181884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121032761) (lf 9002839851673342902292) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537361547) (lf 95663954444312) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 1004413776705437704) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861148) (lf 1062970471157170268) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023615) (lf 882808885621522468) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 837755299040804892) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 1004413777510744084) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 801715507442368520) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 107759119401008) (lf 3359023) (lf 3359023)))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 8707854098070271393852) (lf 756683911430455428)) (node (lf 26941189316623) (lf 117661971955796) (lf 26941189316623) (lf 26941189316623)) (node (lf 50033618214931) (lf 107764957872176) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 8117414146134136815628) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 105562780467216) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 9298113889528636407886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 712789) (lf 1004418178778546244) (lf 712789) (lf 712789)) (node (lf 16980599003) (lf 9002902902068126203924) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 954865381221548056) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 860278797688422412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 630578717843881992) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 1062970465587003428) (lf 17249050817) (lf 17249050817))) (node (node (lf 1466531) (lf 102265856147496) (lf 1466531) (lf 1466531)) (node (lf 127007486173319) (lf 12818186276) (lf 127007486173319) (lf 127007486173319)) (node (lf 8255266891) (lf 7305793433487435923464) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 1099008059235991600) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 945853785262669874) (lf 1204359)) (node (lf 8486322021408760414342) (lf 7822284270745919422504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 12818645028) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 7231790286609372577804) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 10939531288) (lf 1098989367538286666) (lf 1155085)) (node (lf 62125695688721) (lf 837765192095268910) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995625029) (lf 882803389875388466) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 6936723450620822208532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801187861) (lf 981870486713761816) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 9298239994716249522262) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 108858631249990) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 93461709930532) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939724) (lf 1135026961187029016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 76972794044428) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 9002677715489687502856) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 93465468076074) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 8117450199120411656248) (lf 4630814725)) (node (lf 57728185999397) (lf 100067235512366) (lf 57728185999397) (lf 57728185999397)) (node (lf 1810629) (lf 882796792805621798) (lf 1810629) (lf 1810629)) (node (lf 16175194287) (lf 6567788564747913576460) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 864786790463569966) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 864793387331960884) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 891817741928415288) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 7305712375291212873748) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 12214255640) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 74773166325768) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555817045) (lf 1098989367538212938) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 891810587452260388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 119857237147676) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 860285395295158292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 801715503818473480) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 101162049536048) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 9003074058645175894072) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 12214599734) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714439) (lf 882798991828877354) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 8707664920497642422284) (lf 16175194349) (lf 16175194349))) (node (node (lf 26939175854089) (lf 9663873040) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 9298023806540972556346) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 122608163815484) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 7748479269057321205780) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111123) (lf 105557411659800) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 105012488110088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 1098999263142862940) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 1098981670956531748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 927827291588378652) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 990873288258060308) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 7231952413996934955016) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 108858631045168) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92368641532038) (lf 3391869) (lf 891820485338775620) (lf 92368641532038)) (node (lf 91277957943850287122137102) (lf 136353669906516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438002440724053245970) (lf 122608834625584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 882782499758440460) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 131951059927056) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258023) (lf 1117005965339394126) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967255) (lf 107764958167108) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 9002920916466635718676) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 1116998268757737496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 122604942131212) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 7231754255613330292744) (lf 1827023) (lf 1827023)) (node (lf 1157563659344281792) (lf 765703203097755686) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 88255274414891845003001860) (lf 119858042454056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 105015708942372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 891787499989942280) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 828760194950823986) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 8707709977384637136946) (lf 286725)) (node (lf 88859811120685952419553314) (lf 7084333443002902364200) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4765294601) (lf 122608700391460) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 990866691792273416) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3359103) (lf 9003002007648207601732) (lf 5033271307)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410819158163) (lf 12818645040) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867061) (lf 1062926485121990668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 8855220860888101011472) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9298122900026426048596) (lf 101717107859607) (lf 101717107859607)) (node (lf 794709) (lf 1062972120760156228) (lf 794709) (lf 794709)) (node (lf 70926889558125) (lf 9003001981259928535060) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386186381) (lf 981901273039798296) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 1004406080392364044) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 9002641686692668473352) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 828753597881057318) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 1062947375842918450) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 927833888658145320) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504331) (lf 129757338239012) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 8707529812508821061644) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094371930116) (lf 138546787147800) (lf 1098999263142936668) (lf 1206980094371930116)) (node (lf 11215908654132681310224) (lf 8855301942174068244526) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327135158293) (lf 990889780932476978) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 828743699055116308) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980840616371656237060) (lf 92362466721816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136297) (lf 122607492390962) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 1098987168514957382) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 107756703318052) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 1135043453861691416) (lf 778273) (lf 778273)) (node (lf 138551351550108) (lf 1098955282677751820) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925283) (lf 846751500763168776) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 909824986230177840) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 7748542339243313807416) (lf 13221601413)) (node (lf 57728185999369) (lf 131953073193006) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941645) (lf 1004423674323501094) (lf 1941645) (lf 1941645)) (node (lf 16040714415) (lf 882782497342357516) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 963886881576763476) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1116998268757737524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 882810542942093372) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 6936804515414115024916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677893641) (lf 14630469656) (lf 1677893641) (lf 1677893641)) (node (lf 105565532897448) (lf 1004406080123928584) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718605853) (lf 115461539561554) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 882806686598234148) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 819740897712701468) (lf 1564823) (lf 1564823)) (node (lf 869299194305118368) (lf 1004406080929234964) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 909801896485978120) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 103361072824368) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3539313) (lf 9002893916859104002108) (lf 1122313)) (node (lf 837765199679471754) (lf 138550948364346) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695889) (lf 105014769811498) (lf 1695889) (lf 1695889)) (node (lf 7852679219) (lf 7453313345080875483148) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 7822176171160722800656) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 963875879816708160) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 891820484734795844) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200461496) (lf 7305793440084505690132) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1286173) (lf 6442876952) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 1098983321566609416) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832803997) (lf 134148204068959) (lf 14832803997) (lf 14832803997)) (node (lf 8658067521) (lf 108858631045156) (lf 8658067521) (lf 8658067521))) (node (node (lf 105563922071696) (lf 981870487116922908) (lf 105563922071696) (lf 105563922071696)) (node (lf 14295801989) (lf 1062930883168428052) (lf 14295801989) (lf 14295801989)) (node (lf 8121032745) (lf 7231970428395444469768) (lf 8121032745) (lf 8121032745)) (node (lf 3359031) (lf 990907372917112880) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 9002893911361545863218) (lf 155659)) (node (lf 100616656707719) (lf 954855485616848936) (lf 100616656707719) (lf 100616656707719)) (node (lf 860229) (lf 111063492804644) (lf 860229) (lf 860229)) (node (lf 1941613) (lf 9003074032256896827400) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3539327) (lf 909835983359918150) (lf 10403029131)) (node (lf 1071961176664227982) (lf 16107044960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 134153237332016) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434528969722038816768052) (lf 828743699055018004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161240211) (lf 756690501989793816) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1117009263874277460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696345) (lf 909835989198389318) (lf 696345) (lf 696345)) (node (lf 68726792364093) (lf 91262686642212) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386137229) (lf 981902372551442456) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 1004411577950584844) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 6789068426640514777096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 909818391173873702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3195229) (lf 7305757431078695960632) (lf 2483101701)) (node (lf 57727649128487) (lf 963862685677174824) (lf 57727649128487) (lf 57727649128487)) (node (lf 1810635) (lf 860280998456541222) (lf 1810635) (lf 1810635)) (node (lf 7584211023) (lf 828739301008506892) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 92369916264488) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439284441139) (lf 9150548926545760272430) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433477) (lf 1062954527366152242) (lf 7852433477) (lf 7852433477)) (node (lf 8121147479) (lf 909808493555744788) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 963862685005709336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 14966128703) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407790235) (lf 1004423676739420234) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513899808129212) (lf 120952453464100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778255) (lf 8043537106642709839900) (lf 778255) (lf 778255)) (node (lf 516151) (lf 122605478903828) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 74773770305544) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1098976173398310960) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 8117513249515194957880) (lf 2617319431)) (node (lf 11342758024) (lf 12885426228) (lf 11342758024) (lf 11342758024)) (node (lf 15906611341) (lf 1098983323579875366) (lf 15906611341) (lf 15906611341)) (node (lf 70926084186217) (lf 990868890009862156) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 1135023662652096547) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 131948912312372) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 909830485197799484) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 8117396136133673811988) (lf 8121131113) (lf 8121131113))) (node (node (lf 6107144219) (lf 16912449560) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780456) (lf 891817738707189768) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718556701) (lf 1099000918718709842) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 101162049536036) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 1134992876326256668) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 891817739512496148) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 1098953083654111240) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 909834881834975280) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3342709) (lf 909830485801779260) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 136352327729216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 122607894986800) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 8707691942095406694412) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715085) (lf 9150341744470226436112) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 7896161339924160348238) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553853078) (lf 1004413780731969604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 8707745989688981749780) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 864791188308672536) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 105012755988492) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 115455700910116) (lf 8657838145) (lf 8657838145))) (node (node (lf 417827) (lf 95668786282536) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 105014500835364) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255283307) (lf 8117414143935113560072) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 1098999263142838320) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 909824988243640370) (lf 1204357)) (node (lf 6715398561535624495238) (lf 7822239234749645635624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979639883) (lf 120959097602084) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 6567707499954620760076) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624369291) (lf 95668450738200) (lf 945866979402203210) (lf 13624369291)) (node (lf 62125695688745) (lf 138554572243056) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933445) (lf 860290894866645042) (lf 5704933445) (lf 5704933445)) (node (lf 136905641320661) (lf 81370840072212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004497941) (lf 864776894657298456) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 1080981565830070358) (lf 1515577) (lf 1515577)) (node (lf 8120967193) (lf 990900782491205702) (lf 8120967193) (lf 8120967193)) (node (lf 139105067245757) (lf 909818389160312868) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 1135024762163740696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187741) (lf 1004418175020449804) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 8117233999950018412552) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 1098969576328986662) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 9002857885863061717048) (lf 4630618117)) (node (lf 26940786647049) (lf 1080956277062631464) (lf 26940786647049) (lf 26940786647049)) (node (lf 13624713357) (lf 860288695038050342) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 1062926485121433612) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 1335392) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 954863182198259764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 1099000916571226162) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 1098959680723877908) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747780) (lf 1134999473395925016) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953443865) (lf 860268901815189512) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029609626) (lf 1062960575552520266) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 828760191729549348) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 10469408796) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 105013292957716) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 6936723444023752441864) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 909828284765110320) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 8707854095871248138296) (lf 10134560903)) (node (lf 58827831894059) (lf 16107044916) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339945998) (lf 860288695306485802) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242032) (lf 7231925394598193938444) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7600842263877932630150) (lf 136352529055840) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 9150449851752004452406) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 990895278490615868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445950943288) (lf 7231970434992514236436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 1116988373152940056) (lf 12550643867) (lf 12550643867)) (node (lf 32439015923739) (lf 1004418174752014344) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492372788973043740) (lf 1062970465587028060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958111) (lf 990895278289027108) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 9297996768450533867548) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 945860935041040404) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 8707664918298619166728) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 1062957271447273520) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 1062952873401057340) (lf 79174032212100)) (node (lf 61026184060967) (lf 119860995244116) (lf 61026184060967) (lf 61026184060967)) (node (lf 63228026183699) (lf 107758515421232) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 846753702739410956) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 116557896908816) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 963883576398102606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120885333) (lf 990899682979577924) (lf 8120885333) (lf 8120885333)) (node (lf 16980598971) (lf 7748542319452104507412) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 954868679756480536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 1004393985764278284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 6567671468958578475016) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 129749620686884) (lf 17249018097) (lf 17249018097))) (node (node (lf 10773132748219717271556) (lf 105564391079976) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023044231) (lf 14965669924) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 882780300735184904) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 6936804531906789441586) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 8707809056576439468082) (lf 1335431)) (node (lf 8486322024707295297670) (lf 864783493874843688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 6980100132) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 7453151215494289850380) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 13087014936) (lf 9003074068540780544074) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 864786790262145070) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045651) (lf 1004410480989077554) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 747678908983590932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 83418980732527781374738436) (lf 85768349646872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558569) (lf 1080983764853325914) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978131) (lf 122608834904134) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224653501) (lf 93465468026916) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 131948912312344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565801365660) (lf 122604942589964) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892547) (lf 747672307484622856) (lf 1892547) (lf 1892547)) (node (lf 3227925) (lf 7453313361573549899818) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 882806689014251576) (lf 9463472261)) (node (lf 57727112224777) (lf 102266258800686) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941701) (lf 1004410480183771174) (lf 1941701) (lf 1941701)) (node (lf 16040943823) (lf 747674510937079820) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 95668451147822) (lf 5301723147) (lf 5301723147)) (node (lf 133602945163411) (lf 954865381221548084) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206611) (lf 1004413779926663224) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 7453286327881157722132) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 12482723864) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 122604673597448) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057755) (lf 1099000918181838922) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 97863514603556) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 10469769244) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288176160) (lf 1004400583371014164) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564549) (lf 828737101985349640) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 1062950674377408560) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 7305793462074738245692) (lf 13355835527)) (node (lf 102816082649227) (lf 131953610063926) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893165199) (lf 1004410480452206634) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 9002812825677532119052) (lf 17248952557) (lf 17248952557))) (node (node (lf 26939175837705) (lf 92368640737296) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 927843784262795322) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839151175) (lf 1062954528037240892) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 8117414150532183326740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 113254932578328) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 74773770788872) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 129755190755432) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 891820483057057828) (lf 2105473) (lf 2105473))) (node (node (lf 6510092321) (lf 8043735265026314502172) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 1004423673115541524) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 7453313342881852227592) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195187) (lf 1062958370958917680) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92368641532036) (lf 3416479) (lf 909834883848290372) (lf 92368641532036)) (node (lf 91277957943849737030778894) (lf 138552693194836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020455122562727954) (lf 111063492804656) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 8707745985290935238668) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 136349106503696) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1135020364117311566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272537) (lf 107759119622212) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 8117513229723985657876) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 1135012667535654936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 860285394758287372) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 7305541231908302716936) (lf 6510321697) (lf 6510321697)) (node (lf 3162371) (lf 828753594659766310) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927598900822020) (lf 11275075624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 105015977410596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 8707754990291166740488) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 8707691962986127622194) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p26554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc00847ab83ae15c42c0883d10fe1eac0a6817910fa1bb4389883b11121fbc16f835aa2df116c215435b875a0d6a1aec3ad06b9148e2b9852288ab15dc22a44598aee116220dc3d50835107e1ea841e88330f5420c447f87ae11fa77fc4b11dfd24a61da892887d30f641f4515583e2455256bc1f315ad45461da9150a2af0f7c8ab512f8bba44ba1d7c67f075d43d61e890f4a2bb16f4885511180b6444209bc3b9026d43961da90e4a1ab158c86a428b87720a2a148c3b90521118e2be846284cf07cc133426b83e609aa134c1f304d114c62bc853088570f7421550cf83ea433a187c3b7061d0c4e1db8312862b0edc18a437b876a0dea1bac3b506e90dce1da8372843b07c410e421983e2086210fc1f1043d09b60f9826c858707d416142c783ea0b1a248c3df0921122e1ef848a842f07c410b43ff87b60ffa278c57b09e113be2bd84ee89db15ec2764311876e0c42868c3b521a10b2e0fa82ca858b07d416242c983ea0b22137c1f304dd10061ed840087fb0f6c1fe43f987b60fe21fdc3db07f5123e1ef848e89d315ec27444eb8af613aa1e4c3b307910f2e1d983ca878f0ecc1e345398af214e229ac5790a6914ce2bc85328a6f15e429b514b87b64572244c3df091144fe0f9914aa247078c89f50f18af643c287fc1f5224521d61db90fe8f4f21d43d3428d842e08742eb828ca2db041c09a47b58f6a06c28b5c59d0d491fae43a87eaa2d301740e75165a2ca1a3a8b3c63d0cc14596407886ca2c7078c1e651618f4621b28afc75d050e073a8aec0650bba10028adc0d1019a009a6cbceb31f8a05bc727496f82c203140e747b1900e1ec2494c6f706e90fa602183e889ef144428484f713210c9e31c86370b590c8e193896f125a0c8c494496f86760ca450a4327867a0c9c19c896e9adf456c6cb817302ea35ba6cbcd9702de36028adcd911af605c46f7515980b2010403a4a198e821d243944973943225ca56bc3dd0c1616b21bbc3b506ed286656b83370642286256bca23064a2b5a4b9c973126a0c7c4be50b1a19642c42378b18a2af041c247515580b20872244c5790af612228a9c5db0bae1d7215bc1ef056d12361ef81070919454637b837690c30f7c24647d58cb209f643087d4817702ec13e4379876a0de28a7c3b50dee0de28a6c1570339452e305809904d90a3e1dc828ea2930ecc0f183c6a19b0a2c563c6450c8216b255dc1ed010a09724acd0cd12b22b1c55a833b15752b1e1908329158d2566866896b12b20c8c4ae51478e921cfc3725145806e44862dd83e2901f20e440747a390721e8a3d2c3d102e243d489088110ff21e928a1c59b0b3a1c0a869c5dd21a545063ba872ea27f0e7489ec775079944ee3b383bca27316e4017911ca26f1bc43b8875ca26b0f6c2be857b080144ce045825a8fbb21dc3ee4905852e0a844825131a26217042de908ca2633d8c2dc8f64875f044424842ff875e0bfa897c30121a50afe01390d7057e0c42896c57b21b2009c0a981ce8de721fc3d546f18de61bc42d6421b83e2086a869c1f121a50f3e1d9877906820f3a895c3b3079d20fe4018841107d44a602290e3004d449e1da86ff0c6e1d72892c579076a1c043ae51238cfe044416341a181920794079419f833e06cc0d0512185be12ec07b8124a23f16dc0fe511d83d20bbc0ff511b808a063c09646e78dee1d72371c6e70e821b8a88cc7730e51445e88187c2a22b08fc0fd48578e12185a3c2c78510ae184a889c23903f544462cb859107f9443e3288612a21b1c2425c8690a21707a401a81fea21317c43095107816e06040c481cea20b202c881c87110ad44060c680eb016d1e1e3c3886b0d2143fe36281430621205640a8877101143f600d801500ed43ee40a88770f7d43e600d801521ef03b403b50f58b7e00ec25d83e2a1e7170417981fea1e31b140a184eca1df0494876c7c50f43217c3d050eb902a21dc3c7461982e2029a09bc63d051d04c609b8017026101fe04880b680fb01fc009807c8c2b18642c28614a1d3438c09650e78be2185a872c6ff06e9438e0818101039d43861dc828c8e6715f432384628e631cc439f8732a19307d4864486191122182409c87710291e063c088128f9f21dc3e7484f816e008409648278f0e209a3c1c783109d1f7e40b887110491f363e688790fbd437e30b881510ee2152144c3b905111f2e43b87caa1bb0f641f447d190e21f4286dc1e1015e066286cc13d0282009a86bc13f0276009a1e6c3b30799435637a81590a69434e032821ca1a30e5c0f183cc877f0eac1df50cf820a0b1a356c07100e6009a353c6ad0b2a1a9a866d0cd219e0cd418e896ea19f433456b831b12f943361978319065a25ca865c50b0a1213cc4ca50c9820a19d416350c7836a06f40ce50c5836e06fc0ce50c386020d2a0fdc1e903f542f60f8859d057a087a85ad0b9216a42f47ae82cf201142e685c90c185ca0b341708f42a16f42dc17282e11e6942fe3a3873f02ae0dda85ec2d305d23ce285dcf2505ba3e8a85ad0b5217342e416c82ef1e6d42e67a982d5200142de79182ef1f8142d67a28ff705ba40da859c05d00c2073a858d0b10a1213dc58950b1964213cc58a50af808a04d277fc49709523bfa856d0ad215e00ac0178e10a15f42b46c480351add42b60168033007235c2855c1df0779) (q (ReplayFast.packedGroup 6 0x48e454dc3b7247a0ecc55a8a0b07722a6a925c70502ce0e8a91bc04921b92a6e91b8a9aa47b0edc1d98347247949262e483e8a48f1c8c1d05245876a0edc16286630cea1a3c627523da47a0ecc9208c36a48719cc8ab4a0f8a0e283a920d241063e0c944ae5241924e0c84506523f876e0ecc1a3523d97de48d461a83b7076648e61679238a4771a741d15239868e30da91bc293186148d61da83b7058a478433a8bb1189e0bcc5f75233876e0ee4918c059042d47a631891e8a45f0e341d540e18eda076c15280e0a45b07cc0f8828aa4571ddc33046798cfa19e2914c03903ed1966318829d0cb1489e413858ea44b1d043a88660a20314fc375876503ae46441c89100a44702cc0f0819ca443058c3808534a43f1dc434e86e0a43b03140638026a4370534376835aa4331b0c18a521783ca48361a2920ca42b3f742038fd4a427194c431873ca4233fc470582371eed28b62a68a2ca41f08ec798520d8ef244aa905d20b241a3d3c11b8fbca41b091411f8f22a41736fc6f182391b4944a604881f32251482623383fca40f14044c852058a06146458c5203952214644a45201a3fe2a342a089c2a3ff14fc2a689bc821f145408751fd89f624ba4d3c14309e1265629f8920821f144c27d89948217043c08581ce932f269c27e8996a3f7010c03d51f9890213a28a6c19d229a055413651f7802a006c03d51f5876a055c0e751f382ae0de28d5c9a70a7e266a85ed0bd2355478e2b3917123c6009a211c155019f033c21151f18316438a8d4c0912303180413547b3873646a23d6c55f23011e9e33a86a882ef00fc05b414b890213b206ec14d075a074c06e817701b6037c3d987a7029503763d687a90f4e1e2c06e814aa3df171435251d98c8e47628f6c1c5062947ae304826ca3d30a7432b51e785ba373a8f2c04100ed478e0a981290331478608282c2a3bf050c27751c9a3922a42880d1010e2547768ad828ea3ab475424087490a69476e1ef83dd0a65476606a828ea3af14544a651d5890214cc276842721b12c6e27f8b1aa3a7109c0b08536a3a3007409651cf8f6205ea8e6c29d149101fe022807ea397011405b47ab8a9a1eaa8e3c20905160a243a891c6a393141c53e51c7838a0c4a8e2c48121e1470e2ee806507fd444e06a9112a3831e5c40851bf81aa11aa8dec0410f76009a8ddc4cf21b944ee0ef913aa373041409951b78b26168c35451b581fe1e228d9c7af100546c62b386a6a35f054c0aa86aca25b02bc896518d829a46328d6c15302aa009a8c6c389231944f60f2913ca3570c2c163510d8bca01ac88651a982ae453a8d3c1530252066a8d2c61723471e5c42e51a18d7a1d7233cc6790eb9467e0f1919d8ef60f328cdc1e3229946662078fc2a32f1e0c3e0519580b601da8c9c60904dd46462a687650b01463e3a58378a31b1bb41ae518b8c0209a28c4c5c921b9461e42f87fca3031bd40ac9180a30b183c2285171816a04ac0cc488585120a3c320826c8d671f2440840c381861162316c7010a710efe3ee8845056e1acc316884881c30efc8b880e085831bec0ad82c106f51ec63d88884a307056429b5181884214da8bfc72309b545f62de915d22f7445c30b44238846026a8bcc42122ef058c38085368cb71d4427746558cb61cd432a517583ae16028b9c76d077d45c63cc8802a2bf0324870513b8ede0efc41fc83f0b0144ce431865890cf20144335121807e1eec03c479b8f36038a88fc63d21c1444e32390e0a21b038c3cd865895a325ac28a8ad0a20f209c40645238dd6148a880c85f107943ce1198f30a19b02cc0cc50b183c644aa3ddc05500ae073a3c4c7890f75212e0d8884a8f371e6c43350ab803601d24b9cf270b7e3cd24b7c63d051524163fa8842911f0444446c67f059104d6009801d0269222e1dc915e9113011488342bf876e0afa146c1f10519221e27b90b090ff0ee486646198066186243ec5b92219215e2dc885690f315e44b740bb876202ea191c32312e521de151890487570eac89d487187a244823d2c03b0f4921ae2fb913290cb00e4879484183d2447a41cc03f2201207e2db9112856b07bc15a41f783d207da1e0c3ab078109660f6825884bb07b412e425b83da096a2c0c5710b01081e0f58206883b0f5420e427f876209fa0fec1e903f907e60f481f883ff07a40ff42b983de0ae2403c3ab21550ef61d583bc87c70f441f1447d87ae11f21f8c3d307e111e61eb847888f70f5c23d44578aee115a3dbc8070f6d201640388048feb201c3fa47ed900e1fb23cdc8070f3506c642081b08f5f21043d747f99082207a3ccc8410f3100463fc80108f931fe43e447978ff21e5a3c4c8390f1120d641c88348f2b20e43ca486390ca218a40ec86510391f5e43287d690bf21fc43e482b90fe20aa3f8c87f0fe11f9643f87e490932224424478b91121e2a3f7c8890fdd1f9e44487e690a7217c435483390be20ca3fbc85f0fed20c64388830902f21c440b47db90e21f6a3c8c8710f211f6643c87d8908b21dc422477f90ee1dfa411c87710451cf6445873c909b223c39e484b911a1cf2424c8870e7917e642985f88b1f21242c74847908e163a422c8450b1d1ef6426858e8f77212c2c741b18f7606c23dcc7b903611ede3de81b08f671edc0d8478b8f6606c2008c78b00211e263c480108eff) (ReplayFast.packedGroup 6 0x48cc5a78b4881771f543b18007001216dc54d9265076e0ee43e387c3101e440c05d83e3169e101402c928918f6087c65e859d059e2cc46908c3724ea49e2598c493153649943a781c10862110c29b8d17093a12dc6899157179d02ee3e191030f8e1e5454d8b8916924a9c02c80a1014a31d406c80bb088633dc0b891e517911f563b18007001216dc54d87d516622d24919822118ea07ec3e19103088e02ea598c0091536499467247d5992a1d8c00380090b6e2a6c3ea8b3103f6088411c8b67a4662d0a598c007001216dc54d92650f86440c2028c7b08664ac488747d580122a6c9328405088e34823b1c763000e00d401e843f088e2e223b1c7d5153600240038035007a16dc5989233044207e43b18b7b088231d2598c007005e00d401e800925562cc23eac007005e00f401482cf05ba1f549378b49188a2d9a3eac00715361d1c1db875507720164944821f19722f0466285910b3a133c37286a88ec7001c01a803d00121f0c88180bb08822de45d040bb800e00242db8d03221e17cc2f892a480131d8c6af8009000e16f45c88a9b017648cc11081f90f86440c30b8705076e0ee402c821f0b9a07a49328d1b07a61efc422859d0b224a243a38755250a32ac3338d650dca1a923b1cb910faa1d8a5c8ca9b01764a246608007059e4a7a3eac007007a00d467e844d17351d8e54d80bb2466088400381f70ec6111c5cd4763a4c2319c0428007006a1efc3e388130f2a203c052843f0862110c94d8cfd1a6235441f185f70a8a107a05dcb5d0ec6110405d425b989207ea05dc0bb1abe2d7464a843f19f902ee5cd800716ba00bc2de8009017634c4043825b0f7e1f1c3e188130f2a440c20f80a50c2e151c6a8843d0ec7325467e425b8012001c2de8a9b24ca346c028802f07a607a40e383b70eaa0ee40fd915d04420864936859d0b9a32ac16e82db1aca2f84277928b1a8e19b48da40bb8012001c5cd85bd16ba00bc9398c6701764a5c0fd40bb810a1efc3e387c30f9e1e54881825b0142184c30b863101be1d8c3ea80ba801317cc2f88c6724e634c2003cc1d1812001c2f985f1255d001e54d8c23076e0ee402c821f0b3a4a345c88b6f00662eac9498bf9006e300c2c88c0917ea019c93b85b10012001c61b8855108a199c1f484cf18512de661b85f30be22de2955ca9b24ca110494e4c23953649949554c099536499460e8c091846101495c4c23a51a308c5b78037256d4ae6601844d18454a3695c8b91a51a11046014b7996f249cc5c852b9a5721d643a383b9076630745b78c230b6249845f985f30cc22fd43288a4714da184c14c92bb10b549869308a9aa57b01648f252bb8f2a49ea95cd28d256f10fc60152ab983a30242068b3a99cb103467247d38fa61e54617528d953649949464c959536499420984071a352f0694292ab17820b6c64a52ab85ce4aaa937c03924de2cda95ac67310c14ace2678132a56317c468752af97e649cc60752ad8b4609ba955c2cf250a2ef2954c6c90d1d4a9e0428087254b316c9398ceaa5471f3c12e52a191e628ec14c8a4e969f10142098b4ea53f4a146555261876a0edc1dc826924c2099a94ecce5081a2d2294dd29b0b6e16d4601529b99fa170c60e529993de0a644fb5297846e321a94ac7830bd14a4e1da83b7020a0b2a8f4c0ed23c909f614e91e904fa02ea920c80d0cce214c3474a0ba482282a948c59d04314a3e2d186a4a51b30742028c08a517041c2638860a5130924919528785ba326a93cd2790be649cc630526d876a0edc1dc8217043200749365285876a0edc1dc9283858a0b0c2ce9281803a087a93fc3b5076e342461a8c9aa4fb0244137527b810a028293cd265080a343a93bd265076e0ee42e685cf043e01645a752758be200f493281ff0f86440c30984050ca231ea939c3b5077249c6305809904dd49be017802d175549b62ce82caa4d7145c58952558b660b7c92a526989fe2c82933c5c105ba07f292ac66724a949961db83b924c71774032821ea4c3166c00d821ea4bf021c91d525d80b60ffa045c08b0bee107a92dc0870149496640783e2a4af016c87b52558d9e12cc347523b8f8e1e5405251bb876a0edc627c1110cfe0b2a624cc41014130ee223866098730ed41dc91ba97df0ed41dc918a95372a6c5f74c378b62443a61ac67505892b0e1c08ac29863468c0524c2f810a02925d8c19102612dd60108132956b17cc55d4a9b9536088455a8c3518620b6c16a82dd176230e46278c37189216dc61d818f16ea00d40fd8c2f18831e443e14c3b876a0ecc91d8130985f0ed41dc8167031e2dd40528081010a021c6178c410c1609ba61bcab5186a30c41678c3b186d494e0248c4498770edc1d9834a98633124618840f187549460209234939f064485749c9939627241c189cea37702441334c4d85662112618cc490b6e46ec54d8221076e0ecc618834b0d9210fc626524f8f821e0c3e191030b6e19449274c4d989a19440fc87c30f82440c3c1924f8c2616242f450ed8072048c87681fca49b1404922c66d01fe11f291ec041098e48d60838132a377093454d4c458b9246ea55aca9b04420ed41db83b3058a43fc8f08675188a2ec462784a705e600e42e081fd0f8a214c92286c90696256461b4a9b956a30d491a8a9aa47307fc34788530f892ad65f783b70766))) (q (q (ReplayFast.packedGroup 6 0x1a103cb6f02f60224331820704b209d6249866884b30e545de82f31965081e249820704af170c01e83e310221f2415982b4840f170c01e8493169e0ed41db83b303fa08841d0869d069105ee044849316de198c00383b5076e0ecc64d8b89179200e416d80f7040e0be417d82fd1972095c12c82791a0607fc3e387a3024a059c0bd8d0907461a741a5417b8072198c64d80f705b62e2461c8c5b03fe1f1c3d18125024607443e187db0f8a214c3df87dd0be60df4595800703d60ea41dc83b30cce0ae4348887d06ae0d64383843902f631d413a88bd0f52088c1df82a884f303dc16d8007072634243338bc10cd509661da83b30b8216f468492471a05095e64d80071792081c17c8cb901ee0b6c01c8cc704ae07fc2c285870b7a340c3c28c5b06aa48a415c82030fc21f4412c4257998e326c5e480f705b600e424983b707661efc3e387c510461e8c4298125024605cc67b82571a120d2c2e086672551095e07b8493097e33c4336875a840f001c5e0803905b603dc003868f040d02265b7808904ae09e2103c58b0f7e07f42c38583056e1f34103458b8f961f742c5468f98722d2213ccb890cc6326c5e482db077209e45508c3918b62a6c003466b8072170433581fc84f32f2425984ad1a1209e467b425781122dbc331825716d612c43318b7f05b6170c01e8007169e2f5c0fe425784ae12a412b84b117b609e42578bea84af30e412b8bb31872315416d8a508cd70ed41d987c70f8a1e8c429812524961a42334c5c30c2300f45e74439856e0ae417c835702f646cc1d5439585ba0b6c5f542b385b60aca1c9c3b50766491a12bc5c3007a095c5a782b4840b03fc10242b58b8600f400381fb04522f8212bc5c3007a0f4415982db03fe095c3df42b38b8600f400383e310221f240fd8229195509e61da83b3032a097639283a2840b19b423f408996de198c0448c97198e2f0c5c2803d0b860b6c10287c7101e09e466f887104ba30e462c425d978600f42e18c9705b608143df87cf000e07ac12e8ccd0d1e21aa13dc5c50d55095e00381eb076a0edc1dc8ab7157e2a84159825684f32f0c01e85c3192e0b6c10287bf0f0a31643e7800703d631c4139886b0876333212ec4b708723352102c00703fa088c638408996de198c0dc81c101122dfc0cb82d5076a0ecc0b4ca4d149e0e044db408996de198c5d58bc90cc6326c16a8007076a0ee40448c5b06aa2a6c54e408981ee00e416a92730f0a2cdc6758d030bd6164c2d183d50b7a07fc3df87c90fba05a4382808882d3001c0f583b90d563424333870b0f7a0adc1028aa4811300e416a8b2b0b7a07fc3df87c50f861f3c3ee87f72206022462d89c5166d022607b800707520d542f9825904ba0ae41c98395056a184413d8279011219a4335876d02d20bec4254bcf969e07fa5d5c3b51756303c5de82d5157e0d545e74c0f85da29425d5cbab09622ef2604c5f30c2d2eae5d584b1179d2fce1c18a4e979f30e45d94bab85aa0d541da8a4c96df300c2078c1c84ef00fc92b4275800e0ea413a8277109527162f586168eb7140c23e458b840e162c15b46638cc62dbc8dd83b5076e0ecc16191e1058a008433a89c5074230546018bab094a1d3c1da875b0e8e0ecc1cf819521aa305c26c87290876303c28e8a76938b0ed42d183b904de2fcc6148c1518062eac252800717fe0bc44e2827317e927161da83b907662a8454e8a9f09b20e0c1c08aa50ad22712347c27318e1198e15686630b86170493f46638d1e2de43318bce97af088c5bd4bcf800e2f5c6048bcf0446321a5e7c2f3007a2f3a604cb911ac92fe61f18be5a20a184a5ebd1bb17ae2e445f584a3176e00f4003822317412f3e0fe87c7101e43d25d0cb4f03f52e461da83b718691a3e5bc91bb055a001c6788bc900722e845c8868f03fa2f061118c748d1f199425380f90f7e1f1c3e288230f46214c23e81230a0a1a3a5d0c2f324fd2e46156927e96f30ed41db91e084af081412b884496cf07f45b1c223044a31b259bc3b5077249f2331c3b5076e4784331484180b647a2331c66310822dac5b18413166d2d8e1da83b70586007401f90f69083198c01e800704522d8c42087c7101e43d401e8007045221048dd83b5076e2d9c61a8d4c96cf1f1c40784a507c52d8e331803d23760ed41db82f3058a19d46a684a5169e207c6474b4fa4b21f1a331c2ad076a0edc33191e124fe0bcc5e44663a37633c41eb8b89000e174411481eb076a0edc1dc82c323c20b140108bc90cc6168c01c826f1082316c3df88450be617dc681843b19d52d2662d8a9b84e631d23c2c3b50772180493e40bb8be6215a003ca9b250a001a004c0870a3a107a003c0bb00122a6c9328ca1000e101464d4007969202ec6348b4f000e00242db843f085a07ec6578ca30f8619442f88784969302ec003803d006a326c2208b7e8fab07e43b1d1170c2502ee05d84410ec6001c00485b7153649943ea8b4f03f62d243e18c7b220630dc2f985f118c249cc6874b4f8012001c54d8221047208fc5b34b4988120022598c0a50a8e439a3eac7d517422a6c05d8763000e00242db8c89047207ec3e38795085a10f469b8d55010e028405280d901be05c45b192bd17c91f5621f80bb80122a6c93280bb00ce325494e40bb8ec6001c00485b71536499405d81fb0442) (ReplayFast.packedGroup 6 0x27c62580d9049201d222cc4591a6a10ec2168d0088b32d8421d8d0108b2354c060878b028e14745f186931a91116621d84588f7335a43dc84b317c51ee66b48693093235223c5c0c10e8a15ec3a985790dba1e2c9348b148f1715ec2bc850524d51e2640a88708e6b130c24446cb8af615f43de443b8876100c68f46afa46e2f8a349c4c50fa116062bc89e31616150458844e18af215f425ec0990c1610aa224c7250ad910d633a82c88393006c05b40c1886a11244ca80c1117a10d42c086eb08921a042bc81c90e0a15b429d8b2f0eae07342bd81bb038615bc2be84df09c2347c8a5846f131226043b284bd0d26065c1be871310f6212431a828f12a11a4e22281c8897b1d4c3a284350d5e1b9445e8581089215e40e480c10e0a15b40c984bd19b916062bc899909e6261a25ec3170d021d340e1846f1312258443e838712ee25d41a090c906ed112621a87450ea61b2c36e8be30d5e1f446a44435839222f42bd857d0b020f6426584c9097a112c224843517c635a43498d49173e358c69a873507ae11d426f8033010e17c42dc8d1f22960fe41fd8c4b0b9a01340f587888b0322f427d85808e6b15ec2bc84730cce35241d78cac8b0316046b487530e8a1b7455f80c08b0334040e488bd097e352426f8d1f087715ec2be841107f6016c5b040c1839203044258be30876358c2178445087a34d45cf8d01006616ec4d383e31016440c8734459887a3402060c84b17c610ec6b181c90a7622f4597856f0af215f424985650ace267445288a7130a268c490814f03ae221c26484bf1a02352401d887101f2137c2718809017e1e2c3dc883b103a116439a8580817f02fc060877e910f07242b287450ea61b744d1857b132d212e0e487450af61d4c4258565099a268c36e8996909722f42bc87d11a92212c4ce846f1319212e42581c88d5f22f42bd8579110e1aba425c56b02611b2e6b488bd0e8a1d4c36e84b30d5f262c27e89888d2715e44cc88bd0e8a1d4c36e86ca8877110c0e4c43b0392268c27d88bc887710ec6a9462f86be0e8221dc579128e14fc4a441c99842354c21d8be303922adc16d8cad12b63524250894308762f8c0e48ab705b632b44ad8d49109622f20e4c1c912320e740b3843b17c600e43828d53117a2cbc3a687451ad21ca42e084b905e6259c093895d0f461dbc436862f0d5e1a4a48cc43b17c6354c2bc89191ad20bcc4b389650a82244a48cc43b17c6354c45e8ab705b632b44ad8d4909422464425c84b154924662bc89189097354c21d8be3156e0b6c656895b1a9215e434e888d1a6a1474425899a92b715ec2bc87cc911b15ec2bc857d07f20fec2cd801b085510ee21d8d53122222342a08948911b15e44a34769807a2e8221dcc21087632b46a9857912760b746b48769129214f44a34769917a25244a1869d09fa253221dc1c907360414164888d0b3a22f46a4857b0afa137c1fc8d1e8393354c45e874d0e8a15ec0dd81c30af23374396872f156e1da40e4819d008a10ec6108d3505aa32b433a8105251604cc6a4869d0a3a2664365c4fd133507263b4874d0e8a1cb436588bd039215ec0dd87530afa04c434e84c71a92137c68f914b12b6041418a83cd0695256e2be857b025a004c1fd47698e9a1d143968ab719ba2f8c1768c208ddf458434846cb95421d343a2896d0e5a1ca43a986df1ad2330c6a98b2f153625ac36589670ed218be307856f0af215f44b2895f0a82244c1cd862512b625a4377862f242525b63a2875315421b7c6b48d530af22cac8d5896d0a7e1a1c4b2496d99861d140dd896d065e44ac4bf4b2b93462afe4b3868713412a865508ab68e0f1c1c55f89990a9a267255fc5410a8e268a48cc9871312150448c4ab79aa622f42bc896712ca14fc29e896d12c21a7427e896a9543354c2bc8aa11292251c29f894e9543330c45e81c90af61d4c2be8aa118420b9c1678be3195a04c486484c7156e0c4a550ccc3154233741708c209543354c2bc8aa11292251c29e8942956f452c6a48aa589be347a550c39d0736330c0e487530d3a1a644ac8aa1062204a41644aa197c60b9c6104a9d8c4a11aa54dc2e9184127163128660934f12ec2528d69132b12246a44801878244cc40048bd8af6251243ec1df0ede1bac29f838d245e461c389484b8af61404289851913211ea63d48b9e8fef016403d47f1820e12423f0c301068d1f762828acc8fa315ec2bc87d0891319cc24447d1820e122a3e6c3df075d1f2e5c7914b16ed1ef602d83fa8f5315ec2be8405171e104c1fd805b16691e866a9840f19f51e4e29f89de8e031c040b183788f0b17c42dd8bf88eb707c41264707923a265448f46e789860fa2347c7770dc919ae3b986e68b171fc41ad45838b060b7416f8d888b0736341798da28873163423f43bf8f421e4a1d4d0ef22b90e561af830105850d6637a853086af465c0fd4349848a3cd217ec08701410bee1af82c885f3021c2f8841c85730c0410e42b78dee1caa15ac301058d0ace36289a684f300f40ff4275810e17c486f841c84bb00d40178d7c84b3088c0fd4257876a0ecc0c9825c840f1f1c407817b807a170c1f1408996de198c044817b040e095c13a82d505b62f0a12bc5c3007a124c5de8c9705da2f3a103c17b01122dbc33182070926095c2e1803d09262d3c2e1803d16ce)) (q (ReplayFast.packedGroup 6 0x8e432883ef040a11cc69f86cf0bd111de00881d303ba110c01a80c10b6e07a46408c8d0be20fbc2bf8c7303261124649851f02610fbe2f8808707de11dc24984cb099a14022bfc1bb0e8a0df41e680350b6e07ec8ae8221047a08a416a8c6f18661f84635456f820a04b2290c035103d07760ee80c100562cfc36584091819077600881dd0886309a1e9c797014107760e9801101821d5c3a2860f0cc207741e984930996133469f8c931a1a19443c243d387de304c2b785210ca210f41e9456f8be216c42be8c83221e216c3ca82fd0aaf036423545218af615e453d8a8508de2a2a0eec01103a6148460983ef087a17c404383d50eae1d143078661018216c42bd81b119ea077463c86650ca2443c42a8813108a107c466846f11a51486060801103a6132c28f85f1081e33ba28fc01103a6132c24980c10b620fbc28f8d2b190233bc1eb865117ca451228fc7530d021d1400881d30dba132c3ab860f0cc203041f783d5081e16c467a81dd18f21994367910f0ca2215446c88448a030f543df87c7101e0f8c67a8d0d03ba199442244e38d96303223bc5790f8e1f0c3ca9103014a185c23ac1670e0a15b2239c4cd01820fbc69587c7101e11cc5aa804108ea4624677447587ae125c8a24473887a104c67744598b6e445222bc5b703f511260c98579099a112222ac60104d90fbe26087d083a700440e9843d179a101406041d383a600421ecc64b08d5074e0608bd10d962ce421e84131799004600880fb818210542048b390d962f42008c011017e03ec1ec83ef01821d143a986dd0d26074c28e84150812105e5ab86cb1a290fbe05f801101f60f6434980c10d9e15ec2bc8d4f0a3a144c2808b1287b3030420a840904f32d543658d10840b15ec2be85d10b9e310c8a58d1083bb15ec2be85d10b9e30fc8a58ce881f702fc00880c10e8a15ec3a9857d0dba06c46778d0d0d9e074c28e8cf5081203ec674859d07f1074e2bd8579162a2c8427f899a8363103c06040fd808209243fb40fb8af615e43f840bf818210545ad86cb08123462026c5c721b900460608279091211643cf80111a8a33ec24b809d04f2030422c879f017e004467d8451006e16d42448d45010e0f8c40488131046013420f82050bee32a4632843b06be074c60d404d81f6171406085b5091235141ea857b0afa03f44638aef118a105c02680ff08ee32a442286750b9a1aac30f85ac809b03043bf804d080a346207ec4750efe013426f8d18809b01342bd857d07f503ee0f48c1a8023004424a8489095233d2008c09d08a202fc04384890022147467a85b5006e0f8c4088797014a059c0ba854719a61c8c2c0409f8c0218a2008c0bf010e12240088cf50b6a00dc1f188110f2e0f640524011813a114405f81bb038615e404f8011033a332c0ba89de802315e42bd8b03119215f457885c5010e0f543918c070d5600d42ce8675193e1abc07f8829002201341f7913519d1027e2be857915e22c2404e84510b8a183c05f80870d0206ec0e1856f0b6a00dc1f188091022203440988230f2e20cc00486af0b1a17d423f80fb01fa0f644ef8557013e06743828765017a07741be87110d56220c33a8b27036102fe2448d2b1a5e33bc2da8037093a0f8c40488230f4234ec2e280bf040a329433a86ab0e461ed40ba8cd0817f34bc2448d2b093a34ec01b85b507c620241eb857b0afa147c22a8b0515e6232c2398475017e138c68885cf07de21143bf8633010a115c3fc85f889c715ec2be83fb00b6104c5aa4455891234ac697852107ae2cb42bd856f0afa14fc2a087b5160e233c57a8475017e138c26f857f0f6e208422a47b5813a06ec0e18723033a26ea3d0c09d23091e7e2e4923687b315e453b857907b11166244809d0376070c5ef8bd503322f6428e857914ee26f41ecc54b151109e604e80c10376070c249827917be2f540cc808707b22fa43cf84c3179a16d401b83e3101220443cb80a502ea11645e3479f97be02740dd81c303322f6428e8579137a2a240ba91ff178e1c8c546478b8b6e442a357c51d0409116639188231026124c1d2845917b2147400482050bee2efc1af8bb488b3130c2078bcc87b3021c24980c10b6217c422c8bd909862f3401b83e31012204440588130f2e440c1ec841e88b317c40608009102621542f885b1221e2eea21dc675020a0b221ecc087166109e626384cf01821e84207857b0af233d4677851d151213ec54041d3806a16dc40488111026208c3cb87c904f207ec110823d045208fc1ec8087014a028406c843b19b2334c28e81d287b3334416a83d883a71a0410281d307b3310c65f8ca5060243220e9c205010e106c052841f0142163406c81d3017a11fc07d80fd07b210ee0ba8b5b22b2311a1ecc56f16520bdc3f287b487a7103c63c43af8b8609e217dc67505f507be61791c110e10306060843b1a01030622083af03de130c6a480c1099e2f8c0a38b610d96347c26f84c91aa615ec0dd81c3173e06640b8851513c90ebe0f7843b1a02172435781ef087634042e480c1028e0fa45b041ef83de10ec2208d0083df35a421d8d010f722e7c22c878b03de10b469a41ef83de10f46a941ef810e1b2c68f83d300860f64060857b0af214746a483af0d2632b45f181ef05be03dc019817102920494661879d0f3e1dfc3c8804d00a6) (ReplayFast.packedGroup 6 0x323694c829f052a2902640c14306292f3611b8e96932713f44c9488790fa221c206858295332f3454c89b6979b045c08c8a5097770cfc104824c948f0d0436f487d90fa291c5e68f788b07160c5dd4bcd85be0bcc79f4b1991f60a745224aa59b5e0b746ea4a6d827a123a41fcf61046e37da403c13911b11dbe3b7883f100d291e43e8e96910f221c5e64a0f849e08241a5825291fb2a9447e8a0f14d928065008b1914da0a4c5234c7d928224e414d894a98f700f41f14c6fa1c60512632c36b039d318608681ce98bf311c3a1875118be252428386dd0d3e250a62fc7430ea2145436e850f0d3e29e262cc9490a26253262ac7510e861b92625c3191275311e901851323ad3116607824e988729ac620c29b1489174e2e983f0987f09cc0f64c3382c6056c2474c29928214545354c2382860c4a0fec03d03f9308602186929837257c60bc01d00ed2ca6594893a96d72dac14e8a450a2a24e260ac5152405304e0ca87b8981f08241a547e5821a1f925fcc7d90f8207ea5f5c1d5071e0eaa415c82b0ff9280658c8a0097d300d45f1927a97cb00d40018be3988207ea5efcd9b05b6375a5edd02705b63c222c1c5831b3a0b6c6ec4bd597aa36620bfd0fb083d05f60be81a302fd2f5e01c81fa97ab0b6c6ea4b6785ba3972501ca0316ce248a545ca8b13fd2a161798a8496cf145c4ff4a85897619a24c0cb67140223f414a8a468ecb2a14500898111f913e63b284f897a30ff406882888487056c356422b848608ac78c4bcf80c20872087c10f240a267a5e6cf691d2a0b7c79e4b89811e2e225e1c88f06292f062af8728946f28dc28a8932977f019410d4bbd9b3e08bc6d74bbb8b0636ca442c1bf110a0a22587c16302b20e923f2c361059113de27b810f0fca2c3a5daceed11323c2a5d9c05900ae0c525d5c94b0a2a2a3a0e4c01303912cae5958a94974310246d54b9f8e861d443704b89830e02da5b3cb67052e0a8c478484f808a213a5c2c939052e248a5bfcb77052e14545224b778a2a27fa5b5c51311f52d3e5a78dae96cf237c14e89ee96c72d8c6d484031b552d8e20584111ebd2d861a58b5b92322d460879202969f102c7b34b4988ba01941fe4b438ea21d0c36e4b4191ba2cde14e89389663250414d8938965f00b46d4488586ca02544424b2d86ca09b2595c513151d2ca628b8a54964f250415288dc96332c6414d82a113dd2c664fb829714812c562f38a009617063c0984af591e60a945274af1838a03ca577c1e522552afe15288fe94fb294453f868714f9213e0c7884e956f008405b4aa5954a0a7414d88f4954b290415288f0954302cc1d34a9b949e0cd44a04a99823626ea053c79505f9028e2018f668007029c00180a2950b2a1447a82a111bd2a2e28a8922950b0a8c15289f694cf078405980f2942303241444a0f8532291a4f1c2830c91277e4ef838d06fe299a4efca61070e29c24deca6f15a20cb44a64995932a2802344c68b0d122a624d3c1b3037e03ca4d1c109058d26860f081969337016c1fe499788ba23124cac5e31405262e0928985801e02922fcc1e101e50ae618085f90571260614f8a6c8fab16f43ea43a9806a0ea215fc5a9057d07762dc81dc92ff08e4927427d8c6209f23d5c061217913e61c387aa89ef13dc27c4977806a07ea335c3b50cd525d601b83e2914f159c8b8413f827e229a22cc02f08b11b9e2e486e684bb00f412e486b8712486a0ebc1d723210f461e8914483db07b4435486583d22192403c76f100d25b6263924292d700446254969874225961d3815706f518462e184b70c2125869058235048636ba4afc041026524860208c4492331b148ef48d98d620bfa469c091011a4382467c7710dc9233602180769197018c1fd48c9837a06d40cc48c78ace158424748c58baa0ff245ec05f039d229e1078312914b0904123920e9137078406381ce913312d425d8f02910f221c16e82db1de9221e75e82f3202521f643e902905e63b0243ec2dd05b63c2a425cb63000d21265078a109077001c11382231685207e2be80cb039d20760f883db0bba1bc23f8c899113616b23f2c6c9240a481a3f0c831104913e686589a1219613e458c42f7855e0bda3eec63f0b590f6617c85f108a60f6430947cb812209b23dcc7430e961ca23dac7710db91ea60f183ca8f4315a40cc479f8ce61242349c05900ed18ce33a82b48b9f19d4352451f807243bc0fe44398a3a10e400440118812173c3658c0d00220364076851f18fa14843e3879503a600cc30c82fd1a3210bc68840118afa11ac3658c0d0b6e1d5c3a28c7d0cc2111c221843f0862147c68c8ce9002200cc29084b7169d185e0c791ca8bf3007416345f58d3a0e9a2e7c4150af615f45a8914b168115fe2bc89fd13fe15044d4451f8af615f43e54501812209aa270c4e10fba259a270c4fd0a2e258a23bc7a9171911ce18082c487df064c09842059a7614746a541d383a60044060840f085a301a0eec7090d19074e00881d3018207744468c7c83bb10b42028c7883a70044218801109c21d5c3a28661018214843e191030f8e203c01a85b7085e07746ac842d03a612a41f141dd8af219448878615151e2a2c2f9853f18c9074e6838c5f0be6443a008c0c10022074c0ee844308ee081421e840f1a0d081606081e90b6e00d429087c10f06)))) (q (q (ReplayFast.packedGroup 6 0x456c02c828e9f0f088c11a8f869ae707c414841db83b635ca3cfc4db0f3e134a57acaf514ad3dfe47b8a69054a29ea1dec5a1077936d62ce805e97e736d47e98fef09763aca526c4b71fa123ce2c8859b0c511ffe7de8f7f1e451fee4798a57054627c22c5c9df149a2fcc52c42ff9fa63f9c2528eb2834b17f431441a3834a068c2c541a98ffe1fec3f587ef03520bfa887c74b0e7e19825e1c5650e61049e0a1891921e22efc5e1412180220302002c127000a0482885c237204144162f88c36a17b05c40ba8ea893c728cc51c8547136119562f286548f5704243d548078c0a278a31ac5c3217913060c884c089071af424143298652201a061c635018540862de89768ac71bd42b14c238d8a308a5dfc5dd177d3e068ed91d4844b3e041128f309eff08a47bf46d18da21b547f94b15802e007403d48b9962a250a45ad021095e12c475b48938b5a224c45c84ff116943de00c801f00f543ce02d88c4906306f429a480b9062202a6dacdb51d6e12d47554db5897212dc7ec4bbd8bae0862499cbbd1b692496499892d0536249232bc6570781278e2eb89e29a0f341c281850f14e943be6e6823f1e65437e26d8cfa9b7f175422e86488feb1fd45354d738cae45ca433cfbd1f66104c6df465790ce195a652ce35044e38fa650cd730452360a119ce35046638aa5decca1194a2ef286ac5bf1ef1432e2db90a8a17b16ec2da8f76a04f16dc2de85c3211125ce4b985c10b863f62348c6670d2140867ec84b31d55130602284c122d936d68108dcb1b6a3682810d02121e63c3a810c23f044e3e02789cdcb047a36826dac23f045236d26dbcf131be2369c1148db69e2740847ac82331e254086113823f1f113fde7ea86691e613f367e68dcb1b8a10146e14fcda42a10342098fcc9ed32314482801d091d174e33f85d29e7b00e46c94c598b862fa22f9c5f3010a46940504a6394c63f742018fd494c710242078fcc9253372c2088fd4920b1d442ea814115e10f063b683c0909b13bc5a846578eda195a3fac9bf0702298a3f6c92918b245420ebc1d7120a46322c5c58b11b10eb61d686b1063a0abc42687ed0fea3bd646c81a983520d6a74ac55b0e51375603b824e81bb04e406e47e9a1fa093a2c5c58b0fd12bb63a5874315d9276e1c2838713b536e658b8b5095c70e445714daf955a093a6cfc29d1555276629f89d896373b1c7fb82db1e892bb6222872e95671d643ab8aed22d2087a557c1051a3d174e088848e80a7014c2e94aad807e01da4c9c5590922135a4abc10709a125563ac8757021231824a9cf031ee60b6c81048d582862d42121c15f0485228618882490629141646a8515114113f627e89530a0a264c4aa495389fa2acc58d895689fb2abc282895509fa25e414d89528a0b145c2828aac955f2acc4ab84ff155d35a62ea84009ac70c041274d5f9d320b7c7a04d598cea0b1a6aac2dd1d852bb60308aec9a8b12142764d359a6a103c20a8de69a6b418c2088df0998b430c1274af18baa0fe24d2c1b515e1255e4ab89a4964b1644592495792fa0a6c4ab4955933e25544bd4aeb93b6150457549558536255258bccd91989275e1bf838b071a275a574c6751a692abe557829b15d12ab658b8aac964b164c3244aed8eb21d2c3ab87431a892ace5928aed05362aca58bcb1705362b9a6a9c08f011a073a6a5c10d06c20b0a02fc05f07f9352607980c91401351e04a81ce9a8b454c10f4d3f89a6136c33986a49a77134469bc107025934d666a84d6866b0cd45064d318ab214c2697c559244133be02b814498bf1454449494d929a18e431d863718be1d446778d2f129222e466e88949a5f33bc4a48cef0a1e29e2677c94d0c7218ec31b8cee9a571c8c3554d21874206724a6c94d17552d262ea8b48877b007c1fe41d583aa0e2c1de4cf78b3a168c3244cc194d2290c14c88f6993f15ac31287b898b3057c1354b7f96fe310e64f88dc982b33045374b7f8a2e325206ec38501b9120e24184ec9663145449d4b1983660f323d8c54f0f61253667b8b7f166233dc58c8b7f182a3162284c5091299305690b8b8496ff33dc5bf851518852dfe67b8c151632485c5bf4d1f808a04b268cc5fb0c51345e2b3819e861f07c40fa830e9a27181428049b5853626d2687ca43053629a25a0ca4f053628ea58cccf71682145458c47dd8c861f72683c94309ea2512680c391137133ee8e485190a1a250a67bc6410c8a191c62f875119ee22e44a485030a1e2a0c66e8a7899ef1904322864719df317c3a885150a0e13ec4a2889319ba250a672c32d15a1337e104824e99bb120c0a0c4ed09d205041fe4cd987be0f6c2744cd583ea0f7c33f85ac912b140c5414893912622542d648b9916e22e42d64cb9997233462878b158a2a29e22f1c5e3162933360f981f114212a6654c893b128604744884cc5a1b213ba661c6730d51258639286a684832584120920a998323fc14c8a48992b325447d4cbf81ae073a65ec55f0a6d32e64a18507129129b62778a6d09d132be049826a8f631c4c3d88178995b1a2c5684ca984d6024c0794ca58472088c6dc4a9b95360cec197893a9947078490e91f49943091411682371e31172e21e85ca8ac7158c8c14c9f92720a644a04c9594d60a645224c8d8a2a23ea47ac31704a523c66468c9511ea0a4c4784c9591be) (q (ReplayFast.packedGroup 6 0xcb418d8a14940b284c14d8a049edf15647c04f658bf617f43ae4f639ec6280265fcd53197d0a6650688e3053228127b1c765129a316a79fc5c51e2f19cc3554f15958e16b430090e098cb0c2c6324f118b264a3a75cd187078a1d72722c2630c82457a6b9c13d1945351635c8d448c6b409c31a8f630b623d8255fc6950d3616b2388c7790e2129be5378abf1529351e6a38ed7095e3b926a3c4b10966419a56ec39115b934be35c8d098d8a0d3215bc775056d340e77884ab1dd533f62ec86b9080133c6249849709623dbc9288e9699d733ac11782391e3533ae7bb82231f29331e2b284da99471ae42764c9b9dda12cc84540758182016c1ed82ed05de0b5474f8f971f06010421d90c9020a01d42b78303194531863008c6099033a5c16b8f3e954f2a9c78a822f1ec12a9e11c82231f15242e485823904463e3a485cf6b045e3c5a483c22f1c6921de43b8907052a0a4c4854907920e0a7c5534c7598de3c441178f4e9327264c26d4c6f84723e1a630c45504d2024c1474c5b81920a3a46fcd8722b101b64a6866080d301a446f806d11b901a603580691245313e3628c80989b3ebc16d8eb68daf1b5c7b247d38fa62ad223fc47f2295149625f8524980703c487e4bc988b64642292c6730a4a123a59dc2dd05de0bcc75c4a6594ca0b6c176900894cb3b9416a8ec494bf0824147465786420a6c32b49d38b26168c3554961899225824e4c9c913ae276c4e94a43896a25d251ec12122e528ee2bd91a090d71dcc43549c5890234ba4cfc67905952366871813290e7170488e422d8b8625d2070c007167608b45fa40bd817a0382435c63d13891fce37b91408fd7464448c47e785be3cd23f1c1e5079e33ea3eac7190eb91d862c8859d0d5505461c3815084cf099c0498d468e230d0435d86e48ddb31bc0e746d79e76403c16d8ef08d63170c2db903e8c9b16ec2da85bf215118ae2da90d48bcf07cc6b9447fa1e2434a1d6c919177e308a1d5c77706861b9209dc3b70276318435d831086b746b40cb4355864e1982194c0df01410abe2de87632041029e05387c684070d5463a820305360ed41dc832904d2168c1db826700420b2c64d835b1a0644fc67583d50bd6001c0f587590e8e33f433085d1186e16c452f8a65189a2152101cc7506b6340c101865119f9080e1d9835b1a060ca40038355076e296c10183b514c20ee413485a304ce00841658c9b055e17ac3ea8c0286ab0ee419483b7147a0ed413485a304ce00841658c9b075a28fa194c35b18ea0ed41db83b918b60ca451f8a3d06aa28ec8f082af19350d561aa8cc7076e0ee451e83b5147e2f241d58c9b075b0abc51d43ab8e9e0ed43a383b707720ecc6278b9119e234241d0839f094e1ca42b48a4286ab0ee41da8a3f076629043a7874706fa0e0c1aa8a4b19362e44395435b98ea0ed41dc83b306b62fbc1948a41147e0dfc51d439380420054096435b98ea331c5f783290772300c1c98d0906b62f241798a3a86b70ed41db83b9147647849434329800e09cc62d431da1c6257a17bd0bd1c2a05cc72242f58eae1d140d6c43f0cc106a634e87b48347199423f4151863a0abc35886ed0ec21a1c3f387e310e621ec17b82f50dae1c4c38884ad0b62068c3f9886b06b605442f3803903f61f1c3d18519023d068e34386ed0ec20abc18e87e710f61c4430786b110e61b5c0d481a307561fac19488d9035a0eb4315864d0a2625ec4cf8ef58ef619820d1c31d055e068a3f3c7e70fde3bd2923c6b909d1361e34f86970b5935de1dc86450eb905866bb8d8705ba35c20aec16102b92f1666b8cc9096e2f128e7d1cf0e2548160f283c688531be42d684290a6d0f761ee85c5240905760ae80269a63143c4c14425884a34c2590cb210a322662286c50d164118b60b1862c8df31be437e85aca48715cc2ba8571162548e62bb85750ae2108457b522f8086465290dc049098a437290acced23ae206c3e491eb1809484e0209194a41f475c0b888191066154a903c04721b948162ff85ac9917148464551b3a3b646cc8ef51ff8eee45628f5c52118ed09d613a868b22b92abe0c78aaea3af15dc2b991d6a3bf15cc2b891de8fc315cc2ba866508f115462b985750cca127c2a887e108f115462b985710e12127c2a851078ae615d42518665220e21c28efc7090aa1441e8838478a3b715dc2b985f1083146ae8d58ba6a3af021c20d51d582e246ec3f08552a39305c42a951bb8ae615d407c847aa36b106c8d9c813105946ae2908c908edf17c420f42598b8609620efc1df0edd469634a869b0fb9465e1db86bb0eb946460329190a16742cc10f4f3b9e760bcc16e8ebaa32317741fe518d8d8213ba1efc3df090a456a8c3c36723d53cee74982df1e752fe65fc828a995b19e416246858b8248e233dc685195919de33d86770eb9461635e875d0cf613c25fcc0cd04d90aa65fc82a8a2e719c4337875ca2e31bdc1bd5169825204ac8ad51618d6e1ad42d651598d721b728a2c2fd21d60be2510c77915dd28263b8872890971a543da434f876e0d3c191884b17f923b635c84ee91c3238450488ed0532288289acfef09523f62494c9290fff10542078dc2844b1ffc112823d04623c3a503c3f915e223962ec875c91c32394152829b11c12396503829d11c944ce8e1828f0c8e2bc288ad22d004e) (ReplayFast.packedGroup 6 0x14ec0dd81c303361f440ce8cd3225210cc22382050e1e2a4a894c57915111cbe29d81bb038606743a68745088e1cba641c7cd190544762d985b71859357e2b2869d143135566af82f31aa9445630e86230b5938ae30f862721010036006813d09d52276289889c97831bd45e04c5f9f823c8c16e8fa0915f317c448ce2b112214544574eeb9dfe3baa091c547024544366d091e71b79442e75b8ea505ba3a2a87cc4031d0134ae2e28d2a8d7b15840ac86bc917b09ec36e4487890e04a4269406380c622f286dc76b22e943667c98198a19b078405985671e2b420c0cc482b8132182c13546bd83c24332291c2010242454a16fcf5d05be3ce2091c14f0a4620ac5f540a781be00bc053910a801b13a448c86bd058d0006000800d024523960248107098a04ca2eac5d511c9165e2cb8f14908b165c4224abf8b2e2afa561c5971585435e2cb91dc91bf165c46f4d878b2e361a214c59708511be62cb86f886ab165c1aa415d8b2e05721adc59706b543562cb9114a17f165c8b450bd8b2e44b2841c597235942062cb9160a0f7165c8d248938b2e224a121c597048541c62cb91ae8fbb165c3ee50518b2e4872813c59723c540262cb9128958f165c5634f938b2e46f2193c597064d21fe2cb887e9f23165c89b46f18b2e1bc27c7c59721ad3e2e2cb90d88d5b165c35640278b2e009a2d6c5970b5913862708ad09d2b1c2430a48578b1a215a3f3c7e71e4138ae11081f121ee24ca342c0390cce1a126cbc1c11c552ba62ca8ae89a1312ac6cb49d780823422460c3bb13ad22ae46088aa940b0df45024a3d800e28f2652c6f51d29096601e825893b71ad44ed42bf8b560afa587c03d194920ee3bc8b0e81c320ec0704cbd8dea32f2439c03510e5290e2df8a4290971ad44254f878122461a66ec59704e2179c8ad4ae98b3a2ba24edc59d19b90afe35f82be86ff0dfc4ed4ab38bae2aca6eacc4f16a1317e00f81f100323752460c5e705260a5c46048b7806e30ba44bc8b70b5616642d385a118bd1fe63fc80c28bcf225c0f881f31422179a7c1c1f1126535c60db912a99433a641688f408bcf225c2f3846b03e207cc4b748bfa2e20e7a119c233194235c22f3c0d50c8e179a44bc8bf0a2a225a7c0c34500f922268f480ed21f2015c02a88889efb197432f91729ec7170c2da8f309e771adc2ef4079808601e278fd0bb1f951a1616e86849b2f12bc24c9080964712ac254849521052b262a2854f0a962c8a470c2f71b2d21de1c48ac8900321dc470476d8eda200278ccf191bce10348314f19880e10146f84ee98eee459a76ec46308d53a7e3a5872c94bf1aec18948d78e921cb2468c21f049d228e32d84628ad315a426c489f8eea2bba3f8c331067a2b42345c75108c516a60648a5e8b4b0a8c886449b893642022cfc4951dd1165e2cf8e9f0b2d167e27d85978b2e1a2c2cf85150a32235a2cfc68b113e144c451459791a216a42cb85a50b3e14543f84e9f8a06227a71fc6eb0ece1c4a2fbc087006a170c2fb83e325462022715c1c30eb93426266813283fb170c0fe4abb8b861da24ebcabb13ad33c63bc83c887571aec1d54cd9899a1142652c5c303f531be3a4873f0dc12cee3a4872a844b08ac1124a65872e31ba3cdcb3b14c919560f1920c846708cc11f8ca480d71954035879a96333eac7f782dd1e5d1ec63ba839916324542345c6b919b1047608e868b0f6133ae8389073093a418a63ac72f0e961982399c0d50e6531be85f9162987f3b6c76f851d1db92c3e1a083c8879f0d0435d8311036a0f3a561c5910b3a0d5255dc38f1391292611c823520a1275e4e489d7158528562329190918f231c0cc4a0d9dc63d6c179907a940b28141778a64940b281474d82d91d19281616b82f11e85242e2b284d8920f4764462828e80eb01d48c8846700f921162e28f148fab119c8c845af83ca0f3a03ac07500b64764462828f019201f203ac07500f9149e5878369228501d603a8a0300ea25342938bbf0b5e18ac77a8b2b052e144c524462b88d23d8a2d7c075177e08ac4a685af06a117862ec86c524b916be1d985af0bb2342492e45af8d9617842d783db8b220f6a2f0c59b07b516be2d784690c5116be3ba87d52279149e901807580ea2a2a238c515126d107647983db88ce266a1d7c5d90d72497203acbbf00b608ac1d7807507b6242a115cc6f045631d21edc46901e2016c4cb86cb08b633f41fe859b00f647dc020842b085e28041d98779079a1d7489286f50a5e436c1d243af805201ea03acbbf01da241c043846901b20ac45538075014216242e6878f1336204c229841c8563016c8fd407581da241c04380e901e2016c4cb80d90d9602843cb879510221f1c15881f3081e0f6c11183af0b86001c03a83e31f12124c2388f9709760c7474f4471800e1b6c8b986d90eba125c254860906ce1c5c7c88f930a4e1c0a1edc05b01da241c20781f3132e1b2c1ed8c1d19e221c44ba8ceb0b5e18ac30086db22e61b643ae85ad0e2a23ca158c08701b202843ca87c70f2e20443c787cf0bc2103c40987cf010e0f5450281e904460ebc2e18f7d0bee2aec422841f06a60ac42388f83111e3e422f0c9750bc2170c502cf1f187e3c62483ca050446241a502ce3f047238aa458c63b21e51b5e79d86d6915b281450648ab916222ac14d88ac9427))) (q (q (ReplayFast.packedGroup 6 0xbbc75b4a079c5e3d340b88e8e93db24c44f4c503145d0ca6015832892cb25941ba479b83c2160216fc79b05be3a42212c4810849057e12f815f231e43824a1c943046e08e470649e786be223a4ebc06100ba073a088c1110cfe0ad24e7c181039d26ee276813d026526be67082dd192d267e02084f292d71bdc1cc872c92c702540e7495b8d76291a4a1cf351fe608fc6e7491d839e420c27948d9898e3cfa452cff11fae104c2028dcd21e63f7a031ce511c8e104c2028d7521e63922008c01100c5226e00891208bab00442ea488d80224362444c0111111222e0088f7c8fa3004465647bb802232fa3d2c0111ec91e4e0088eb88f17004463246ed80221bb23b4c01111b1099e00882668ebb00444cf4757802235da18ec011063904ee008813a8ea700448c2474d8022354a33bc0110ced1d1600891728e6b0044503472f802242ca365c011232d1ace008889a8cd700443354679802219e2348c01123e1160600891f48aff0044804410b8022042a2bec0111f2515ee00887ba8af30044445454380223e4229ec011224d13ce00890e889c70044871446f80221d720e7c011039d113e18b88a504823c4a1f7c01100c60ff20efc01103e21c5438d861f22a616b20e6c60104d220ac8bb40c1a38243d2008c0c1081e00420e1c38f03bd00462798010837731243c541b1a2ba03ee01a8c488023004407d857b0afa1ef467481bb017f13ec28a89628023004405f81c3036210f45a641bb81f615ec2be846f1595043e26583ee81f71d1407d87530dba06ea07dc0c1089e073422780fb002202fc392810f09921724355867503862d12227c0c10362004405f857f040b132492441d38b8a150a07dc10f002202fc22784e3040a14f417680fb03a613344eb8105026206445c0453d818213cc2078cca840b081427144f3802210f405f44e3889e043c00880bf03862d1c59f8b4505da2ce42668105139e074c59a444f889e30b467182ed021e32dc5f68011017e074c29e8ba8889f138c0878c9918020bcc5e38105002202fc0e9844f170d138e0878011017e0bbc1788bfb175e04140e98b73089f064468f42ad804209b2087c10f05b20b5c16a8c2d002202fc07d81d3099a2ec45b9410f821e0b6c060840909c6105459f41cd882a13ca087c2ad039a043c07d444980264742087c1d3002202fc22482ad0af20b743978011017e113c224810e889f004422780be821f324c3a287530dba03043ab857b1ada1984328810e8af3074c5b98011088a02fa0e6c579039a30022bccbc7002202fc26681d317622e1a29ec045032215ba21cc813104610e220bc0b311f9048618d8ad480230044100812085eb01040964279868204b4009821c839b14f467182d5196d004600881cd040b1b2c6068409018107360088b3f038710540604011802203020ddc57b16a100460e68011045208142c087350812105417a8417037610b413c41bb887e110428e81bb0d9634943488b8e837714ec0e18115037606642bc8b3502e2247217ac57b0af214542818b1305ea345428e842d1a211a462f8902121f6002217ac6cb111a051c17a4205839a081407d84cf0b03103c2bfc4090af615f467484150f7a2d322abc53f135d150e30087230c5114f616e82ef1931147e2e082dd03f911de5298a550a7e296217acb570a3a2d520d1c76f001e068a117c5c105ba1a420fecc7b0d6607f20e6c0c1223a25ac102853b0a7a073417a851f045e11dc6038b7303a604543d284d912b62fea23bc4770a862e3223bc0c1040a124c63d88110f92148423b451f818208142498bf718f22df41148c7b03a6204417987c903f90bd64b5853d039a030488e82050926147c17a8bf718f208a463d803d10221f240fe926705de0bcc6358c73155e03ea28fc7570e8a30ea17ac96b018208bc2be846b016603b4127857e839b1104060911d040a124c2bd8579039a2fdc5be822903a605c4179851f01ee03e46418c6a839b0bd4060911d0a7606ec0e1822f039a074c0b881150332150c21f853b0e9a1d143948c270ca21c244f641cd8a761d340e687450af606ec2be843f08d61ca45d280f30ca21c243658b1d16020fb45c745438182081424981d3006a05c429082f30f8e147c3ca89848a7b030488e857d192630b411c853d1a1a0bd42208ba903a605c42ab8be48a7b08e410284930ed113ce2078b4c891316d401d83e2840b08143c94207840e07f2102c49509e61224102853d19ea12dc0988bd88a7b13cc24485c9095a48dc5ec44f38e8a1d3429d84f30fa21ca2279c2050a7a13cc2c0453d8af22b244a1853d0a8627aa4a1c579159227a42a489e68fa31e4c53a89430fa212ac5f684b7137529d624f849d137710fc68649439a9e12d421f8cf48f2708144dd8a790a8215e453a44f3840a15e4279879313c113ce2bc854d0a8e2c22237c3ed15990e762df916518f5081653f894314ee150c279820506fa14ec3a687450376070c2be8199013a02cc47d8a73152611bc1ce8a6b017a2a3c3128729091212b45ec4a7f89e6081408a818f0fa211bc0e98b9694ef44a4279c9430a7a13cc2bd8579150113ce279894294eb15ec27d8b02928729e42bd8a7509fe250a397cba905ba2e02102c5790e5e08145468a7f0a7e29da546c5490a7a2a32102c20508df15ec2bc8a83151211bc53c42058e5e) (ReplayFast.packedGroup 6 0x413e257904ea1b33f6479382f31d551a167ec8fa51e4e1a14755498d97662632619cfb30cd23c8a573c213026d25c66f78fc5048a41ca44ec3270d9519fe33f8c33111d096e01a825a8a0b141428c889c824304845738967063225c2573c321065a2ae256ec10d039d0bf617e91a322112af603d805b21b127966e784111fb125ee4bd850315cd247e48f850313c921de43b8abc86ff0dfc56e511da4c6093a88bcf8b09d92b0e3b98ac30cc218dc55f8b42880f045c2034a9b846e3dca4deca9b1379340607880e9039d28ee51d846e94e31ddc56149b794b226dc52747e7822a1f9a123c2471a0229c24aac95505852d8e5b1840705da2e5a87dd0811a2a1c542374f9186c60b124a2c9d7043502be05480af004d22560ac89448f370e9c3cd83a0866f246411ec23d112a252218fc337063e24f26edc5070a1e2522530c38914c126de1c789b6912b08f444a49458382365c0ab8f90848f0e341c589c2847b13ec28a89448477376c11e8f59047637c211ec23d048e369a6edd0351e8a08fc6ed48bf917e0e9a87cc4e509a104be0208b15025d27de4fb8923064227ca465c2010432148e003852287f3232c1fc50f5989e2efc15943f9977e48641fc4e1196720e826e2d1590986328a674c897033a067c0209082974b0574299479d89421e72516ca2d13551a8e0de809b1f1d0dd62e286a282b70de40ad8a7f06e926361db8f8f004e073c08683148d671acc6744987930e262429f898c87db0fb47ee897d882a37124aec2c712d11fc62bd8ba48ea7152c2a489b2889f113c90543398ea646342d6433380763842195c7f106720cac199897c86730ce4568433d8d82177a19cc33d06722572874c3b5039d438e271810b09ad43668fb8db8812f025c0ae842a926b2d0c33047358eee1b743aa87770dba47fc3a487348fd71fac627432f924e24b41978934a1ab3f1c6e084131f8542f67928fc7047e3702855cea905e63f2a075cf311e52101479340e581d6039236bc6d70822160a44dc03f2156226a596c095165942ce8fe8930a0f347b409b489b9072226a835c26106be1afc18a505f82ae0e82072c0e509c61ab2827cc991e0d40de2228a08a01b1d1433b84d699d3031481342c18582009a29ec3b508de14f4674460d8e9218324ecc54d13b125e627d8978a0131e943144fff815242f2779c6091de5183630686be9f273e2c0e74f918f4a1c0a7bec99f21bd3d963b986609ebf171444586aa913700fc5c4889a9ebb171478886289e33189c30f86be86f7056c0e7810906f53c5e30e8d14828b006c0a24f1390ea470a779c36704d13bbe0dc81cb01e53b9e1a2825292b71de44ad42bb8576414275cc33f04a53a5600883fe9cf7275c10b4de983c206626cac5230e5d35fe94082c69aef03bc07381ce9adb1afc2374d5380ba08725e3c01b178d353e6af81a899273d446498ed29a4b1dc43654d15a1021b72688c63d04e2179c1dc8777210211ba686c35100fa09022e1c523043907f62e181fc801b43fc00641138226009a090cac5024225ea67ac5fd19d31bec2d64bc780262f1a51dca3b0d8216b2671d00d05b63bba670c5a304d9334e6698e7b081239f2669c40f21f1028e0518f5f08123d82051c40f0145332e1b383a0997f18f413885e7077218845c64cb7957e2e7a656c56508a1326625884b3095a421a361c5d507f9101e3618eed1b32101c77946c38d86104c2028d948d87364c2068ee68d7f1b0c35f85ac8df31be464bc15d0a6d190613885e70c8a19046c38b428c0f181c2374c9385b63ffa641c6d90db611ba63dc44309b531e643e840f0dad31ce20a84091afd31ae630828a98cb18042d6414580420512626c727074d312613885e7077218041418bec98770d9404a8454985b1c6438f846e984f28545cb4c0d8d5a414404d4c07980e418c204905e980f100c207906a8ddf1bbc0924c01912e090c1bc4bfba1021b7a5cbcf19172e417a4d0c9a713412fde25a907897db2e343144be38402001c33c830d0f4a16b25ecc7710e552f1e00e90d497631aec3da4baf80b646444834ba9a3b211aa5d2c145039d2e5e83584131bd12e3e81b82f31d8d2e368408542970f1c6c3a24b8189b63dfa5bec30124c507f625b81fc85d70bac7ae4b738a46087a5abc05b15592d5634786e30b8a42025a6d18121fa094a5a3c105004d2b56384870f1f951bae0a786eb239d1f9e56a87e6968b17242618f1696832d0471b85b11c692d062db85bd1d0d2cfe2048e48967307840ab8198966b2d0452b4b3196622952594c2e705d63cd258ecb2915a12c060ae8534931700cc3d1879513152a7e084814483ef48ec0fb4295852a0a7c54f4ad585e63132566d04f02e239a23efd1171d29161e28e85850b0e00243ef84789593204c411876f001e11ea557c03517c62a1a546cf8b09d52a1e01a82fc950313a45a84a278d720502497c5f1055d05fe2f8817e87db0fb45178515125d0fb627d83ed144d29fe33c82c694f3181c2154a778e1e18521dfca8709f62a4a002c08702e200cc05283bf000929d637c85368f3b03e40b8803308721e740924a53952614544a741b1810e06c2423cf351e563ccc7878f2f1e5a07ac0d1458f911e45dc3e641a38b7217c41ea851d0cca211c2c78817104e068a055d051004e1244055842782ba109c04d4a4785da)) (q (ReplayFast.packedGroup 6 0x89403d83b302c647ec472807d21ee47dc58a8057089203c42be818309d60f343bc8b5082c701ec1d98225008201f487b91f7162a1fdc07480f10c0615f417a8133030a060c0ab83cd0e821de41a6898d0876223c268407b810a4454342822500820d941988163044a01043fb807b00ae297c03e808500ea4454215822a82c7021403a8331044a010403d805711da01f407480f1162a0bd42c091150fee47dc4558347076e1aec680898d030a10ec0b184d08857190462d4365962a04ca198c32b06a2249c0424225844a0cc48fd8057010a01d42974331844a010c3fb808500ea2fea158c6bb0db908961128cb884570d1c1b2822b14b60cc44924225810a311c03e822514420ac403a831f14b50da627c893086cb296c505823501450ac60428075066d089603e8c47044a16bc0428779162a47dc07883cd076603a403a842b0fe233bc15886d90d3a0d941b484d30f3e14b425d43698db21de41d985670ab205944a6836908dd12ee3cf86bd22ee24dc4b989ec86cb44848aa85d718760d9425d42b196860ac2215d1f721ee119c3bc83b3010a01d488a86b922b206a4855842a92e7145427cc4f9121d24de55380a3081e100c1118f8c844b021403a822492572ebc6c3492780ea296a3f5c4d709b6042c2ac849082c70c0c44787cd02c6340233fced11e9e0b6c7fe44f9924e24ac27c893686630cc450946078b8a1e9438a8628864b084c79d42b1a01a264a042d1f700fa021487b8b1505620c94301c2f5240a064c4b9432585620214020807b00b62c5409983250dc6133c531432585620214020807b00b60cac7de84091f690ac60428b1505ea01f4078804100f643dc15883b30af6060c1e687410ef22af2158c085008201ec02d8225866e0d1a0a1c52f188d021604282b1188e47ec097c0570a5d021603e8467044a0c9462380e9025e01f42338225010a311c07886db02860d1c1d983cd14c6016c4cb91110d861d1438b86aa883b3aac24e8eb0864b08940428c4700fa119c192841d14c6016c67e899b119e167413d441d81e2445436d834707660f3469581d30c0e4484508432580fa02142338142844b0214623807d08ce1b8c0a183470ef208920a1cc7b076e050c87887eb0cfe3402112c6dd075e298a042c07d08ce31ec03e8467010a107462380e90c0604be5108a63162a0c948c88d59044a3e94505812e8c07311c35c807d08ce021420e8b15247e1b6c215899b0b36180c2698451090245ba301c4bf21e235640ddcfa51661021662386e3247e2c5424986c900fa03c407480d90376180c57482c9058e0c0c0e7836b010a103c86c4fa5a1ae103c7d24c7b8f7a298a20ec07d188e31ec34e8a63222a1072855c8f30545429e6ac8675210b043408490e905890cee19d8f231d4e0bcc7e04603865e3fda215d24723f212fc228860308552ed61768bb483df07bc7cc4bb585b63e8a36fc7710dbd25ce1d982f503c625cc8a44899976a22648424ce58cea1aaa619cd87157e15b2594cf231d4e0b6c7d04a2387662534619460799ee1d12301c6030c0d25ce0c1888c8d0b010c8a543ad929a457c50041bb8d0a06ec1d68fa48d0b22d4342433b96523a2c1748eb6866b0bc479a432f92e63cc2195c32b065e0cd419d8ce4866b0cd451150459a4a0d1a817c84b158e43ea2a1c8970a8535b68558f24986730b489e4bfb94062d6c1a6822a975f18243028c8292e73ad41798ff28fcf0edc35d87a485471b6c151468592e61a1432dc7e722150ce632d833894b7296c81f84032089296e204840f207127de01e914091332ed444c84b7214d1cb63b88bfa8a5f23b411e45298ee21cb2292c3b71ad912ee2378d01228614bc25d42cb86d64ab416544bb8a5211420d8d113227e1cca097cfb31c8600dc7df85bb00fa036458a8c331e46124c0ff81b10f8e3edc3ca800302ce04bc7539135097605c47e085251f750c7e18f89f6875b00f4817432580b62ebc1d683fa863f0c7c52d83251281452e4a68a01178e01ea199c0370665450601a80391c391a16342866907c63cd49208f20873b016c4cb41bb916a0e74207868481831d2439f86dc810b3fdc0608e471f3602140dd51378b6e2f92060c6691c5a3cd478e8e8b006e030493d51359f663a9c2528fb8915729a4455512da25a44d287dc77121f544b625784ab1fa544a62ca8628873b3cc47ea8ff31f5a199c1ce46d18da23ef43678fc0a24f2b1c147502f806e38b2816d02f206a10148165085a11612e484241bb9c8e3aac793803303754486919805924620324146479d9f72390c7db8fbb0f3a3a9a88ac46900f9401680282ed05aa3b02802d00505b63b8286bceb51e620b6c7d64cbf9ed6405c16d8ef885471b643d28d8683bf189c0ef406b854601aa2cbca690b2d211653488448caf076432b435b912e0d6a2aec61b197d121e2ae84869f2348b486b434f84420d3a0f7c03703dd2ba62d18ae890ff29a443f44258cfa3e420afc6fd08490336066815e92d71dd44b54db9999a44526a2c13d1a89333623488ae94d3333445745238402148a282c5051b7104761c8811c8f270ecc3c946578c62195a0edc2a503b51e2e1db878a869f0ecc1a741278d8a049a47bca6913f60a7c47b504f90ea084c66a4ed585da0bbc76a40d781ae073a681c4a9209d326664c8d029f4b3aac79382db1f49) (ReplayFast.packedGroup 6 0x354e861865a952b473454a4bb58d9e3de257bcea9176a3c9253fcdc314fd1d763d2875c93db212c3da86b70c4e27b2551c4b5093a3fa2480c183025923e688f8d53051514fe47c88fb0a7e24024a1c9431c7127b645789ec95371e94324496384220d2a484c5710aea15dc57b47538ea6258c51c49039536381a471caa311d91d5e55f90810ead1e7e022813285ef148c10f4113a106044a14cc79f05ed0a5614a82988527238c484829312053f9e7f384a31fdd362611c82451b1142166c88ee1047e3a42322c443086214ca165c09505950c963228324a0d729a48934423815a108a538c39723350cf6321833c856f0e6415b46058b4229c2142c60505092d1e0fa8b4698cb07cc63248bb915e11a445d43ed80f60fb2606c073181909e61a28278a0d307cc83546eb8a8e1baa0d1c49f03452f8e0fa8be2a09f413c611506795262a242a389bea0c345dc37a91d308a92a5e175856f21691e7e6b7824515c61e7c73b429d9496240414e8a96954706f40e28aa2a0672d7468c500d9cc205d40b98e1883ef00d40fb4ffd91e61fdc2cb4fd1a1060672763c12b0252009a493c2c7124e0b12730cec7206605c4730438b937e0e2c53543118d460c42635c94d18d623f23f6c6010fda462a772c2ad08dd24964a6828b11f91b1e47d82a5951e0a94535410d858e0b14086914e8af31b1c2bc4285850a32ba16cc2d91e410bae4928ee51fa20bac7484fd185ca0b8c74d4925924a3b5676a8f5305e23a3a63dc74118f53f2667a83789dcb0b9c17082e91dc93ef67d88fc105b23e827dac155013501e602c8078977b434c3998bbc9a9710946a58d949d5b362c75a840d1d593e960a38d749f2f19943338fa8894f3f9c75984a71fdd3e361a590f116a13de67988f4f85ba3eb27a2c37f180d3bfe0c581830af528465088ba89dd741a4839840520c1305e00b8c169d3f0c141b1846e9d2b3b5c17990669c632aec7984df59e5e2aec7e94dc3876a0b0a6ddceed05b6402a6d9c685081e3d5480182db1dad0cbe86c840f065d346e20784031a3533761278350993321fc93143f9989e0fe2248c4d112aa124243fd11310fd311689980d101aa0fea5e8cc4506a121fe43f91910b222f42574cdf905ba37424abc18915d125564ab84da8693250c7bc83491b650a1e94187d1050e2552571c17102ea3b823a9c75314510e1e66e8288870b0e1c1c28ae292e325c46b788e1048a32626d6c245047236b2397c9a70e5d36d619f911c9b53091411c8da89a8f124c0988d469b473f447ec849f1fa5293617f84a1149900c6018803b1b11365e0f9820d05062e326bec24f0686498a684cf271faa08fc6e14d0386024a0a67bc2d7176a3c825ffd1c321e2498a06bc9d7060e035a43fd113232221fc6da82889393087c1a1821a93270804003491f849e0d0c39741358402085c0038993026923063208cdd21c121de7978feb047e37221b7c303060a0dbc6cb81ce844f21dc1778e0d044e3e5a43bc2ef047e08a46dd437f90ee2724460837e9237247c28a84fb12352ef65df8217177a01742314877918221dc4e44b75a19243fc26946498c9211ba5aec7431d3d235e3a088d6959f13a427b433d87e60cf2562c2030822103c5ae49af935e2ffa380cc4f0e0243c255cc01516e9192629186489547026c7c54967895e125c6a6467da3c2433c33e91f28caf2b1455c8aa312ce195c567436f839e0dbc4544c999e062fde0b78e8296472c8c64c4a2d97ee418a514ca2d145127ae3a089ea99df43c427b4cd98402434c00384ef0e820ce264ccd09210e125c8504a1388623b724f5c7490ea228ea380c5d30e02223a4eacdb305b2368a0adc15b058a33dc3e8415b86f2056c0df8cf714250e1e4f5838713a931ee3a487510eaa28ea63ad085058d0a4614890d30e651d762ea85ac86db3d5c74881711c610ab6304836d055a1d725fdc19314312f3e3b98c7492c7153c4d843ef88be0fba049c09312c52ade00b8ab6971f1d348e5416587fe3a5400d8164970b2e146c1840f1af92e1620884151cf92d9e2098ed0940b1adc5024a5f86da297a58acfcb1f921c247e246a3838a1a8a583c1b7217e0662581c5df0a792ba609481810022009a2abc54d0aad2b76393917e92f7092c4c3497992f614544bc4abd8d321a842d647638b7a1d8c0ff47df8b7a1f7c0fd4aa78bca2a5252fc6090e05284e08482c6941710546fa48ab899e33623d4d0b70f5222ac7e542918c8e0a42502c6b907fd0a4606a829093d342cc28a89e893db187c2d643c183b20f024c9c18313ad263687890d309d213ac2ed8bce930f113c5454973887e24a249bc2d31e4124c60648cae924f04341bc4925971e3d12455c2e91e4922a608482c88f5342dc7d8459f8ef21ea224dceff093612b42cf449b9dfe126c77544ff89fe261a301cd03193113fe27f86028fef168c894479f82e63892368ce2505b6396a35ece8916ce38da091c12314650d861818361039d0b7e50282de8d0b40147ac46398e361c54292460d8c8e35a2301cb070a7e2c0a03dc07d01da01ea29cc15d0a71175e79484091e6114b63aa87470db913e60c68187039d12ee19d83658da22b4219ac7510c190cc62c8916a84570cd474542258bce22a414b88ba830b2e144a5410982122b720b1c5db185a23ca042cdb90c72177a03dc08500ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11548a6911288ab29c40f183b30b8e171443f8455187600540108199039e43e4099468b8d16188c2e3824f103d1a2e31185c70d26111c2e28593088610c4538846b1a0609a4211881f068a36d43458a4e903f260449447b78e6623f4531468b8b32164448c821f0026034c3458b168d27171c2e284430d251bbe0208c1a8d271b8c1d88cfb09b6199e020807b0d2609322c0c6e309750fae63c8a5086df0dbc63a42b98b2a164415c43b184a6261a18ac581062907464a6922b11f9053e4a688c51f9905361b183a48273199c07b86ee826b01ec4c34129922214544df40a9826a225c05c81e500f60f343bc81290152031406380c920a22d1c083814c815307941d980f3015206047c9412983ca01ec44b80b90252414409c80f28253079409a83cd0ef204a427b41359516063c09a814f025213dc03d81e50682408c499414f80f607940c780f3151602e40a7413580f607940c780f3018e03140d08a8b017204d40a7cf8320a104d65a3807b020e04a487a81351265053687a834c82730ecc45f40c38c1211ba05cc041008a079454f8c470682408c49989b3188e04c40f2877906822a7c022804101e602e41d989a7134a207c0d0801314520fac67e892313de27e44d489f3076215dc06181d1027220843db814f029a27f44fa9125029635a2514cc47008201144d288ed153e27a24d9c12b197126b635c90ff1ae61ed43fb82c691df0b0c162802119c123ae27189010dd90cce4fb833291d3080c5c18bfd18b2315a46fc20315762dba46dcfb315763c8a3a9cb5b12b118de64b848e8c0b3f6455d8f348aaf1d4c51442998aae26c451c8a2f09020a622abc5570a9a150451884811469155e4d689b30902155a28bc07d130d13ee23488eb0a2e23bc3bb88af09f623a430286610c6e237c28388e68a2f11a4475851711b513ee23484fb11d5127624e817a8fa311bc18287d097b3196c5284ba18ad6067a5bfcb7f18290fce1f984ee969f10445a74b739f5a36f411f8f208bb731942ed8ee4969f100c6fe4ab39c5a35d411f8e50954f01a42f18dca936b2e845a743f9977e0fe24d0c56b0e6114be62389a108ce269412791910a5d268604d88bf808a02cc45f46b3934a269c0f086b30bf122fe07380ef09e51826304826a861311bc1848b72916711a44da811718f91cbe5358c41151d165e459829b11750b7e44b87b5018238ac5ec42c199f6343c68342619d2a3d520b4c5910b2a35fa0b1c71f0e3238e204dc1691ac6058c04d826108d2093c16082df24c62a9a16fc26101360b041a5824f02c608342238467088626848c88b971f92091a160c46903ca44f422388f303421cba0b4c09b05be058c130824f088e119c4d089a723222c7490b868922a205a45cb4163887e098204dcd5304c211a4221824f134e37a4233809b067e0c2418083a7185a201c45f409b9aa60984127846708d2110c4d38de901360b040f2872f1566058a160c1f108d20e9c1a5871f0e3238ac54d409b84c211a40648cdf14d2093c21f820d0416354c0d085f9134e012c21883a706960e7c3138c490b2e026c1604d53888e09825b1c30118e91cbe397824e95430c0c5b181ce84c3098454fc1e514eb4834623497d801a2a7a3eacdd3081225f2130c2610faa29d40608bd9016611045e04a7594ea1f5612787d51541343e35c87b4954309845b08aa1018240da56ac74b1f0e457a130c261049e269453a8ad504160834904852e95ab29d46be852e94eb093c86182df1639221e32882aa84c3093c13090c3110e03242fc839f06be2d0c8af4887849e09848618d7d134a14ba2e5c4d5087a135a130c9a5134e093c53a8887019217e43cd839f117e0d9c1308a090b96365a443ca751afa221c32d8b3094eb093c1a58cdf14e9221e2348887166929d653a8d53163929d62348b351a1e21f43289004937332f44798a74936b26d44dc431591520c52386c70d15aa3fd26afcfed0e163fba52fc67914be11ba4eac9d51d5531f62348c7c94f329e46564bc1848e34d253ccbc114f21ca2687c469165534262b5819c8e571d0c3a5872a94b316f48bd9020938317541ff483f907e342215ac30125220ad21d6c469075926d64da89c08d13091c5cb467b8cf61a2452c49c39abe152c2a489c294f7343c53d50059aaa40ac7bd82db1e193f2631386f09ecf07c403280269abf2a4c2a789be9903225c7e446f1912e1bc42944b63812a0dac67088a8954f3f345b18b348c9b193489849d59d6a104c6c549b793aa0b541778dd8848f091c4db4a578d3a2f0a527c6fd09c126563f6809e8bc726542f18aa693e3357c90f4685a00a3204342468d949e27c41508a568c0f1d2439f86068b6716cc34649039b5a240a700cdd71b620b747074dd39b96102c7ee4dab9ba636aa37ece01154a102c7b3426da44244fc13686fd0a612a965528e0c9ecf3d9c84982dd2021380620484151742374e6e982dd1c01408e1d989a7034239ea6a4c4691a912e8620a8ba08d1b1b3c3464da9874e0e7c2b286f714112bae22080f28597073c08482ca9467480483349719eea3c1416d90228533151c2a68a32852b0a644b84293852a0a4a4ecc9d915d520fe6d4883e9ec73d8c79385b71fa912160108485222d003648c800c9ef30b547524a958412476247fca9511fd38e630f8a3a9b87253447e83b908dd) (q (ReplayFast.packedGroup 6 0x20e7d7902901063e147a18223081e403c21f8441085a40ac72f901b0ca224ba041cf431f5e40a411c808301b20394328902b03f2397c06f8dd900b210fc80784431576409425b91e51d8907e67d7902901ca1944223902a81cb40a47a18faf047203948078b0f0f8e203c04180d903f24af424441f9a05203943fd900e81cb039421f902a81cb3ebc072842d203617c47a1902904720abc0fc40e59e863ebc81482390b6e403c58787c322064424202901b1792404a041cf431f5e40a411c85b7089a3764405902b0ca2020c8078b0f0f86440c884901b080a404c0728074810740a47d7880b205611346ec82011e8632d4658807b0492400404181f98882397a041c651047216dc01a852117d20fbc15787c70f861b4c36685ed0bde1e543ed873d0142221c3eb808304fd03962268dd9049240a47d7880b2056194402c8f43047216dc0f88cb30bba0ffc43a9263193209c404c82ab0fb21f0429081f917ae397c85a8ec501ca185a405c80b087e403a405c44d1bb240a47d78f4300b208e458787c7080a1e544079013179212248f48820889b40a47a184590f8e1e54209880b201e406c41f902b089a2a1c72f483f9e8640a47d784590f86440c88248219cbe20847a1480b8826202a410ca872035202e216900e8ff7104c6ec44899d8a12c42444689849201ea2f1c17109b50fbe81082af0f82162494a418d831a0fbc27c45db8bb638342078df88bb7104420a908a857318ac478428d94762702115c7750ee61d9210bcd6d148e08aa025c07b0d12178c499804b0ef60ecc4a68679057229fc2ed801d051a170c0db84252339012e344893321a6178c2348217009601a45988aa51b5610fc202883e8097178c344834d1266434c4a6877b0766192c45d874504f61b6464182a3087e111c11e898d231a47e44b681c52286012c870825f162d085e34489330bc6192c45d8219042e16442cd806119b208f2344c341188d178e47985e3088e01ec77789a708ce10fc3fd91911042202c06481a114ce0e9c344480b940207944054821929a0eb48af81e512891fee4a68c5b030a24cc5bb45e3826a1fec4c08765086223cc3fb846b0d161ccc8ec80d5225e434c422895b00d2178c552480b8c0246a4654472b89da2d4237ec72b1ec91b5e3a08b3a8d271a541aa46498402001c38b91b70c91180e40583e28b8f368c5518fe683df3efc72181ef1f65164e126807a8a2f31bc39444db806a497c4bb43eb806a00bc6ba4291844201ec2274279985e468c60440a98b2217142e386230152054c28b86d70b26110c235829101aa191c26d8955051e09e462342918dae10c40a986230b8e145c2c9846b088602a42e285950d260a448bc83eb22ae180a148c291068a04c486f42918c8e1bf41488bbd18c11a4e59183eb8e660fac09886930dfb256c67d4693988a26b486f43eb82620faa2c9c6d70b8e054c28b80a90c4617142ca8693089247942c9876515ea337c1a590cf0dfa311435c87b5069d1a4e0a980a90c46171c2e286930c4e0e9c12384431a8e2e0240fc8e102511b5e31181530dae23f42e380a90c4e0e9c12387b7a3323f1a36bc5c702a6145c05486230b8a164422186d7067e0d1486f844923ca234236bc07d103d1a4e31385c50b8e22d40548447074e091c2218ea911c23f2c79284db05e6273228bc51702a6110c2e285c70762093402c91e50dc6437a28bc1530a2d1a2e4c080750e65054e22181528bc32a843f64153988e054c3bc83b30b8a03045a1846f066f1ae411e41538b8a054c19b84e7876e14b41a54337866e054c05485c70b8a14bc1a8834701822d0c692834f874e2f0219bc15301b202a42e385c50b2a03b407880e900f60cdc4cf84db19f60d0c63a860307d5054e06c80a90b8e171437183b101da03c407483371ef902a60a980d90152110c22385c50b8e188c3138431069e0cdc371877d08ce07842cc8595076203a418a807b033206740e78073049a1a441d0888d026630348bb825f09a23bcc24884e715350d3e0a986230c4e119c2188447088602a40f080d90b8e17142cc8337069e03a418a807b2222073c0cc819d02020e844468c0d04be298c247cc7d08ab1454397434f83c214bc6a48928866f171c2e283b70a5a2fbc1a78959069623a2054c4470886054c0f08599066e0664054807b0caa311a054c3b1153e02a219bc9a7062b41c403d41538c46171c2e28595088e110c21884550bc20c541d981e314e222a42358337037a05640a9868b09b6123c59183ea8d174794377805b1146124219bc57b066d0c56223844308aa17843138315038206e41da8d208bc306fc0db8055066f47940cc43158c461a4c2ca85c5088e110c22a846b0862189c03d8c1721fa09248ec9181062a0d2c16380c1168625a42319213033d0c56349845500f6188c2e384430b2a1664223846b21fa305c218862706861df418a81b5066e228416487b7073a016c74f91e5033d0cde3a885e108c50c5603d8249111a06f418a85e1066d115622a86230b8e10c43138443088e17142cc85950d1611ac36b819f049e24a43db8d3511fa01942c580cd1d8e32e236bc24f074245dc49487b711fa2bd4032887f06be097c36b8ec722ae2c8c7bf468b88aa188c2e387651251164e2e3892888ab188c22184470b26078c345846b08621ccc06a8ba92386) (ReplayFast.packedGroup 6 0x110421e8c7f19122dec0bf8c8481130224207820281131d3c1da87590e8e1d541dc83b301120384633918b0cc2123c6e140e18112049410183b5077231c4629927118fe462c61c826919122dec2f585bb076a0ecc0708bf509b629641c78a608113081c0928007076a06e40e083b90766022404e81970252088c1398a3f14820e0466d4207824a321c1038007076a06e40e083b9076609cc51f8a4119b60e041c181291a12292a111c889176d049610181250446095c6a88c1d01c20a4e2548aba844730746b2812516f232ac643800704020ee41d9822305ba139c126829289cf0ecc2734125800e080c6438c1d04b21f1c3d18be111a20ed41d988df1aca2e4465580f705b604941d187250c223542092c203006e059c450812491bf080c60e8a8517c123464688b9a82e705cc09448d1840e0222467c4091fbd23164a68ef4917f130c661417382e63b8c71381751e0922ee0b88e08823f261408f48ad81be3fc20b9c8ad02e605bc74248ad9cf205c483a48a3914605cc0b88e7691472fdc83942fd80660bf2450c4b1040522260b78c70910f38947818ae3025111c62388a38866f0cdc6234867881e3aaa2c7c00d0b1d21160de81b5038a0424181914f058521066b990f1058d109e011842682ff16f40bf483f80924aca046c0cb0119121610388be86f70ed41bd4017802e1212156c73f0559201e10388888aff081c2bf44898ea212223f9c34300f51b061cc87f287e71b041f9433387c20cca0a9c46902a502de02280b70312081c4e7478b923e094a06bc3b701ad0c461dc902e861f0c3c188474b9b6a094a31cc04512ad17b66be82528bc307847ff44278036109a294c8971fa10a1e942828689170df467b42ad8e960ab21e5c5c50c710ce634e8a08850741c44d34251812609aa0e9d10f08d222bc3b987290d320d520e6c049098a45b20a9c1d302a61b8c623415382a6027c0e681d305060b7c89e807b0492110c8198c5b04a10a0e5f7860103e62cb438c871f1a2a01ec344807108ce10fc68086c3050625f41a587b106563182141c32b0a49073630089310a5217845f781d303e61e2c0da81e10f36313431387190e3e0a0c13581cd002a006c0108467087e17b4361833909162c8c53d8928850714a430089310bc21e2c0da879b0c4e07841cf83cb100e0a0c83443cb8c0224c41e585e183ca1e2a294c5e1227a14a43008931107e0f2e5f781d310820f2c4c348418a5e0d1a294c601231624c441f81d30bc21bdc89e84430a520d2c1d8483f8bc244f431381d30c021e2c0f0843f088640cc403826b2316005437b85ed104314a467d4807851e084c1048c4906a2261a3c5c44701e517860a9809e87970ee40e9852f04a509461a580f104a10ace8068e611cd605bc76742518c02462c3f68caf076e17843c5859283a7171404f81d30b8a18040f9871b056616b433a8251040228f4141899484a309442e281f30c020acc55e83e90b5a19d403d807103a62fbc3f68b870192241c195c94d14c50ace2e2859d0e361c5429183ed03a618045f782b30baa2654135802116b63562128c25103a6171404f82b3227a074c2e2834b06a2337c662899484a310fc23381d30b8a027c38d83cb05661c545f7860103e6094451d8b5084a32534403886704a20caa1f6c0c920d50ace390869d03e617143b886010e2a1d5c55f8523104242045f7899504d620ac23785d520c2174c010894d20f6356415988cf068624cc1f648218b8a18044ca826b004247dc6ac83430b25207e3ba8d70901746442c947fb89da13ac2ec83fc8bcb179417c47d985e6422a015c02b1de2103c785441f88b6266a015c7fb0fb23a6c21f8f0d005640843df88131e1616dc20f402b80561f5c6ce417f810e40840bf85f109b6151c52c45e58b6e206c40987c910aa115c2f2910880573adc01587fb888238a2015cf0b005610fc786402b8ca216c406f802b05fa1f662168efc8faf088403d441f8be2021c26d8a59083e10f42a38f068f830b3c041473d9b8a0d2a395c19f103d1c360df81b703310e961cf83a5076630b2331c87517c6308a069c19f025102364578207036e071404680d31d8e2e3a296cb150e1a357a28fc58b172d0b4e7d18fcb05a63ec2260cd9f1619128e0c88730893b43047de4207840e14b45b780070446127410187c10982259c55d42078a5a080c3e08207095e323a103c52d16de1f04647809d0a5a198c634852d04060b740708206893b0274296866304061f040708b6f093a323c6348c85096a147a24ec7c1093a356c29680e10406011446f849309461cf224ec52d040603845b787c1000e09643e3880f008a237c24e8493096a48d46a640e1844201ec070452d8e561f04296472b99f6071c3aa84c50e550c7e1da83b313be26ba15cd23f076e0ecc18f800704020ee41d982b918d91f069298ac524a6080c4208d1a8e7b48d46a046d39a02264c2c946cd887a0c549114293852611a4456467d955a01642c94679896212a47594617810e30c21b9c1570cfa0dca081c103120117be29783508bdb34ec66343cb83ca0f2a055c10b01550dbe33c836e828b051404944898e820c1453f4475a2ba1f1c3ca87bf102600d42f88087083e45f4052851b08e911364f584e887ff133c8dc42ab8a4209fe367897e83f31c8c7ae40e58b8a069468c8c831eb9))) (q (q (ReplayFast.packedGroup 6 0x1cdc2f882f91036204c3cb87c910aa07346028a872042169430941cd887a15dc17c88191066477c41387e11a8630642bb82f910361f243cb803510ca496c5ee8167039909d64a280790aee25444ab84af19f210b460c82751a59255e4a28079095e10f44ab842f19d9255e2bb8c0504eb0be440d87c90b7209d2029c5770aea014a4aac3b500ed2546255807887a3021c2bb8573236a0f424a2c815128a34142168d391ac230944aa89510f7d255640a8c8a92a3204c8eb4945902a103c6b04931885e33e2495c65118ed244621891d719d9205640a843f088e01e448885bf095e036c48fc40f173924760bd8b7092232e2c8eb881b0f9230148f58cfe902b10fc2188ced0bcb103c69943d18ae615c48e4422d8ae615c45a9920f16b1036e8eb881512e901e603c8d6b087e342c61580db1a7a110c2238d5d174e475c4098809095208b203ccc2b00f20f442088d0a883308dc0fd43d187a211045d343d180f210b469e80a7192101e62bb8b6908322e9c01a807901b2451469e80db81b610b468540db881e359a03ccb691ace10645d380db1a1610f42168d5d1a7a05fc110822900f2314206dc419174e00d42bb80db1aba10bc2f28d3c81b710645d389110f8e203c1e880db080a484c6934911a356106620c84411a15106620c84331a7910662bb85730be2106440d87c90fae2c3a0cdc157072e066a483c907081e2d3a483c907081610246fb4907941641f206ec1171436037450b49018c42186c36945e18bc217e2475c6e319f523a60a988e788623ed22eaccb70ba9237e4a885151555170e2bd85c2911316f48bd81fa894f237c395449f894e2224758849f0055237e4a690e111f9234620a8f0884f3083413c48bb98420932454c2db010522362de888c8627337418948a181be186244dcd9b11763612446c5b91ea5222e18084249113129c25084b91fd102f65128a2b143a02f4473487982fe3a3a422ce9700763d82003c0071089051600381448157001c05547eb800e1faa2f7c0070bdd20c60038efe831b001c0c64093800e024a400c00711d50a36003828c889b001c2264163800e058a04dc007013514be003852e8fe3001c6a547d1800e1f423ddc00713811e960038aa086df001c1b74361800e0d82184c00706111ace00386b28f37001c52f478b800e24aa3b4c0071d3d1d76003875c8597001c1654639800e18e20adc00702b51d66003878a82cb001c0b242ad800e0ab23aac00711511d3e00390e28213001c084474d800e40222f0c0070bc1181e00386068e8f001c5d744f9800e13e22a1c0070a851d160038c2c8547001c151473d800e3402376c0071ebd1b4e00390fa8d87001c3f84691800e35da345c0070d8519de0038d948b87001c2e1466b800e320a2f5c0071cf517560038b8c8afb001c5f6457b800e275a2b7c00712391526003899e8023001c0084545800e175228dc007111913fe003888a89eb001c3dd44f3800e1e92277c0070dd9139e003876884cf001c133431d800e0c72271c0070e991276003867688df001c3a2441b800e1a42085c00702150ee6003857c876f001c43c43b5800e15ea1d9c00709e50e0e00384e28703001c23741cf800e073a1abc3570a1e140c5824357932213d44c443298746022a18fc14b090220c215fc2bf0b5907f60458fc515ee3f0c0fe8f2481b712dc06d42d3859e0b9c7608ebb080a3af2166c2cf05ce3b0215cc2e900550a1603d8fcc84f32fe483541df800e077a139cac722bd095e1ab85e884a30a2c3b9866b18c2459a0e1c54d0385088e5e68d98840f001c44d4203895e12c401541ed844201ec49941cb87ca1342045cee100d63b8c0f6808b210a3a440358ee304063b6c2f881cb055e386a101c16d085a3b5a045ce9102da3b5c045806b1dc61104216843d1c363b6c76f817f044208a403c8e9c83db194475441cb82da110476b416d881e3b8206dc4b50055022e2348bab1d5201ac77186511dc101ae221843f00d61894754894d1dae3b7c232844708623b8470d819f1db616d42028a33138625d476c851b22ee20248c8881318c2022c751406b83963b5c76f8ea90c1e111c218846b1c36067c76d8453010e04a40b681ed083615042a288fb151e036c0358abb1d2107b676d80871d52206c3cb87c9065236443458221161e3a420e5c0071dae3b7c75480d902a63a8c22384311c36067c76d803724f61e3c3cb87cf102620440f6808b148609cc28d8c3f00563a7433981df1465071e024856e8383001c12841b985c20b341718e8c835b00d42de827881cb001c0724197893a0b4a092c40d1fbd03862de85b71fe1030e0038285018502260f18346809b1c1489d854909fd001e003820105720934070804d076602243ac81cb076e0d2c9158125245e11ac2168462824b03841d983b706961d64915819681c310fc044404d81c2119c3aa81c7009a13bc11e404d838e07043698089076601343a383b70e7a1ef2070c12501110136070808907720ecc0d6804d100201ec092c4411ddd01360dc8089000e080412783e90b2a010c0269249035a03840e3874f076a072c3a383b707720ecc0928729166a0b143cd831e83730ecc1dc80e111fa06b604487590e8e06b20cbc0e10112072c0dc83b907662bac47e4125887a0222070c00717ea03841148c8681c32fd4044842d087e) (ReplayFast.packedGroup 6 0x2a3c53588fb22f210843fa84510c1e076a081c0530236119c23288af023a17142188443020605644dc411d82ce03d42b98571023a10bc2b0856716120546258814b817201e407a803709562f4a08ec11b017203d41f085730ae22324228845b08420be44768b20823704742b985710aee2be448480b901ea0f84217811b0902134a08dc5710aee02e408e842f01ea2bcc08d84a917b9046e2b8857715e6260c08d8aca823b15cc2b8857715f2056448480f507c2014c2b185610a6611442408f3e8173040c0a880b901ea0f8402986730296123408e8467115e057c0984179a3ca094a0afc6730ac2056422885c5039a431c1f9411d82be014c0a880b901ea0f842bb857115fe047446c8450823b15c40a5857715e6040c39c81ab034e1cdc2b089dd023a2b2a0afc05302a219cc0a5848d020602e407a83e10dea32f42af81bd08a2171438d861f112e31ec2d6875d2319054605c8103029603d41f0805302a20d6429884510ce209ea0a8c103017218b40a5807901ea00dc2b8856102a2278425580f50172125c69441518206157c29d811500a61a0439c81ab034e1cdc2b8815102f21ebc44187131525054608185610abe15c41c28ac1020615842b8855f070a0e24569414b820602e402984cd098e14c42998749037a052c48484650c0e22aa081c5730ae22a2205cc571020615dc05c8af30aee15c4698410380a6040c210896c8207116c21782f9017215cc2b884e9248e13ac3a481bd0a6a143458440b9885e014c2b98571098e0be405c845b248e13a42758749037a14d459040b9885e014c26382f921e215dc2b9857115b22be4461922102be2b7c0a8844d18f608c402984c7045a0be42bb857111862bec2b98af921e22b6407a8bc9120a11ac20f8ae515de07941e680b902063dba20fc5770ae2260c190841f0536316c554441f8e76069c207876c845b08b417cd239248508b62b8857708ca014c263842f0ae62be49108adf02be43c456c8469115e10c40a88c7b221e0c7a0a8c0530aee15c434f86a115962bf40a88afe839b131c3398d2a81eb01e407a805324a610f4216843f039a08b492486e7092610a417c841f17cd10a62b985711a5a2f4c8ea8d2885f3475c2f888191026209c42a8c3717720f448dd8d42845b014c929822d045f2f4c5f38429175908b621e822f045a107c17c8c1907a2304220fcd5707a234e217cc5730ae210a422c8d2d0f8e05c441a8552845f12b46968c190852355a0e6cd331ac210a460f4141a1e21a941a583310ce21dec0a0863b070103d667f822f00f2073407a8d05082a2d2c2498cf900a615d42188ced23ae0f4440d8bcb0f92131c679807b0b0e08844bb8c0484631cfc18f40f5839a124c1178cf900f2014c2b985750ae208c441388330aa6059c0b88bcb098e33cc23d841501ea0bd45a5423180f21f146028459169608a63eb9020839b08bc67c8079082a10245a58ce70462301401a81cd1a0a10c467684ab02ce05c40988bca839b014c602839d095e116c5e4841f222230f42ce822920421f1c41a81cd19921aa435587170cd508c62048ce7082a2d2c03c857719761b5425a882d105e204c3c189111a0a16c417c8ced1792107c61e85cd046224ac2f444b5882a2d2c2048ce7096a08bc67c807900a634140e68cc90b66107c2aa87170e3a15122d9c22f08a115560298761083d12d603c8431242908be1178079085e3014257cced085315dc17c881310aa206c3e487970e76069c0d787370b7a408454385a522110fce1f984288957475c875925a845f110c68241cd8ae615c40ba870f0aa901e6029807916da247c9298b8a80f3073403c849300a6130c5ca91bb104a205c2168b9323b610fc5d1407980f2073648f8b8a80f3014c9248b33082a2e72029c4ab00a6073440a822f174601e421e842d173246cc5c944ab80a607341178079087a12ac5cc422f8882014e0e6881500f208bc02984af092612d45c58d0519f212e45e58c050b661efc89c8b0b199116ce409843323b633b2257c4af096b104402944af845e073440a80791716341425a8cf880a708bc0e6881500f2014c5c58d0519f212bc25ad1b3086633b2257c053045e254467c405380f212bc25a822f102a014c6ab8c19007a09d42df4053896a205403c8053007616cc5b2881500f200ec2d986031ac200fc03c803b0b66205420291951a45014e30184b50bca205403c8c25175a2cf48ef91e5257a20b402d8bf10f02014c60545e5902a01e401e85b317ce201c5b244b580f208bc0e68b99096a179401e8b708c0715dc2b8846714e516fe2198d2c8b6716fc2d945e580f216fc0e6881517462e642d9c60323bd09d63c491da845f073440a8445085e2e8c5c58b9323b6204c404891d095e01e20e6c079128a16e413a81cd006e441c1f180db101a20cc8ef822f1a5210bc6a1422f84ea073403c8945045e10bc2dc80db0bc908be01b85b907c6203441991df10221f2440487cf1832457443982dd19ae329c44789e706a62ad463141cd80f2251413a81cd045e10f42168d2d23be20d4436883310b21c2469988570b6515462bb857112121204579422f839a33b413a894500f230141178cf30aa224c2117c42f19f21c248ef8837106620d43e4885910da21cc05d822f199231744f38c9c839b09d403c89450b721cec2bb81a7035e)) (q (ReplayFast.packedGroup 6 0x1e489187b91eca23f419d81790e0a059c4ac8fbb1f823c8c7538fa10b8212e408140b5816a0544398818b0306038c063815900c2094c457816f182e146a0b7c42302be024a0a8c0c700f201840ac88af016a05bc8c5817d0e3e060c0c58719049a094c33b857b0a4601040a884f30c4e108c15f417d91ae01e40639123031a23f403086df0f522c720b7c07900c205640638b4d0f6502d6063818d08d501e603c80c70c8e18f423540798ad601e405a8163a21e446205ac62500f301842b58159018e05bc1cd8163115e11ac88981b1227e05f48ec91c308a2083403c88d3016a3e2a0bed22f04a5058e0be816f018e22bc313816316a105f60b780610ad6031c45781791c561d120bcc7710a2d05be2b5873100c20564063844708d6067c8ec820b02f101860ce8195030e05f40b7806102b2448c2b587b9034206dc607828e834306646078884833b061c0b791230696031c0c688fd073601840ce865b111e0c1418184ed0ad6135427b419d82de2c720cac187073605bc03091230e3e1c640ca87510fa2067432d834b0d8a13820cec187031a0e6c0b78159018e448c6358c0f11f906560c681870e32031c891871f1b861d14030817d0e4e23240b7843f17e611ac22e87ad15ba2f642e981a0831b189464f8f64830f05f40308ba082fb061c1cd819d111e06342238195143205f40b78061018e11042b4846b111e071422f81a189e213da0cec44100c206740c3819517e6331c5ec419d831a05f40639123237e23f20c6c18702de448c27c88d50695061e22389a082fb18943b986fd182619820b7c16f018e27b20b7c7b50ad62862030c06102de1ed4623416f97f61b5a0afc05723c9018606388af0c3e189c03087711a2901860ac817d049201840b7812b02be031c457912321860d2c50787ed060e083c2b78ec70312239a0bec56b00c2235c0b7812b0c4e031c0ac912302fa0d2c12788af21fa484c7c7884c82fb235c5ae86f1049e484c2ef40618c4e187c312843f018e057c0ac91230736062c0c1871f039e05f400883b500c231ac7e6417d915e47940be416f8c4e187c063815f02b222bc891816f0316060c38f831d039e05f612783071a2a0d2a0b7c6270ad6031c0af815916ba10c454e84632426093c40e882082bf111c2b590c50e321c7c313861f018e22bc8918a9d08c21d1429290810695056609a9123068e2ec41a84151818e22bc78c414b8c2e439a09cc8fb053e27fa063c0b3018d0476526841d05fd040e01c8138818f15ac08e81e1020617e44d380c7018a06640a58ec724a60b020a5c10303c2269c0cc811d11ca26942d085a70b3200942d5843f107e286427688928207225c03d807100e6047421f81e122460c5478a810311ca28643da84671f1a164c8c88a80823b15ac0f0811d112e43140ce83150bf1047608e894d073611a4891814b08a244fc8af848e8297253419b8744823b04742fc80cb018e0314862814b0e3e1c643458fcc8297311c65c87710d3a29e208ec11d03c201ec0388ce9030603a420d912300e604cc0a8875b07720e6c0b388e908a244fc0a5415180e201cc62387710fe61a748ac88008297124c0f789f1137904762b58de9134e225c18a41198b2e179a081d2530f424922071c18f0945026e071809b0a1623ea04dc09b09261f8c04d849302060d0c67d410388d2038c28589ff151e0a8453540f588d2253434685a91669038e04d894911ba038c2d7850881c711a44a5894d128231f415085a91245026e249809b01c603d44a4854b11ba059c234894b00f6061486d82a1107a250437981e503422a641a6809d02fa1de41be83cc81eb026c0718493129a01ec28588fb08d22a3c150829714d629140f2915f03420d344698779079a1e4c6978d06813703d428588fb08d204642498167129a04c452a851115220d14397838b18b6022c34483a7073e026c37b866a81eb25242a58493062e2374234894b0ed6436c4218805127607544a0834519f5038e491850b13fd036e22387770d3611a4457869281731ddc36c84f30b8a11a44578695064e1b4a03cc187031901ae7898c9880a701ac02980b916bd01ae207807880a7014c13b806b00f2103c68e40b9882201e603580530172014c03c80db04ee2d2a06dc079082a33fa05cc44119cd01e6220805280d7100c0298441081233fa029c5710ae62a2407a807900a61a0439c85770356069c0d787370ae201ac29d842f088615642af80db0c5a040c08e8af3162202e4570846708ca05bc4868b0d0e26220c43d88810f321fbc431835d04aa444c46f84c10cb2104c071410381b601ac2ac842f020601e407a80370ae227840a584ab094a34a206dc06b0ab210bc08180f50ae2036c0a889e081b7014c035855f0ab2110c217853b00f203d401b86810e761ce40d381af0e6e15c408e85511622119c232890d161a169455d80b902de1c4c4408863182209d406d85b50ca502e605c807901ea00dc5e9827517cd04760358443085e02e403c822f096203d2035c06b0aee15c42328a728237171438d861f0a8a16b2035c603020603d41f080530aea15c408d846b084211442e281291506181c08e853100d619cc240872306ea18a435c877909e501ae05c80f507c201e4667806b178a0f4466b411d817201e40b7817517b9046e08180f507c21cec2bb857114e6) (ReplayFast.packedGroup 6 0x361c1928213188a21fc83c91c50f3506c63b281850eee253433080a9027223dc47881190362166c1a38b5483631ddc33088f90c02361c68a41399852141c09c41859a1a280a0a6c9011585038e11081ed21a601ec02587d481370bbc16c404b8ef2088403d804b03da026c0718bbd21a6113c0a683cd22c607940948981086606c40c2821d089210bc14a418583da08844a68bbd00f61adc29191250dee28cc2178dad00d2381a0a6d0d3078605340d88467130105365de8399029a444c10c85eb0a4e232a0a6c60b165a0d9c2e140e3929a1de435d895b06820f3c41d86cb01c642c40a6409b88ca012e025877900da026a073cd890445026e3bc820f0442253404d846b18b6061428a8a45052e2a3a04dc22108d61de410383c300f60d0481180e701b246445338441090a04a404d821b0d721ad436c87eb1171086e1e1807b204625341c08ad51662101c0c24207879a0794235404b8442081c0258ccd0449081e110807b0481012e110804b1c56081a107caef08d5081e5118a9c83fb01141c18f6683df308c108866283cf4af412641dba44a1a3a057c1e1234e225c057819f025614a20eac61b16a90726313861f0ba907060a9915e835f04141ca41ab81c6332c33541a780f6372a0d0c0370b761f1c3e18795101e440c45b88710a9e30220cac23505ce48a2093c4671015036e05986b2816f491c3398a6c80a7111c05b877700da11040298fcc816f0654222844108d201f433e8f8108d2111c3bb916701b6088433e8343182e02dc6ac8126833b134424e8490832b111c3bb8934831b19e42568eaa824f443c03686611a2625944b4858b03f9014e2328735088211942348b570866111422380db031a46444bd8777032a0c5c23488af12520d543308933221e459c27d869f1ed22bc48c1884922ee0da4093850f00a626aa0c6c46916ae061a097c7490d721eea05cc0b9188e1ddc234812f245e06340348d75087e01b20cac46f0ce618ec482418d88d248bc0c3cc470eee32e419b824f0bda1b742ee8ee90d2e36e2097c0b9188e11a40bc8043025e01da0becb3f1ca105e66398e810816360a05ccc470eee2e1466983af0dba1a3c234807d11620e0488780b908de09ec24983ab182e356402d91e504422cc40bc8abb081e38d20bcce331c3a0b6c72b41738bb20fdc00b802680ab015423140b7a1fa057c8f28055016d05be08185ce82b7067c0b9411d8f8a16343c3410d805e3cf2065c4390f1e496a05ac04123ca20c409640b185ce0ae2023c03f21fa2e2441c80b4800f001c34d80dc804307d439e80e901e2090c3aa40078206001c33a86f708e60fb41648021232605e41624007808e02c400381b3036a1cf4081913d00c211a40fa80930d3a1d1c335813115321d5c6df894d1d5902c600381b3036a1cf4081913d0ee2024e8618cdc808f001c0d981b50e7a040c89e8675021a0c040b78cdc800f040c23486750126011c38d871502a6032c0ad8007060a0e04058837908761c8434880c3929a1caa058c153037e1d540618447134d011e33a8103008e429c3aa83030dee073c1b580b10187300403d40b18206011c8538303039e269c5768047214e19d43aa86f716c6040c89e8d2519b9011e33a81bf020602c48a7888f08760434180804702de1aa42b284d28163071402386750126040c89e882b03821d1c1a58187016219d465686a8808f19d4023809387da03245b14047820644f433a817d008e268c1a582cb01261dc436c80c2808f05f408e8047030f0c0c0fa826705761e9208ec17d0606024c1828061038e040c89e84690f4a030c3b8811c82fb19d4081810d060205e6623816f8d3a1c04683411d820619d435488bf09921cac87884fc819707d43ee80cb06dd040e39287170e46311c19c8cb881bb1a8467d40bd8cea018455b82c70e3a1c5c0fa80bd01ba1a6c44e40dd80c205e455b80bd02061c742328675058e07241cc87e501ba459c185816e82071c9435081d281bb02f40bc835f12de1c7403084650cea2adc16381c907321f9438b86a900da17240c3868b040e3f3205ec06102f22adc0e4839906be1c940be90af01ba02f4889917911fa174c08e81031b5e07b44fd410380c205e455b835f017a444c08185910cea0b1c0e483010616086c12981771806138a05ec1030d3603740308179156e05f433a82c706be1c7405e8301061a19248e38134817b1a6c55b90af0cea0b1c1cc835f013a1c9438e837d03da0634071828b0ed21b1447e824d10c2047405e418d956e1d445928387051200fc0e28312820705f433a8061156e0b1c38e871703ea1aa408186ca81bb03740bec4410d4219d40308179156e0b1c0e4839906be1c7438b81f508660cd40718dc302f9061e126830302dd05f64cb8aad1f9905e60308675156e0b220b7c1e709e9056623488af064d05460088cfc827f09c42f38ac6820741ec23540dd8b92481a029c05301b9038e38e8717070101860308cb90d3a311a063c39d14c502d61da8aac80f32bdc2458f791d1501862b580e30c4a02d406380792246018407188af02061dc471586e0820723f425d40e380c21cc40bc839b01c6040c447887516a1040e50c815900c2038c09f80b5018e01e489187b91eca23f419d849f14a21364466825281c701e40ac87310736018407192830499038e05a8061018e)))) (q (q (q (ReplayFast.packedGroup 6 0x67c54c421d8262225c36680431835086e44b9071244508560458b1b05ce0b4479c405580b60152109c67502061aaa107c04907fd081e01e887083ff172445f41f583ea10fc391871b079a06dc1958a1283eb189c30f88af03ea1a5434c8673089a13da0fac4310e6623f421f86270c3e22bc3ee85ad03be0f2c79d834b03da1aa412684930646236a0f5c46f03bd068e2b2872111d5062e234848e8307361c371416585ca0b8c01541558306062c0e74031807a00c207dc03b00722cba07bc77119490316708819e817703bc3954023887a3eaa000c43f017648bc233911107d210f421f807b0102036411080010046038479740bb8102000403d8221168238b42168e4b087a393c05d8e1517ae1efc3e1881322061dbc873851d0e1239343738e5481772ae403d89211caa092471d81eb1ca217442628e4d034610b47254023810214ec24980d900f6092411080e11e623c3c2d885d1004600cc74584cf098a10b4423402380f6088406c808101c20314011853b00b6010c050878f0f2e204c42e80f71e3a17cc05d87051e6a133c0f28427146503de02d809501323cac233873d0be20fec27280091e59038607d9020800348bc06c807b0442000472980e104b500060008f7b2492133c373849309923a647b88f7501f211042168e3703c63db2000c05b000248bc74c80d900b6010c21680ed01e203a421e8f6d1c6e3dd423383fb2222137490d83e91ee2124c332851d08f220a43cb800302ce0eca000c68100f6092478d81eb1eee48bc2348115096610b41ce80ed01d23db41478e37040e0f54019808702aa485c1a181651e82355407b92550cae21a443685150efe1e8c0004165a1fe172a0aacf77245e081c07480f1073a1b3c021820f10de49547a081f50212009c56882f106de3d6c1e2834b06060d840ff873d076e1674241815502c9083e2168f6d245e03b471b8087006603641e9420787d20f6c91741ff86c21d520fec2ed05de00aa0f2c1e11e290756822835083630ba43e0402d806600b46bd411f8f2a1e8c0b8811e82971ddc31e9167036211a4457877722ce052c30e8b548297052c3bb916708d222bc31182a31e2d052e3bb9167088611a4457877722ce166c21f8b5502963e041a281bf81de24a20a5c63d08d222bc0a6877722ce11942cd843f16aa164468a85cd0b3a0224364864b048e0e9c69a8c0700f61fcc5e38c1700ee0bd43de827916ea00a44e2814b0d0a2cc20a5d199029628cc7ab414b847216dc12b40898c7a075423488af0eee459c5aa86232102053468a846f112a06fc6c38d11088e159c0a58137223e2b9c10a820d055a02241a38a65204e229c8a18f6f028907563bb861d22cd06fe3bb91670c7a06c630e819b88d222bc0a687770c461bb468a414b837e2c1a065c5bd09b5012e0a5819b085a492424984410dce10f421f8075036200e40ea85bd00f608845eb87c32206012c73380cb1c85012e03a843f0296066c21e86e708824924249842d036200e40ea85bd009601ec1108bd70f86440c3e3879503ca412430c80d9245d07962de817f221207f47dd41d59cde412c829905701f20752025c14b033610f437384412492124c216804b1cd6399c7218e691cca147426f8ac910aa032e8828e6c8097052c0cd843d0dce11049248493085a06c42de807500963ee456690471492136a025c14b033610f437384412492124c21681b100ea079417682db006616f407c804b03fe032c7fc9031040e000c61780d91f3e305c17d42078f2a1f1c11441ff9f76412426d823920a9012e03a82db006617240b382b302e2045c7dd904920863fec2f884df020619d42e7800d0fca0e9c299804b131e2224880899083cb01d401985bd0f3a07fc3e387c31316440c0b89049220a41520d8c1b11e95052e340842d088210fc0cd8075029639bc8258033087a415c0b8925b0f2a1f1c4328f50829710f40cd85b9088201d40f28e431f763edc0198171029507960f28e6b209200cc2f88f4d05e61d8c0fec65120a907960f28e6703fa1e543e388651e9107f60b88033097202940078f4905e60ea20f2c7090b72439c42d885d0f2a1f244328e2f02e200cc92d414b8e12052a0f1c03303ab05c406541b180ea03e47a68e2f140e3d2401980ca833710fc82e8075087a41644468f531f82066c11c905a833710b482684410bc639c203ac1b100ea10f47644075836201d42218ed280eb06c403a84451c3101d6307807516ce066c6c740759d4e3b442098d8f00ea101476541b19d9e3a3c7538ed1047206c47478ea71da208e40ea8e191d9e10fc769817f085a3b320eaced10882103c76441b185263b220cdc22103363b2401b8ed31da23a3c22b84050f863b2c881824d17923a9c8828ecc83373b4c216843d1d9a3b3c03d822110f106160f1819a827304c401540ef951603bc0258c4681df01ec4c38351027201ec077862b134a119c8c8814281eb464448340ef827201ec4c383ad030a1f2c3a380ef088203d20c2c441027203bc03d8987129a061433580f5827201ec4c3862b08d228044a688d3075a0a0448390d3225e07f463c80f4830b04e403d89870c560eb41b88691060e0d1a09ccc47027208ac3b288f102322534330861b0c4215740ea908104a2084c1a34139827223dc3b281850eee23c408c894d0cc206c435d82b10fce) (ReplayFast.packedGroup 6 0x6fa0d3c1ed140504e65df90d32386413c87840ad826a311c05685c50dc502b690681b7144222bc3bc83b1015a17fc2fd861d09e60ebc76e40bb817604e2056c7790159064639f83c8831b19e40c68fd282b3074459841418b460af413740e583223eb421f8fd508863fac07284a91f8e3cc416a866881cb1c8c0ac91ef0cde19cc07285c502822d420acc0e509fe10fc07280530db21b6c2798469115e17140ac85ad0cd6069c391870304f6149c1d283a10c8a121c1e181cd118d069e2e280e502b219ac21f8fd508863fac25480531ca20d4c1b38f9d08623f8c2fb8f3083231714072867508d2110c21f86250b9e09ec5ba83ab00d2069a072c43f0c0e171407286d90db63f543a6884b112e046c2018fdc81cb181c0fc8897032219d4072811b000e07d423541919f8e3eb421f8fd508863fac79882d509523fda05acc17016906263288baa8303090c1bd86c282a33fd40c080d91ef6054474490a90a421f1c3ca840f211a10b4543909e830342a42078409211a48bc84a4151a15203b4556805b08124252080c5bd2195035e0aa8448815b42043724045a1de091411c8db0802306440088151031206042bd8249051e225c02280ad1d8e139c06b8101069646fc2f684170fa904060c4818102a215ec44b80ad008a3b1c00883430201035e0c4818102a202b40c8801104920a3c029834b141e119406b4191815a0544008818f03120f343a08345030215ec44b80451d8e48d44dd84f682a30a3c0c08189008a25541278010820348d4677408d83b6099a008c18f03220604911808d00220a52046c011015a06240c08897008a04041a6846b1f1e02340e7410199f6004603d80110882241a008c0ad112e06040c480450c7200448dc879f09ce48d4080845f1ae6100423f815124320d1c3bc86dd00c21d8214ac189031e46741a8428f831e06440c0922285032b6c190899c82bf009c1058f908137026c85d4025804a057a03bc09d00ed07ae38d81ea84e70094621424194d209ca0b2c1651da9005600a8426821b0ccc12040f78d3a03da017c02f083100f601e810c804b032463e4017804a005a13cc07b154d07862fa8da883b30a642ab41d1819222ca0e0c1f30f1506c6069889e833718c40ec83c10eda200c20487f8825f04bc36e416d874201841cf414d896201d2095c2e705c205b2044cc5f036224dc79a40198bda241a009c01301de01040248253049e0064064852f098e2ffc4834019808209e400c80ef04a62f445bf40198082004c0958279129a012400c834f029a060a009c01303c209e407780410112283c60a40898112004c0f0827901de01045078cc08113010400981e1050209e45e885111885004e14080ef0262078413c80410026093c0cd80890381066e4a688fd03a227242cd819a83c30a040778041008a269c064852f0262078403087610eb21a9a140c0ef0082094a13cc04101de094c13ac1d701dd099e47f8b6b1655098e26f847c84bf1dc4715838084b7162c6034257968618fc3218d8684ab04c40f084e684a3091c1d38054848327dc71980331d2508c60698a20845f08bc6234139953204e2117c0ef045e195438280918a2a08c447d846901221cba118c0d9054a052c64a422f929a1c140948391022e08bc1188241074e022c22491e50a2a0a94915843f069d09060778345046b1de419b86e484633234117c0ef0e0a11a4048921708a9087608b812883b703bc0e081d7868a311a0e0c0c90307057c28a86c682bf2c9c4a540c9812203bc4a68c5b041a457c53480c902be14bc0698a0f0e8e2afa0afc1db019302444a68c5b0d12070462389f11971024662380ef129a316c106915f14d2060c4a789491972057c048825f04c624fc6c380c90d121b8a064c0c90bf225348af825503ae04a20afc183129e32e411e894901de485c4a0815f129a316c10580c914d2351435685e10252312c0e1418399a203bc4a68c5b041a457c5348183043a1e2c297421d8306076e12980ee8307253462d868901de334490b820d0416457c06485a914d203c40c180f3043a01d428a81da843b1454090418384c6060a0edc0ef242e048408a804b036b049c52d40f3870615fc35680f282bf253407785a9127a145452e40d3988e485c061c34101c62a2a05dc67b14f902be16d8d8a80ef045429d817101a5015610e80550992133c220819f011610fc05d872b044204a40ad88a306da16f45eb87c32206022c882842d1ce605c48364055887e01dc057922f043a13140af84eb00aa2d445a1922b08d502be10e80770996131402a804300f601c4057823d0ff606d40e283b280ef030c0768077087a1caa03bc0430186087421f80ed00f601c4078835b01b2022c5e185cb085a10f403b8a33090208f2061c1db00aa10fc10e8043112e11ac2e58441087a030c05d922b1dea09243958b7f16a20f7c09b422d917601f203bd07500ee41ca0edc43f043a311c3719147099e130c264869d0116012c220819f085a14c40ed80d902921c1c83a90731f8a01de73a807720d9076e02a8c47087e076c23540778b62194417e4055845a010c216846700aa01da116c21d112e08b4220863f08ba1d0c3a8822f24a6131468a8a80845f10f4061422d87ca0872115c5bd07dd08a6021922f21fa1412112c0ef1f8d088e62a8f3a843b0874045843d0882)) (q (ReplayFast.packedGroup 6 0x160200ac593024e000c21e81f3000e01ec03880730dc62d4447581cb151a2d445ad844d0b36391410f400382a601ec0388073044203b407480f101b2005421780210006009c7e780870165009e07880e901da01ec0398071002a10bc0a980c91972311c65692170121000e04b802101e203a4076807b00e601c40038015085e054c3268ddb019200dc0f9846901b20f8c40887970142000c0408167004e1824085874f0a7215b40d88a7a812f01ec1108119092603a403d8073000e095445a40219bb6054c03d822101da11a45d5802115760382010ce351c6e1944716401588ce054c0f98451002a026425e852b04d900562338451013212f4013810b1601001e6238007002a1d8403d92170042031411080ed01b2119c4cd8cd30c6a028c5f28167048e0e9c60340158d2e1a7c00a81f300f6485c0108007018a01c403980ed012e2b5c6c384671156266c86680b70d5a099405540b780f601cc00a81f3016e025c34f869715ae01c4076802111564334233899b228e485c00380c501d203c408480ab048607841bb40ab87463d1204bc13b0156119c00a81f300f6485c00380c500e203a407887bd012e429c0908145014603cc16980be815700540f98021000e031403d80ed1a8a1ab404c81590bba02ac9234159816e164a09dc0b7000e03140da40b7802a01ec3448343085603a407890a700f6485c010800701da20ac455819903c22cc40c58078802b225c03d9217000e031407480b70ec2119c4cd8a63002a1a24144818a802b001c05b876108ce266c0ac89d300f601cc07480f109ce03140768c5521c2057409d89190d5a4ad400a849a82bb001c03d876100e2087c2c94015885e00547da8c3282b302dc45c40e19c8e39f43288e7e816f01ec11e8d450d5a485c040869f0d2e09042498021000e031411080ed01b2062c08c80b39fae3c9c0708e46815712fc22840978686084411140218156171400380970d561ad4338807b00e601c4221843100361d6c3b086f908ce0ff40a980b30042485c06280e901e202dc0c0815c812f119c0558007086201ec00d875b02a601c403980ed01d203c434b809700f6054c07480f1000e10c400d875b088602cc2a4815882bb0e8c1bf8eeb205a04840b989d90a82153414040ab800e1714218807b00361d6c0a980c501d203c435384430166152469f4097821602ac60688e3012e266a0acc0c509a50086218807b00361d6c0a9807301da1aec351830f0cea0082003c00700971a7465c400780961a2400381b11baa0d2a025ccfb092606c4093875300f606c407480f100c21524110804b00ea056446d40c5887a494c076815d01a60314128415d82ba09ac03d85c908ce1b9c3ad826f089a289c788426f887a01ec03980710eb603b407892531e2a09449068b5082bb10f403d807300e2168407680f124a60572135c07b00e6119c21e925300e203b407883bd07fa057678a8331242e094204bc4670f7a17640de80970dce13b204bc5d908ce1ef40de85a100f603b4141805b00e60574135859b012e1774228801b0b2509ae2b684bf09d909a66508f5084bf0b9c1678ec280531dc4014421b81de0d1404641e38022347a0b9c1731396244c19089c682e705cc48b8319122905ce196831b13a104be7458abb1d5503ee07d8e9281eb364c16d8dd081cb045c03a40d7887a10b46f08ddf088210fc6bc8de5130e08840bf8da4810b03e40f1405d80ba035a014cb9f0dc231bc12f8a18803f0d142cf401b803e06dc00d843f0492119407a401b84d2006c00f808508ca197432f86230c3a11a445780290ed21afc62783fb160500a6135801f08d211940428623036e1fa432f821b04d24344030861d0cba22bc1a586c921020e0429e8b030df617341fd812f117a05cc0148091087e0392048c09104e509a600d80ad02d9006e223801f010a110c10d8061087e1194234801b0c4606dc8cf819f23ca093c8c8851f02ae320410883728037007c10d86230c3a09ac0308469115e06dc8d4918104d2119400d865f0cba10fc22190d121fa1fa48c883091de633d4863826f11da3f3413992a1045e0efa137c9630fd109ae00f825b8296311a042c1b7010a093c032843f120d02160db824900b6096c00f86230c3a11a445780ad06961ddc8408d1509fe021212dc01f036e092430e821b0c4610fc02d8469115e018419f86bf1766021415e816d04b503960db801f0c9608840728f630bd221443e48457081e3c9a10dc01f0c4a02b4135821b087e091c1d3801f0cba11a432f8c1716620bd453f8db284d7007c0db824f087e091c1d38c26843706dc0fcc343188d07468bb9183073d007e21f801f188d02ce059807100e60c54074821b03ca106c60640e3869a038c1a341cf920621da0d2c9a5194506662b3819920be345a08cc40f1c61007e0e6801f023209244834119803e02a40e68343088e110c05681d1120e069430f8a63129a046436941a58fee069431481cf124e439412d41cf874e25741d08969182e041459c401f839a0d0c05481cf088e110c05681d11422007c2cd85a30bfa187c0fc83fd08ce117c4928929182e47944ae84a683f3016c127401f815218a46df86d30b42007c502854283a307cc3008153013e1fa4188826a839f07c42ee8b49193218042be41cd80f606fa056c0ad188e0d140dbc07b087e) (ReplayFast.packedGroup 6 0x2d20afc89702bd05de00086c682e700041334163912e095a0aec00104510566000892482a700040fa4149912e0722023c001008d046e44b811a828b0004377413f8002233209ec0010cf904ee44b828c8257225c3964127800209e2091c001053904860008c168233225c63d410b80022ada03fc00100fd042644b911680d300040344101912e0f7207ec00114dd03ce44b8b1681e3000487e40ed8002213a074c00102ed038600091ca81bb225c7c540db800211aa06cc00111b9034e44b85ac8193324c12f8268818f000433340c59fd63f547988ff11f3a39440d08b0e817f025c91540bd8dc6069a05bc001245d02ae00091e4805b03046f3802d087e37ca016cdc1000619442d880c11bce02ac6bd843d085a37bc6f585f12212215442d88130f2a00246f688e5011635bc016925a815702ac2208de68157369c0018dc10472111c6f98b0f0f86440c21991051bd501f6222809702c602dc234807d0762014c06e80530ee6119443580b708d222bc04b80ab017a074c1aa834d244a19cc1fc8ace816f025c7b28465129a1104531919121e6093a059c097244901de05182528077025c5094005882a000e01d8003206a006c83b8f5900ee41cc05990631f8e03bc217822120de40843e4800480ef02cc83180c11eb201dc045853b0166418c001903501fa07b405b8abb247a33aa03bc077007502ce7e3842d20de00ec02a8df1000640d400d9077014e3d6201dc0b31ced00162dd881b10ba01ba001c03b1cee001406290630006022c7ac82e70c2219a48398493085e11d4837403b800a000c04580c520c600ec2229073096e02fc4384005818a418c001808b0962052483b84430862111c839906f1cee001400180c520c604ac7ac40c5818a110421e907300aa0c5c73b842d20de3d6411d817e818b10fc83b4003844a000c47a40c187c234d2059c4410166418a001c31700f6000c0f340bf90221f247ac81951f8d000e0018fc6816f0f84516801b01fa41dc7ac8f89040e20443e482591f8d02ce7e38f59088e41dc2dd844520e602cc3e3880f095205ea059c02f161e1f5c6f840ab812e2f3a051c097244a1a3c0518469045a025c46280c71de9028e234807d049a2854234822d0ea6296a050c5c902dd025e00d8469115e18745aa8c46812b1c542914091842a06e403a82ed05ae3cda040c729084a1cc2039c5c1020101c6222917680df00041ec4051840637e42598d92809f080c64d40458606429a000c0030001005e0f08a56800711a400b800280431cbc28a8024802f08c46234007867e3562000c007000224a2003ccb90002001c0f8824f1121001e003843d0002110400b8d81082a3a0a00bc051000e01bc02780d3087a11042168001002e130c34e802122ee0dfc1d18e77082a35ea010c44100020694022401780e20144003806f009e005c220843f08ce000429785cb1a9e008426e81d9046646440bc407180a2001c037804f002e10f4220842d087e000492984c50a5e353c06080210a62263438382330a2a278a028c00101b500861df89e90e12250a003c00101b601bc02780d3087a11042168001000e494c36d869d00a2008448d804502ea05c48bb832880a301bc00386970986013c36d80d30d020f9418b843d088210b4233800108d201c4010897912361d9c1c78beb03861ff442f8e3f0e261ba43358531027e2be44cc8b1f00a22ac2038c06f000e1a7402786db088200041df8021934a3712003c06f000e013c000852f087a0304038846d0042073c4f4402180e601bc02780d3062e10f435c831f0042020428a890f038624b2040c9b10246287a039c06f087e353c2388021887a0082038c06f009e0004297843d088200044d281cf194627a2003c06f087a1104216843f08ce00044d389a500e2464400388ed018214dc0224071800211044d2804f0a5e01bc21f8d4f03da27a426e86b903b213b2037c04f00de034c7c6406f81a6000426185ee80a30a6c0cd404f8002094c0008986809b46443ea404592360efc383854d0a8e140c5894017887e013c00b84151eed005e0278415002e0114220842d087e03648548e87009a426a027c017008a1104216843f000203647078d851b623814026c5c1155d005e21f8001002d0116220843f0002013c000843f002e11049298001215a10b421f8467008a494c21e8441087e000406c804c809f3a1c20a8d84809b382c6d8889b226d01164688045010e105484d404581b2051c022878d0f220282022c06f009e014420a8f9523224242013c39903a9008600081ce802f01149084015803a04f43fd4007943206a2000c001000e01ec03980e901e200540b38c47242e1b8c5a1801b21c20ecc65c8b3103c2062c10b4015988e0004003807b00e203b4078921701821b8c1a18467047a04a419b8cb91a1e005c4ed856712ba33a2000c0f100f629d40008469000703242474001800610f4216807b00e607cc0388021174a0054069800708ce054c07680e901e2009c26a80f3000202547c69247068613ba013d0dd19f644440609247141225e41ab83bf009a0e3405f402180f6001c001842d087a07cc038807301d203c4085802121ba33ec2ca80c10c6d0086076807b02a6000c21e801501e207cc074810b0d5a0004069807100e613140f2872b03c2034c5b040158006001c00a88eb098a))) (q (q (ReplayFast.packedGroup 6 0x6403bc00901de076c0bc865502e500a60308a528033085c01f852d00321c2c02b8567020a04cc4af804913c9009e0048076802f00240448087000215940308027002e1dc41a081810102196a013c089010e00a42b2800114321ee4046807d0cb6057426a888f02221bdc12780268113021c014833b012a03ba043c029098a0f9c2b28001143201841c98109047900a62b284d1011a331c083911b005101de0c081788053000465685650f7201dc0308097005202643e6819d0eea021c044409980c2026c0cd80988137002422d80da8133003404440978002159450c87b500fa006c656808d00e2116c05a8fcc811b00045e1407d8012023203bc55b00ee00043984077800201dc03e40878012009409489bd0336039203ec6f50ab6488429a816d03661dd4895801b194901de24080f716a101d67f98075081e3f6203ac33b003600fc79a802b088210f472a8fef02e201dc1a4807480ef110472a843d1fde05c400d803f1e6a1f5c03ac0cb085a3f92036c06d0bbd01c600480da80db00241fa80da80c72aec249814480af026c78f805385aa020a026c0ff08721efa01fc03f1fe210546e6403f9fe200fc05b88ce807f3fc42078fd68013002403d80091516119400480ef009a07b201cc9b7005900de0a6800a80333ccc792870b1e690026004805300322d4400480b3007e03c413b80f28033002422080c68013096c0048097006e006401c8dcd030e049201cc0630012015c00c80370442192c01c806d081a3f6c4978f2880db371c4978da080c7006401b80091aea10340c38e4880af10b400c80371251006600c80dd0305006601b8019017200242048415006e088404b864b08ca10b41279191136a37ec4978dfe8073061c01bc037027e015c05b8142806f311c0048221012e192c3648777017e01b431d839d114a018c11580ea806b10cc038400f9c7a0b6c709400980ee00dc220807d012e192c11080750132003c49790a5010e00d401b80390b0a01cc9298f0902e2496c0fb878f05da204c001800902062d14851403980fa025c325822100ea0264007892f214a2abc26d817502e2000c78480b50071003e03a8099006a01f401b8221012e192c2168fe32132426c3ef9021055e42743df87c70f86163492988230f2a440c77c861502e2228438280a51c062d140079249016e425c2498263211d01f621e8037806e111403e8097214a3ddc0518221052501f60518097006e18d4110807d000603f442e87c9161e01d603a8f3081fb192c8848a77088a10cc84c407d814600dc03e822101da040455d8493088a03f444c4101806e03b40518e97108a04042228f728203192c25b878508663daa051c0371ec2025c31a8221014621743e48bd71dda035e00880c587260382051c097211218d43259109086641fa01bc097006e01d404c864b04423fc47f185f1055e3cc204cc0751ca100de23280a3085e088404b864b00ea39447ea8feb006e031c12480c51e6212f404c882b15761f7c136886b026e3fcc91e870d1385031e03a89288147025c7f88075929a02fc6234039915a382a005c10101ae3ecc81f8001208219447a382390d62031c03a803917ae1efc3e387c30f021e548818c37220a25fc2c4903b0d9210cc2178e63207a05c4052800b014628dc1268bc92072036c22983f109ba2d42080c18b01ad01ae38482f300d5035e0cc80d71bb901ae25c806a81fb1a9c3bb814b017e119403680fd0bda1f5207ed24921e6298a07dc04b05bd037604b88c480b7016c15b406d812e01b206ac1511c1d02b636c81aa8157067c44340338066047a054c0fb2179027e33588c909a6328c14889e9012b062c129406b8b7a457408e917c80cb036c220842d0e1a118a02fc1bd019e037202dc01b034625aa02cc4d1038e1352000c0590036000402f805b01de09343719191012e171404f80ad2226008202dc00112e6016c055844300be025c02c80650b8a3464303843f031a25cc00083af07021d7c47980ad01b6027c88987f70202006c3078447039a1cac110824d11b608040e88bab1bea11dc0ca827d14820cb449c406580361b8c02fc065012e0164479800108be017a032c00100b2025c0db80ad0efa006c1268097169202a47fe80d4800301ac04b80db0002068202cc01b0236094c04b80650036046c126861f0c4e025402c811901b5016602c894d103a04ec3ba80fd0a2605da08cc94d012e006c000817b103e0082032c06500d710fc5314065812e036c00d811b049a01ac30f8627012a470c08c845d0e8a01940cb836480cb187c313801b023609348e1811900d6025c06d845d0e8a177466a8447087e094c032801b034602ac3d485c700c2238448589cc80d7189c04b801b0e46077c0f5867501b6191c0a9899500d5025608d801b0ee20934313861f02920254095411b812e006c06d81a3027200a404b86950e2a046c0a9413981de187c313801b140607b421f81390509035600d824d01aa498a0d0c0ad0041035600d824d03de470a000c64701aa0002069c6710dfe034a0cdc0131a6d06662078de281f700b4122800281b304846ac403d820a078a01dcb3701b100c6018803d01f50006000803a832b000429f418b800208b2089c8970225060e0008b7e8303000410d408d800202320bdc001142505e600081828053225c01440b58002) (ReplayFast.packedGroup 6 0x7c0778b310012013600190d505da2752025c003044e2a2a023c0031b6e2a2a01ac7a701f6339200fc00f0006093c5be8906802f000c0fe80c104c1002600f8009002e47841af8070803f002400b801f008200d4022c0e315150106867859d23c2087c3d5805c806b000c127401f8012005c86790c90006094c2ce82190179005e00b80150086005e0048003002e018400f8bbb152a0824125830302aa18bc068814f0515007e0018009002e063c12e819300c2059c1108b3100020104032833f0c9a07ec3e28853008e0084317912d1bea2aec302801f1f3606b4723401780120104598833f002e0e9a004c009000606fa00ac30100d90026004800f0cea000c127888b022218cc180847306be01140b781692226024c00a8034808b000c1278633003a0c0408886750db619ac42082f70c1a241a021c003130d01060018252806b0f0c02283c502060cc433a87e50006093c19f888b0af21fc2007c003076100260048b3100060cbc2ed82f301ce2aec0288413009d00265988009082a0232004c0031b260bcc6fc4003801200d40018065001e1f5c929806300e900d600780091662024401380788007003c0048b31216a015c00d80190006021c0a882dd200d003e01a800f247a4324878823c806b2cc4004803500aa0bb40078001040a110401bc72b02b6021c0554035806a009c0048b310f6e00dc1768eb4806f002459887b705da219a01ac009166200d401b400f80020024598800f00320152007c043008246e4249800100122cc43eb8019157641940078fc280870024598803b83fa026400d8a0d042e003e0438002801b3d3c7f94009816a0022005c1ff00962d12004c00b0882002c01d800d00d6010c0008b310fae462437382050926017c039842d00123894784895302fe3be2004cb310fae013432880090492003c290822b125e1efc75f8ef710464932007c5b703d2385c0078e211c46387c2e883d70cda1abc2f89226809b389c76189711df63c04026852080e7002c006803b00d6017c021918909260814373800116621f5c16d842d00e616f45eb80771cb640744a98085202d01de3e191030f8e25fc8828e59202a146401940739cba407c4b880852031017e10280010fae00fc02f8e151d6605fc2168eae80bf010c8c48493040a1b9c59882db00be3ea47d58085085a3e9a035c0a10fe60362006c0011662003443e865b010e4012033c2f3115100360058067089610dc05b800d0b1e135468340678016019c013803a80cf000459887d7007e00a470a842d087a01ac0bf8eb28077062c005c03b001602d401381ba8077002c05a80011662032401d808700e500ee5988b29059e0b9c752400b82421f5c54580771ab207e409e87d71516048403b8d5905f6471c21a836306a6040c05a800116620434033807d0d4e124c55d803b001501f63bc8c550d95019e3eb8a8b238e0e9c010804702ce019c7cc87d31c85019e59882e71d421f4c70a400b9662019c00582e71d5501de05a81210fae2a2c03b807d16620f1419f8a7f129a0cba03ec0b500ee01fc09084890d1203c41a5807d06060d7c4f382c90b3a05048ec899b09e2135c27b407f816a01dc34481210fae2a2c3f9834505860d7c03ecb3100fa0cba03bcb31016200da03acb3100ce002c17082cf200500de3eb8067001600dc55d403585c200d2039c2cd0cfd01ae7578fe100d63f92036c1ed1515016e0038a7080b301cc0fd403b810201b4117803a800b00140164047804200fa01ac2e70115007e343868303b9004606b80c501da4522003c00700b6004400380c2802304d4003c01104a6011c0034011800e0e5c598810b07320df4110809d003603b41a2833f010204a404a849300221a046ac8275007e435c3278445088200d40978df5022e05ac4a786eb128d00461cb8399012a03b41e28b31002209d432d40119662042c87f8a7f129a0164225832e800f01d400f807f166200440c2800700ee46c410b407fa29201d604b807501c201fc047819106f101d604b8099012e0f24678873f00e902661758b30812f042c19f8b311a3e009c10b8d5900f101d60858075004e0cfc6ac8b311a3e01e203ac075019a03a41294075800e0f1c0d983791e221402003c061000e016e0778074800f0e6402d877502161ec400383c8812b1a9c05d4045838a0112046c7d91dd9017e02f8e4c802f01840328017026101c688980708013002451b4089801205e2043c009031102060048baa804b0024012407d8012056203ac009024d01b6004812280430024010406580da019408581e280cb01b4032813080db32e4008806580360024263823d01b60cdc274845b1155017e72880f9087a393c250806500be02dc0be40658b92045421f803f07d21cac7168fa5042616f472082db156643b202fc42d088210fc01f805f089e10546e48d751b4205fc6e3405f8882494c395807107ce10b426180650786311c36c920d0e222ef40f689e909da0cf40e0805e80cb110421f92530e56130c7c681e1001201c422084c324a61cac7c681630db20f9c2e4870d119205b40ab80ad00ca027c87080cf17fe034c1b1806d022500a6179807480330064014821702520e44098801714a500a60138a970026059200cc00900c200a400c80ef129a01f48a490b902ca00842c58105002603340af407d8052)) (q (ReplayFast.packedGroup 5 0x1e00086d0800b0014598800100060024032841500710016002801b000e002c0328011077616dc59882210002000c12e802108ae241c3e1874b0fb609c415482a70ca21af406f8e00801708840018007006200141dd85b700362cc4000800b120e1d2c13882a90ca2338c20880128017000c3ff4007800a000c77382210016004408788e500ca006c59880270002000c1f5910d003e2c6422b8b5105ba1efc26e8fe91046001a005c00500063b9c598801712c21104002800b00063b9c5988221215a115c3df87c71046009c000800316a2137400a80191b79005616d8eb11d66001e24a9244800b00545988003003a01940038004803b0054004cb31082a002200ac0031662000400e801500ca10542078ae88043000c4944015803a2cc420a840f00290076220801d00ca000c00d8b3100420b7420a8dcf010e0352010cb310036007403284150002020c001910d02c20aac6eb401f88b21f144298001010600fc7cb8fa9176a12640ee8022803b11040b682211662005c2e48003049e42b422b87bf0f86204c881801d041a034c00f82db004225343358a0e8043006c2db803f1c2a10b40378eae803f020400d80010006105400986511b79007659880030042007416d84151b1500760008003082a36f200cce411d4a3eac0a384ad0065005e2db801b0002000c03390050b06196c015827f005d0056000800301e9004e000800317bd003e000800317a900260008003005a0bb416a8d8c800f00041778052800300040018987002a000600780090006094c1278eb9166200040098007007a00ea003c3c50786001c1434001803a0002009c00f0012000c1298b311d72004c0138217087a012408291e100b604b2009c00f0012000c1298b3100363ae41278221078a0f0c143835306be0e5c0e390ad00b21efc3e78012801f003c00b8042802b00540224017802a0d1a007c00908822cc400780090006094c00d80170b92083c01a84c90e5600dc0cf821d0049005e00182530036003c59880190009003e004800304a6093c00b801d0882003a00ec88b060219d42e48103014218cc35586db0cd6007432082f6802f00240018253049e0c040248105035e46e402088c10125003e00182531662093c180801b044242b402c87bf0f9e05b400783530027009c01f80291d422ad470a4001800217241a2833f006a173c61a84c90d81003e1af88ee8013003c009806516620024013804c80272cc40048003002602a4177834880272a2c007801b1662007c004800319be093c105801723c2033400c8b4700261eda00bc0171661007e598801f001e0024027810500ca0ad40258046809f) (ReplayFast.packedGroup 3 0xc00081d7188e08d4000400381de01ec034800280030224003840f082a000400280b70005000600085d6800f0004798400580023c9a001cda100030014021800501de002c03280011662001c001910d047e0022005c0071662002c11b8239001d002e000800300162dcc11f80ae800f2a2c002c00304a6001c598800d00ca00140018001154a1044000900b05ba422a006c00716620014000800f082236ea005c00121ad001e5988005000e0194013800980020032003c4411662006c002800b0002435c0048006801700045ed4009801e0004053842d197d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26554 : (runProg 6 (evenMask 217) (s26554,get4 s26554 0) p26554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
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
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h104 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7577,(R u1 Z3 1)⟩,⟨Z917,(R (R Z5205 u22 22) u86 86),Z917,Z917⟩,⟨Z1817,(R Z6192 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6855,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3877,Z7755,Z194⟩,⟨Z1167,(R (R Z5403 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2110,(R Z6372 u88 88),Z2110,Z2110⟩,⟨Z2965,(R Z7006 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4798 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5836,Z1369,Z1369⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6560 u116 116),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3166 127),Z7161,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R Z5029 u76 76),Z702,Z702⟩,⟨Z1503,Z6052,Z1503,Z1503⟩,⟨(R Z2478 u40 40),Z6727,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3318,(R (R Z7317 u88 88) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R Z7627 u116 116),(R u65 Z28 65)⟩,⟨Z970,Z5265,Z970,Z970⟩,⟨(R u102 Z1899 102),(R (R Z6224 u82 82) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2790,Z6895,Z2790,Z2790⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4114 u76 76),Z7839,(R (R Z270 u22 22) u38 38)⟩,⟨Z1200,(R Z5424 u90 90),Z1200,Z1200⟩,⟨Z2143,Z6414,Z2143,Z2143⟩,⟨Z3008,(R Z7068 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z482,(R Z4920 u76 76),Z482,Z482⟩,⟨Z1400,(R Z5864 u112 112),Z1400,Z1400⟩,⟨Z2302,Z6594,Z2302,Z2302⟩,⟨Z3220,(R (R Z7202 u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z723,(R (R Z5052 u76 76) u112 112),Z723,Z723⟩,⟨(R (R Z1548 u86 86) u90 90),Z6094,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7489 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7650,(R u65 Z63 65)⟩,⟨Z987,(R (R Z5316 u22 22) u86 86),Z987,Z987⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6262,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6946 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4542,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1280,(R (R Z5528 u90 90) u112 112),Z1280,Z1280⟩,⟨Z2169,(R Z6482 u116 116),Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R Z7104 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,Z5968,Z1427,Z1427⟩,⟨Z2352,Z6658,Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R Z7225 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5085 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1631,Z6122,Z1631,Z1631⟩,⟨(R u49 Z2550 49),(R Z6795 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R Z7511 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,Z7693,(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5352 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u104 Z2013 104),Z6314,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6971,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z377 u40 40),Z4769,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1299,(R Z5689 u112 112),Z1299,Z1299⟩,⟨(R u44 Z2192 44),Z6530,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3120 u108 108),(R Z7125 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4972 u76 76) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,(R Z6020 u116 116),Z1479,Z1479⟩,⟨(R u102 Z2383 102),(R Z6703 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z5174 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,(R Z6158 u116 116),Z1712,Z1712⟩,⟨(R u36 Z2663 36),Z6825,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3557,(R Z7542 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7587,(R u1 Z7 1)⟩,⟨Z948,Z5219,Z948,Z948⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6198 u82 82),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2744 113),Z6879,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R Z7766 u116 116),(R u1 Z211 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5408 u22 22) u86 86) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2130,(R Z6394 u88 88),Z2130,Z2130⟩,⟨Z2981,Z7036,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),(R Z4815 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R Z5843 u112 112),Z1376,Z1376⟩,⟨(R u44 Z2254 44),Z6566,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3194,(R Z7170 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z708,(R (R Z5038 u76 76) u112 112),Z708,Z708⟩,⟨Z1510,Z6062,Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R Z6731 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z7350 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3706,(R Z7631 u116 116),Z35⟩,⟨Z974,(R Z5294 u112 112),Z974,Z974⟩,⟨Z1911,(R Z6230 u82 82),Z1911,Z1911⟩,⟨(R Z2801 u86 86),Z6900,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z275,(R (R Z4190 u22 22) u86 86),(R Z7852 u116 116),Z275⟩,⟨(R Z1204 u22 22),(R Z5484 u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2147 44),Z6436,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3015 u90 90),(R Z7084 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z492,(R Z4924 u76 76),Z492,Z492⟩,⟨Z1404,Z5910,Z1404,Z1404⟩,⟨Z2331,Z6607,Z2331,Z2331⟩,⟨Z3224,(R (R Z7206 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5057 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1553,Z6100,Z1553,Z1553⟩,⟨(R u113 Z2537 113),(R Z6754 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7495 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,Z7663,(R u65 Z70 65)⟩,⟨Z1004,(R (R Z5325 u22 22) u86 86),Z1004,Z1004⟩,⟨(R u102 Z1967 102),(R Z6282 u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2855,(R Z6950 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z4653,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R Z5541 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2179,Z6495,Z2179,Z2179⟩,⟨Z3071,Z7108,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1442 u90 90),Z5990,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2360,(R Z6664 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R Z7230 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5103 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1654 u88 88),Z6130,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6802 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z7520 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3842,Z7701,(R u36 Z159 36)⟩,⟨(R Z1071 u86 86),(R (R Z5366 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6350 u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2927 49),Z6976,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4778,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1303,Z5741,Z1303,Z1303⟩,⟨(R Z2236 u108 108),Z6536,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z7131,Z3124,Z3124⟩⟩,⟨⟨Z683,(R (R Z4976 u76 76) u90 90),Z683,Z683⟩,⟨Z1483,Z6027,Z1483,Z1483⟩,⟨Z2393,(R Z6708 u116 116),Z2393,Z2393⟩,⟨(R u63 Z3270 63),(R Z7264 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5186,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1762 u100 100),Z6164,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2669,Z6830,Z2669,Z2669⟩,⟨Z3574,(R Z7556 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7602 u116 116),(R u1 Z18 1)⟩,⟨Z952,(R (R Z5231 u90 90) u112 112),Z952,Z952⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6203 u82 82),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2775 u22 22),(R Z6884 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4054 u76 76),(R Z7794 u116 116),(R u65 Z226 65)⟩,⟨Z1181,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1181,Z1181⟩,⟨Z2135,(R Z6399 u88 88),Z2135,Z2135⟩,⟨Z2990,(R Z7042 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R Z5849 u112 112),Z1390,Z1390⟩,⟨(R u44 Z2258 44),Z6572,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3199,(R Z7176 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z715,(R (R Z5043 u76 76) u112 112),Z715,Z715⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6737,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z7385 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,Z7635,(R u1 Z39 1)⟩,⟨Z979,Z5302,Z979,Z979⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6238 u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6906 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4242,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1242,(R Z5499 u112 112),Z1242,Z1242⟩,⟨(R u44 Z2151 44),Z6445,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),(R Z7089 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4933 u76 76) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1408,Z5954,Z1408,Z1408⟩,⟨Z2342,(R Z6618 u116 116),Z2342,Z2342⟩,⟨Z3228,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z741 15),(R Z5069 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6106,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6762 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R Z7501 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7675 u116 116),(R u1 Z92 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5333 u22 22) u86 86) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 Z1975 102),Z6291,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2872,(R (R Z6956 u88 88) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z343 79),(R Z4680 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,(R (R Z5582 u90 90) u112 112),Z1291,Z1291⟩,⟨(R Z2183 u108 108),Z6504,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7115 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4959 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5996,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2369 u38 38),(R Z6690 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3257 127),(R Z7236 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z759 15),Z5116,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6808,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3521,(R Z7525 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z173,Z3854,(R Z7720 u116 116),Z173⟩,⟨Z1129,(R (R Z5372 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2089,(R Z6358 u88 88),Z2089,Z2089⟩,⟨(R u113 Z2943 113),Z6981,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4784 u22 22) u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1307,Z5818,Z1307,Z1307⟩,⟨Z2241,Z6546,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z7136,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R (R Z4987 u76 76) u112 112),Z689,Z689⟩,⟨Z1493,(R Z6035 u82 82),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6714 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7281 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R Z6171 u82 82),Z1791,Z1791⟩,⟨(R u49 Z2706 49),(R Z6836 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R (R Z7564 u88 88) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,Z7610,(R u65 Z22 65)⟩,⟨Z965,Z5245,Z965,Z965⟩,⟨(R Z1892 u38 38),(R Z6219 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6889,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4098 u76 76),(R Z7812 u116 116),(R u65 Z239 65)⟩,⟨Z1190,(R (R Z5417 u22 22) u86 86),Z1190,Z1190⟩,⟨(R u44 Z2139 44),Z6408,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2997,(R Z7051 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z472,(R Z4914 u76 76),Z472,Z472⟩,⟨Z1395,(R Z5858 u112 112),Z1395,Z1395⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6588,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3212,(R (R Z7185 u82 82) u116 116),Z3212,Z3212⟩⟩,⟨⟨Z719,(R (R Z5047 u76 76) u112 112),Z719,Z719⟩,⟨Z1530,Z6087,Z1530,Z1530⟩,⟨(R u113 Z2529 113),(R Z6745 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7399 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7643,(R u1 Z43 1)⟩,⟨Z983,(R Z5309 u112 112),Z983,Z983⟩,⟨(R u102 Z1959 102),Z6250,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2837 127),(R Z6916 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,(R (R (R Z4300 u22 22) u86 86) u112 112),Z300,Z300⟩,⟨Z1260,(R (R Z5517 u90 90) u112 112),Z1260,Z1260⟩,⟨Z2155,Z6454,Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z7096,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,Z5960,Z1412,Z1412⟩,⟨Z2347,Z6623,Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z7216 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5077 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6115 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6776 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,(R Z7506 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,Z7684,(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5339 u22 22) u86 86) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2002 u40 40),Z6306,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2884 u40 40),Z6963,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z353,Z4721,Z353,Z353⟩,⟨Z1295,(R Z5628 u112 112),Z1295,Z1295⟩,⟨Z2187,Z6520,Z2187,Z2187⟩,⟨Z3101,Z7119,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4966 u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1465,Z6015,Z1465,Z1465⟩,⟨(R u102 Z2379 102),Z6696,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3261 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z764 15),Z5143,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6148,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6817,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3546,(R Z7530 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3868,(R Z7731 u116 116),(R Z190 u100 100)⟩,⟨Z1141,(R (R (R Z5399 u22 22) u86 86) u112 112),Z1141,Z1141⟩,⟨Z2104,(R Z6364 u88 88),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6990,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4794 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z5828 u112 112),Z1343,Z1343⟩,⟨(R u44 Z2246 44),Z6555,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3162 127),(R Z7149 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z5006 u76 76),Z694,Z694⟩,⟨Z1497,Z6042,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6719,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z5200 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1812 u100 100),(R Z6182 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2724,Z6847,Z2724,Z2724⟩,⟨Z3613,Z7570,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7578,(R u1 Z4 1)⟩,⟨Z922,(R (R Z5206 u22 22) u86 86),Z922,Z922⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6194 u82 82),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2738 113),(R Z6860 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,Z7758,(R u1 Z195 1)⟩,⟨Z1168,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1168,Z1168⟩,⟨Z2112,(R Z6380 u88 88),Z2112,Z2112⟩,⟨Z2972,(R Z7031 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z437 65),(R Z4799 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,Z5838,Z1370,Z1370⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6562,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3175,(R Z7167 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z703,(R (R Z5032 u76 76) u112 112),Z703,Z703⟩,⟨Z1504,Z6054,Z1504,Z1504⟩,⟨(R u49 Z2509 49),(R Z6728 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7329 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,Z7628,(R u65 Z29 65)⟩,⟨Z971,Z5266,Z971,Z971⟩,⟨(R u102 Z1901 102),(R Z6226 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),Z6897,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4116 u76 76),(R Z7840 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1201,(R (R Z5427 u90 90) u112 112),Z1201,Z1201⟩,⟨Z2144,Z6418,Z2144,Z2144⟩,⟨Z3012,Z7071,Z3012,Z3012⟩⟩,⟨⟨Z483,(R (R (R Z4921 u22 22) u76 76) u86 86),Z483,Z483⟩,⟨Z1401,(R Z5865 u112 112),Z1401,Z1401⟩,⟨Z2318,Z6595,Z2318,Z2318⟩,⟨Z3221,(R (R Z7203 u82 82) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5053 u76 76) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1549 u90 90),Z6095,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6751 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7490 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7656,(R u65 Z65 65)⟩,⟨Z988,(R (R Z5320 u22 22) u86 86),Z988,Z988⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6264,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6947 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4634 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z5531 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,(R Z6484 u116 116),Z2170,Z2170⟩,⟨(R u127 Z3062 127),Z7105,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4945 u22 22) u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,(R Z5974 u88 88),Z1429,Z1429⟩,⟨Z2354,Z6659,Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R Z7226 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5087 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1644,Z6126,Z1644,Z1644⟩,⟨(R u49 Z2551 49),(R Z6796 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7512 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7694 u116 116),(R u65 Z129 65)⟩,⟨Z1065,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1065,Z1065⟩,⟨Z2029,Z6335,Z2029,Z2029⟩,⟨Z2912,Z6972,Z2912,Z2912⟩⟩,⟨⟨(R Z378 u40 40),(R Z4770 u90 90),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1300,(R Z5704 u112 112),Z1300,Z1300⟩,⟨(R u44 Z2193 44),Z6532,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7126,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4973 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,Z6022,Z1480,Z1480⟩,⟨Z2384,(R Z6704 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7255 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z787 79),Z5177,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),(R Z6160 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6826 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3563,(R (R Z7543 u88 88) u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7594 u116 116),(R u1 Z8 1)⟩,⟨Z949,(R Z5222 u90 90),Z949,Z949⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6199 u82 82),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2745 113),(R Z6881 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3884,(R Z7767 u116 116),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R (R Z5409 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2131,(R Z6395 u88 88),Z2131,Z2131⟩,⟨Z2984,(R (R Z7039 u82 82) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),Z4856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5846,Z1381,Z1381⟩,⟨(R u44 Z2255 44),Z6567,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3195,(R Z7171 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z709,(R Z5040 u76 76),Z709,Z709⟩,⟨Z1512,Z6063,Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R Z6734 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7359 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7632,(R u1 Z36 1)⟩,⟨Z975,Z5295,Z975,Z975⟩,⟨Z1923,(R Z6231 u82 82),Z1923,Z1923⟩,⟨Z2806,(R Z6901 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z277 102),Z4194,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1205 u22 22),(R Z5490 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2148 44),(R Z6438 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3016 u90 90),(R Z7085 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z503,(R Z4925 u76 76),Z503,Z503⟩,⟨Z1405,Z5915,Z1405,Z1405⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,⟨Z3225,(R (R Z7207 u82 82) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),Z5066,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6755 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7497 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3773,Z7665,(R Z87 u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5326 u22 22) u86 86),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),(R Z6284 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2859,(R Z6951 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),(R Z4657 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R (R Z5562 u90 90) u112 112),Z1287,Z1287⟩,⟨Z2180,Z6496,Z2180,Z2180⟩,⟨Z3075,Z7109,Z3075,Z3075⟩⟩,⟨⟨Z586,(R (R (R Z4949 u22 22) u76 76) u86 86),Z586,Z586⟩,⟨(R (R Z1443 u76 76) u90 90),Z5991,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2361,Z6668,Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z7232 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5104 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,Z6131,Z1655,Z1655⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6803 u88 88) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3498,(R Z7521 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3847,(R Z7702 u116 116),(R u36 Z160 36)⟩,⟨(R Z1072 u86 86),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6352 u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2930 49),Z6978,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z390,(R Z4780 u112 112),Z390,Z390⟩,⟨Z1304,Z5746,Z1304,Z1304⟩,⟨(R Z2237 u108 108),Z6538,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),Z7133,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z684,(R (R Z4977 u76 76) u90 90),Z684,Z684⟩,⟨Z1490,Z6030,Z1490,Z1490⟩,⟨(R u102 Z2394 102),Z6711,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3272 63),(R (R Z7269 u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,Z6166,Z1765,Z1765⟩,⟨Z2700,Z6831,Z2700,Z2700⟩,⟨Z3575,(R (R Z7561 u88 88) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7604,(R u65 Z19 65)⟩,⟨Z961,(R Z5232 u90 90),Z961,Z961⟩,⟨(R u36 Z1834 36),(R Z6204 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6885,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7795 u116 116),(R u65 Z232 65)⟩,⟨Z1187,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1187,Z1187⟩,⟨Z2136,(R Z6400 u88 88),Z2136,Z2136⟩,⟨Z2991,(R Z7043 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z455,(R (R Z4907 u76 76) u90 90),Z455,Z455⟩,⟨Z1392,(R Z5853 u112 112),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6578,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3200,(R Z7177 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z716,(R Z5044 u76 76),Z716,Z716⟩,⟨(R Z1522 u22 22),Z6071,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2526 113),Z6738,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3376,(R Z7392 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,Z7639,(R u1 Z40 1)⟩,⟨Z980,(R Z5303 u112 112),Z980,Z980⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6240 u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2820 63),(R Z6907 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4270 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1248,(R Z5504 u112 112),Z1248,Z1248⟩,⟨(R u44 Z2152 44),Z6446,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3036 63),(R Z7091 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4934 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1409,Z5955,Z1409,Z1409⟩,⟨Z2343,(R Z6619 u116 116),Z2343,Z2343⟩,⟨Z3229,(R (R Z7213 u82 82) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z742 79),Z5072,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6110,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6763 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7502 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3808,Z7676,(R u1 Z104 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z5335 u22 22) u86 86) u90 90),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1977,(R Z6294 u88 88),Z1977,Z1977⟩,⟨(R Z2880 u40 40),(R Z6957 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z4681,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,(R (R Z5583 u90 90) u112 112),Z1292,Z1292⟩,⟨(R Z2184 u108 108),Z6512,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3089,Z7116,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z645 79),(R Z4960 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1447,Z5999,Z1447,Z1447⟩,⟨(R Z2370 u38 38),(R Z6692 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3258 127),(R Z7237 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5127,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6139,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6809,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7527 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z179,Z3858,(R Z7727 u116 116),Z179⟩,⟨Z1130,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1130,Z1130⟩,⟨Z2095,(R Z6360 u88 88),Z2095,Z2095⟩,⟨(R u113 Z2946 113),Z6984,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1308,(R Z5819 u112 112),Z1308,Z1308⟩,⟨(R u44 Z2243 44),Z6547,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3152 127),(R Z7142 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,(R Z4989 u76 76),Z690,Z690⟩,⟨Z1494,(R Z6036 u82 82),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6715,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5195 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R Z6174 u82 82),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6837,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R (R Z7565 u88 88) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z7611,(R u65 Z24 65)⟩,⟨Z966,Z5251,Z966,Z966⟩,⟨(R Z1893 u38 38),(R Z6220 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,Z6890,Z2781,Z2781⟩⟩,⟨⟨Z244,(R Z4100 u76 76),(R Z7815 u116 116),Z244⟩,⟨Z1191,(R Z5418 u90 90),Z1191,Z1191⟩,⟨(R u44 Z2140 44),Z6410,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3002,(R Z7052 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z475,(R Z4915 u76 76),Z475,Z475⟩,⟨Z1397,Z5860,Z1397,Z1397⟩,⟨Z2295,(R Z6590 u116 116),Z2295,Z2295⟩,⟨Z3214,(R Z7186 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z720,(R Z5049 u76 76),Z720,Z720⟩,⟨Z1536,(R Z6090 u116 116),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6746,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z7401 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7644,(R u1 Z44 1)⟩,⟨Z984,(R (R (R Z5313 u22 22) u86 86) u90 90),Z984,Z984⟩,⟨(R u102 Z1960 102),Z6254,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2840 127),(R Z6918 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4302 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,(R Z5519 u90 90),Z1273,Z1273⟩,⟨Z2156,Z6455,Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z7097,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R Z5962 u82 82),Z1413,Z1413⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R Z7217 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5081 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1606,(R Z6116 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2547 49),Z6778,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z7508 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R Z7686 u116 116),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R (R Z5341 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2004 104),Z6310,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2885 u40 40),(R Z6968 u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z356,(R Z4734 u76 76),Z356,Z356⟩,⟨Z1296,Z5646,Z1296,Z1296⟩,⟨(R Z2188 u108 108),(R Z6522 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3110,Z7120,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4967 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,Z6016,Z1470,Z1470⟩,⟨Z2380,Z6698,Z2380,Z2380⟩,⟨(R u127 Z3262 127),(R Z7246 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5147,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6154,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6818,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,(R Z7531 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3873,Z7732,(R (R Z191 u76 76) u100 100)⟩,⟨Z1142,(R (R Z5400 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2105,(R Z6366 u88 88),Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6992,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1355,(R Z5832 u112 112),Z1355,Z1355⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6556,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3163 127),Z7150,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R (R Z5008 u76 76) u112 112),Z695,Z695⟩,⟨Z1499,(R Z6046 u88 88),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6720,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7292 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5201 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1813 u100 100),(R Z6184 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z6848,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7574,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7585 u116 116),(R u1 Z5 1)⟩,⟨Z935,(R Z5208 u90 90),Z935,Z935⟩,⟨(R u36 Z1821 36),(R Z6195 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),Z6861,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R Z7763 u116 116),(R u1 Z200 1)⟩,⟨Z1171,(R (R Z5405 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2113,(R Z6386 u88 88),Z2113,Z2113⟩,⟨Z2977,Z7032,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z4802,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5839 u112 112),Z1371,Z1371⟩,⟨(R u44 Z2252 44),Z6563,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,Z7168,Z3177,Z3177⟩⟩,⟨⟨Z704,(R Z5035 u76 76),Z704,Z704⟩,⟨Z1506,Z6058,Z1506,Z1506⟩,⟨(R u49 Z2510 49),Z6729,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,Z7331,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,Z7629,(R u65 Z31 65)⟩,⟨Z972,Z5285,Z972,Z972⟩,⟨(R u102 Z1905 102),(R Z6227 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),(R Z6898 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4117 u76 76),(R Z7849 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1202,(R Z5430 u90 90),Z1202,Z1202⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,⟨(R Z3013 u90 90),(R Z7082 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z484,(R Z4922 u76 76),Z484,Z484⟩,⟨Z1402,(R Z5869 u112 112),Z1402,Z1402⟩,⟨Z2326,Z6596,Z2326,Z2326⟩,⟨Z3222,(R (R Z7204 u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),(R Z5054 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6096,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6752 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z7491 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7657 u116 116),(R u65 Z66 65)⟩,⟨Z989,(R (R (R Z5323 u22 22) u86 86) u112 112),Z989,Z989⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6270,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6948 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4650,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R (R Z5538 u90 90) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,Z6490,Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z7106,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1438,Z5980,Z1438,Z1438⟩,⟨Z2355,Z6660,Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R Z7227 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5088 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1645,Z6127,Z1645,Z1645⟩,⟨(R u113 Z2572 113),(R Z6797 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R Z7518 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7695,(R u65 Z130 65)⟩,⟨Z1069,(R (R Z5360 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6336,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2920 49),Z6973,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,Z4773,Z380,Z380⟩,⟨Z1301,(R Z5728 u112 112),Z1301,Z1301⟩,⟨Z2230,Z6534,Z2230,Z2230⟩,⟨(R (R Z3122 u108 108) u116 116),Z7127,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z669,(R (R Z4974 u76 76) u90 90),Z669,Z669⟩,⟨Z1481,Z6023,Z1481,Z1481⟩,⟨(R u102 Z2391 102),(R Z6706 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),(R Z7256 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z5179 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1755 102),Z6162,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2666 36),Z6827,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3564,(R Z7545 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7595,(R u1 Z9 1)⟩,⟨Z950,(R Z5224 u90 90),Z950,Z950⟩,⟨(R u36 Z1828 36),(R Z6200 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2750,(R Z6882 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3885,Z7768,(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R (R Z5411 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2133,(R Z6396 u88 88),Z2133,Z2133⟩,⟨Z2986,(R Z7040 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),(R Z4885 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z5847 u112 112),Z1382,Z1382⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6568,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3196,Z7172,Z3196,Z3196⟩⟩,⟨⟨Z711,(R Z5041 u76 76),Z711,Z711⟩,⟨Z1513,Z6064,Z1513,Z1513⟩,⟨(R u49 Z2518 49),Z6735,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,(R Z7367 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,Z7633,(R u1 Z37 1)⟩,⟨Z976,Z5297,Z976,Z976⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6232 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6903 u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4210,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1235,(R Z5495 u112 112),Z1235,Z1235⟩,⟨(R u44 Z2149 44),(R Z6440 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3017 u90 90),(R Z7086 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4926 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1406,Z5922,Z1406,Z1406⟩,⟨Z2339,Z6615,Z2339,Z2339⟩,⟨Z3226,(R (R Z7209 u82 82) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z737 15),Z5067,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6760 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R (R Z7498 u88 88) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z7666,Z88⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z5328 u22 22) u86 86) u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u102 Z1969 102),Z6286,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2860,(R Z6953 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z4661,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,(R (R Z5573 u90 90) u112 112),Z1289,Z1289⟩,⟨Z2181,Z6502,Z2181,Z2181⟩,⟨Z3080,Z7110,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5992,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2364,Z6670,Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R Z7234 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5108 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1656 u88 88),Z6132,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,(R Z6804 u88 88),Z2594,Z2594⟩,⟨Z3500,(R Z7522 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3848,Z7708,(R u36 Z161 36)⟩,⟨(R Z1074 u86 86),(R (R Z5370 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R Z6354 u88 88),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6979 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4781,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1305,(R Z5748 u112 112),Z1305,Z1305⟩,⟨(R Z2238 u108 108),Z6539,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7134 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z686,(R (R Z4978 u76 76) u90 90),Z686,Z686⟩,⟨Z1491,Z6031,Z1491,Z1491⟩,⟨(R Z2397 u112 112),Z6712,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3273 63),(R Z7270 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5191,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1770 36),Z6168,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2701 49),Z6833,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3579,(R Z7562 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7608,(R u65 Z20 65)⟩,⟨Z962,Z5236,Z962,Z962⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6210 u82 82),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6887 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7796,(R u65 Z237 65)⟩,⟨Z1188,(R (R Z5415 u22 22) u86 86),Z1188,Z1188⟩,⟨(R u44 Z2137 44),Z6402,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2992,(R Z7044 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4908 u76 76),Z459,Z459⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6580,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3208,(R Z7178 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z717,(R Z5045 u76 76),Z717,Z717⟩,⟨(R Z1525 u22 22),Z6079,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2527 113),Z6739,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7395 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R Z7640 u116 116),(R u1 Z41 1)⟩,⟨Z981,Z5306,Z981,Z981⟩,⟨(R u102 Z1955 102),Z6242,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R (R Z6914 u82 82) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4290 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1256,(R Z5510 u90 90),Z1256,Z1256⟩,⟨Z2153,Z6447,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4935 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1410,Z5956,Z1410,Z1410⟩,⟨Z2344,(R Z6620 u116 116),Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5073 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6112,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6765 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R Z7503 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R Z7682 u116 116),(R u65 Z115 65)⟩,⟨Z1023,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1023,Z1023⟩,⟨(R Z1999 u40 40),Z6298,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2882 u40 40),(R Z6958 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4714 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1293,(R Z5604 u112 112),Z1293,Z1293⟩,⟨(R Z2185 u108 108),Z6518,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3091 44),Z7117,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4962 u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,Z6000,Z1452,Z1452⟩,⟨(R Z2372 u38 38),Z6694,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3259 127),(R Z7238 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5134 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6815 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R (R Z7528 u88 88) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3861,Z7728,(R Z188 u76 76)⟩,⟨Z1135,(R (R Z5397 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2096,(R Z6362 u88 88),Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z6988,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R (R Z4788 u22 22) u86 86),Z406,Z406⟩,⟨Z1310,Z5822,Z1310,Z1310⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6548,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3153 127),Z7144,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,(R Z4995 u76 76),Z691,Z691⟩,⟨Z1495,Z6038,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7288 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5196 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1810,(R (R Z6178 u82 82) u88 88),Z1810,Z1810⟩,⟨(R u49 Z2717 49),Z6839,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,(R Z7566 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7620 u116 116),(R u65 Z25 65)⟩,⟨Z967,Z5261,Z967,Z967⟩,⟨(R Z1894 u38 38),(R (R Z6222 u82 82) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),Z6891,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z247,(R (R Z4106 u76 76) u112 112),(R Z7816 u116 116),Z247⟩,⟨Z1192,(R Z5419 u90 90),Z1192,Z1192⟩,⟨Z2141,Z6411,Z2141,Z2141⟩,⟨Z3003,Z7057,Z3003,Z3003⟩⟩,⟨⟨Z478,(R Z4916 u76 76),Z478,Z478⟩,⟨Z1398,Z5861,Z1398,Z1398⟩,⟨Z2300,(R Z6591 u116 116),Z2300,Z2300⟩,⟨Z3216,(R (R Z7188 u82 82) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z721,(R Z5050 u76 76),Z721,Z721⟩,⟨Z1542,(R Z6091 u116 116),Z1542,Z1542⟩,⟨(R u113 Z2531 113),Z6747,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z7408 u88 88) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7648,(R u1 Z45 1)⟩,⟨Z985,(R (R Z5314 u22 22) u86 86),Z985,Z985⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6255,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2841 127),Z6919,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4327,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,(R Z5521 u90 90),Z1274,Z1274⟩,⟨Z2167,Z6458,Z2167,Z2167⟩,⟨(R u127 Z3056 127),Z7098,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z5963 u82 82),Z1414,Z1414⟩,⟨Z2349,Z6627,Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R Z7218 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5083 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z6118,Z1629,Z1629⟩,⟨(R u49 Z2548 49),(R Z6793 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R (R Z7509 u88 88) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,Z7687,(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5348 u22 22) u86 86) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2009 104),Z6311,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2888 104),Z6969,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z359,(R (R (R Z4735 u22 22) u76 76) u86 86),Z359,Z359⟩,⟨Z1297,Z5662,Z1297,Z1297⟩,⟨Z2189,(R Z6524 u116 116),Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),Z7122,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4968 u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,(R Z6018 u116 116),Z1471,Z1471⟩,⟨Z2381,Z6699,Z2381,Z2381⟩,⟨(R u127 Z3263 127),(R Z7247 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5168 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6155,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6819,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R (R Z7536 u88 88) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3874,(R Z7738 u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨Z1154,(R (R Z5401 u22 22) u86 86),Z1154,Z1154⟩,⟨Z2107,(R Z6368 u88 88),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6998 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4796 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1356,(R Z5833 u112 112),Z1356,Z1356⟩,⟨(R u44 Z2248 44),(R Z6558 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),Z7151,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R Z5010 u76 76),Z696,Z696⟩,⟨Z1500,(R Z6048 u88 88),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6721,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u112 112),(R Z7304 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z888,(R (R Z5203 u22 22) u86 86),Z888,Z888⟩,⟨(R Z1814 u100 100),(R Z6186 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6853 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R Z7575 u116 116),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7586,(R u1 Z6 1)⟩,⟨Z939,Z5211,Z939,Z939⟩,⟨(R u36 Z1822 36),(R Z6196 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),(R Z6878 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,Z7765,(R u1 Z201 1)⟩,⟨Z1174,(R (R Z5407 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2116,(R (R Z6390 u88 88) u116 116),Z2116,Z2116⟩,⟨Z2978,(R Z7034 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z4810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5842,Z1375,Z1375⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6564,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3188,Z7169,Z3188,Z3188⟩⟩,⟨⟨Z705,(R Z5037 u76 76),Z705,Z705⟩,⟨Z1507,Z6060,Z1507,Z1507⟩,⟨(R u49 Z2511 49),Z6730,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7340 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R Z7630 u116 116),(R u65 Z34 65)⟩,⟨Z973,(R Z5288 u112 112),Z973,Z973⟩,⟨(R u102 Z1906 102),(R Z6228 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6899,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4119 u76 76),(R Z7850 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),Z5461,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2146,Z6435,Z2146,Z2146⟩,⟨(R Z3014 u90 90),(R Z7083 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z485,(R (R Z4923 u76 76) u90 90),Z485,Z485⟩,⟨Z1403,Z5902,Z1403,Z1403⟩,⟨Z2327,Z6599,Z2327,Z2327⟩,⟨Z3223,(R (R Z7205 u82 82) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),(R Z5056 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6099,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),(R Z6753 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z7493 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,Z7661,(R u65 Z68 65)⟩,⟨Z990,(R (R Z5324 u22 22) u86 86),Z990,Z990⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6280,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6949 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4652,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5540 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z6494,Z2172,Z2172⟩,⟨Z3068,Z7107,Z3068,Z3068⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5988,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2358,(R Z6662 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7228 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5102 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),Z6128,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2573 113),(R Z6798 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R (R Z7519 u88 88) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z7696,Z141⟩,⟨(R Z1070 u86 86),(R (R Z5362 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6338 u116 116),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2921 49),Z6974,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4777,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1302,(R Z5739 u112 112),Z1302,Z1302⟩,⟨Z2231,Z6535,Z2231,Z2231⟩,⟨(R (R Z3123 u108 108) u116 116),Z7128,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z671,(R (R (R Z4975 u76 76) u90 90) u112 112),Z671,Z671⟩,⟨Z1482,Z6026,Z1482,Z1482⟩,⟨(R u102 Z2392 102),(R Z6707 u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3268 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5183 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1756 102),Z6163,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2667 36),Z6829,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3572,(R Z7553 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,Z7596,(R u1 Z12 1)⟩,⟨Z951,(R Z5228 u90 90),Z951,Z951⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6202 u82 82),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2753,Z6883,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R Z7773 u116 116),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5412 u22 22) u86 86) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2134,(R Z6398 u88 88),Z2134,Z2134⟩,⟨Z2989,(R Z7041 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z450 65),(R Z4904 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z5848 u112 112),Z1389,Z1389⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6570,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3197,(R (R Z7174 u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z714,(R Z5042 u76 76),Z714,Z714⟩,⟨Z1516,Z6068,Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z7374 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3743,Z7634,(R u1 Z38 1)⟩,⟨Z977,(R Z5299 u112 112),Z977,Z977⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6234,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2814 63),(R Z6905 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,(R Z4238 u112 112),Z284,Z284⟩,⟨Z1236,Z5497,Z1236,Z1236⟩,⟨(R u44 Z2150 44),Z6442,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3024 63),(R Z7087 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4931 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1407,(R Z5942 u116 116),Z1407,Z1407⟩,⟨Z2341,Z6616,Z2341,Z2341⟩,⟨Z3227,(R (R Z7211 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z739 15),Z5068,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R (R Z6761 u82 82) u116 116),Z2541,Z2541⟩,⟨Z3456,(R Z7500 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,Z7674,(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z5329 u22 22) u86 86) u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u102 Z1970 102),Z6290,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2870,(R Z6955 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z4669,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,(R (R Z5581 u90 90) u112 112),Z1290,Z1290⟩,⟨Z2182,Z6503,Z2182,Z2182⟩,⟨(R u44 Z3085 44),Z7114,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1445 u76 76),Z5994,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2367,Z6672,Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5114 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1657 u88 88),Z6134,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),(R Z6805 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R Z7523 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3849,(R Z7709 u116 116),Z162⟩,⟨Z1075,(R (R Z5371 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2084,(R Z6356 u88 88),Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6980,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4782,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1306,Z5817,Z1306,Z1306⟩,⟨(R Z2240 u108 108),Z6540,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z7135,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z4980 u76 76),Z688,Z688⟩,⟨Z1492,(R Z6034 u82 82),Z1492,Z1492⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5193 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,(R Z6170 u82 82),Z1783,Z1783⟩,⟨(R u49 Z2705 49),Z6835,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,(R Z7563 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R Z7609 u116 116),(R u65 Z21 65)⟩,⟨Z964,Z5240,Z964,Z964⟩,⟨Z1885,(R Z6218 u82 82),Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),Z6888,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4062 u76 76),(R Z7805 u116 116),(R u65 Z238 65)⟩,⟨Z1189,(R (R Z5416 u22 22) u86 86),Z1189,Z1189⟩,⟨(R u44 Z2138 44),Z6406,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2994,(R (R Z7050 u82 82) u116 116),Z2994,Z2994⟩⟩,⟨⟨Z471,(R Z4910 u76 76),Z471,Z471⟩,⟨Z1394,(R Z5857 u112 112),Z1394,Z1394⟩,⟨(R u44 Z2261 44),Z6586,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3210,(R Z7180 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z718,(R Z5046 u76 76),Z718,Z718⟩,⟨Z1529,Z6080,Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6744,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z7396 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,Z7642,(R u1 Z42 1)⟩,⟨Z982,(R Z5307 u112 112),Z982,Z982⟩,⟨(R u102 Z1957 102),Z6246,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),(R Z6915 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1259,(R Z5514 u90 90),Z1259,Z1259⟩,⟨Z2154,Z6448,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z7094 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4936 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1411,Z5958,Z1411,Z1411⟩,⟨Z2345,Z6622,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7215 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6114 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6768,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,(R Z7504 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,Z7683,(R u65 Z116 65)⟩,⟨Z1038,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1038,Z1038⟩,⟨(R Z2001 u40 40),Z6302,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2883 u40 40),Z6961,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z349,(R Z4716 u112 112),Z349,Z349⟩,⟨Z1294,Z5606,Z1294,Z1294⟩,⟨(R Z2186 u108 108),Z6519,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3093,Z7118,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R Z4964 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1464,Z6008,Z1464,Z1464⟩,⟨(R Z2373 u38 38),Z6695,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3260 127),(R Z7244 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5137,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6146,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6816,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R Z7529 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3866,(R Z7730 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1136,(R (R Z5398 u22 22) u86 86),Z1136,Z1136⟩,⟨Z2102,(R Z6363 u88 88),Z2102,Z2102⟩,⟨(R u113 Z2952 113),(R Z6989 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4792 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5824 u112 112),Z1311,Z1311⟩,⟨(R u44 Z2245 44),Z6554,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3154 127),Z7146,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R Z5005 u76 76),Z692,Z692⟩,⟨Z1496,Z6040,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6718,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5197 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1811,(R (R Z6180 u82 82) u88 88),Z1811,Z1811⟩,⟨(R u49 Z2719 49),(R Z6845 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,Z7567,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z7621,(R u65 Z26 65)⟩,⟨Z969,(R Z5264 u112 112),Z969,Z969⟩,⟨(R Z1896 u38 38),(R (R Z6223 u82 82) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),Z6893,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4108 u76 76) u112 112),Z7817,(R Z269 u38 38)⟩,⟨Z1199,(R Z5420 u90 90),Z1199,Z1199⟩,⟨Z2142,Z6412,Z2142,Z2142⟩,⟨Z3005,(R Z7065 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z481,(R (R Z4917 u76 76) u112 112),Z481,Z481⟩,⟨Z1399,(R Z5863 u112 112),Z1399,Z1399⟩,⟨Z2301,(R Z6592 u116 116),Z2301,Z2301⟩,⟨Z3218,(R (R Z7199 u82 82) u116 116),Z3218,Z3218⟩⟩,⟨⟨Z722,(R (R Z5051 u76 76) u112 112),Z722,Z722⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6092 u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6748 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3415,Z7426,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7649 u116 116),(R u65 Z62 65)⟩,⟨Z986,(R (R Z5315 u22 22) u86 86),Z986,Z986⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6256,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6929 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4354 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1277,(R Z5525 u90 90),Z1277,Z1277⟩,⟨Z2168,Z6464,Z2168,Z2168⟩,⟨(R u127 Z3057 127),Z7099,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R Z5964 u82 82),Z1425,Z1425⟩,⟨Z2351,Z6628,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1630,Z6120,Z1630,Z1630⟩,⟨(R u49 Z2549 49),(R Z6794 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7510 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7688,(R u65 Z127 65)⟩,⟨Z1063,(R (R Z5349 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u104 Z2010 104),Z6312,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2899 104),Z6970,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z365,(R (R Z4768 u22 22) u86 86),Z365,Z365⟩,⟨Z1298,(R Z5683 u112 112),Z1298,Z1298⟩,⟨(R u44 Z2191 44),Z6526,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3119 u116 116),Z7124,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4971 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,(R Z6019 u116 116),Z1478,Z1478⟩,⟨(R u102 Z2382 102),(R Z6702 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R Z7248 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z768 15),Z5173,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),Z6821,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3555,(R Z7537 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3875,(R Z7745 u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨Z1155,(R (R Z5402 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2108,(R Z6370 u88 88),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6999,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4797 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z5834 u112 112),Z1364,Z1364⟩,⟨(R u44 Z2249 44),(R Z6559 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),Z7159,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R Z5011 u76 76),Z697,Z697⟩,⟨Z1501,Z6050,Z1501,Z1501⟩,⟨(R u44 Z2467 44),Z6722,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3317,(R Z7308 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5204 u22 22) u86 86) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1815 u100 100),(R Z6190 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z6854,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,Z7576,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26554 ok26554)
