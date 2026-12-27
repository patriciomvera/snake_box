import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 846767996390572070) (lf 57349)) (node (lf 12953329809) (lf 7084369458605781860368) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 1117024657037197396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 6936714436824497684488) (lf 7584211047) (lf 7584211047))) (node (node (lf 2751668233) (lf 3424633) (lf 107757508788272) (lf 2751668233)) (node (lf 102816082649227) (lf 981897974504865816) (lf 102816082649227) (lf 102816082649227)) (node (lf 130855776895174) (lf 1062926485121916940) (lf 130855776895174) (lf 130855776895174)) (node (lf 1135043461982863588) (lf 990866690986868744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170760) (lf 878307490923020316) (lf 8707755018878469062716) (lf 87970662170760)) (node (lf 11289668611578869858322) (lf 7084369471799921393704) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973385241) (lf 945860936517435434) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719085) (lf 7969840193544191967244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 1080969474624847936) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 9298023804341949300790) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 108864469598278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 6936723459416915230756) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3211601) (lf 846770192461004842) (lf 1204363)) (node (lf 15369281669) (lf 8855364976076177129488) (lf 15369281669) (lf 15369281669)) (node (lf 5973254153) (lf 12818645087) (lf 5973254153) (lf 5973254153)) (node (lf 62129722695761) (lf 7231889363602151653384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 3441023) (lf 120952453726256) (lf 11476770955)) (node (lf 4093992973) (lf 7084306414808068325404) (lf 4093992973) (lf 4093992973)) (node (lf 120410953375891) (lf 105013293416468) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621122617) (lf 738667307924226060) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161240211) (lf 927848736896958504) (lf 7748542345840383574084) (lf 14161240211)) (node (lf 16443138213) (lf 927833887852838952) (lf 16443138213) (lf 16443138213)) (node (lf 1126020867820175514) (lf 6375997488) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056863) (lf 1098955282677825548) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 119859854393428) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 9298023806540972556346) (lf 8389107741) (lf 8389107741)) (node (lf 16443547813) (lf 990907373118521426) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 882795691481890852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 9002893906963499352106) (lf 4630814725)) (node (lf 1384489) (lf 1116978477548142616) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 972852292678778888) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 990866690986606600) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 927848735286345744) (lf 1062947375842918450) (lf 9731940485)) (node (lf 25841409253391) (lf 9297978754052024352796) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672078421) (lf 105014366961700) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905708437720) (lf 7305676342096147333132) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691192343) (lf 1080971124630487086) (lf 7748542346939895201862) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 9150404811357684154414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810589) (lf 107764957872184) (lf 1810589) (lf 1810589)) (node (lf 1958079) (lf 990873288056373268) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615890572) (lf 1135026965952036954) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564847) (lf 981890277923520576) (lf 1564847) (lf 1564847)) (node (lf 8121098345) (lf 134148204068959) (lf 8121098345) (lf 8121098345)) (node (lf 3162411) (lf 7453331372673524531236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 111055640920112) (lf 4765048839)) (node (lf 57727112224777) (lf 100061195714584) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137682628) (lf 882810539720867852) (lf 129757137682628) (lf 129757137682628)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 113260637044760) (lf 6979977272) (lf 13892968591)) (node (lf 35737416622121) (lf 9298086840443081441308) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441748119) (lf 860290894061338662) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 76972793659404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 107214866645050) (lf 1098999263142838352) (lf 84628054252200188107210760)) (node (lf 66524816023593) (lf 8855419035764380090414) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 103361073111100) (lf 942187) (lf 942187)) (node (lf 2105585) (lf 891794095449096212) (lf 2105585) (lf 2105585))) (node (node (lf 1269911) (lf 7600761199080276983824) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 1117005965339295822) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 8707493781512778776584) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 1062939679261327396) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 93462246850602) (lf 155659)) (node (lf 303139) (lf 9297978747454954586128) (lf 303139) (lf 303139)) (node (lf 5973270597) (lf 9150566962934502342742) (lf 5973270597) (lf 5973270597)) (node (lf 7449731119) (lf 738665111048454152) (lf 7449731119) (lf 7449731119))) (node (node (lf 756683911430455428) (lf 3539321) (lf 107759119401008) (lf 756683911430455428)) (node (lf 837765199679471754) (lf 119852807913496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071970524325265550) (lf 860278798225293332) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130803) (lf 9002956938666584981512) (lf 16712130803) (lf 16712130803))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 9002956967253887303740) (lf 1812111379)) (node (lf 12282388627) (lf 9297978760649094119464) (lf 12282388627) (lf 12282388627)) (node (lf 16644776150) (lf 93465468461098) (lf 16644776150) (lf 16644776150)) (node (lf 139104664527037) (lf 882782499758440460) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143888187405) (lf 1116999922857476160) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 1080963973643927606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 108858631249990) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 765702100364902436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3227987) (lf 93465468141610) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1134986279256752144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 738665112055087112) (lf 7047094281) (lf 7047094281)) (node (lf 111225898279995991999184976) (lf 7748398197666958622728) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476885643) (lf 13086916643) (lf 990907372917112880) (lf 11476885643)) (node (lf 3288637453) (lf 9297915703657241051164) (lf 3288637453) (lf 3288637453)) (node (lf 1089988771729391762) (lf 860280998322323492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66527500640313) (lf 7305649320498383061004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944596496403) (lf 981877088682983464) (lf 107759119499332) (lf 15944596496403)) (node (lf 16443220117) (lf 1080956277062533160) (lf 16443220117) (lf 16443220117)) (node (lf 51133398294557) (lf 129755190755376) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 7748371182666264117268) (lf 974943) (lf 974943))) (node (node (lf 103914654638229) (lf 131954482479188) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 1080966172667183162) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 1098993770618060882) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 972867685371478052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 93465468338218) (lf 13221568645)) (node (lf 57727112241189) (lf 864783491727163416) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504331) (lf 74773770788872) (lf 14698504331) (lf 14698504331)) (node (lf 8255332435) (lf 846751500763332616) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 972880879511109688) (lf 3154255887)) (node (lf 96218744414351) (lf 9150422815860589019164) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 990896932388569124) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615723) (lf 8707628891700623392780) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 878307492667850806) (lf 108858631127110) (lf 14429642899)) (node (lf 855784546461073558) (lf 864786791604420654) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778327) (lf 115455096930360) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 882786895388934164) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 96716463925156082222497824) (lf 8043744292016778559552) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 6051162634893771505672) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 846766896878944292) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 120952453529648) (lf 13355786375)) (node (lf 57728185999369) (lf 1135007169977434136) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970471896088716) (lf 909832137485139980) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13724936103172250681444) (lf 882780300735184904) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398541) (lf 117660831105048) (lf 1062968266563715128) (lf 44533509398541)) (node (lf 62125695688721) (lf 8043744272225569259548) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108004270019068102) (lf 105014501376038) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329366077) (lf 882782497342423052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 1080966176089964602) (lf 8707854110164899299410) (lf 6107144219)) (node (lf 11511308769138242404392) (lf 9298239972726016966702) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990885) (lf 891820484734795844) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 9002902902068126203924) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 9297861653864642740240) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 8389533805) (lf 666607514862911496) (lf 8389533805) (lf 8389533805)) (node (lf 3473723) (lf 8707836070477622345764) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 93463857463338) (lf 1138821)) (node (lf 1351843) (lf 7896071233846752313360) (lf 1351843) (lf 1351843)) (node (lf 5436399625) (lf 9298239996915272777818) (lf 5436399625) (lf 5436399625)) (node (lf 16175194287) (lf 8707601867903835865096) (lf 16175194287) (lf 16175194287))) (node (node (lf 92368641532038) (lf 3391869) (lf 972886377069330480) (lf 92368641532038)) (node (lf 8633913991695749628042) (lf 981902372551442456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 860285395295158292) (lf 7583965201) (lf 7583965201)) (node (lf 16577880279) (lf 6051198665889813790732) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 891820483728162884) (lf 5570453523)) (node (lf 102816619585683) (lf 9150422822457658785832) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 12818251824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 8707754992490189996044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569869) (lf 113262784577614) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 9150566945342316298294) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 972888576562495562) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 765702101975515172) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 846770193803214890) (lf 1409359877)) (node (lf 127005338443943) (lf 9150566924451595370512) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593296392) (lf 882810539452432392) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 111225898279995991730552880) (lf 74770549178376) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1155085) (lf 756694357259911184) (lf 1062968266563715120) (lf 1155085)) (node (lf 7315267597) (lf 8855220867485170778140) (lf 7315267597) (lf 7315267597)) (node (lf 64327403610195) (lf 860290893927120932) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643491687329514818043960) (lf 738667311682322444) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182981044251920580612) (lf 878301994572759086) (lf 8117513256112264724548) (lf 10182981044251920580612)) (node (lf 134153036513428) (lf 8855419032465845207080) (lf 134153036513428) (lf 134153036513428)) (node (lf 1567303803656110108) (lf 105015306289202) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105591) (lf 765693303735009300) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 1080981571400237142) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 9298239979323086733370) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 120959097700444) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 1098968476816900132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1098971775352242218) (lf 11074183301)) (node (lf 31338833174537) (lf 1134999473395925016) (lf 31338833174537) (lf 31338833174537)) (node (lf 13624713357) (lf 860268902083624972) (lf 13624713357) (lf 13624713357)) (node (lf 16443662547) (lf 74773770469384) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 107757508788280) (lf 9731956875)) (node (lf 1071961176664260774) (lf 8043645193033766928412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1062954526426628132) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 846753699786522636) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 981891933365026870) (lf 1062958370959196230) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 9298023799943902789678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181671640) (lf 129755190755384) (lf 17181671640) (lf 17181671640)) (node (lf 8657969217) (lf 9002857866071852417044) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 927820693310210064) (lf 188431) (lf 188431)) (node (lf 106115624304800) (lf 9150566950839874437184) (lf 106115624304800) (lf 106115624304800)) (node (lf 7181262891) (lf 6936606350433440595976) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 882795692287361060) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 103359462211632) (lf 13355901063)) (node (lf 92919873962120) (lf 927847081589604376) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556295) (lf 945832893937762316) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566740) (lf 7748524298456525225992) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 82209907429036952849072140) (lf 138549404860440) (lf 7305793462074738245692) (lf 82209907429036952849072140)) (node (lf 4362477585) (lf 9298239962830412316700) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 860285396771553322) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 990868890009927692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 927847087293972544) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 8855274924974350483510) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 990899676537126980) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1062930883168305172) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 8855193839290336739344) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 9298140911126400680014) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 666607517010395144) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 9003074047650059616292) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 93465468076074) (lf 1138823)) (node (lf 1351717) (lf 9298023783451228373008) (lf 1351717) (lf 1351717)) (node (lf 5973352517) (lf 105015306608690) (lf 5973352517) (lf 5973352517)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 3539325) (lf 111056043720752) (lf 5033385995)) (node (lf 7315267627) (lf 1117024657037197336) (lf 7315267627) (lf 7315267627)) (node (lf 102158438020456222141603906) (lf 882810540257738772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 783718705078321192) (lf 891820485338775620) (lf 14161191059)) (node (lf 12685041829) (lf 8043645199630836695080) (lf 12685041829) (lf 12685041829)) (node (lf 120410684874907) (lf 108864469516336) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 9002956940865608237068) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 7600923351756606799930) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 115461539381328) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 9002776810074652622884) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 7305793452179133595690) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9298275985030361579536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 909832137216704520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175186156) (lf 909801896485978120) (lf 16175186156) (lf 16175186156))) (node (node (lf 9887580933094851559428) (lf 878301992559493136) (lf 129749620686896) (lf 9887580933094851559428)) (node (lf 7315365901) (lf 7084369465202851627036) (lf 7315365901) (lf 7315365901)) (node (lf 51132995624981) (lf 891817740586237988) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283609) (lf 765688905688498188) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312389) (lf 927848737299611694) (lf 9003002007648207601732) (lf 10537312389)) (node (lf 1499191) (lf 9298275998224501112872) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 990896933328093234) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 846758097833033748) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1080983764853276739) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 8855365002464456196160) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 1098999268176199772) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 90166933258276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 1098976173398310960) (lf 2617319431)) (node (lf 26940786647049) (lf 1116988373152940056) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611397) (lf 105012756086796) (lf 15906611397) (lf 15906611397)) (node (lf 16846315731) (lf 846751502105542664) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 107214597963800) (lf 1098986069003108408) (lf 11745222795)) (node (lf 3288719401) (lf 7896134290838605381660) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 860280998456541222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 76971183046668) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846089) (lf 864793393975787578) (lf 9003002010946742485066) (lf 48932092846089)) (node (lf 31339772715033) (lf 1080959575597416494) (lf 31339772715033) (lf 31339772715033)) (node (lf 17181638816) (lf 945860937725395004) (lf 17181638816) (lf 17181638816)) (node (lf 17249050817) (lf 7748515297854340235284) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 1134986279256260624) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 9298276011418640646208) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 630578719991365640) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 891802893152731172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666164743) (lf 3309941) (lf 103361072824368) (lf 22541666164743)) (node (lf 1400875) (lf 1116998268757737496) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 990868890211549196) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 8707754990291166740488) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 720655664502898824) (lf 878301993364799516) (lf 8707746011679214305340) (lf 720655664502898824)) (node (lf 62126769446953) (lf 783718699776720936) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901719) (lf 882798991828877354) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245805) (lf 7231970430594467725324) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 963877535526600768) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 864791189650931766) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 1062957271447494724) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 9002983966861419020308) (lf 3326221) (lf 3326221))) (node (node (lf 4362346513) (lf 783705505637187600) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 1080981565829988436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484325) (lf 6125057697579801018376) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 91264834207782) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 8707709970787567370278) (lf 155653)) (node (lf 1319057) (lf 8043600150440423374864) (lf 1319057) (lf 1319057)) (node (lf 1035945575395639430) (lf 1135039055815114836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 7231862342004387381256) (lf 7584211023) (lf 7584211023))) (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 945863679390810160) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 1080977167783411736) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813011087502) (lf 1098983321835044876) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121147479) (lf 74773770665992) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662154376) (lf 927831143905607708) (lf 8707773033276978577468) (lf 87970662154376)) (node (lf 11289920813158002606098) (lf 819747496795750440) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426865689) (lf 990896932791222314) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224653501) (lf 846753702739410956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8043618171440365453450) (lf 1080969471201927232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 7896134305132256542774) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 945864779774967878) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 747687705076613156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3293521) (lf 882798990016839722) (lf 1335435)) (node (lf 1026913085091496068) (lf 9298086833846011674640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7046995977) (lf 860264503768612872) (lf 7046995977) (lf 7046995977)) (node (lf 62129722695729) (lf 7305676339897124077576) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624254603) (lf 3506559) (lf 6979977264) (lf 13624254603)) (node (lf 7315365931) (lf 756690504942682140) (lf 7315365931) (lf 7315365931)) (node (lf 133605092909203) (lf 81370840555540) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 738667308461096972) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 107213658685480) (lf 8117477227315245695044) (lf 14161436819)) (node (lf 16443138197) (lf 8855364989270316662824) (lf 16443138197) (lf 16443138197)) (node (lf 1126020317460381850) (lf 115461539381296) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 131948912214051) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559227) (lf 927843783457488954) (lf 12953559227) (lf 12953559227)) (node (lf 15369543845) (lf 115461539561554) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 891802890870849572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 891806191687614506) (lf 9463472261)) (node (lf 26940786663461) (lf 1134992876326060056) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 990866690986729480) (lf 15772278987) (lf 15772278987)) (node (lf 7986913395) (lf 74773770403848) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537279629) (lf 107212048072720) (lf 882808885621522488) (lf 10537279629)) (node (lf 91277957943850287122169894) (lf 7084387479601361141788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076821) (lf 945860936114782244) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200477912) (lf 765688907835981836) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5838675991) (lf 1116988376039227438) (lf 9002920943954426413126) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 7084387489496965791790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353181) (lf 107758515421240) (lf 16980353181) (lf 16980353181)) (node (lf 1153058960071049406) (lf 81370840170516) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 1581121) (lf 1080969471202066496) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 1099008064269221996) (lf 7584161833) (lf 7584161833)) (node (lf 3391789) (lf 846766895268331556) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 5369167920) (lf 9597689991)) (node (lf 31339370061833) (lf 981884780365135896) (lf 31339370061833) (lf 31339370061833)) (node (lf 120959836651660) (lf 882782499154460684) (lf 120959836651660) (lf 120959836651660)) (node (lf 68727597867123) (lf 882780299124572168) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 113262784528408) (lf 129749620490296) (lf 1187857)) (node (lf 26941189333009) (lf 981870486714220572) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804250415303) (lf 882810541465698342) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1062926485121531916) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 963877535123947578) (lf 129749620686928) (lf 84628054252200188107194376)) (node (lf 66524816023577) (lf 9150566940944269787182) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 1062954528037240892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 7748524305053594992660) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 702640712344371216) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1135020364117213262) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 9002641686692668473352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309881) (lf 8117513238520078680100) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 846770192460939306) (lf 286739)) (node (lf 319523) (lf 7084387473004291375120) (lf 319523) (lf 319523)) (node (lf 7047012421) (lf 9298140915524447191126) (lf 7047012421) (lf 7047012421)) (node (lf 16175194347) (lf 7748371176069194350600) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174032212100) (lf 3187075) (lf 1062957271447273520) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 131948912214040) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583965263) (lf 860280997248581652) (lf 7583965263) (lf 7583965263)) (node (lf 16712130791) (lf 972852293282758664) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 972880880585080892) (lf 3422724115)) (node (lf 16308953267) (lf 7084387486198430908456) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 1062954526829281322) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 8707745985290935238668) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 1135012670153392192) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1116992771199762486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 1062958376529264710) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 6936741473815424745508) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 1062942977796014122) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 8043744265628499492880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159817) (lf 860280996443275272) (lf 7047159817) (lf 7047159817)) (node (lf 111225898279995991999184944) (lf 8117333079141820743688) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13624369291) (lf 107212047581200) (lf 115455700910128) (lf 13624369291)) (node (lf 7315267621) (lf 7084333436405832597532) (lf 7315267621) (lf 7315267621)) (node (lf 1089990970752647314) (lf 105014366699556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943320) (lf 738667310071709708) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46731190542357) (lf 981891932425502760) (lf 1062957271447371844) (lf 46731190542357)) (node (lf 16443023509) (lf 1116985074618368040) (lf 16443023509) (lf 16443023509)) (node (lf 68725718605853) (lf 129749620613168) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 8117306064141126238228) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 136352529055828) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980123837) (lf 8043744288718243676218) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 990910671653404760) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 990882084149395492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 1062942977796210730) (lf 10000375941)) (node (lf 31339370061863) (lf 92364614205464) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 1062954524547579912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 882780298319167496) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 1080953530431176720) (lf 103361072824376) (lf 5301739535)) (node (lf 131403384971431) (lf 9297996768450533867548) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 990882084351082532) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 9002776796880513089548) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 927848737836482614) (lf 1098987168514834502) (lf 12282159239)) (node (lf 1107989974220161190) (lf 8043645202929371578414) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778319) (lf 120959097602104) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 945837291111645204) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 783705503086870544) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 8855401031261475225664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 6272523563778688778248) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 8707709969688055742500) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 6979780656) (lf 11208351879)) (node (lf 92919941079177) (lf 864793387331960856) (lf 92919941079177) (lf 92919941079177)) (node (lf 129757137633420) (lf 909804096918732812) (lf 129757137633420) (lf 129757137633420)) (node (lf 13724936103172250681428) (lf 8707745983091911983112) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44533509398537) (lf 119859854393368) (lf 1062970465587003448) (lf 44533509398537)) (node (lf 4362477609) (lf 8855419025868775440412) (lf 4362477609) (lf 4362477609)) (node (lf 1108004270019068054) (lf 1062954526560845862) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329235005) (lf 891789696731381772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644179) (lf 1116994973108994106) (lf 1062968266563846232) (lf 3959644179)) (node (lf 11511308765289750265880) (lf 9298276001523035996206) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 7748542319452104507412) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 6420223621556246741008) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 9298122896727891165262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 7231790284410349322248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 8707854084876131860516) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 945849385739485226) (lf 1204357)) (node (lf 1368227) (lf 8043645186436697161744) (lf 1368227) (lf 1368227)) (node (lf 7047159879) (lf 9298276025712291807322) (lf 7047159879) (lf 7047159879)) (node (lf 16040943823) (lf 747672308155727880) (lf 16040943823) (lf 16040943823))) (node (node (lf 92368641532036) (lf 3416479) (lf 990900775847247920) (lf 92368641532036)) (node (lf 3288686629) (lf 1080983764853276696) (lf 3288686629) (lf 3288686629)) (node (lf 1513271052884099088) (lf 105013293023252) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880247) (lf 666609713886167052) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 7748524331441874059332) (lf 10134659219)) (node (lf 133603213631667) (lf 9297996775047603634216) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 105015977410608) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 9002902897670079692812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85835946946058649289785356) (lf 963883580894396494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 9150666024534118629430) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 990902975072010314) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 7969759141945038684196) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 8117414162626811232298) (lf 2483101701)) (node (lf 100616656707719) (lf 9298140877041540218896) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 111225898279994892218925104) (lf 846751500763267080) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1140957189) (lf 878294295977984016) (lf 120953259130928) (lf 1140957189)) (node (lf 4093943821) (lf 9150368772665060474908) (lf 4093943821) (lf 4093943821)) (node (lf 48933972369429) (lf 846766896274964516) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445145505848) (lf 8707601870102859120652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981046450943836164) (lf 878304193596047406) (lf 9002956971651933814852) (lf 10182981046450943836164)) (node (lf 134152365310100) (lf 9150566937645734903848) (lf 134152365310100) (lf 134152365310100)) (node (lf 12839492372788973043740) (lf 882810542271004722) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105583) (lf 8707628896098669903892) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 1117010368419266646) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 927847081992372288) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 120953259155548) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 846766893926121508) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 97861903990832) (lf 13221666949)) (node (lf 57728185999399) (lf 864786790262095896) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611403) (lf 860277698176778252) (lf 15906611403) (lf 15906611403)) (node (lf 16443662515) (lf 1062924286098341896) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 107212852920344) (lf 945863679390810168) (lf 9731956871)) (node (lf 1071961176664260750) (lf 8855301932278463594524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 1062939679261450276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599019) (lf 882782497342357516) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 1098987168515031110) (lf 13745439023113)) (node (lf 35737953558569) (lf 927837186387722286) (lf 35737953558569) (lf 35737953558569)) (node (lf 14765719712) (lf 129749620613176) (lf 14765719712) (lf 14765719712)) (node (lf 17249050873) (lf 7305793440084505690132) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 981863889643962384) (lf 778263) (lf 778263)) (node (lf 1153027620231151776) (lf 9298140903429819285568) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 7231754255613330292744) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 882795693897973796) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 945859281344233520) (lf 13356032135)) (node (lf 92919873962120) (lf 105558753935384) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556239) (lf 972882532268441612) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028083) (lf 7969885227341442498568) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072136) (lf 138551552344088) (lf 882808886426894396) (lf 82209907429036952849072136)) (node (lf 7583834161) (lf 6715398561528040243240) (lf 7583834161) (lf 7583834161)) (node (lf 5973401685) (lf 105014769418282) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672121417788) (lf 76972793724940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 927848738507571264) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 9150422830154240180278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 107764958167108) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1098959680724140052) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 9150341744470226436112) (lf 4362346525) (lf 4362346525)) (node (lf 5839118407) (lf 9298239990318203011150) (lf 5839118407) (lf 5839118407)) (node (lf 139104396091621) (lf 7748299118475156291592) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 765703199339659302) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1062942977795948586) (lf 1204359)) (node (lf 10773348921001831055364) (lf 927820693713305616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047094341) (lf 12818571320) (lf 7047094341) (lf 7047094341)) (node (lf 16040714415) (lf 765686706665242632) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3359103) (lf 111057654333488) (lf 5033517067)) (node (lf 4093992997) (lf 1135039055815114776) (lf 4093992997) (lf 4093992997)) (node (lf 102158438020455122562727954) (lf 882786897200971796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 7748299120674179547148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 12685041813) (lf 8855301938875533361192) (lf 12685041813) (lf 12685041813)) (node (lf 1126020867820241098) (lf 111063492804656) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056891) (lf 8707836057283482812428) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663780156267462668) (lf 1117005970372755534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 864793388674187322) (lf 4362575901) (lf 4362575901)) (node (lf 15906676933) (lf 12818645072) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 801730896981262372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 882798990822244394) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 819740897712504856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 909801897895477256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 74772159791112) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 134148204068912) (lf 86321394720907)) (node (lf 11068532865974057385996) (lf 819740899725983772) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 64327135158341) (lf 891802892548751396) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 765688906225369100) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85771907383428) (lf 107214061338670) (lf 1062957271447568452) (lf 85771907383428)) (node (lf 31339772796967) (lf 7084369475098456277038) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 97863514972210) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 882786895388868628) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 1080983770423492698) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581247) (lf 9150512907644345892928) (lf 1581247) (lf 1581247)) (node (lf 8121032807) (lf 129755190755432) (lf 8121032807) (lf 8121032807)) (node (lf 3211559) (lf 1062939679261130788) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 103358120001584) (lf 4764803079)) (node (lf 57727649128485) (lf 837769590141796376) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832672909) (lf 860285394758287372) (lf 14832672909) (lf 14832672909)) (node (lf 16846315699) (lf 7969840191345168711688) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 102265520603160) (lf 108857020432440) (lf 13892706443)) (node (lf 4362477615) (lf 8043708243428550230044) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215052822) (lf 105014500917286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 945832893065068556) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054144109948558278664) (lf 878307492936286266) (lf 1098993765584617552) (lf 84628054144109948558278664)) (node (lf 66524279136297) (lf 1116988373153251374) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 990896933999181884) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 7969876226739257507860) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 6198808649475800924176) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 963883575726997582) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 7748263089678137262088) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 8707755005684329529380) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3342709) (lf 1062952873400696880) (lf 13745036271621)) (node (lf 3959808043) (lf 1135012667535654936) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 105012756545548) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 909801896888844296) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 9002893916859104002108) (lf 720655664502898824)) (node (lf 62125695639569) (lf 8855220874082240544808) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973401625) (lf 891817740988891178) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 7305757406889440149516) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 981890282822516800) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 8043645207327418089526) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 1098986074036666436) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 1062930883168501780) (lf 3375377) (lf 3375377))) (node (node (lf 10805813393) (lf 8855220860888101011472) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 1080983764853276756) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 6272631650169745866760) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 91266444820518) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 1062940778773151782) (lf 286725)) (node (lf 1581217) (lf 8855256889685120040976) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 1135043453861691476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 7305649318299359805448) (lf 7584210991) (lf 7584210991))) (node (node (lf 92918464454791) (lf 3473785) (lf 972885277557686320) (lf 92918464454791)) (node (lf 129204361715851) (lf 1117005965339246616) (lf 129204361715851) (lf 129204361715851)) (node (lf 130855776895118) (lf 860277698713649172) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121147447) (lf 1062924286098538504) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 927848736091652124) (lf 103361072988220) (lf 1204243)) (node (lf 11289920815357025861650) (lf 8855256902879259574312) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 990885382885965866) (lf 8120901657) (lf 8120901657)) (node (lf 141304224522429) (lf 8707709956493916209164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286173) (lf 1080971125838446656) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 9150512902146787754038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 990900776048754758) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 8707610890496253411364) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3162451) (lf 891806189405798442) (lf 1597579)) (node (lf 1368103) (lf 981863889644453904) (lf 1368103) (lf 1368103)) (node (lf 7047159889) (lf 630578720997998600) (lf 7047159889) (lf 7047159889)) (node (lf 62129722499121) (lf 7453250292487068925960) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476787339) (lf 3539327) (lf 129749620490288) (lf 11476787339)) (node (lf 7315218445) (lf 8855193845887406506012) (lf 7315218445) (lf 7315218445)) (node (lf 1089990970954113218) (lf 1062930883168428052) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 6936714439023520940044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 963862690173468712) (lf 9002920942854914785348) (lf 7748434236364146507923)) (node (lf 12684927125) (lf 9150512894450206359592) (lf 12684927125) (lf 12684927125)) (node (lf 1810525) (lf 120959097602096) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 6272631656766815633428) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 131952334995540) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 7896134307331279798330) (lf 12685107357) (lf 12685107357)) (node (lf 1099008066820014244) (lf 115455701016658) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359007) (lf 90165322580004) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 8707755008982864412714) (lf 10000343173)) (node (lf 31338833174565) (lf 783718697226534936) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 990866691188293640) (lf 13893197963) (lf 13893197963)) (node (lf 7852679251) (lf 1062924286098276360) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 963877532305375248) (lf 891816085010481208) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 837755298235498524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610181) (lf 945846088077295652) (lf 64327403610181) (lf 64327403610181)) (node (lf 140754200461528) (lf 7969759128750899150860) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5838921751) (lf 1116999921649516590) (lf 945864778902536262) (lf 5838921751)) (node (lf 100617327796375) (lf 837765193840148526) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 12818448440) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 1062930883168043028) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 35738222010417) (lf 1116998268757901376) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121032745) (lf 1099008059235991647) (lf 8121032745) (lf 8121032745)) (node (lf 3359023) (lf 7969840206738331500580) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 115454224302128) (lf 10134560903)) (node (lf 57728186064937) (lf 1080963973643681816) (lf 57728186064937) (lf 57728186064937)) (node (lf 129755929673868) (lf 891817738975625228) (lf 129755929673868) (lf 129755929673868)) (node (lf 68727597867109) (lf 7748515291257270468616) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175837705) (lf 13086916632) (lf 1098993765584617528) (lf 26939175837705)) (node (lf 35737416622097) (lf 1080949679992766492) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441649815) (lf 882796792805621798) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019293) (lf 1098955282677366796) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 981886984287633466) (lf 134148204068944) (lf 1269787)) (node (lf 66524279021593) (lf 9298140893534214635566) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 1098983325056270396) (lf 1892581) (lf 1892581)) (node (lf 2105537) (lf 8117459186528457113620) (lf 2105537) (lf 2105537))) (node (node (lf 1564827) (lf 8043483056850111528976) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 8043744299713359953998) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 6051198663690790535176) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 8707809048879858073636) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 882798990016774186) (lf 77978150488493595035746308)) (node (lf 352291) (lf 7600923328666862616592) (lf 352291) (lf 352291)) (node (lf 4765294601) (lf 9298239994716249522262) (lf 4765294601) (lf 4765294601)) (node (lf 16175194343) (lf 8117306057544056471560) (lf 16175194343) (lf 16175194343))) (node (node (lf 756683911430455428) (lf 3219847) (lf 1098986069003108400) (lf 756683911430455428)) (node (lf 1053937981793255562) (lf 136347495596056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465169) (lf 105013292957716) (lf 5436465169) (lf 5436465169)) (node (lf 16712130775) (lf 9003001974662858768392) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 1062952873401057340) (lf 5570207763)) (node (lf 12550824083) (lf 837761895305265192) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 1098983323848310826) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 9002893890470824935436) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 1135014321366990912) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 1135007169977679926) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 7231889378995314442276) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3293523) (lf 7231970447087142141994) (lf 1089541)) (node (lf 100617059377319) (lf 9298122862643030704144) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473105837752328) (lf 105012487651336) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 111225344864161882050265136) (lf 765686710423339016) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 1098993765584617520) (lf 13624500363)) (node (lf 4094042125) (lf 783712102706954268) (lf 4094042125) (lf 4094042125)) (node (lf 8929206034056095482002) (lf 860285396368900132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 7969732107153134878732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182728842672787832836) (lf 1080956280485314600) (lf 1098986069003206724) (lf 10182728842672787832836)) (node (lf 103366039732372) (lf 1134999473396285480) (lf 103366039732372) (lf 103366039732372)) (node (lf 68725718556701) (lf 134153237332016) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 8707601874500905631764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638221) (lf 138551552344148) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472861) (lf 8855419042361449857082) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 118754235899992) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 90166933192740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3293533) (lf 8707836073776157229098) (lf 11074117765)) (node (lf 26940786663433) (lf 1080956277062172696) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832722117) (lf 1062924286098661384) (lf 14832722117) (lf 14832722117)) (node (lf 16577896691) (lf 74772159856648) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 1080971122617221136) (lf 1062952873400696888) (lf 3154239495)) (node (lf 131403384971407) (lf 7600923335263932383260) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 105014367158308) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 801717702841729036) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 107214598209590) (lf 9002956972751445442630) (lf 14429642887)) (node (lf 1107989974220161174) (lf 8855301942174068244526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248788697) (lf 120952655151160) (lf 17248788697) (lf 17248788697)) (node (lf 8658034801) (lf 1062930883168108564) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 819734300642705424) (lf 221199) (lf 221199)) (node (lf 96718788228421268288176160) (lf 9298122889031309770816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449960523) (lf 630578717843881992) (lf 7449960523) (lf 7449960523)) (node (lf 3506479) (lf 9002857874867945439268) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 129749620293680) (lf 13355835527)) (node (lf 92919873962120) (lf 981886979388424216) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695823) (lf 76972189941772) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316500) (lf 9002893888271801679880) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82208726765350394861289480) (lf 131954482479128) (lf 129749620686904) (lf 82208726765350394861289480)) (node (lf 3288670225) (lf 9150566931048665137180) (lf 3288670225) (lf 3288670225)) (node (lf 1108004270018969750) (lf 1098983323579875366) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68726792364093) (lf 76971183112204) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644171) (lf 1135009371618508858) (lf 1062970465587101788) (lf 3959644171)) (node (lf 11511308769138242289688) (lf 7084387493895012302902) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 945837291111841812) (lf 3227907) (lf 3227907))) (node (node (lf 855771900466610318) (lf 7084306408210998558736) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15369543813) (lf 8855419053356566134862) (lf 15369543813) (lf 15369543813)) (node (lf 139104396091627) (lf 7305577260705321746440) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 9003001990056021557284) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 972870983906361386) (lf 1335429)) (node (lf 1400995) (lf 8855301925681393827856) (lf 1400995) (lf 1400995)) (node (lf 5973270537) (lf 9298276037806919712880) (lf 5973270537) (lf 5973270537)) (node (lf 16040943791) (lf 747672308692598792) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3441021) (lf 108858631045168) (lf 5033271307)) (node (lf 4094042155) (lf 1117012562409111576) (lf 4094042155) (lf 4094042155)) (node (lf 1728595) (lf 860290892853379092) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 666609714423037964) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 133603213598867) (lf 7600923341861002149928) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825607806998102042) (lf 107764957872176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513899808129212) (lf 1062926485121794060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127537679366701088780) (lf 963883583041880142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 9298239977124063477814) (lf 4094124061) (lf 4094124061)) (node (lf 7852564517) (lf 111063493050442) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 765702103586127908) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 846770195413827626) (lf 4630585349)) (node (lf 127005875314855) (lf 9150666003643397701648) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979639883) (lf 891817738707189768) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 882780298319101960) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946296333) (lf 783715955024183312) (lf 1062970465587003440) (lf 1946296333)) (node (lf 7315365925) (lf 9297942725255005323292) (lf 7315365925) (lf 7315365925)) (node (lf 51132995625029) (lf 882810541331480612) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955257345633878072) (lf 9002749775282748817420) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981046451145187332) (lf 864786796906020910) (lf 972885278631592004) (lf 10182981046451145187332)) (node (lf 1098981675118133396) (lf 9150666016837537234984) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1810651) (lf 882803389875388466) (lf 1810651) (lf 1810651)) (node (lf 2105535) (lf 9002776801278559600660) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 1135024766928781398) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 7896134310629814681664) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 1062970471157170268) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 882795691481956388) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 97863514603568) (lf 13221798021)) (node (lf 57727112241161) (lf 95663149137944) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832722061) (lf 860278797688422412) (lf 14832722061) (lf 14832722061)) (node (lf 16577880275) (lf 7231970428395444469768) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 92369915805720) (lf 107759119401016) (lf 11745239183)) (node (lf 1071961176664227982) (lf 9150449837458353291292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1098983323445657636) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 891789696731316236) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 1135007172595253302) (lf 111057654382666) (lf 31337759285257)) (node (lf 35737953558553) (lf 963865983540953134) (lf 35737953558553) (lf 35737953558553)) (node (lf 140752254075040) (lf 134153237332024) (lf 140752254075040) (lf 140752254075040)) (node (lf 17249050865) (lf 7453367392674450538516) (lf 17249050865) (lf 17249050865))) (node (node (lf 778255) (lf 1080943082922508304) (lf 778255) (lf 778255)) (node (lf 140750441922720) (lf 9150666030031676768320) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846266603) (lf 7305541231908302716936) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 8707745998485074772004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3178869) (lf 972880879511109680) (lf 1122313)) (node (lf 11342758024) (lf 981890277923356696) (lf 11342758024) (lf 11342758024)) (node (lf 100949364644900102929465358) (lf 972854491702034444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 8117459179931387346952) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 7969876248729490063420) (lf 79724190736521)) (node (lf 7583703057) (lf 7084333443002902364200) (lf 7583703057) (lf 7583703057)) (node (lf 66526426882133) (lf 860290894329774122) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852565098911132447113276) (lf 1062926485121597452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550643867) (lf 105564055699520) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 9297996782744185028662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 107759119622212) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 7969939277134040809492) (lf 3293449) (lf 3293449))) (node (node (lf 2214797329) (lf 9297915697060171284496) (lf 2214797329) (lf 2214797329)) (node (lf 6912860231) (lf 9298276019115222040654) (lf 6912860231) (lf 6912860231)) (node (lf 16175177957) (lf 8117233999950018412552) (lf 16175177957) (lf 16175177957)) (node (lf 3473729) (lf 6936741474914936373286) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1098971775351783466) (lf 1335431)) (node (lf 11342749829) (lf 7896134284241535614992) (lf 11342749829) (lf 11342749829)) (node (lf 5436383241) (lf 107764958093380) (lf 5436383241) (lf 5436383241)) (node (lf 8855513644349823500462) (lf 6567806576947399835656) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 3383707) (lf 115454224498736) (lf 9597722763)) (node (lf 2885984269) (lf 1135043453861691416) (lf 2885984269) (lf 2885984269)) (node (lf 102158438020456222074355730) (lf 105013293219860) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 8117234002149041668108) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 9002902928456405270596) (lf 14161207443)) (node (lf 16443220147) (lf 9150449844055423057960) (lf 16443220147) (lf 16443220147)) (node (lf 990912328639266970) (lf 5369225264) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056887) (lf 9003001976861882023948) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 1135020368882270286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389140541) (lf 8855301948771138011194) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 129755190755408) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 90163711967268) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 882798992432857130) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 864776894657298456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 105012487913480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17181843694) (lf 945830694041813000) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731940491) (lf 864780748316999696) (lf 1099008059235991600) (lf 9731940491)) (node (lf 1433647) (lf 8043600157037493141532) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 909832139095752740) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 6936741460621285212172) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1098986069003403332) (lf 1237015)) (node (lf 65424767508519) (lf 819750795330633774) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853149) (lf 1098983324385181746) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 81369229557780) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 1117012565295038554) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 9298086860234290741312) (lf 1564859) (lf 1564859)) (node (lf 7047274537) (lf 129749620686943) (lf 7047274537) (lf 7047274537)) (node (lf 3260711) (lf 7231970443788607258660) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 107756703383600) (lf 4764852231)) (node (lf 31338833158153) (lf 864791188308672536) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906414733) (lf 105012756152332) (lf 15906414733) (lf 15906414733)) (node (lf 16309182643) (lf 846751503716155400) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 107214866432024) (lf 108858631045176) (lf 11745222791)) (node (lf 3288719377) (lf 8855364982673246896156) (lf 3288719377) (lf 3288719377)) (node (lf 119311441748167) (lf 860285396503117862) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 972854491231944716) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210772) (lf 927843788759089210) (lf 118754235842640) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 1135002771931168814) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 990895278490615868) (lf 942181) (lf 942181)) (node (lf 2105593) (lf 8707745989688981749780) (lf 2105593) (lf 2105593))) (node (node (lf 1319055) (lf 6420169578360718196752) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 981897974504915022) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 8117197971152999383048) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 8707773020082839044132) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 1098981670956531760) (lf 22541666230281)) (node (lf 32438747488267) (lf 113255335444504) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 76972794044428) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114405) (lf 7748542312855034740744) (lf 16712114405) (lf 16712114405))) (node (node (lf 79724123619464) (lf 878304192388087836) (lf 891816085681651772) (lf 79724123619464)) (node (lf 62126769446929) (lf 9150368779262130241576) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882073) (lf 909832139498405930) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245757) (lf 846753701128798220) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 981891934036115520) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 8855301946572114755638) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1098986069003329604) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 747687701318516772) (lf 3440913) (lf 3440913))) (node (node (lf 12953329821) (lf 9150368766067990708240) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442498) (lf 1117012562409111636) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 738665108900970504) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 91266444886054) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3424585) (lf 801734195516145706) (lf 155655)) (node (lf 1335331) (lf 9150404794865009737744) (lf 1335331) (lf 1335331)) (node (lf 5436399685) (lf 8855419057754612645974) (lf 5436399685) (lf 5436399685)) (node (lf 7449927759) (lf 7453223270889304653832) (lf 7449927759) (lf 7449927759))) (node (node (lf 92918464454789) (lf 3506553) (lf 990899676335603760) (lf 92918464454789)) (node (lf 129205167022219) (lf 1135020364117164056) (lf 129205167022219) (lf 129205167022219)) (node (lf 130855776862350) (lf 738671709124853780) (lf 130855776862350) (lf 130855776862350)) (node (lf 7986667575) (lf 8117513223126915891208) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 107212853379100) (lf 1062952873400860732) (lf 1543675923)) (node (lf 12550856883) (lf 9150404808059149271080) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 105014769811498) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527069) (lf 7305793435686459179020) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944730714125) (lf 1116998271643877440) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 981884780365381686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 108864469794886) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 765702099828031524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3195219) (lf 93463857528874) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 1080943082922999824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5973352457) (lf 666607518017028104) (lf 5973352457) (lf 5973352457)) (node (lf 62129454063665) (lf 765686708812726280) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 92369916026920) (lf 134148203872304) (lf 13624270987)) (node (lf 4094042149) (lf 9150341751067296202780) (lf 4094042149) (lf 4094042149)) (node (lf 981902380672499858) (lf 860278799299035172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305946681) (lf 7231862344203410636812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 963877533915988008) (lf 945863679390908484) (lf 1220629)) (node (lf 16443220133) (lf 981877083783987240) (lf 16443220133) (lf 16443220133)) (node (lf 68725718605909) (lf 12818645040) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 738671705970737172) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 131948912214083) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091067) (lf 981886979388637242) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 1062964968028889170) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 945846087204601892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 9002902914162754109482) (lf 11074084997)) (node (lf 22542605918217) (lf 819747494782369816) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377291) (lf 105012488110088) (lf 15772377291) (lf 15772377291)) (node (lf 7852679219) (lf 1098953083654111240) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 981874338628845584) (lf 103359462211640) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 8855274910680699322396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 972867685841567780) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 765688909446594572) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 990900775847329862) (lf 12282159251)) (node (lf 135801968320663) (lf 9297996778346138517550) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 115461539381304) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 1098959680723877908) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 1135043456478969976) (lf 270351) (lf 270351)) (node (lf 70922862534705) (lf 1135012667535818816) (lf 70922862534705) (lf 70922862534705)) (node (lf 108807751488355205487820840) (lf 5460866824533992112136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408175) (lf 8117414159328276348964) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 118753161838640) (lf 11208302727)) (node (lf 57727649128457) (lf 1116992771199516696) (lf 57727649128457) (lf 57727649128457)) (node (lf 129757137682572) (lf 891789698409218060) (lf 129757137682572) (lf 129757137682572)) (node (lf 68727597867093) (lf 7969876220142187741192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 117658683621400) (lf 118754235842616) (lf 44531361882121)) (node (lf 62126769446959) (lf 1134992876326518812) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211661586583) (lf 105014501179430) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 846753699786588172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 981891933633462330) (lf 9002984000946279481426) (lf 3959660571)) (node (lf 11511056563710617518104) (lf 9150666020136072118318) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925349) (lf 891820491177246788) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 891794097059708948) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 8855139796094808195088) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 8855401038958056620110) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 6272559592575707807752) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 9002956954059747770404) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 891806189405732906) (lf 1106053)) (node (lf 417827) (lf 864770298930003984) (lf 417827) (lf 417827)) (node (lf 7047094343) (lf 9150666044325327929434) (lf 7047094343) (lf 7047094343)) (node (lf 16175194319) (lf 738665112659066888) (lf 16175194319) (lf 16175194319))) (node (node (lf 92368171745412) (lf 3375485) (lf 108857020432432) (lf 92368171745412)) (node (lf 1053944578863022218) (lf 138546787287064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434513) (lf 81370236190740) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130743) (lf 1062924286098735112) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 1080953531236483100) (lf 9003074060844199149628) (lf 3422773267)) (node (lf 16308986035) (lf 8855274917277769089064) (lf 16308986035) (lf 16308986035)) (node (lf 67626072694859) (lf 105015306240048) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131228) (lf 891789699013197836) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569877) (lf 113260637093966) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575931) (lf 8855419040162426601526) (lf 4362575931) (lf 4362575931)) (node (lf 7315693637) (lf 945866978798223434) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 7305676355290286866468) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3342675) (lf 7305757423382114566186) (lf 872488965)) (node (lf 96218610196615) (lf 8855419019271705673744) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532535097922191368) (lf 105012487716872) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 111225898279995991998988336) (lf 8707628889501600137224) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7453250302387237781643) (lf 878287698908119056) (lf 118754235842608) (lf 7453250302387237781643)) (node (lf 7315365937) (lf 8043564128240474112028) (lf 7315365937) (lf 7315365937)) (node (lf 48933972369477) (lf 105014366765092) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 8117306059743079727116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046451145187346) (lf 1134999476013858856) (lf 7969939303522319876164) (lf 10182981046451145187346)) (node (lf 134153036513444) (lf 8855401018067335692328) (lf 134153036513444) (lf 134153036513444)) (node (lf 1567320846287716436) (lf 134148203995184) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105595) (lf 9002749779680795328532) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 981902379597906006) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 9150566947541339553850) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 1062968266563772504) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 1062939679261065252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1062942977796407338) (lf 13221601413)) (node (lf 57727649128487) (lf 1116985074618007576) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906463941) (lf 1098953083654496264) (lf 15906463941) (lf 15906463941)) (node (lf 16846332147) (lf 990866690986672136) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 1134996725959720976) (lf 891820483057057848) (lf 5301985295)) (node (lf 855780147877691534) (lf 864776895999770652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 90166933577764) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 76969572433932) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 972886378143219782) (lf 14429905047)) (node (lf 1107989974220062870) (lf 9150449847353957941294) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832836769) (lf 12818645048) (lf 14832836769) (lf 14832836769)) (node (lf 8658034753) (lf 1098959680723943444) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 864770297587499024) (lf 778267) (lf 778267)) (node (lf 96718788228421268019740704) (lf 8855419045659984740416) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8255266891) (lf 630578718380752904) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 7305793448880598712356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 882808885621522480) (lf 11208417415)) (node (lf 11342758052) (lf 1116994970222805016) (lf 11342758052) (lf 11342758052)) (node (lf 44535523139655) (lf 945860934504169484) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781798484) (lf 891787498379329544) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907356971112272592904) (lf 136352529055768) (lf 1099008059235991608) (lf 82209907356971112272592904)) (node (lf 7583703081) (lf 9298140883638609985564) (lf 7583703081) (lf 7583703081)) (node (lf 1108003719927611542) (lf 105014769352746) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658419772) (lf 972854491232010252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 1135014320964337722) (lf 1099008059235991656) (lf 6107389979)) (node (lf 1531963) (lf 837769591886659638) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 972885278027612228) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 81370840432660) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 756683907872915472) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 9150566958536455831630) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177963) (lf 7453151213295266594824) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 1062939679261524004) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 990885382684278826) (lf 1597573)) (node (lf 1466531) (lf 9150449830861283524624) (lf 1466531) (lf 1466531)) (node (lf 7047012361) (lf 105013293342740) (lf 7047012361) (lf 7047012361)) (node (lf 16040911055) (lf 747672311913824264) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033287691) (lf 3506557) (lf 1062958370958917680) (lf 5033287691)) (node (lf 3288686605) (lf 1135026961187029016) (lf 3288686605) (lf 3288686605)) (node (lf 50033618231379) (lf 846758100181942292) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 6936642381429482881036) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 8117459212916736180292) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 864783493069537320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 107758515421232) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 8117513225325939146764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 981897981551394894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 9298276005921082507318) (lf 8389107771) (lf 8389107771)) (node (lf 6778560549) (lf 111057654505546) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 8707628904894762926116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 8707709972986590625834) (lf 1409392645)) (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 891787499385962504) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663541484) (lf 891787497708060680) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946263557) (lf 878297594512916496) (lf 1098999263142838320) (lf 1946263557)) (node (lf 7315169293) (lf 6863008536317934354460) (lf 7315169293) (lf 7315169293)) (node (lf 64327672045651) (lf 882795693293994020) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554777) (lf 747674507178983436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537312403) (lf 878307492130979886) (lf 9002983993249698086980) (lf 10537312403)) (node (lf 134153036398740) (lf 9298239969427482083368) (lf 134153036398740) (lf 134153036398740)) (node (lf 16980353243) (lf 945860937054306354) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 81367618945044) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 1080983764853276707) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 8043708263219759530048) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1062970465587028060) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 90165322645540) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3260771) (lf 1062947375842476080) (lf 1105927)) (node (lf 31339370061861) (lf 1080959575597105176) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906463885) (lf 860280996711710732) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 7305757404690416893960) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 107214061027352) (lf 1062957271447273528) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 1098968476817285156) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598971) (lf 909804095509233676) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846101) (lf 1135014320695902262) (lf 8117513259410799607882) (lf 48932092846101)) (node (lf 66524816023607) (lf 981880382318870574) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181671584) (lf 882810542942093372) (lf 17181671584) (lf 17181671584)) (node (lf 2105597) (lf 882786896194338836) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614215221262) (lf 1116971880478343184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 9298239982621621616704) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 7453115184498247565320) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 891802891542118436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 990895278289027120) (lf 13745036271623)) (node (lf 11342741640) (lf 1080969471201902616) (lf 11342741640) (lf 11342741640)) (node (lf 100949364644900102929432590) (lf 990896930777956364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549875) (lf 891787499989942280) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520417976457) (lf 878297595318222876) (lf 882808888037507132) (lf 88520417976457)) (node (lf 35737416572945) (lf 7600842277067709333544) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106603545) (lf 882810541734133802) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792886373586534460) (lf 1098955282677432332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 107215269298240) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 7600923349557583544374) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1062957277017636932) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 9002956945263654748180) (lf 3293453) (lf 3293453))) (node (node (lf 4362346521) (lf 7084333429808762830864) (lf 4362346521) (lf 4362346521)) (node (lf 5302181895) (lf 981902372551442516) (lf 5302181895) (lf 5302181895)) (node (lf 16980517101) (lf 9002677715489687502856) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 91263223595046) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 6936777505910978658346) (lf 1597575)) (node (lf 15369314469) (lf 8043708236831480463376) (lf 15369314469) (lf 15369314469)) (node (lf 7047159877) (lf 115461539487826) (lf 7047159877) (lf 7047159877)) (node (lf 1974385) (lf 6936741458422261956616) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 3408255) (lf 118753162035248) (lf 10403029131)) (node (lf 7315218469) (lf 6862945485923151052828) (lf 7315218469) (lf 7315218469)) (node (lf 133605361377491) (lf 945837291984273428) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393785) (lf 6272631652368769122316) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 909834882237677636) (lf 12013756563)) (node (lf 12013838485) (lf 9298023796645367906344) (lf 12013838485) (lf 12013838485)) (node (lf 1126020867820241050) (lf 12818448432) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056879) (lf 1062926485121990668) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 117660831105108) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 9150449853951027707962) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 990907379560972370) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 846766893926055972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 8707746001783609655338) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 927827290380009496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 945830694914506760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181843692) (lf 972852292208689160) (lf 17181843692) (lf 17181843692))) (node (node (lf 86321394720901) (lf 878307490117713936) (lf 882803388868755506) (lf 86321394720901)) (node (lf 26941189349415) (lf 9150404801462079504412) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 909817291058266148) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284696) (lf 7231889365801174908940) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677910023) (lf 981891932828155950) (lf 909835981749305414) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 8855256906177794457646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072797) (lf 105015977410616) (lf 2072797) (lf 2072797)) (node (lf 2023615) (lf 945837291111579668) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 1117012567442522202) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 963875879145603136) (lf 1564855) (lf 1564855)) (node (lf 8121032805) (lf 134148204068927) (lf 8121032805) (lf 8121032805)) (node (lf 3309863) (lf 7305757420083579682852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 108856349229104) (lf 4764917767)) (node (lf 57728185999397) (lf 927841584031383576) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906611341) (lf 860290892316508172) (lf 15906611341) (lf 15906611341)) (node (lf 9224480056519836713138) (lf 8707709954294892953608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 107215269134360) (lf 1062958370958917688) (lf 13892706439)) (node (lf 7583703087) (lf 9150512887853136592924) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415315) (lf 105014500982822) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 990868890009862156) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252196339615170568) (lf 927848738104918074) (lf 1062968266563715152) (lf 84628054252196339615170568)) (node (lf 35737953443865) (lf 8043744282121173909550) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 105015977771068) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 9002893894868871446548) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 7084252365015470014480) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1080977167783460942) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 630578721601978376) (lf 16846250155) (lf 16846250155)) (node (lf 3211577) (lf 90166933454884) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 891820483057057840) (lf 1677860873)) (node (lf 90068884532267569981440010) (lf 963883575726948376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131405532684431) (lf 1062954524816015372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549861) (lf 8117477194329896861704) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662170764) (lf 864780749122306076) (lf 891816087292264508) (lf 87970662170764)) (node (lf 1466419) (lf 9297942731852075089960) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 105014769614890) (lf 8120901717) (lf 8120901717)) (node (lf 139105067180221) (lf 7748479264659274694668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 1080969471201902627) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 9150449851752004452406) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 909835982755938374) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 747687701855387684) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 9297942718657935556624) (lf 1319069) (lf 1319069)) (node (lf 963883583311200390) (lf 1135026961187029076) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211051) (lf 738665109437841416) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 1062940778772758566) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p28623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc63d281d6801b1dc4006476d8eda00323b4c76900191d9e3b3800c86e70ed41b94375876a0dd228ac5470a2914462a3851089b3152426c44d78a92135a26dc54909b511de2a5847688730f7421c443d87ba10f221bc3dd086d126e1ef849aa3fb0ef48fe43ef87c20fba1eac20507a9489e1099226a4630854918521d877a4872916c3e72459492e10091f2a3770f648dd51d5876a47528d2c3c12349468e2d191a285a30f0416842d787820b5a144c21505110a3610a828c85170854145444b87ca112a1a5c3bf06950d3e1df834e86a30efc1a844a587ce12921c5c3bd07150e161de838487070ef41c1423d842608f211fc213047d0a3e10a828e895b0f9c25644a787ce129a11cc2130471100e1f1840286930efc1a4434d877e0d3218bc217062d0a4610a8290880b0f8c202440187c610021fec3e307f90ffe1f183fe89570f9c25543d187760f428c7c60f231d44be1f1912ea49316748f2520f842a483a1d6c1fd075946fe1df91bea48f3ec42688fa080d70404035823a8f23220c3c8524584f63e1a921c0d501111e9e3d381d6907b214441e47db91061f6a920c80310f148fe0fe83d2a47b1e2443c523b8b6a1af22f6c5ed0be61602897c0730b6e10127bac0dd01b200aa7adcf4120ee062c76f4f5985da0bbc50a44b19eb612c426484c51eb13d6e7ba84bf09763d6a7bacf7509a244ba254c3e7095148e61e080d5234948de0bf80d103d91e8e3fd87a2a46b065c15c8194a4670bc417989f0a45f05bc36784970a2147f636b838487df01241f74b018c1a182c2c048819106220252eca5d160229241ab8a4696030d8c1ae8b0094bb0d941ad836114b944265e18bcb092e2f3a7afc5a323f912ce7af9137096644ca87dc7310e6e1c3a254c65d0951299e9178a669593488c56a838f15913d467a89109097a43ea77fd08d1e8e12f485644a9824612a2537ca79071e29ba74bceff1d2e12f477c523187ca17842c04387877a0e1a917d22f06be0d54583522f963a0d645bf4a6794ce293c1a98a78a45b0464255522b802e007c0445229a44a489e033823ca44b16d42d887428607083c1815223872a0e6c5cf5221855e0ae4750521f87ce0464254521d8dae0e1a90dc3e709511dd64278774a43301140475217869e052c0475215a23a4494237912c87130ef41c45213877a1b5c1c4521182ea06f2907c5e1015a0a3a16ac3c105a948361dd81fd07a1482e9058ec91d7a0a647824ec9a2e60a54764520b9d723b441518ee2a2f70ab48bd514f85a244d630c86150b0144568a79135082e44528a7c423081a453a904caed016a28c21eac76507a9481e108834d047d48163a486f0a40700ec900c58f07d5200e42788028f13213c3c451ff900a1e2e3f6878aa3fb01541114e8d9d1a133c25c8e889d1b3a1c25f8e8ca32316dc8c851fb81ae12128fcc7650aad47de3b291f5840a0f4a8f9c0d501fd0eb61d687598eb20f4a8f8c74b079547be32384c9021604c418191ed82061e128f5d1e10ea61d0a8efc20323bd1f3e3b291ea8207222c3e740fd8206077407e51eb840a15628f4c0d701f50cfe1db833ea3cf0f8c03680e1080947960268222a3c70534015817103d91f1644e87c48f37224c3cd51e18da61b442c051df81aa0402111c211044508ee109823aa323084c8c851dd87761d7c1ea51db87760f528ecc1690a25467e070919ea3af012c089802aa3ab1b3c0b78372838308141ea41bf837e07640e051d38b16086a362c6110c751b0636287310d8147462f585610cdd473e41b889d0f19473638683b0a397038c04551c9818a067c0d381eca38f0194031800f238647161bc81eca38706b407b80c4a3831ba4337476f8ede21dc33751bf8d32053c1a651bd8032004404551bb8b2600fc26883eaa37312fc0868132a36f1a640a784eaa36b04cc8d9c7b30f0f219c3c351b183ae210444987a6a35f05848d6c6b323571e544288886a353183c31d51a783ba076c16a873d069d469630882d4a33b0edc0a0868506821acc3ec889d10fd18fe36a851e8127028406240918126003c04846398c721ccc31f4005800a000c8ce4113822a044c0f651a38b363fba8d0c7cf111621d28cfc61b09090b4e1e082d28e33186c24447178e2e1cbc38c519d8c8e0c0a42fc72d0c62226c44e88689017222c40547c191161f02415c76f10551dae3b5885e8fa71dbc3e9519b901e21f441447bb8f7622343e851999016222c4314813911a1eea167c3c1059d1dce3b988128f73222c3dc519787c20fba3bfc86f0efd05360a4814d005546560a5814700550f4e1dd83d2a327032417280f2a32301cc11e518f888212128c6c7e5113a223a1e6c3b30799462e04280870055462605a80eca30f461475c82b72035461615582a905263b228c1cea11f5e0a947c351819fd23ea41588eaca2ff3fc47d882b11d6945f615b82ab1dc945ee1588297206d45e6313862521d939ce2058423083e39ca8bbc2130ae20c4c11f51758e6a1cbc0ba83869d233a444c288bf05d224da748ce9112820b9446650c1a18218943109078a18341ec313910ca0ab415482b862721814156312862120a93a4617382fd116d01be39a803980d601bc0f6402fa2ea00e401780331d2100e68ba8de50072371a8bac031006e00f46e4517385720abc1518eb8a2e30a8c15782b51f0d) (q (ReplayFast.packedGroup 6 0xe8413d92baa6cb050c34184d8a6c742542069088866b198419a536184ba3eb29afd35f04ca095c7f7535f9f5e097c85c535da6ba4d7c7dc825920d54d7e13382611f394d767188e5104b637fa9add19500560c241a65359861a0e1a8ebc0a1042a475a9abc5e922c50d061ae81410d0a0d029aad355056e0ac47d653559dc20aac7585353a6a63b3c1558ea2a6a70adc1588f9ca6a33bd41548fbaa69f3fbc85c82a91e3d45be9a790ed0d4e45ba9a7c6a30d5243ba8c0d181269e0adc1558edca69f42c41548f1aa69b17a437b534b829e13ba9a4c6830d5d0486090811d03d94d1e024808e9fd70ac47f55345808a04ea9a1c0110032023a9a0c201267f1d8c8ed533d87561d6299dc20101aa0b4c39991daa6730eac8fa52058d96149c9025337877e070299ac3bd02ea07b2999c5390aad4cc60ba8388a5a701fc96942d7845a0b5a971c28d0c264b8a997c61b01c2121a996c29d19554cae7cf8ed1053a402a93ec38f04f649f2994c375264a0f32993c375264b1f9c3f8532381424c862ec828ca63f0a3405280a101fd4c7617680b51d4121a642b8868a637010c06253058c364c1298cc07f02c14c5e2ef828ea62b1b2c379531382c21e543ee52fda5fa065a988c04501154c3e167828123294c368e3808aa6170c447ba53099eea0b52983c3e707ca1472982c0e105a94c0e8cf920f242d1126224817f0a414c062209300903f1ea440f5229a45203ca980c72f0e6614840f18484a5ff22640cc52fd8f421faa97dc7910f494be60258092a5ef226437852f580960312979c1e30a414bc611682d1059e1cf40f3834ea5df16dc0398402a42f038490b52ed83fe4ada975c0c323d14ba602291c700554b9e0f18100a5cb1e443f982c4a5c7178424252e1851a0a242f09284a5bf117c2ab52dd879a066496dc7a10fed4b6685282b51f4949de3ab9276a3c705c40b9918a817f02fc8f152b982ce4ae296bc17102e600aa96ac17903d94ae61cc92b8a5a705040b0475984021d62434c8690c5d4b4639887370e294b3e40b8474a59b09ec80552cb8d221d0a32bc6570e854b26304827ea58f1dac3d852c58ee61eaa961c06901154b0636a85370e294afe1cf874b07994af639c8388a577059c95cc6cd06e94ade3b08556a56b176414552b38b3e465a958c2a91d854abe3b091d2a55b1d2c95452ab8ec618f2954c3cd0de64a9e43b87f0a54b09ec1ba52a380fe03ca943c751250d4a863ab853f24a54a7e16782d50c2a0a3a94ec3cb24a2058294dc0cf08ed4a6636f8522a52f04ac0ae529587e61a1c949c14509b54a460658477082e18c2947ceab1d860a4c76c528d85ca0324945c3cd24be03c2944c6db02f20c541c55287a4ca4954317528583021482941c44b08c922663d18898a503080c06b8100a4ff0adc761527d82de1b3c1ba4ec59d8a0adc826527b80ce08ea93cc28d071549de0ff85430aad49d629f8556a3a707fc8e9527382ee1482938c60308e903ee0f180faa4df05a4295926d8d96144a935c0c303f64982934c0c301fd499e0c086df0a4118ce09581968c5b18cc38f862ca4cb07cc931c7510799498606b80fea4bf1e043fb525d81aa0b4a910c0d52441463e06b918ea4b71e840cc52598c060fcc23b52578e360f3292ac7f910e5494e1018556a4a31e543fb524fa38e0232926c1690d96125c288522f8a6a12928d3d1a701e548a640b877aa443184416952178c360b4a900c609058d47c63bf879ea3df1b2c28843d587760f528ecc0c30371474e2a08556a393200c3d541fd83fa476a8e3c06300ca07b28e1c1d710b5469e3c18872a33b00640445193819603ca8c4c4bb1e75453e04980c501b20b3a7acc61105a13b2602591c894cf00648e348a5877e485a451c3c1229d22861099228841f083c8f744b3896212ca44fc2ad1d9122761ae919c912707c48c4489185d63d62446c547245d222e15a922091072974533487d876647c2437c3d9240121462a391d8909f077c8d341c18ec20702422c20923a50f3e02191c28603083c18042c587660f3a13fc3b905890836106827e887f0f7421f47fb83f2464a1a0c3b7068108ae105822a844f082c1134229841608a2163c3b9058d10ee1ee843a86870edc1a142c387720b0a10dc20904350c16107830487970ecc1e543c987660f221f5c3d907d512661ef8498893b0f7c24e45138a8e144a23ac54b08e91ea63fd87a88ff31fec3fc47978ff61e5a3c1c7fb0f05075e42881d68f4321443d0481d90a220723f6c85110891e0642887808f2b21443ca47b78fda1eda3bcc7ed0ef11f5e3f687d6801b213c006484d909e2132411c84f10451dde4278776905b213c416486d90de21b240dc86f1035202643788088f9721bc3e54833910620ca41dc8831075201e441880690ef224c448484191262102418c89310611f9e44987e68f87224c3e14857913a215a3b8c89d0ee120fe44e883e906f227441b4817913a205a3f2c89d0fc91f6644e87d890cf219c43b484b90ce212a3f0c8670fc1212643e8848901f21f44074821911a20823efc88d0fbd214e44588528ecf222c3b3482591162092396c8a50e59226e44f872c90b7228c396485991421cb242bc89b0e59158e42b856290ab21542b1485390a6158a3d6c85b0ac51eae42c856283af1eac0eb47a98f5a075a3d2c7a903ad) (ReplayFast.packedGroup 6 0x9146884c3d80820c8c66d8005187a31bc6418c5d0976327261ec31b278e15dc32081170646336c0258c3d197233b43378cfb19ea1bac9df8d0299f70a6c1498d12991300141e282bf191133b66b2829b1a1932e61de83c1276532761228a20987b012c61e804b0976132c9df8d9e987b36a425a93bf1b712886510821a987312ec6a3476b84321dac61c8323187931ee25d866c987b106c39a873f0d7a0014112826f1879312e352866c987b0efc1dd88831a8930e63b58c390836327261cc76b00820014124884519b630e420d8d9898731ed440184bd07d5288667187b48ed7318400282490ed6211401e8c9927420c6c9e4476b98c21ec43b58c391aee4ed400285ab0492086411287410e6a0eec2e38a211af60c746ab8d410c6e345413783c5163530e66188cf70526345261ac2bf1a2930c61de83c10bb24eca510c6a51a81039604a850d087900160028ced14424e6c61c8c35187203941498c311442106c68a4c39800a33b40728cff0526347a61ac40f19f530c61f480e5000a30e46188c349873001467680e505520a746774c35800a33b40728c57053e4f3a618c45d08a24ec49e74a21800a349c072829319da341a072c00527a203945108c39186a30f46188d72987b00149e6874103d61cd40ef845d0c6a36740808dbb1896189c0758c3c987332d422e8cd0986b345422e8d28944300149cd8a21186a4f3461c8d26986b32ac510c0e527a200140f581df186a4f340808005279a31ec6b98a2108a2365263dc7410e6a179431b8623187a0f041dd8c4785ba0bc45a64c3d87820eec611ca1505b627ea510c741000a4e6c0f5843309121cd42f286371b0e311c6cd862508de03ac51040e581ca30d46118d271b760ac463d4c23800a4f3461180052736362c20b8c4a984700149e6939b18460a941588ced19dd30e668c8417185930d66668005273632e42078cc09857019c98840e5a7a2001461a80e519da32a2072c00527361d040f5873503be4f3495a8cef01f233dc6838c2b19f6315c072844f090e33fc31e939f19f930d69e893d5186a349c14b8c7a986b00149e681eb03be03e49cd87410e6a30e4227863d184630d420b84291b01308e611841718c930e66188004986b07ac3a08487186a30b461e8c390c4e03a42378a20a7ab4f44002939b0e8207ac39a81df199a32e465a8c53089e121c6608cbd08de32ac31e80ff0c4e03a451053d1800a4e6c9e893cd199a102c65c53d1a7a200129e7c00519da4f3c68a8d2919de117414e8c58a79f001467682a905264f3c62b845d1a154f4e328921aa7a34e6c9e880052736103420e8d80a7a330d42038c3ca79f0a4c6768cf69acf042c0868cad19b6330a618d39b1ace4f3420b8c3099db0ef41df83c1051633b414453cd84d64e129e5c1b302754f2667b829b1aad4f1e1de83bf022e0c5a9a4c14326924f168d5815ca7870bf41748b48a7830d4c5c553bf836204ea9dec4bd09a213346618cd5199219449ddc5990e0e1a029dcc8670cd94ede28b84a4a43f194490f52c7a58e171a9dac6231a294ece0508290a7631cec1de8741077e0f049d8856f0bc608fc00c8288a7630ef41e082ab053e0a2c67753af877a0f049d6c5e1015a0a429d5c03310894ea62e8843aa747152c06781d6939b27341ab89ce905b20b43da539f88de189c510539b877e0f049c7c5b700e608fa676c56f003208fa675c4dd19d301a42014ce7836a0ec2671c80307d533860da83bd0776329e38583b08cd31ecc433866899130efc1e083bb16760d745294005800a329c6448005194e4e8495a938e99bf06dc22d81ba99bb19443404cdb877a0efc66cc1230cba0c5a644ccd90526336a62acb8106ba29ea537cbd506ba2df2002cc552742336466f83bd0e6a0efc39f83bb19d20014644832b063e0c9467686bd19ba3384352837116e62e7c1aa8a6e800b337c6738005064e4e8c670400599ce33a466f87350e7e33b435e85870d4a338c10f8c55009a337c1e0939b19b60f14670831919ba191c9cf866d10ea040c0028a5986aa0b6c52c4ce399da31549d08cd919be3d7c9248ce319d600fc268939f19ba0c641518ce099cf33a462a93a119b2337c3a087350e7e0eec66d829519c20c9c673863d19da1af431386a517a94e861de83c1272d315666f83bd0e6a1cfc1e083bb18aa4e841938ced275233a435e86a5173e2d3c13d8cd9256a33ac1588cdaa75333a462a93a1064a322401b832719da0c6466e8cdf0b0e4e7c2688ce3274f01549d2c5a3232d4e8662a93a119c14e8e1e28cdaa7430ae41508ceb19b24ad61de83c125694e7e323810b273e0c0c3ea81030f1221d409883630cd94e7e1ab8355273b04c491e866ca73713448cb8ce2a733014c959539781420a229cac03d026246cc10d539389ba487a9c8c8670f654e3e67582b718a94e360299196a717167c1f753898c8e19b29c3c65124594e161df83c100ce08e29b2c4fd26c94e0e1da86cd10ad4e063ec87eea6ff15c420084a2a6fb085410982d08947128c277465b8eb618da32bc65b0cad4dee36686f2a6f3194419953778ec2494a9bac2030ec215629b9c0a7013a11929b8c0c303f606f29b7c1810dbe147a35fc75d0d7d4db606880d3005549d63ab9274a4bf497c162536b82ce1b341b95369840a47e22aac1ff0aa94d9e10091dca577))) (q (q (ReplayFast.packedGroup 6 0xf40858cf704fa157c61a855a8f771654323821b0606040c3d7455f99fe00122adc55f0f5e086c2ae855b06061eec113455f8f72040c63f427d8ed634cc002833b1a81015e62983690ed600141df80410b2e1f4462d8c51021609f462b8c5d0676091410d87af0f72040c181855f0c82192c1158c6f00ae01846328b6f18e6131c0ab8a6096df0ef41e084dd0806486c2b78021052109f613e8c5d000a0cec5b74b73a57e145e3b887ee84fb042c2cb8041097a133426384d118de31dc6398c830ca23174002833b048a086c3d787b90206202c18183010ac2157c113822b04fa015c0308c6509ba0ffc252846d0a16145c21f8c688fa30ef41dd87d116e6324426684d11a72325469e4b738fa2322c5b98c89099a3282644c7d119162dcc6d88ce106652dce64480050b5609242cb804119260cec10d87af0f722dcc1134c89800a09242cb8041099a134410d87af0f7232740da80050b56352c19d8c89044d32761de83bb076232743858709053e36d2653c1f325b932761dd83bd076236e4386829f1b85322e9d083bd0776322c26684d11a06343464ac1b5194d1f463e893a119e233cc00283bf07820eec19d8b3d16f20b6c67747d186661f44648800516de0cec64947d18b2e010400283bd07760a7c64a810b16de0cec6a887090fa12dbe1de83bf07822dbc13d8b3c992b165c0208005193a34c2642c1111909322615f8d24990b192c24d4c5fa746216a629c76b065930c69d08cf696e70afc6464b718e9e1abc1628af38ff2222255bc3050fae1eb252cc74f05890da63b58cb506d232ba3e8c3b1030a04cc3c3880107d50da66298a5906d21f4466184bd097632141948cd48fa30da457983bd07761f4464284cd18bd1f4602581af19710da655b8cad000a0cec1de83bf077632c4196832f06d2330c08c865109561f446448ca88fa3012c39d81e5275e4efc2904369800a0cec325811106061f443ef8cab04960f141b44af3956e32b4002833b077a0efc1dd8af319620cb41978b710cf6330c5b98b7f096a0e4466481b1157d2dc66588cad077a0efc196832f0cf62dcc5b88371186232a2579cc9519860ebc66083290cf62bca660c333009632e608c813a992b12ec25a8cd50e16332255bc69d15e6012c64a8cad000a0cec55b8cd50976132c6618cc902324efa55bccd116e2330c25a8cc9036233041948cb1156e0dc46548cb919cf159c666c5770d012ade1de83bf07762db45ba839f156d33063858cb127420a8c6544b7199a21cec39a81e5023219442558b71199214849d78ca919820ca438a4cc1877a0efc1948cb10dda0dc45ba4b718ca204642558cd1077a1d0439a83bf065232c429d8cc10d02159c65c8ccd0c6a32a4310837116e12bce64284bd09a213346618cd519922bcc385832c95e719446568005067608941df83c10d02159c6668cb904a632a4655826f057e2bca64ac69d192a4ef46424c95995a0ef41dd8c9519aa132c66481b1239a0cba64acc311952001419d83bd077e0eec1948cb1191332ac1b883c516d9296652c8c52948f05545234c7f844e157c1814a5999563304656800506761d0439a83bf14b2334431d862517112966656800506760efc1e08c3119520afc59e476b8ed629646298c7f19aa0c7465893a119520a546554c7f8ed6296465a8d1918a631fc9e38c85007e0ef41df8317020a336c66184bb0c8a341c33691bb100a1e2c0988d8b195d31fe66d8cc3097619142bb8cb9195231fc6688c89192932f63b38784992b117c22b8cc9197a026c2e8850d0936466c21e4c898aee32e46548cdb198612ec32280031ace321418d8caf1962325440088671911325667d8cc2991319b46448caa98ff15dc65c8ca918fe321418d82a3196131fe66d8cc3097619146c088790cde1b8c1de83bb0dd21b9c6588c5f99ce332252ccc7f0632296418f8d1919b6317c6308d572742367c67b4c5f98be314464a93a119160a546464c5f9a0233d46858c5e99eb4e846ac8cf5055e33ba6accd0b0532344a685ccfd1a0f360443c4d0198de35649d08d23052a340263fc3190642320c6b293a11b312966190876b1b36367452c8c7f0632358c9d08d0b052a34a252ccd19256a198466d83bd0e6a1cfc1dd831f063229646458d0119e633d401f8da323721af468386a52445368e3c38d5f900246ea52cca591a7e0a546884a599b46344c00282bf0cc21cd41df873f07820eec35e8d5f0d4a2d3c52c8b409b4719841de87350e7e0eec14a8c8d1a4600fc2688645021a1af469386a5244619b491e81329b3f0a5468a4d198ed634642c9858d196a36766bb8319256a34546ab8d95852a33da68cc76b1a32163c6ca8d9b99aa370c18c92b51aca366669682951a1936562c483211999346665a83211af51dae3b585970b2a16446308d7b1aee0c7461893c899db0104676821a944301045104ced99da001267dc4bb07d530f6045826c8ed730f43b58ca11a3233ec3b58cdb1b2a12f46d14d95800a010464e4d8b877e0eec6c3c35d06c62de26a3c1eb03be03fa68cccfb187a34646a34d81900646ea6a3cc930082336c6a384bd1441346600282431a2133ee67d8c6099ff090c68a4cfb99f6345267ec4bf0c8a470267dd3a1052633da61ed3c70aee0c6c61e8c611aae32e414d8cf6987b00140208c3d10f61edc10d8ced8486) (ReplayFast.packedGroup 6 0x446a314c74d0c514f3e1018558a1af4f3c86b8feea7b30de4054929ea7ab0de414753cf8c464f3a9e4c0a1059d4a160ee81ad01260b3a91fc3f309b548ce29f870ea393079c07c511b8202400606b861c9acf105c211911a93b708048ed42cd80420312110c221059a0abc7e48299055e0ac439991f50ace1ce439e85a10d7a432c78190351b32028414682cb2002092c4ed91c9043e4f441ab8b05060e359a8e4c21f1635276e15789daa21f1a1435950d78c4a3f7a802d1c923753f3617882ed16353e16700841d1f85276e3129104859b08842b58567221a3f3480289db052a4e7c7cb80a1051a0b34165827500861d0419b832f022e462c01580651d91276e110910d1f9a40147dd83c50e6647d439c8711052a3e5c4fa8f850496276c58d5005843e43b41e2873323ea1ce438882ad052a3c7c82789f5200a092c91993ae9f9b16847f746298d0a18a4359888110d5297606a82ce93b74e7c39982ef2466276a110c56704420abc14c8a5d0b424e7c7c580a1051a0b2c13792851f8529761108299055e188c2b387330e7a1af452e939f1f9a3ecc7c580a10d4a09941468b35218f0b2c1374a5d8b46087c39e87330d7a188c8fa8a5d04ca430e58d8b3506c6293252ec2af2186106c86342218e6647d42b382210b423f2c9cf8fbb052a09941e28f9701420a34165826f279e2c6a110c73323ea1cf435e82211f963eec7f8829504ca0f143528f97163a2f5413782cb27a9088610f910f052a1ce4399871123ea08849da8265279227d481542218b461cf439986bd0e721c448fa856b0e820bcc17a82df05de48fc4ed89ed15ea2c740ba933103f603541c3828103da046c11083070056019452e90d70846394a887c73d0e661af48fa910f219a1a94132821f27a14f5e5ea82db16cd4f5617982df169d4f4659a82f316394f3e3138fe0a79b0b2c30e53c9849e09947ff4cbd997a04ca9e3c1fb036d48fe17989db247e2c7c1cb8b0aa77f01a420052858ace4efc9cf845b08a24a129dfc41b1f794ef620d8ef8a76b2cdc1ce8b1aa767186c73b53b1882e3f6a9cfd39f055e0ab4759539f9d4a0ac47e549f58ace15949cf49db85e60bd49d783d3040227d41d089daa50b1ce439987151f8e3f2c31182991f1602846cc828d05963e041279233166e2a94295928516614ebe58f83a115414eae2118f0aa747042c6b1539f859608ec00c828ca7370b2c1455385a70a0abc14a904aa70b441c14c9030a467030c919923f16364d2617a89ec9b7312446dc4ab787be2ada945c4fd269132260fc928a9897161c62544f989f232229a7d355269d4d363a4934ca5a707d4969528d83f24a32450d38511414bae16e92eaa72300f410d4c5d806e31729b5c03b07d549661dc93a2a49b122c92c4e6f8a5249326cec14b1cdd1a461cd8d9c89471a44251533387324daa95fc1ff2665480e0f992be87b30f6490151f9840247e20e0c3bb03814dfe153829320694d860ec81e301fd4d2e153829320614c06207841b1f9d4bae16c88b0a5bb005400b8b00a5934d7412b82651c1d299e050806300ce299c94f8288867f1a1419f52a981420274169529182ee147a911c1ff0aa54736024808a8db31b648e6521d80e20ffa8f6c1e103b606e28e6c177093e14f428f5119803605249bf4e778b5e1002737c233069d39a6131826926c1398e0fd80d303d939867308e632232105c73b4e639cc239bc731840f1cd139867309119239a39da730ce6f1cc1473688c8429222147067ef84111fb139de73b9128a233107488c51658816106c7eb5153a2a6102c2039164a2a7454c20d914aa36b042c6a55119884610348a44e778852104488c4e6f9cee3a0c2058e6e9cef106c2038e769b87035c0f648e983ee0572473c8e711d216026ddc849105136e630180cb0fee1fd43c0881d10da4a440794db58c2616026d8c5350882368e980855703b2077429087390909367e2f487490c5d367617992649b37032c247860308ed3666050828e9b171ccc39c870e9b03080c07f4d67870e07841a44d6583f64baa6b1c647060535660d792f89aa3019c0454d4b807a46d410d4c698a1a31a40724d3d835e4bd269cc5c50cd93466033826b008e023a686c4bf0cd9342e169823e9a0f011c6494d01a722086a67fc261275533ee050828c956f04443258ab6845316ac02c8255045133d6325833b060533c62ec828e99db004c8cb4ce180a633562cd9196999317642fd4c8584be2112409c50d19091aae355888110b11db63b6880f1025017602e87669987191c3374cc18b96143421b476f8ede2002402c03f100a46ea658c019018932b643b86ee99534a9c3774ca1869a0d3c1858c51846a1602402cc511009327606792c8993317dc31b4c95a54e1bc2649c067011d324603483fe991717ec2eb846299131a0c0a1874f06c60b143f98791107622040b084db082e1aca641c6df03020e2263fc74b0d964aa263bc213042209ba639c3a724390c160858647026247b418240fb83b203ea637c75d24a50186030822898d3158424d4c65904a1e1262ec18b2371316e1d3828e98af0a342b7823a98a705dc2914813812a172c21d476990261da2628c78b026130d634c934a96df1ed440187d18082165c1f5455f8b2e33b22adc74f04fb0f2c57986ae80af0da43b5800500ae34cc6308c992742)) (q (ReplayFast.packedGroup 6 0x506e2ce82f523b609bc112822d113a2802a09c2210ace159439994130c3a506606a9414a82f052425554159b02117c929541384061ccc06b92df01fd5046116826ea2cb454c8964fd1a2ca3f4297fc40b21a1099e282814325fd096612c826704b63822a07c141067d09667ef82591d05150e39c8733071a0e6c389854313cd4fe650282f116f94c4e50a8b7d14ee01fc0a0834103ea4c4a97fc3f30d06136a79acf3505263cba88ac5370a413f3e0e884769ccf4454733489d8b82141444e4f118846105c7e74a579c123f442118fde93eb27d416f82f314a527d653b82db14ad08862b6822105260aac10c89f50aca4bfc399856d1e22088414982ab043227d42b385650c3a035ca07820301fe15649fc826ea5ff186c97f93bf04de0b2c8279045081e412a97fc26d05964bfaa07c56725fe33ec07e540d882e4112a03c0c123295006342835d0d654bee97d815ca7f303d404380850ada15ac2b385650e821cf430e823f2356462c8ca834d2793047c0f651ab81ae46aa942c685028246ba8d5c09f0146370c8958482a18f05848d586ae9e23088486385671e22186c8c28c2327924a12989c50526253c4611089f5218e08642b385650c3a0aac8c282a9059615949a78271277e3c442078f14a7eb053c1a746c38a0e1b0a9f8cdcb1d82105c763489d8e9a22729f2c04104354f8613780491aa14f6600d808aa18f0f5486352ff9c5e412c214904ea2a33a3c89d840d22a1431e4fa82210432308c800821904ed16b68278e2f084640fa030c5ad00c14006021808b045e09ba4fad0c713ea400497f53c987460a2a800c20120014ece0f9839f10f94ec642087f0a5ff2d344fa90c71c3303546c049f593ea067486349f584420a4c15590c713ea431c11082ab054e1ccc70c8b1b040602c4061925324ea2a942928535166e07cc598874b1fff05a497f93149c33431c11082a705561ccc1798b19840602c4061925324ea2a842928535163e2c6458b8749262a225c3d0819b025629224fac257048609644fa80bd00863ffc2b5940e93eb38bc4fa8e18833b1ccc4ed419b8336070c0ce41c58c4e441a0b1c6b5110e1e540afc163038a057a9cdc1cb032d4a1615382ab05523c12863c3d51f99311e20080dd059d16969f48073276508862b38733044250042d28c4713b6087c8638eb3237a0e8c14750c78e66276c9fa4c478b4a50041108c47043e431c0428eb30ace159439e826f05964e6c30e823f06ee035c1a681db01fd431e62385a5043e3acc8638c22988f500494280f701ea1694042821f008615ac2b385650e821cf413793d9188e33ec11f93e5084a103c9f393f9225607b404f935a988f09bc30d82cb0802311c9f2528584424fd4a00523385e60bd450751db85e60bd450b4ef585323e22623c40f27f1213e0bc918a8b4b500411087330b4a4f844274a6786ee0cca427cb4d1f9a299c759934f280e27d413280d521ae03fc42793e294cf1ccc39e85a1008e1af418c8a6719260d2c4414a67808e3f345a680d51dea27d49d882031f991696a0082210e66169402191db13b646741e745a58442500494280430ad6159c7e68b4d01ee435c53385a514ba48cc6cc8c4727c63fc6132824b1f0516962b389f527b24f942d2859f08364fc22d2d3e50e661cf435e85a524963fc435293c894cf010c3a08fbb05323e24533808ea50b1594399873d281a476c4ed83a9250a27eaa07c7390e661cf4450806726b550367e680f701ea2d3402193b11f9a1cf439980430ad61ce44508067017a4d6aa05c74f2539500e18c834c9deb500c77a82972055502677b82b121dd501e9a98fbaa80b373c77984231dd1500e15882991d7550061ea911aa50b076c02680c5250a0c6400c834d0479446ea00911a9847308c17982f505be27daa00c21f04ed45e68bc90e30c4643829fed3fd05d64ffe1b28a76a7fb29341b18b1aa7f74fec728824f1c294fee133824d1ff94f8e5268b1b06aa2c129e8c00f003604ec199524ba7a20bac1778bd4a237446c7e64eb3a7c63aca800c5670aca492c80080fea53b07dc94e53f1a7e23f529fccf8f05323f6a9eec09f27b94fde51a82f117a94d269a48fd4a7eb46f402193dd237a1d04986c043079e4c329a4c2b11d4d27ee4fd82f505be0bbc4f54fcd9f9a22441799348a7e73f841588eaaa7e30a647c653ef8a761c3a5a6cb4d05e60b7c1778af4a7db105c75453eb83020e2a9f2d3e51fdd2d365a68b1b05b62bea9f4c07304754f9e7f482991f2546b634291ad25a53ace7cb82971d654f9614c8f94a7930a647cc40d981b24f229f1c2b105323a7a9eccfe127020ac41658cfb1d55468e3a781f723454e067f082991f214c3e0fb930b87962bcc3594e8b85e212345dc4e73a7020a647ca8f91085237ea733ce8b1ce6399a919c1e327b20b3a4fdd23313e20b644fd523385ba0bb457d512b80e213942014c47988e079c9874c478e821cf40f6930b06a1308e6238c22969b0bac16c8b4c9f9b3f3444889f09ee3188c8954f6f9ee23dba8afc7390e6648ca8aed15d0c46457a7b8c6270c4a3dea7b7cf710c463dba9f0c9db01214f7e3428141238532c60078cb0a7bb069406253b1811e1d0400c91c714ba0de494f53819fde4ec470851a386824e041e54ff1a3461a947f853db8e661cf433e86bca237080c2b3856523be) (ReplayFast.packedGroup 6 0xf5430880b30aaa058ca2f8a0d2495058e05986110e660f54177855502c60bac1b1850516321844399942d141a24444d4945713892c661b18b371652515ca168aa482c718445eb861117aa1ccc3a389851786199c0b18a0d84061ad406a87331b0202f48ef94270ab1058e5e1850527fa2c6c04085c502c604aca168ad28aab02cc30882ef07aa1cf49fb8fcd1032232c89a88330aaa0bc40fb8a3724d21fcc4408505144e50bc342942127f120cea1094688aab1ccc8e9861105de0f545e18bd70166232c40c91351f9a4fdc39e8ad3284251a4a358b7c85df0bbc95083d505e60bd48ed82ef0aaa49dc4ef455585e60bd45078503016618444658819226a1d347e6873d03de04ac2aa915f10661984329945525162804508822d1d69155617982f5141e140c39e86111f9a02cc4658819226a20cc30d8a0d0bfa179424586290aa922569e286b290670d742aad42114010bbe39982ef285a0f5417982f505de286405986111196206489a943d05e60bd450785e923b61ccc2a085550b8214248b686d90a4e284a177c83301aa02cc308943d05e60f541778ad5112a2f12177c0b307aa0bcc41980d50c2250f41778ad7178e225609594411edd0bbe05983d505de0bcc41986b501aa1844a1e87330e7a17a444a838d163251048b194291202170489a942115720d7487651638c3617f439e8977176644d4282848b28422de41ae8628963317a458c8d80912b0f540598611287a0bcc2f4861b112a0e8456685c10916458a44ac5c1221920ce17a82f307aa476c50c89df246607bc1d085030256199c296934d112a225c41987a109a6065c24a816702d2282c509853526dd51b6399942ca8d71d1c0f785030256199ca2a529783de4a5aa34c35d06c62df29a9c2991f1545ee8bd920aa6a34d4c9a854678e721ccc388845f0e253cce15582931e65519618c8276a8c7127c29d851ea8c3237c1ae8948a8bf262417989c29197517c46582f11301517e17982f51179206640c898505e2233240cc2f305ea22fa26bc4971ec510b61f981430a024a6c40c8791100e20ec0ad842d097a135a8b2c3e508c1447688e916490fb07cc1cf887d15e650baa2ec3a923ed4e6e0f7939b0795516e0ed8556a8b350740a78508a887182c39c830f2885515e09581f7073e14b443e939b8fe61fdc3c887a1273551560a086852091514e1f984d6a8a3076c275544f8bee18e2a26d1e50446011c07e544b869a0d2c0a5823aa89350740ed81e7028e040407f80bd2315510ea21838502fa0a32a23c1e7020151160f380fea887182c39c83870712085c187828d004a2c02a20c203287f50ac0258d808c3b15e430e543d8ba617eaa1dc175074a0c1c1c354398426085c1a554378bb633ea9cdd39b02b920c6281936509a620c441c54359082226aa19d36d03d91ac62e086b09b6b033c92644fd8c2e36d2133c4fd03ea099aa18c30f070d50be3a386670d5d50960a79425186950b62a09252a8571d04089813aa3bb08148ee5427a84e1422a14c12b1edd509e30d873d226a44648c554258cba0d42887c5c1221d50861169420a847012c09d542186160d2a274c3e707c613a2a0fc21707ce19742c0541d86160d32a0dc81d2499443e1ab910ea83314d42ab54178a6a146a9c0c043011d4c4e399873d0cea1af27eccfd9081a3f4a35ac21504262972358c6b50e3a1ac2964d2c904c64d72524ca4916a10b6698982d905b62c5a97fd2ff270113b6276941709d14f9e052828c95ff2bfc16d82d9163d2bfe5a882eb15fd4bfe15592fea27b44f49f354138d9605a437888999132065a524ca49169d4c4e5a482eb15f11e9e95d81670f4d4bfe82582931fc149ee95d87a78fce1e9a934c39d06c621f2524c6671691291652282eb05b2294a522ca4505b629228a9d15305d60b645a7515395fa0b6c58e513d85260aac82650dba1c24bfc86d511da2a644f4207911ca30b030c235406ba4f601aa759d1851d65272e4e582db139d446e095819a816727b4059426780fe099a824d3c50d5d2bd60cd88990ded27b62fa863893d72bd44f582eb05b227da4f5caf513d60b6c4f64af585da0bc416e8af49e6b04ac3338f34a0770c1c8df4f99a092108c81d4eb5829e0d425c9c20524e905160a284d89307036494f497f9f320a5c75a40b387aa02ca3ecc7d91d460a4c75d47d985520a5c7c44769852e3a9a314c5c10c511aee0348482844307ec93440b3a83a02cca0d822108eb11d453b422181661ccc110941913e911d617889d481670884059859907ef1cf439986bc816702cc16d941b04421ccc1fb8475283214149fb45438a0a140460044758a0a2d9a1fbc0b305e2506c88d8075044216742cc941318464fdc1fb847528160504a108a0488eb0e742a18a3687ef504419fc36306aa2e4a087c2a7055a3ab2059d41b04421664399873d016613c428286bb17a902cea0d911b044216742cc87330e7a504c05986bd27ed02ce611861b1772285474582bd048201d42fe941f2842026650a80cb0a9607d44c1897f16fa4c4c1db814125a61e343c987d9102e1dc43bf833f08ea11dc087809901de0fdc03080b30ed15086a088c22a83f0d74137822d16f9099e0a18267239f473c0b0541ba83650767e68b4d01aa08843999414a8370bcc11085990e661cf435e941318460884a0d82f5139d)))) (q (q (q (ReplayFast.packedGroup 6 0x458e8c48f3ea2bf103c20d907ea2bb045c09d4f0f881a3c3a88cc41d207918ae3a8862aa21719ec35e50f58ea218ac92a9262994302f4a034c51a872328255fd439029e4fd4a0e8c5091331b2c0b4852b0a211bce44c86f294832afc1aa8a40a1db14fc23550458a0a4b4a7e7c50500fe057a319c52d0c6520c641892b89e6b011408a813a9e4b14e49394e8fa7862f0c1728b589d1704ec1964e85880213ba64acc95005535460218d509d0747c40774123824612aa4bac30712ea0e1a739c68506ae29ba503d41f26f1275e021808a939b275c4e6836306ba28024ebca1713ae0d545034e5b83b2155a535c1ff0ab128ee51e83571475296e535835714b52366a30835711b136761f283e108c932563a08bd982364f22427c17d109d2e7e1019260852302a41484b7f842e047c8c54b6d8e9e0f2a30ec3e30c39188e883862322092dae5b586270c463a125b5ce830c4a3a3a30ec3e50c3a2d9e06b848294df1d3c9854a6594ca0d5c53b433f867e29ba5b0c74f261d2d2e8ae86270c4a45aa58ccd9d26b52bd657a841f0856395257ad0f70842397255ad10b21ea108c72d42918bb60a42559c5af07f92abe0ed91c894a72f5c5698399173929260ed94468c3b15cc30e4a45813e02740f649f7809e031245ac06d0801182e34183f31f9e136a0cec5db0519058e73982930556413c82284171c5d057605481ec813302640ae819d0e66058c4ed89f4833b02640ae860b02c60674522460b82c64dd405985090c724ddc29a87330c1e1cf4a0a845f03ce034c07e8e77010e13bc45a80270afe12aa0aec16328da05721a8c2ff23a90bbe0ec92e682bb05741a882db0e66058c4ed82ef0c162f524c3c30718e625d60f0834c8c170b6c39989db15a62f0c30592a117ad182e09581ef0e8e0e84333852d2826494c29a8bce82bb4abc0b192a106a20b6c0ae873302c6276c5ec80b3130e26245808ad503de182c04c873d04064dd498f945916fe05049bb860f1776033c2a5898713122c041dc853513ee2f445cf816924f50576a27815c928b008409d48b584061834307873d1b024d8407e81e701a24efc45a4943a6963f0c14a8f90916b13bc1f3860f0e821cf4580814d223250ca0aec1630e66276c0ae835105b622d49578ad6916b05741a882db02c6026405982030c164c7c9ba83b90e66474c27887470c1e1ce42fe873d159e2b3447f89010cce152c580945915720d7434286af10fe215c9c186cb1586250c568415d82c61ccc4ed816326ea13c49bb81ef0c1e0d4416d83b901661cf445a898d13162ef45e38b010a96033c095945917020d740a0815d0f1a1dc40b4853517a5250e18793ea916b0d4416d80b30132250c0f7816326ee14943a388b50406182c98f8535128a29240b182030132182c98f818506a20b6c05992dd0d022c04108802712ea04ec79a4a498e8e07bc4be89770256199ca094945a6ea1cf44fb8b9b128a28461ae946a916b4aec0b388b50fd60ac492d4945a8b22db24a1c60b0c1a0e341ca83a1131a262c5d094430b010d460b1835101320bbc4a1946d1561250e1a882ef0132250c5b492a102c5250e1a882ef01322d641d082ef01320d445b3874703de058c399852d0256199ca098b610a6a494a1a8c163033a513c0b1809901660d448a98943255e2aca4a1cb6b169e25144a18b010e7a28449ba84f128ae2d6a508c943128a0d54a248b40941b076ca22435186a2058c04c9377255e149429a8ab515562ab4557874703ee0e7493486670d9632521a8c16301324ddc9ba84f10a4a14d45068b5116ba2d943a7836306a128360f78747074228445a48b5724d205a43fb87f10f4221dc506819894231d1c0f7812b0cce24d4a098b4a93ef1ce4399830f0716078c4e5d4150c7124d61b1893482c702640b183d5093f272c16e82f114a5058e04c816307aa127a45ac3a1257620c68c6937a893f02cc39c8733184627f445a82dd05b6286445f88bd0e8e2c0495789df074207bc507812b0a5a199ca098a130a6a155c0ec851f093e12544188a10916b308c4fe88b513ee27fc1b192af13ba27e449ac50328ad22d661189fd05e22d443a392af15560e8405a86390bca2d445248b49025614b457a4163813202cc0b18c231d1622d41788935126e2c6245ace8b0132058c61180b3116a22dc58c4e8b8132058c61182dd05b602cc45e88bf16332c0433b8a798bee457a517c019080127f651789fd05e22d3a517c2dd05b6285a506c2b12629232e1f3936f138122460ed834c8c3f3c9414c8f2c85df026417792a10c3d20ce14c8ec68c3f187c16f809905e61ccc1778b5124a650b42928535169229245558b4b03de0e84095920502d2226240cc5db0515187e399809913b60bbe30f826787aa308a0b1c73326710266059861107aa02640b18a7705e20bac4ea8a4d0c2223b4506416381320f54308861b01660bcc17a8a79139e4a84538848b0b8250f49ab8a7a8133058c950861105de0f549fb8163013202cc4658819226a3f34308873d0e721ccc29f82f1144e4fdc2828833145e099c284855090671d3c178883306a249dc4f34351873604ac294939a84cf518c0ec927481331844282873d1f9a02cc4658819226a20cc44886190c360af42fe8bb9142a3a2c03f826701322f2c116814f284a0d4420083130aab006406e929e82c7) (ReplayFast.packedGroup 6 0x10e2325c64b1b8235f2325c64b009233546e291970b46335c1558d2ea8bf04640154c4f8ec21542325c64b189d370620d8dc08c9710a46e043038c960c0aa2cc5cb0879206640c93ada75a1212a2ac3bf0d1e1d0a8d6c505235951161789444a89f18448a454018a0a500298bc073289d40f634686bca0731d84307855703ba121a765c0b30c7925fe4bf82a905263b2a7ecc039047d388681c903d082e3882788d3171e223f62a27c5b708014c5e7078e030816381297ec37b262d19660b392fd2571195632c86550e855126327864d0e85511e0f883a1016a0662a22c1f928870e741e65441826e04e47ba543383f20bc41c783cca403033c90054298d161a242c05427858a07443f98791230d4b4e0fc835525ca4b4a2f6c75b0bda1a2433986bca4bf07e492f5365871a47da92fd25f01e54ce630793198ec218f2474c1430d061d3c16287f30f2220ec44088e926ca12fc357518783ea4c62318c7270c613df6273807108051ffe26791bb0ffe14ca71ace3526710926124918704be094c7be54258b661d0aa10c46719aa118aa0ed2ef05aa186c5595413a6fa00ac7ba806705a9503e58e89f305fa2cd27fec24304ae3ff28e4c1f9079936e60fc87511b720f328d9c74d239104b601e821b236604b2305c83d103a182a666c599199a17ea9fec3e507c215e42b585fb08c101b60368480a467420485084cd1e79283e50782f12465283e9fe8a0ea80f0bc451a53fd85e6289a919d23317854fe68ed8bd4a10f15c445a4f1b9e36421c85b84d11e814fde2b2856f0bf5092683582491f3901b6201806d09094fd659585c116514fce2e085c316654fa68559089097a3d0a9e6c5d50bf54f2617c8603091618c2994c7390e5e18da3e3d0c120e1071e39787372215070e16d838f04f61d4430281c304fe071c0e6932883871f1c3e287e70fde0dd40e19262a7531d742ac51498eb618f209ac597097a04349ca412f826a000c0974a9f87262a7a0c8c18d03223ce286ec3e322912c2e5508b1f07322c2a578c39315e1436e770829d2031433e86d90cf21aa101c86e4cfd8b1a33f27c1ceb31f0538c62ed8e309cdb165c73651158daa44529a5c69328394a6e3499420a4ff0d74a0752558c124a6a928c69927e9128e2db93e88293052425151e9a6a241b47ce82b71d9d461e7fd82451f5916962d885a49fef166c1f7424984923fda8c1d06320bb41ac20d905ca2c7103c82f515d86be0d8454651498b5e160286cc0130036023a7f6c04720953e0e8c18f4f230e0a747714f159f063fb478a829d1fc126c64d889bb092e26a2151c2a321b143967f7934b1e3d0a8e15c82a3056a3a7a86ccec51d4a0a7c75e4ec5856e3b12869c015003a023a7bbc0691ced1026204841f08324522257c4b30962131c2578f76a1070114a15504d880e106c87f484982c249441e447ff90921ffa05cc18d0266002405c4effa106458c77f504b8b3a088a78dcf1b1e8e132c79d4f1b899e13348464ead9d5a3c6a7f6cf8320952c0e1ab8b029fc7080c8f44f9381aa03e2718c5b127990956718906b04aa3fda7c1cf83053e49fa7c1ceab054a3e427a7d183053e461a762c2a505723e2a756cec51f260a947564f1ba09a3c6c14e8fe895eb13740924ab595ea2ad2317c62f24c53d2e835905d084638c27a4c08102c13cae6ea840b1bbd17162e285c3180113e60fb84f88c5f49543174e8981364ea270acfe31e5612fc7f64dff9e923d3c25d8f4a9bf30cdc8ae832e84c3098470a8e0f1bf2094c6ff4e159c2a097c1228e169c2b3854728426184c209a4128825d1f0509861308f7f04aa3ee2130c261048e3ff2736c58f0b123fba2c8c58b0b22165c89d4e658b6208ea70ac2491c2937de6fb84d1097a43926fbd0d9097e434a6f5ce651bd637cc25d8df69ccb399426884bd1d11399673684bf1cc94f163108e44a787405414f90b0a737390c12f8dfca1073bfc25f84d121054e0e322866ea6f3125c0958f6c95ef0b6c57b50af9c8a37f414f8e1aa123384c6fe82451c6138d68488427083238d2848ce3b0842420271fd0911c7e105c8575261a4c24d8e71d90a308464202930d261083610a471a52619c861074844511994920bbc0808dc3116941fe83f8e431c6e102c71a507fa6c6105c211907ea1a319fc33b8b009f330e449304e4da1a2393421190e09c4f3e647108e2d0836389a7cccf99085244629abd3571cba395420d8e58a6af4d5c214842321e54d5e87b841d22094d361ab8a5ea6970a748274ec5853e3b12842d085083642ba0cec2cb03394ce684f8e3f083a421264ac21719294c7e1528ece82471974091530f8b22086a985d10d084643e2973d3f305563c5415493f2a5bb3e9493dc2b71db145b68b6927b212a1024844527b8826107c83f501ba03649ea807cfad20320a7c85c4fa39f460a7c8075171a14a404414f8fa4a2bf45c48af9089080e42528b8d081211e102c851501ba2e2406c14d8faea517402c152907aa2e70a848b9901aa4f7402c83d829f1f3d49860b38ca6a4b7084410e802aa3e30d745bb50cfa1b6106c20790ce948347c4520524b8fd21f2c64e520587360e3c56351f186c628ea8eac27b193947262e08630a31b1ebc422518987c639828b6d0af2122102c8424b3f85b60d5459f516b8ea20b1246cc8d906c65182317c7510c5d)) (q (ReplayFast.packedGroup 6 0x11f46058075073e359457445838a8e15246378491145501562a585470a92015422a84530a6a2f942a68197180e12445cf8a2a832f151c2a4854b23522f9202ac5830016101c6c4864b0a6a153c02a841d0a82002c26e85bd032e20322dec4d10976327c79a8c3e88fb1ca40e481d30e4246ba053c73d08f213ba02ac53500aa192c2a585470b7a138423e844b17ba0044053854109a232e460b81ec88fb16f426e847d03d61d04243447d8a6a16f427081ed1b8611f406f84dd0a9a195425580130116101c20e8c368b7b203429a800b0c9616f40cb482189ca11ec0f64197824e14942788547039e07240e987210a0e150429f8a8917fa2b8c5ff841d02b61e3c3ca879b110e065ca008399170e40ec5d348118a96151c5ee480d8016192c6d28ca3097612644158d5e8bd7107462445bd897636922c1c00b089a35d2256c015004e04ea223c01112890156223805489271d5431d40558c96152c2a384430a0e14fc5ee803b97de199c5f8400b80aa00ec2de800b083612b46318d63083618842a58437101a10a44108c33092601a402191ca895b01542de864b0016106c31085870a9610a461982b7196e160c6a186a50bd6171c25688608bd7099468b44ad904636ec24940558076002c00183ef08b6465c02a8c2508520adc614403b807612b400183ef18d512b621480030c9612b426783ef18cd12b6325858700161884373882710962134432887923a100ee2de803b0c96002c20d86210b0e30746b8852f0dce35b42f58d6b085212b461945bd8836000c20784291ad20fbc61b403b884a106c6b780031881002e408800b083635e2005c8110c96218c01d845f08ae106c6b8840f085235a4619804300d216f40058d6d09ba33ac64885af090a035c045400b885230cc2078d690016321a2dec4b70b7a35b201dc8631022192c20d8c63085230cc2078d69007631e2659c40f1ad1321e01d8cb6990310a46194c799afa32da256c06909ba33ac6488571088211ec2568121002651a263ad3930ae233aa638c0452585218e4088425083635ba408c86308ba11642278810988310a41f78c409023000c40883ef0c9631ac267842918cd31ae2148c449023000c1f78811184b10a4612481187de204466b8429187520461f78811109610a462283ef0a8e14c40c68c67a71a309a43ac04f232d218e00183ef08523132416c75d0aa11eae2eb85808137152c2a3809b0ba210fa3b9c757279d16f60348c1d19d613742b88c91094a486c0bd8013023a022c1018dc28077161c68b86271a861a94132803b0b06171c42e8103104a16f46b68ceb09ba15c42db84a92436339469a8105105916f62a385490c8a12fc24e8c9b02220c7c69a4583808e01a42d58ce504d6023a01dcd43007635b43228499104a21d4625403b8a9233ac26e85af26322fe2005c00b0932209443a882f0f6e191403483e3183a161c69c8c9b011635f463180f701ea345c8eb829319f1002e24c882510ea20bc3db86450b0e01140238c9b1a7232da001c64b0aca00ec2cd80031b7a103c21484251b1a31346d78ceb1b4e168c2cd8cd31b7a002c6db845b19020aa4695400b8c8a12dc24c882510ea312c6a940038b46000c667859b0ad2159c00584510b05002e6cb8437102220ac42582b51ac2002c6d285bd1b66119c41384cf053e328c684922d24ce36622dec45b0b070adc63e400b8a8e15243228499093a12fc0888ca3063634ea001c5a30b06103c21484250c4231e443183ed0a5e000c6c98cbf08b60adc63540038c8a0f7c2a385490b9610dc2f5881510221dcc37487b71056126424e84bf0016000c08287ab0b7a4c3c6658cb32796321a431c6210b46159c2c185651976218c66285eb0dce31c415b845b18ce30946758c74998b30ec6c88ceb1afd17ae2e58437233217aa638cc451b0a36ac67448638c42363c6c185cb086e4d14405919f10c60adc2f58c71053e1b9c22d8cfb1a0931e62128429081e114463c85650b4632ec2b48dc0997730a465d8cc719d633126e0d461268a11046e0534587fa4efc62084dd187d37066e08c41187e13742524dc199d2370415b8c749b8313746e04dab9b4213746d54c7988a2168c297844d18f20adc6654d39807a34e26e2c01b027535f61548d169ac711546b5403b8076192a66bc54b0a8e335a632c1b125e920b619d8d62904f151c6e244998a8e15243228498807715b42b585830aca151c2a48827083a106c20c8407189230846d68d89277e44ac0348ce909ba369425d8645093220ac400882d01ae0fac8dd802d0076328c63e946d1af920b6045802d07d5209e2b285470a9235d42078429084a35a46198d6f00d233a426e8d6d0c8a209c048808b048200b40228047193632dc25f8499105a2112413cd75081e35a42148c33084a35bc2b28ce909ba35b432293bf00d244ac2a580e301ae319468b8627268a209c4108492a68b151c2a4849d020a04349a28c9a9a7334e44224c658c8a30742b6856b0a8e15240c281fb03da4b5c0168045193612fc24c8c65237136ee0748d168a5f151c2a48645096e14bc6dd84988a5f151c37384b70a5d51be051802aa8db291407b89d6a8d3080c04554638036486aa30c2b718cd3716373852e9b830adc6384d7d805603dc089409d813a028c24244378a96151c2e584369a5f097c9c84cd7812a) (ReplayFast.packedGroup 6 0x11848e984650a7e080c060942b15da304c09585e919490fe62cf9197002a16020e0c54707f2106c21485c11ada30cc54981c123a6420c575812b19350fe66ba8da5083a12f425a8c49194636cc022854f23a650aa1bfc5c11ac1029e04d816109da000c23e80a703fb13740a440a78006026c0b0847d014d058630b83f9090d029e0538479029314bc20d8cb2814f13b42438149077e05846ba8da5083a029a0b0c4ed090e138c1df87430bba0fec04d8003083610a46b68c330382155c37d903b0dc1052624383fb09da141c0a4841b085235b461981610383153c1018d71011612e40228c9a82c313b424384e3083630743a185dd09ca026c00185470aae20849dd86fb0c6a35e43708621266a0dfc5498c0f15d62e3c60881c128d505266ba84ed090e10746108da5014f312425e84b5194636cc022854f1042044c0d1813a813713b4001809b0cea000c0b080a703fa5122053c547000619442bf857d0c1e11e40538c0f0292076c24885571462111422a844d1fc6462c9f9852e82c31c840e981c90a8e1ca400186510ca613c4330816103fa51243078479014e30d40ed85570382412454985c1089a14ba0e0c1c106c60d745bd8b8f13b6124450141fd8ca2194c32085470a92001460f8c19022212744178c1b0fae33d20b0c5470006194c27881610382000c3288d49097a12e46a1844d1a9907068df8a6306ae29d44ed81c113a6124454941618a8e04ac0b0836306ba46fc5bd81fd1579058600186610e52151c0e481d30e421abc443879502c2461c03a91d313ca494c22a8fe2813713b48cf84850c1e000c29d86410a8e19344db89b90a0e303c20d84290b7e16ec04d86f3086e35aa379c641271630ec21bc5cb258a10da04dc0030a7610a420d809b0de514ee00186510ca6190429d409b800619443298641083610a43c78d350132026a326c0030ca2194c320853b0c42106c31384290de61e3c69a809b813619323c7c6510ad24e2c8cb8459187e014c62284b9184d19362a385491ad635b46318111093a466c66b409b8a8e1524326845d1ad635b467c8111093a466c04d46f39af24e2c626464da64634aa29dc5470a92365c69d8da502221274414880f086e026c66b8dbd1a124c8c63e44ed800636c429d873d09da194427581db0ab113b639e8613000613b401d859f232e005486e453b8006121424381e907f200ec23ec3e50b3e465c00a847c884f0f942cc87aa83d35124328864d03d213aa0bdc0030b3e00ee01d8d6f084a35d201dc41b083236b2005c17b0055000e29d803b001636b4213800b00060fbc624452383c611ec29146bf86ba46b232cd3a90d1a5142325c3630a0a208a2dec7570a7e154229dc03b001636b420c8d748a431a3435f447d88861602217c48109061cf41e9c1e709dd081624084830e724bca0cbc1812531015629d851a807701542a585490076065c1e982051b622f6a1e9c5830a9615246d88bea840b11f43ae8197257e00ec02a84f10a9615241e981d903b607742a782050a42147439b8739095212141a68a7f15b22ed45c1835528ad0f4e0cb847d0eba50620cbc47d0eba00ec02a87250a96151c0e781c90e4215245f28bf71522467c5af842f0a8214942a7853f15d2302c09583d317920e7c31986f30f3617943f88197079a0b9c60343d38a8e07242a483d307460e345d5827b0cb1160e3ab880888fb00ec325847d0a6a151c2a48c090a7e2fdc3338c0a88fb00ec21780551b4601549339369007613c400587290a9607242a48be9174a2ed453f836314de11f41c9807f17d64a8450e403b8016000c32585bd0b0621943258003001613c402a85070b7a218c2a385250a9a14d42a0803b233e47ec3c786670f262a5c577812b10460d8c0e08bd28f1f151c0e781c903a62a545768a31025601fc0ad878f0f3648240ca48658c96000c00584f100aa141c2de88630a8e1ccc8e985830a9e14d401d919f0c1e1e4c6078a9515da12440958a311946035ca1f47938016192c2a38667152e2d94608879309222f4c4ed8a328077152c2a3803a90c714fc2c148098a6e396c88a45bd8b7a15342a78547101214d44ed933f10c328942488bfa901316f4283800b0a6a20322dec5070016152c9b4880d0b7a36c45f045bd801613c4283936900aa203493387290a9607246d88bb314fa2e8c1b1847d14de01fc1c98a1b25422f8a24cc60f0909015602a800b0006192c2a585490b7a110424c858317b5126624c85bd0882015400580030c96152c283858317c112662de844100aa13c400580030c96152c6d993690b062ecc53e84991011209e1af835516662afc5c848238e5207240e9872111292036278854710222ff45448bc106c611f403a807f250228922dec055085e4da42de84f10016000c32585471b66160c5fe849915122f04404cda506c6137423e84111b1114be6c484071ae91266005864b0a5e12646de882b089e115c4008d7518fa164c9b547938e520724390836305ce1acc579916a8b7b0154283842e8b0736cc26584cf1aea4e34651442f89e2002c325854b0a8e07240e9854917ca160c603937725da40e4307876114562ba41f8855703be2a445fb807f0256056c3c98809085e12ec2658da10caa12922c1c5490a8e4da45e4854b17ca13c400587290392160c6048491152228ac1b192a114de))) (q (q (ReplayFast.packedGroup 6 0x7241bf417b8a6a4da401d809b00061984394854b0392074c39082c70a0e05ec5388bbb1766070456681d502560d745bb91bf20760c741918b99072a325a0e0c53500760b1c28381c1000505ee01d82c70a0e14d4001817b038349dc95f81770a761cbc28f868109ba11e20bdc03b058e141c29a93690136000c33087290e4a152c0e781c903a61c840bd81c117c22b7c0fe8a84838314d404d854b039207045708a3f06ff0d8c1e988890ff249a20e0c03b0a0e4da4278809b00061984394854b0392074c390837f14fa2f8c1b1839f03810dfe33087290e4a152c0e781c903a61c840fe8a87073e15fc2968a5f1aba09f618e91be83fb11ec13e417b8eae00ec163927503b205fc26f84e30b060f94950809b0006152c0fe837f02f6240c4f090d109222b721bfc09b0006152c4c78a1b21a20dce2488bde83fb026c001854b11c227448688491150505ee01d82c70a0e1d5c93a81d902fe137c2718099094204ac0bd803b24ea07640fe817e82f705ec64742c78a6a4da401d809b00061984392854b039e07243908549132a264c5ed8bb50a121d7463791d314fe287456c849108f62f9c5f590d1193109f65f18bf5177a0d8c0ea403b800600ec1b98535058e167c2a9855103b21d7466e827c86e7000c04d87250a96151c0e781c90e420dcc5ee87cf176e198429f854117e22b6c23d8a8086e7152c04d85470f9e2edc00186610e4a07243908553244615441018a8115b61d743b08757143e2fbc5f68bf105fa0d8c1cf82c506e632a2163c7570a6e154213ec51f0e5e15420bfc5370c7d002e0bf800a83d3010ca3741d58256140c824417b80a604ea0a4c75b0eaa1a0204dcdb101361d943ab8761058e075434e827d0e661cc4001854707f21a042b5859f0b3205ec2a681490c6a14bc8df903b0612048c18e81e907f610dc1bf8bcf092211842358a13088a462c9c0437f8a8e0d8c2918a9715260e4c1bf447d84020f421e9c0030cc21ca439086af084a1ab2163c2c701361d5c3b081d50d3a09f400186810006198439485470392074c390859f02f610dc2788075218e2a4a163c09b0eca1d5c0ea869d04fa000c33087290a8e07240e98721058e13c435786811112167c2cc87f907a629d48638075086d0f4e0e4872106e60b143138dbc86e7000c330872903921c84310862508f90b1e04d875703aa1a7413e849d0005075604d876507a616ec39587250a8e073c0ea875d0ec21d5c6098bd1181e2a541aa835f17222ccc8df925120760bfc112822d175e2d8c1c9837305ce1fa43e582c687a7026c1e985bb8a8e15243ae8c0887a7026c2a3875d152a2f4413e809b00061d743ab83d3093b05ec340447f8406154a1e9c09b0eba151c3b08c0f0eae304c13e800309e2153431a86810922515c2cf859914624614576427d81361cc400186610a8e15dc2b4857d0ca60f4c3ae87610eae1d9423f84f104fa18d424e8c13181e2a545e88491104e28c4a2b926b15d9127623f80030cc2026c32983d30eba1d5c3b284f104fa151c24e91bf0a5f14bc1b1835714c514be53a835d16f5127604d87570eba000c23f86610ca60f4c3b284f104fa18d43b0854d0e52151c0e481d30e421abc4438795093a29d482490c7230e04ac03a8a131aca2b4224ec6510a8e14bc608849d152d14be39487210cc21abc44487f903920e745b645238a8e29b45d6849d8b82192c6d284b91b6509f6394854703921c842a48c0b1792302429185bb04f911fe04d87610eba0f4c23f849c8a47151c2a4838d073e0e4c5749175175513ae37892a716d912762a48547152215242a38c07181214142e08dac88ff026c00186510e661cc427581db03ce154c242844d00750f4e001865101361ccc39784410902148c24241e987a6121a04dc5dd0b7e026c00185470bd6038c0f485071b6214fc4308635077614ba0f4cdb10b7e17ac2ac81db01c6026c001854710c2183c29f81e908fe127434045eb8136151c32693cf0bd5193604d85471b6228944ed86358a8e141c5fe8a8909e2000c33087290392074c3908bc1101a0d8c21490c68b7f026c2a392530b7e17ae6d88a248b7f17742a8850709e24da404d80030cc21ca42a381c903a61c846d88bc115122ff403f85be8bbb026c2a385491b622fda2dfc363218d16ee2a3854917920d8c548457f86ae21f2053d365014d0526001859f0aca10dc67481488a77193c32892908a5f183ca24847f0d0113b643a8466813736c404d44e38daa14dc3a181df0aad11ee1cf80a68137151c04d85491522000c3308725039e072439084e31456474c950847b15d1138e04d80030cc21c942a381cf03921c842a48491180e474c307863515d217dc23dcc0b0742029a04dc0030a8e026c0ee81eb01ae36c423d85590a0e155c5188491181e183ca2493bb0c691276346800309d612ac00992b3007511fe2cc863488f71a7404d81dd0006155c23d847f0b3e113429f8cdd085d11fe0a4847b813607742ac85570d3a037c06b81eb000611fc23d84e328921d0c9dd86fb0d02167c23289d7086f10dc2f58d7488fb0b1457986ac88f3167c0a44437883632021fcc56d0afe1a0204dcdb101350706863842916c1029e29692f70c65026e0b084ed0006151c04d80a7090a120c309860f07c613741fd850707f207044de8a95181e437424885991462) (ReplayFast.packedGroup 6 0x2624544874710e21b143d4889b0fce4aea3d4c5470a9625f46d889728d8b2a744bb83e707ca256c0cb897d02d2135c4c48747151203cc49b83b910e2151c39686c50f52237c40d897891bf0f8c1f38c351292050446f497787ca0f9c3668a7c90e303cc49b83e307ca17f4304848112e5206e0a188de8d8b03cc49b83e307ca032406788bf16ce25ca26bc0f3126e0f8c1f284d7130a2a044bc89770a5a21c44be86c51cde22fc421881b16ce36d44b94871830a25dc54089790052005c1f18db10a6a25cc46f813b02560fcc7b246c582d207c473783a110e1135e079893707720f841f183e507ce23ac4b988df0a96033c0f784d7117e297c292853514fe25f4232897702d202c409581950f3220fc3b88e6f02821b1226bc8df11d625cc0c28029002e0f8c1f3937726ea14d42838977027625f44bc812b07e6135a475c3e307ca298a079ca97152a0f544c68abd153203cc4c28a7512e615ac2bc83e307ca0ec42fd85e911d52af654c8a97152a0f544c680f3130a1d24480856b0af20f841f283e7032e25f429585fb0bd211940588fff153b07bc46f4a99952a2a5c1ea898d07422402079c0f30c6318443184a97a54203ca54ac63f01e523ae880910308de441a079c3d501e52376475819711b92a4e2f4937a952327144b7899d1382272447989570c061d341da816f0a96032c36781f527bd21c642387a310e113a634684e895130f8c1f386850d061b164a48c3512f103ce36280f2950712f48b446c5917e1d8452f86c514ff14fc4c6853512fa1b2c957890102d225dc292802907c2005c2f2845f074202d4a2387990f4220fc44b85110dea04ec25f84bb1d31297e957802507c2005c1f280c508c503ce4c288bf05ea03ca438c63311bd14e629c8a5e81e722fc079807f11bd03ce45f898514ea25cc301848f019629fc079877b0f02205c438924d236625e44c48a818d1a141c2744a7f83ea237a02ac3e507ce1b5402a4a758c3629d253ec95b0d96065c4be4a7587c60f94070848894e707840ed81ba94df0f8c1f2860f091129b63ad86bc94d717dc1f0916494c7183c2404a5f82ee4c1a529c3e307ca17f4301848913211c661f183e50192032c38c4a3fa55e4ff251ac7330aad28c61f183e70282050c50f4a2b85fe0c1c93f894c943f253461a899e8e33264438c893a82e305c409b81ba93c3299c19b49b99372285c4f09317232240ec9814a1d86ca0d8453d4a17a5de4c146484a13a60a39dc16a4a038b3222520fec30703f927864dc8069260a39dc16a80d5012126e64dc809093a7195425549d1869e26f62d9869919d126e60349381173e4d0c03484010ade0a342b885651372023c02390d32702128c1f189bd128a4cf42fd8f82937b1d8401d48118b661a34674424f90223fc412749b993724d9c5a649b98eb618f44dbc60f1eed264e10193a8931f174c2ea8742928b2d347e680990f1d238616492d519e1227e1cd89e8912b44d42c085d905a5222e96b81fb03da03fc05d9194910f080c2a9845f01fd21f62e985d924b921967e282a91e01218e5298863158e0e7c5d8486387222bc2343c6870286473c94948618eba29aa2c8c651095516162c88e6d1faa16147e946798ce619e42c0484183ba0b4a17dc2fb0c4e3dc217dd1290c4a44ea17cd40f10820bec17c8a16908328d417b8bd490734fe48ed94068c474304311482f851a0a242ef8386880b16cc346840490531d6c01d482785aa4694411c0b328791eae2ec87aa904309ac111424f90223dfc1278fb890331d5431e481184b63ff2406c3d514e52026398873d0c791eae678828b014a0b523c9d1ff025d1e3e06a82d48e83022c023826e8933035c24c472b8bb23662394c75d0a0e4f3a392c38d2416227c8b946fb871a1bec153939e8df7222c7d782b31dc51bce34c8eb48de342f477282a520391ab62d082228c530d7428286288c9f14ac7ff464d8512036c40c464b97020d8c534463f81aa088231ac657062d18c606a8d810ec24ddc22f863a8bd72a642f48a9c8bbb1914086939c8147080c05191fb0e661d0430b91ab279d16fe19f8a988b770114a2f457f8e9a1fcc3fa888110da153631886b2876f0edc0a087a88a7707841c3452f8e9605a42958ca68a4707e417e80cb2452366a28fc39124ca059c99344e38ebe47d2250c76323e9127636d943088f70a240aec0a502b911e66fb8dfe886f048c61a415f82be07dc972430385b6457a088c11106050fee87b90f3081e43c21fcc123270e0cba1e9c36127fd0dfe54c835f17a90b1e2a0922283fb1a3c1a641d586120d220e9c1d31aee34541588299186231820e9cd1503a64ad46ca41d383aa34546ab92b503a633dc14b8005044a09bc3b58d331ae6001439a83bf0e7e0f041938d410d7a35ec19d86a51681075668a92b519ee07546309249052632d20eacd15256a0a5c67b41d3800a0afc67b419183223a4c0c78ed0839f165468093828393043425f81c18c8a126a0bdc17703fe14e40dd40a78e3a1c6c24b84d90a22210441c409b878218643a1403b960218f2001c5490e42074c0e481cf0a8e152c39287290006198404d803b02f62f94408850715022fbc0e08adb03aa0d8c5db9369014e47dc3858bf08383152c0bd809b0a8e0704a2e8bb6838300ec2a485470136152c0bd8be50a0e49dc5f88bef1502)) (q (ReplayFast.packedGroup 6 0x199c2939138840b15f42b58681028a193c1f083e307ca0f9c0cb820512de257c333921489ab0f2c2be856b0d02193c1f083e307ce135489991130cce11bc4ce8a7f11d6234424889c489ab0f842be856b0d02135c1f283e3242a193c29a84d50d9e125c4cb8a7f11d61abc46446cf87c20f941f19215132a29fc47588be8d5f12444d844d587c60f941f384d5085e26344ce89051422238a26bc3cb0afa15ac34081450c9e00a400b83e307ca0f9c33384bf12de065c4e08497136a10bc4ce813b13350f2e2be856b0d0200a41f0801707ca0f9c26b9121224a12dc25f83cb1eaa182e2a0813a89af0f8c1f283e709ae12ec203914089af15f42b5868107c60f94203914287970f841f283e72246455c25d915887331a141ab86ae828b0e644e483e307ce0ed42a092af186a26cc0a28a1f11c905164e483990a8226cc1f183e7076a30d429c864f028a0f2c9b4805487971b341e1839311b20f2c0fc81f711550f2e333874709d20f2c27587f30a4e22042b9942e873300a400b813b0732241c2be856b13921a0432783e107ce234c26b88f906ba11e226bc3990afa15ac4e48681120e13a43f383e307ce30d428443b7935625f449c4145873227241f183e7122e051461a83b58a8226cc44d41458c9e0ed44e489ad0732245c26b89570a7227040a2836f0a824abc4d98a9111a105162a3895b09d20f8c1f283e714ea23ac4a389c5076e1d3442d883d028a10bc4da44d787ca0f9c36386cf18a627021dbc6090c0a267447589c48733193c1da89c9073226b4305816709d20f8c1f3872d076e1c843a6874f138a03cc4758913128e267429a80cf13821c644da8c3512ae23cc1ae84d703de04ac97d471989d21c64053472d87ca0f9c36386cf282e27021dbc64f076a27241cc89ad0c16256c1f183e507ce0edc4ce8a7511d636c44a389c5085e15244e0860514be26d21dbc64f076a27241cc89ad0c16256c0b38a31138a244c29a89c1076e251c0798631072225cc46843b78a96059c1da83e307ce1824067872d10b61fb444689b5186a255c47981ef076d28c62a5864f076a27241cc89ad0c16256c27483e307ce180c396885b0f2e1fb451888d1136614d44e0888d136a30d44ab88f306ba135c94b4a318a96193c4e4839912b60ed4301816703e2032c8e1871989ae23ca305c95b09d20f8c1f283e70a4a14a44e093070a3636c44d9891303c21cdc363899d11a22714277854b0c06123c3a689b50c16216a1ccc9c9076a193c1f183e507ce1b343a383990a4a14ac29689b3122626844e188c313524c1c28d8db103c2078c39b89910e32294c277854b10b6506c4cf43999532239454c89c30732193c3a386cd02ce0dbc1da80250af20a3c518893b14ea03cc4c88a6b12e6152c3f788c310ae03545299221135128c651881ef02ce4aec3f587a124b2511c4c88a7f11852a661cc864f030a15f42b589c90d020dbc01483e1002e0f9c333813b1ea20f541d84a5fa86a223244dc4e9003e005c284889a943f193c46189a9129a1afe3a685c10d7d270e32783e307ce270a4e4c3e107ca14fc54c8462828b125c0a249c38d061a1450f49af8c0618144608a75116d26ae3018609128115ce1f183e70d061a142b9499b88de26ba477cf7309763d5a327c57d0ad6193c489853f0d0223ba489d37714bd23be32792af122623ac4cd89ab00520f8400b83e511de04ec0958985135e26fc7ab846f1ea926fe25d84071ee526be1f083e31ed212ec7a9498587c60f941f38f6b1eda11bc7b1464f953a14fc4c289c907422a7429f89c90a6a26fc4d78985138615ac2bc83e107ca17ec2f484650162193c0f788ee953b0f841f2846327fa2a66012801724ee4a840624a9580fe22e2279c3e307ca13ca4adc3e307ce1a0c4ad47d98fb22a5254bd0091f3a0a7c8364a95a0123e7414e8ece95130f841f1915e935f1d243a389c281df1dec07745498a92151c4d74a7f87c60f945b34a7d8bd24c52535c363276526ce9bb93fc91bb0f941f388dc931b0f8c1f3894b186a26524bcc4831181135e1f183e70286050426b495b8d0a135a49ec3e307ce24c461a893c91cf182462f4573935e30d44a844f381ae1222274c4f309e215f42b585790ae6256c27488e7133d256e4bc84ff12b626ca4c4c28d1f0513ce27d84f311c9256e4ad898911c9256e27884e912b6262628084f109d213fc47748e78a02239a4c2c541122525f6302899892f326ac28288e492c7258c0cb89ae92ef4c94999497385e202d4653495b8a0a26aa4a4d13d27863ea2488c639122124de2cb93e48faf164c32381110fae21ec63d49018d1e0d2a46fc0f31275025e0ba838280bb025c02e48c5833607c474148bf93621244462489b81160f841f18e6690e30e341e284e300a9206e49383f3124114ee183834b06921cdc29d47e787c20f9c25891370f533de425e916689af255c61a89b4849f17947a74249849e092202ac05509ae4a844c64055804a005c02a80c509ae49dc4c6405580aa22fc26b898d016a49dc480405589ae263402a897d01e61ea474883e507ce1f9c76b850d1db51f9e3f380f30f523a4476f47e789ae14fc4c647a989ae26341f083e50bee119426b898d002e00943d4854501891ea626b8a6b131912be27884ae89af135c48086e30d8b150451f44d792ee03cc49b83b909ae) (ReplayFast.packedGroup 6 0xf8c61a8549076629fc4cb898d133a50b44828e6f02d246c21dbc1cd060e0514347898703fa08140fb80cf076e240411683e307ce30d41eb83f5085a05141838901045a0f2c457442d828a1d740f381db285a505408088f71212244403a8609091610b21fac1450eba230ca16890687af04f41f383e5032e15240fb83b307ae05a43b887a50f3220ec217852b073e0fd431988c2885f13a44da89ad092e514a1fac1f7076604f40b487710f32079c1cf8199016236021ebc029002e061409d83e707ca065c1b783e107c610bc4d0812b07e63d4c7b0841b1ecd0ede0a2830712020f8400b83e3192639820e6c14507c60f9c61a820506be0f940cb80e3039a11b41db8307120208b449589272456248c40d807f092e39c21dbc1cd07ce0f940cb83e3186a15240a2868f019e08140fb835506de07f44c3813d076e24f421789b505ca0fd448483cb874a0f2a1dbc0e307ce0f940cb801f002e0f8c1db893f1276125c045807f07e639c21dbc1450d1e0c1c480822503fa078409e898707ce0f940cb80250af20b9490087c90f8a20ec3f783d723920e341db43d789d21c743a584d91382125c4d641cd819e08141af81cd028a00941f183e503fa0c1c0f081e7120210d41eb8488886b051418381fd03c204f4347898707ce0f940cb83e3186a15240fb80250af224e44cb899d05ca0fd448283a5076d0fd61d9816916e50f2e0a2830703fa07840128579076f0a341c141cd828a29d41db40cf840a0d7c0fb8355028a033c53a81cd0196252c1dbc921045a0c1c48041cd839a08141aa81f7019e0b0c4a98a7512960f9c1f2819712a205142458a81129e0fcc0a28a81129e0f8c1f39145092e2532173c3a503f6030c90842c3a89e05120e6c20506aa07dc1af80cf028a005c0fe8307120208b44598c931491033e0a283cb0d1e07344c380ce839b031c0a280250af20f8c1f280c9019624e40fe830705cd033e1e580c707ea073453780cf028a1d6c06389ca819f22dc06788c0839b0f2c0638145004a15e41f183e5058622dc46689af03fa0c1c0e682e783c2122439c927885870f2c1f383e5032e0f8c53f83b7039a24e449f893d128224ec24583f3092e45120e6c74b028a07341f383e5032e033c4cb898d133207f418382e703c224044c882250a4e125c8f78843108e1f2c3fc82c3079a09e41c6838287eb0514012894711a2033c0fe8307133a078448084f307af1ce40ce838a879724c406480cf117229fc4a543b58d1e0d3a102c0550746138c0a2c9c9028a0ed448b83d7079608142be856b0d0200a41f0801711e604ec09588ef13090ed60a2864f07c60f9c1da8541255e30d447989b3138a255c35f88d0828b0f2c0a283f50a5a10d423983f50a4a244c1e5852d08e20f5c10281450c9e0f8c1f3890d13760ed43018c3511ba18a44a844738c9e15f42b58681040a0f2c333852722c2193c2be856b0d0208141e5866700520f8400b83e70a8244b48ad84bd02763dca238c3f50a4a0f2c29386e50a5a193c333874707ae152c2be856b0d0205142748913086a15cc4dd86030b8236fc355443587ca0f9c0cb853911f90fd61e5864f0cce0f2c102857d0ad61a041fa802907c2005c1f39161225a456c2a084bd027626fa217c3e507ce258a1fac3e322950f5e1f183e507ce0fd421783d687eb0f2c2be856b0d02193c1f083e3133a199c88e43d7879608140a2864f0052005c1f283e707ae199c4b789b511e6065c1da89c102764de448b43d7879608142be856b0d0200a41f0801707ce44b48ad84bd096a23bc3059160879708140a2864f07ca0f9c4e18961135a065c3a389a10a8e1b2c1e583d7132229d453f88eb1276230c4d482e90c0a170442f43d787ea08141f283e307ae44fc205915487af0fd4102864f135a1d1c1f383e5028a25840cb89a10d960f2c2a389c3115215f42b5868107ae0f8c21a84d70cca198c23891450a1a451c2a089070d5e180c303860908e626a442984d5127618c43fe80f311860fac9b5839f006a2312357c3cb07ce0f940a28961032e268436585470c9e1d1c4e1885b10ae20743f79255127603cc53588e488e30f2c1f383e5028a25840cb89a10a8e270c32784e907c611c420583f310ae267c43f8c350d6625341ae88e489af13a41f1914b08e2102c35543f5840a193c4d6874707ce0f940a28961032e268436583cb0a8e270c2be856b0d020f841f184d7086a444423888590fb60fd4472921507c20f9c1029127135a05144b088a90c9e199455b8a2b217d135e1f083e5223d1356332866320090f2e1d983b911bd081610289ad07c60f941f384d5186a10bc4a6899111ca05041e586c5120d0f2e1f383e5028a25840cb89a10d96193c3a389c3000605a40f783cb0916123449d89a90c62230a26ac20507c60f9426a899111d62d9c4d4849111851356245848d1352230c284937487970ee447342058afa15ac34082050d8a13541e58407097a00a400b83e302763da21e5c20507c613542be856b0d020f2a26ac6c5040a00a400b83e307ce12ec268840702763d8a1e5c3e7080e4532102c2050a8228fc102c3cb0afa15ac340864f07c20f8c1f283e709aa081426b86af0cce245c46585292262445c24b846f136a10bc4ce46af87c20f9c89c91330a1a243429688ca89af15f42b58681028a193c1f0896f12ce))))) (q (q (q (ReplayFast.packedGroup 6 0x25c26a8334812f0cd404b83ad02de09841f3821505464b320b7c261042e085404b91fd07ce0f8c45d849712d205bc4ac842d0ea202c4248928c892f0f9c10b8215012e47f41f188bb05ba125a130c33504c2030c1308335012e15149b093708963085c10981410286246c3798924892f08442fb901a891f3ae414d8ea087cb01f40764261866a025c1d683e504c211de00e821109690986130891e87cb00741088213002a30f410b8215012e47f4130838f1239098600e8211042600540448260866b025c9508523042e085404b91fd066a47dc24788fe866b0cd410b8215012e47f4011801523ee0f8c24b84b087c74a8404b433581c60f8c19a842c87c7008c00a80c4878f1d5c9604335872a085c10a809723fa47dc2478958838725640b388fe82df025c10b821107ca0cb204bc023002a025c0e184b1038605bc29284d9012e13a48fb83e726ee31bc19a827b12b223ec4b4896b05b607cc30285e90b8243d219ac56d0af617ec0e184d9012e13a48fb8211042a3e2c81b82ab0bd225a4487898125724c9490141c3812e13541f381c304f6085404b91f720160a8e1f382db05ba22f20e1c56d0af6070c95785fa83870f9c8fb84d912b20b6c1088215203505be1f391f709b2070c4ac82db02de025c2a090768387025c1f3821504f640cc0e182a3206d070e10a8211012e0f9c13d8f8b0556151a0b7c4d9012e47dc1f3821502de23fc47d82db259905be0b784d9012e13a48fb83e7042208540e1895904f6059c95d8f8b20661fac3f487e50f421f2c447944707c622f44c0918f12e23274155842f08be40da0e1c16f012e13a41f3821105b6480c3f787f10f8a1f943e192bb03860cd414f85351f8d0cd61f382db09d2480c3f787c50fe21f0c3f292bb038621dc3fb87a1078e025c27482111f8e0a7419a43c787ce0b6c10882152036025c151c45f0859070e0b784d9012e0f9c2b6857b042a40cc64e895d038640dc15d85fb231e12ca0e1c4d909d208440118215002a17a41518969018a115424c416f89b2025c27491f707ce084410a816f0ad647dc274809709b205bc1f382150a92256413d84d7206611dc22f853882df0f9c47f890b11f60b6c365827b24fa05bc0e187eb0fd21f9448787ed0f961fbc2898c9d078e10cc24c89028ad725ec4b2874b05b609ec4188f99056e3e2a2a4c169012e13a41f38211042a1d2c16d81f3194e3b1463f45478bca406a291c023002a12c226cc215012e084410984770a46136429cc0970422085429c8f8b206e0aac80d453987ce084410a82bf2035148e10b8215070607641c2872f25bd11de216809789d247dc10b8215073a0e8423b809711fd13a68fb8217042a262c274838f073625b404b891489d3085c10a83e709d209ec4b6838302ea009c10880151d1513a68fb898b042e084c10a8ff5203e408419d895509d2271c1b188f0878f1d2c8e4920311590cd610b821103360cd41e344f3848e022470d4335824e0cd2170c2e103e64ab2274c2170426240226ccff51f020a7c80144d787ce084c10a827b072e3fd226ac0c3085912d61098015187912ce47d80b5117512c6062842c895f414c1b89010895b1d2ca224497917a22ec1c888ac891f0e3c1cd88fa88ef262c1cb895887cf0f9c109821526fa0b3c23b854103ba28d223bc3e70d6a084c10a8f59059e0774011801524ea031410882151f0615b42bd85fa88e717947c144719db20a747d24435a6a63f2a216c211042a10b42178ea5052e3e2a217c29305523af2216c211042a4caa1fac6d50e250f9e108821307ce09bc48c43e78422084c12443e5875a12b21f1c749152501560c0805487c3085c10a83a723f9027e00b80d7077e053c34c834d1b862dfc04f80fe878f1bdc38d86f486070fcc40b883708ee1c9c91f420589ba4bba0e6c3870706177c67d41918a0a443a0a2c6b70d721d0a079c5970b123eb2067c4b1096612bc3d4408d8092023202bc1911eb5015610b82150dbe0e2a014c1f303e222f200fc01f1caa105c87b401f881a102c72e401787c6005c00f40258fea0f2200fc3e1219d005e5448017028a007c07980550ebe276c45582dd11ad007e0a2801705e60b6c476944f11ad005e0e68017040a05149b3805506aa033c014875d003e18c49bb91490c72149439e85e50d7a1c1ca16845f02760ec402a8a8905b624ec0a283e107ce21c41e382db1d2e24cc4a388f7052e20c200fd2a10ad615e42fd8203028a2a043ae8025051e005c00f808f26ce01542be802907c2155c6ce80b101ea50b429a813b03061b84181805703da0544978861d28a90c0e0a2875d002e007c04783e107c609ac52e861d28aa0c0a1ebc75322150f2e05a827b1d710b963ef87b08587108c8214205803e005c04581cd87c24622067c20506aa07340a28a81129e033c54a88b907ce0f940cb8951058624c4172801f002e022c4a684971c790b0e0a28a7512960b0ca278952858722e424781451502253c54a83f30a45033e1f383e5032e08141aa81cd12a2151c06781f707660ef40a28029003e29fc4a583cb01aa0b0c4a98a81040605444a781ed028649340b2881e87970f841f18303860624c21dbc75d285907360e680cf040a07dc1aa83b707ae29fc1e5899087af05140fe81e707c60f944bc43cb828a1a3c3ae81fd027a261c1f383e5032e) (q (ReplayFast.packedGroup 6 0x1f2c13b414b85b20abc9af849308fa2d3432d814a892727ac25089fa82970b641e2847d02962d3424993ae85b3210c1538295055e0ab47c48fbb26463a8a0a5c47d11060b640a5410f821e21920a5c09708fa052c39880990c7a2d3216cc1fb08fa454c04c8b4d00d615942b785711032030c1108aff27ce0b64340866712fd052e1df834f03ce052c5248a0d00861e92424c9ed2899211e421825704ca3f2200bc5f5002d210e7d9829305560aa481090cd26463b9a41ec6e70dda41f235dc0630d7520c60ba81b8905718243874829a37a031240fc311050e00aa407cfb122fa42f2402d2e725ba42923feceaf1fd63eaa3f5c01b13ad082e0ab820a8ccb02a433245bf867e29942df47cd97760d545c247c39f46425a3d3cfab202e0a7c85a47858b2a4e423b7c11b03d9172e7a28f27056e3a4a2bec2b71e89158e97f9170841f4a3c058857d1f4a0a74808420b8676083a0e0c005041634a468d8d251a5a070469142e1821a063401b82e10f0a04ca0e0c58d0b960f74286864510aa158c407882b03811d0607f9361024a198a38fc1790055164e88c907e8a2f0a040be92bd05a513a602386ac89af067c0f644b38e7a16cc8fd8400896339a4964939a88ef467c97143e186ee0c1c68541878212061c09943cb8c8e0cec9d191a118950d8624e8580849f166412742e380420a3a170c80b104a31a215dc03304ba073a13fd1bb0ffa040c08586472746164c8dd880510020d749dc427b86760442130c0c31845093e2ec87090bf50706a2c80090381091e2ca8cc2840f2dbc49b41c386c24f020b7c00f1b8905b61d980cb095a07e428b40ef83ea03ba0b5d411045a4a6c10e821f03aa18cc3af40e78bde17d42c040778086493a02ac67d0cea1602014d149262618a2012c1f70e9e4a12011d341110500763a08090802b164c26586e70ede21ba006c029001a0f9c01282e3048200741088015004602c414e826101ce05b2011c07700aa00341f3802505c6025c10880230426085400a88db074a03147508eb7048a1f6203bc00d07ce00941718241003a0844109801500fa02248484055801a009402a83e705c6084410a8077048e491203bc3e70426085413d8ff280ab00341f3802505c6090400e8215002a022413d8e1a804b00a401288cf001a09042748097071a0f9c1088023042a005413d88bb00aa0e941d188c7115a031445e86cb0a56093c1704029801a0904274801d0422084c10a801502dd0096006824109d200940068241012e0f9c00e82110426085400a83e1075e081c47d4025801a090404b838d0422008c1098015030a0eac1f084e9018a00a403b8167038622ec259816b263a3adc3bf8245004901de006824107ce00741088213042a00541f084e900ee22ec103c27b02dd01de04b83ab07c201dc3c08023030a0054062800d048213a41f38215079605aa0b6c0891bf905ae1f380c90046061400a80c5001a09042748211042612cc98e8893048e3ada03bc023030a0054062800d048213a404b838d07ce084410987f702d6032498e80b500ee3adc4ac8245079105ae3fb87eb001a09042748097071a0f9c45e88bb24ae4a9203dc27b01921f343fb827f0e3e50ca03bc3e704f6025c1c687cd0fd609fc39192a4801b11dc03b800d125d01de27488b107ce025c0118215002a0f841d7891d018a0f2c47a400d916223540fa84b1003a005404484e907ce03244538097071a0ee41088207042a135c47a83a9074a247c48e8003095a09ec3fb87f11c3640447c381d70f86039c03b807b02da05ac15d800d0f6a4c3a26bc8b103ea12c427483e701920ee404b8023002a061405a80c509ae207c1d187a71239207e0c286e3012e247c1d8852300aa24a236ac6d527dd12063ae8485090207742ac85070805206e13d924b25751fa629e81770fd1205e39081b88ff302b42f0828c81e303c438f92cf0ef51fa60fd91d88fcf19ec28447df81be00aa251c4a3000f467c98b40018002001c098449b821a126a3e5c097077a165c07b80f5061a044c1964197a6de11540cb40ef8196050c03f830301dd1f260fa807f234e46ca3d8c5af2849005e00b88288f53005c44a47a5802e222a3b8c017140519e600b86788ebf005c98445bb802e16ea0f4c01703d1002e00b800a8077005c01d472d802e504a05fc017017d1c8600b92d68bdb005c2f64719802e50a237bc01728811bd600b8c948de7005c86846e5802e3282367c01718a11b1600b8abe8d73005c92d46b7802e213a357c01723c51aae00b8b188ccb005c5bf44fd802e13f2331c01726d9196600b935a8c9f005c8eb4633802e44d2318c01725d118a600b8b008c3b005c451460b802e47aa304c01723c1181e00b9194829b005c0a64597802e462a015c0170055160600b85808afb15f414992b08afb3e4414b8eaa8ae715cc8bf457b85963aca2bcc2a905563c2a2b9c2a905563c8a2b5c53523f115268e08e0e8a8f07dc424453991061f62297c2fd1b71148e1cf852e8a27162c69741d5828e0752279c5070cb113a697583e689b3028497e40038006348226bc00318d9135600b82bd07ce3dd205cc037017112d61e18a40892f07bc3194471a6023f42216c36328150f8e1ae9044875b17dc876433586aa468a151c211042a45c2130c211042a11c4808416f9f0e13cc7f9409784c2) (ReplayFast.packedGroup 6 0x18428c82af09263f2228cce111fc210a47f7411b838a000408d85c71026071422e80610be5046e0e280010a3219cc03389d7244203dc08d46738a32019c0e28001085e19cc4eb46f58e6e1cbc35e4673a552019c92e872b0f964e022f9ca570be6380c2148fd28be7106c20e8e0e8a33071422e800108ae467c176d3171cc1065e2f0844b032e14642f942eb854e0bac17684888be717849078197283e0e1a21ac0610be610d22d8c5b1073a0e6c57345d3873a227a2e3c0d50ce516c65e383a1159d12264ef83a1143110be04b80b30132174c2d8411b8c224aa4021872d07821cac470817902360e1c397863c86cf2c8c17583d517710cd639e8733016602642e9943d0cf21af20cbc0a10bc2483c0cb844a862b20441eb41c5838a000406a80fd00c24e7c24483151d56106c2078ea71d5201a43f18a12862b018424482ad1f86071400080d501fa4e7c20d8fbd089e467c2078fbf00d24c5c50942a7a75e0e6c1ce8aa884530f0411441c580c207141568eb11d56106c20784291d4e3aa41898dc8845316643b881bb0bf507160308fc91f860d9c24940898e72025c02180f7010a1adc37a838680c30aac153808900020af4886825b0b160c5498290030b560cd406a82d501321a7403087b910ba07142e340618452018472f8f7722010cd6153808905560aa4782910d220e103c21491010296397a18ac2a701120aac8868293206e0aa4782800105920b2c18a90f9220e103c880931708a2121218ac41b220d001e2288006822f0cd4502410fa1fe108c72b40898002043c308863d0e5e10bc421872b011246940f1838703ba028491c845d054e117c9ab809700864c6c08b875e8113043c00086110c7a1cbc2178843054e17d422e935701421cac2ec83c1012e010c033802b02f20e1c18a811b0b02238411880f70111210e15382a91e063bf415382a9021e17d420d8ef908520fbc6e847e3889e001a087c001021e03543f188430ce7025c3394843854e10bc08787e3108611749ab872b01421f2a421c45d26ae019c9c0481fa77a3bf240cc4231df11f8e0008e19021f0a9c000810f08ba1f8c9ab8813812e204c339c82705aa17e404c86330ce6519a409c0dd13ad182e38c860a8fc7043c6a8845d054e4d5a087c001021e4c1421785d905520a9c78187e31df2166c2fd8efd23ee49d47e681dd081e09c416a8f771df51f8e15382a91e06106c77e410f85520a9c78182a9054e00040878ef9089e3bf48cf9317081e3bea087c0010fc608c41f4858b04b60aa4153840b0846107c77d8dd1021e30ac6758e9714411f8e15482a70816108c77d89b91ba106ee3809448822f045c0dd442f854e0a4c217845d205a250c20d937e8b6350f42d8867928cd1dd68cd88128c1b18e461145f3852a0abc7cb45ed8bda3f22249cfc308523802244cfc9055a3ac21b3c41b081e3ef47df831380924b0a16cc4e51921000616c8313264600043ba43138be6000616c87f90002124c7e0848908fa211c189943719f647ec2b78fc3277e0d9c7df431389264e7c0008fc90c1a09bc16c85d9051600042498fc3012e106c2078fbd1f7e166c2db92ef271e160418991be8c1b0b64249939f26864c82249c2d90c1a124c9918775891211f413b86391699183624985f381fa1222249c2ab091211f416c87f90002211c2499323286e33ec88191fb0ade441c9df910106cf11bc421836689270aac00082a91e0a000416c932100220064781808f04de17641458efd012e106c2078ef91df6166c2db92ef271e16048bb91be8913122413b849289130b6424485f30925122624482d9080e4e7a244c49305b212242f9c26f0086019c188448980020b6415582a91e0a101e8de932086cf2bdc58a431199f602842b7831105110b6600082d91f160a6414b8fcb1d4a11747de8f8505b200047c582971d4a101c7e180f706ce3f2413785ed09124bba2f6c40f1f7d122698b809f271d101e16c80011f160a5c75282991f9611747de840709123802203c2d900023e2c14b8ea505323f2c22e8fbd1f86052c2038fbe891310744a1436780020d9c7c58299052e3f2c7528fc308ba3ef420e84071c0226e47df436780020a4c155842f206e250c22e902d083a101c70f89b9205d0b661558001052640dc217903508ba40b420d903084db3b2c0144001852a0a9c00082ad1d3e0abc7cb8f951f22117420d8f8c829701a44eb405b8eb61b5c2f987190e8618342f6400180b60004069d321014a4c8c6c04083969e0b7c5ea405b89260004990802da37a09da000c6fb286e052c37d80a1051233ec2b7943705b20a9c157935f0ff20f1440c881f01c611f4421826d1c22034c007802d0096013c11f8f2d1faa0ce40aa83670fc61e243ba808300b600042108fdb097a3fa41028fe481a70abc1538fdd0df60f1418880d3046601cc2448fdb1fc211bc5dd8b7706ba29c2188c097005608fc0bc83110399210e0508289012e010c04286b7109e073240fc6fb0142210c611881f255e4c6a427c30d0055207e42186fb01420a2467d856f055e0a9c66882d9012e09b4708884f093e055479692f50096067c0e68039103e3f62427c6fb01420abc1538cd103b607747648f2d02aa127a421c6fb01420a2467d856f241a0f44049931b03b2003c13681cd060e08fa40cc65b1032138c61148198df6))) (q (q (ReplayFast.packedGroup 6 0x108c9d3811e850f000404493210bb20a2c1438309102616dc13a4309822a022414a82ad067e4c840548308867f372c76384291d850c261768089081a308c000821d043e1fe499085d9014a0a2c24e9197043e025c31485d304e90bb608a80fc84c3196c08d8423023d052e6e58ebf08463b1a08fcef9052e40b208dcf03052e40d208ac0890002087408a811b023e1834a2e88288237045408d80890002047c19f9385111a106c9d3887e8293222c43f930b0846224a08fc11b01120004409830904e9045608d811504c211740a582ec822b117408d8001043a087c04b826101ee03d41768389136e18f439a80bd08ae0f142cb849903da045408f93bf066215c40a443c5817a115c24c81c48713046c22e82ed04c20214000821f08ae0c4404c91fb277e4a849fb42ed87f64134882840b21f90b763e589f484c311749ab811b823602242068c230c72046c14a80890002087c04b845d2646103461182ed00520f1404c863d0e5e1d54244933105b9046e08d82af052a02240008261067e413c9c2841b274e40fa19fc085012e028467d82890bbe1adc44741c5829a487208dc0892646117423e82950002087410f8097038a00a404c863d0e621cbc3aa8e2705da0f1419f80bd01861aac08d433f812e1adc1c4411b9592315408d83a11571071614a845d01124c8c13082ed08fa27d40e28097017a117c2cb81d518de0cfa188c4b307ae4fdca1e91fb277d0bb681190290836409a130c275038b022417681c5081a18320e2c2ed0c7207120e6d1511ace39ac2058e78838b000423e82ed04d602241778309017a09840e2823306220c7c0e684a6862327d4157884f0a32124c1e287a8838b000410e83110d72071418684a68613087c9c792ef262e01cc8df86990d8a184c04e83090d710bb61128005000209ac14a8089043a025c22e932305da115c2068c2305864e3c977931700e61f8c30781dd0ba51036a2e8b930942210a176c00104d6087c04b842f05d90b0e710840d0586388a206c40b081a38b2217c10f00520262176c00104d610bc087c45d08ae47ec17640898112025c000821f032e0b5406e878f043a022c13a408980024e9c0878089000209ac420881990ca4c2c15888191e0505c66f093ab1e3d02261178001012e087c0cb92a90d7209ac10e88410112497490b82d3018a4c5c0ee817108b6007a409c85d1cba204c72c485d90ba43fc208910490bb204c44d4841800209ac0878295055e022482792171c5e4c5ca06410f90be043a044c001274e0222409c40f0852395a2e3c7190d79022604b8001043e08c4164822f011209ac0cb920f0ba5043e04b8001043e065c10e865f0002025c19a810f03772e4c1e885171081043e04b8001066a08bc116823104d6171c1e0821f10c6497490b82d3102606ec98b81e310e2215442c93a70be2217400fc01f021e43c2431c09700020cd4117823104d6087c16485d90a2e02241148609241e218c22c87570e25226e20b90fc90c7025c19a85d3890a0bb22e3c21d012e17b42e985c705aa1d7c44d88628ba74aa410e8231045e174c35c925d05a6031444dc1dd08be05c244ac09701aa0b54059863304460044023929f01f61272449c29920690b7616e889286c3025c0db82d5234a0cd219fc3c506c20cfa449ca0b072e286216ec2f105ba2d0c1cb8b50850f0a1c003488f8d724d64144488da06a0a6488648439086223416e8b6907422ac2446c9e7074228da445ce5f0532387a43fd02d053243e2438c3890dba001a432ce5f05623742431c04d229d19ce50283551429071e0e386728f532b4c1d0839517ae2e7437bc6d70ce5073605081cd05111b4619a865f85aa1d7c0f182d10a2e1eac1868c72866b186419a465b9c3e0a5c6e844a7870607160e282f3240911261fb865a8377025c000859d036e1ea4906833505a6145c2ec81bb0da2151430581bf0e2620e418f813708ea215439885d3141e197c2248503094e1bdc1568e492196432426e841721891bde7798dcf1dde137420b8eea836f025c0f181dd0dee06da28bc59d1991022628b80890d71122624482f105ba2d441d08aaa90bf025c000821f0052215e04c93188ba7215c35c44898ba6122242ec3c509120bd443148598c1617ea409c813052a0ab475d485799e202260bc808888eb215c179847490af273c17a8a7690ab16fc17a89cc909f438c86f84111ca5211e4e6836306ba0b7459d484385ea0b7c4ee83a113fd204e773829720411f8e34c814f148a19623e5c5bf05e60d820e2c1c505be1f2a0e2c1c515a51f2e5a1839515550d8604182df06c11dc6112800503da181c7ec46738cf61d4c38845ed8166065a28ccb6b02aa3dba249c63913ea0d9c2df4435a1de43ac2678f4c86cf0bcc16f9179169e0d861ae8b3a838b0e841ca8bd724262e720cbc099262618ca08dc35d14760e5452d40898506001e04b821f06c100060e2811b086a02840008493000e4c6c02191d30e66275c030c01b0e59001e0008007260a124c339806101aa0b547bb85ed00c2046c003800101aa0b5405992390c32071421a80a11306124c04490d7260a1ce40cb8f770ce60abc1b38fdb08de3f72003c11b000207143398061000e0abc7e4841b081e1462003cfef0836103c7ea80071fb519ce08d80611f860abc7f045199f7a001c7df44938236) (ReplayFast.packedGroup 6 0x184498c405b817e0a141fd812502e20af41f38001064a0c6410f821d28ba065c193816b24ba0b4416982250462045c360805b232e0736161829903990fee15e83e704d617b416843af857a0f9c04c86150cf20fda092c28502e202fc15e83e700020c9418c821f043a065c193816b05a20b4c11884d507aa0af41f382d303c60e240f3812505a2089492e83c10002045c1d8875707ae182c87d86090caa40f49db85e287134a241c586dd0b010bae9078468850b0f5405f82bd07ce000410f821d032e0bac1d3828504d61e3c2aa808a850b0bac15e83e7017e05ac10f821d02e209d41188609050a00041d78327064a0e221f0c12124350e260498a0f0a7e1c3c1c4875310a90f16a0483e105620f121f0ceef0d463bca142c2eb017e087c15e83e7000209d411882c9045e065c1e083fb0e0a0f8432a8581050a1ae4101812087c302fc10f82bd07ce000413a8197045e0c6419280fd25521ae417783e087f70bac05f8001074e483c0b893a708c10bae05f82bd07ce087c0cb821d05d609ac3af878f00360072175c001017e0af41f3827523be0bac0b58327064a05c49d38a0f044a045c23a86c107f637ac23c807f02aa19cc2f48f5d08463dea204c1b501250fee1028e6087c3292409242eb85d60bc41798a36878b45bc8744389886a0ac477b8e95099e3bc21b0cbc315160d545c4417187aa05c21a0cee9052e408a19fd029052e3bca17ac7b1080105c605f82f50b3a0af41f3821d032e197c0b89217262e465c7304171857a0f9c05f821d0b3a065c32f8231044a05ac0b88117017e0bd40008517074e1cac07e42f5857a0f9c023826b0da10ab634b86930b0102fe1ea80be850f3ccc30f40bf817e0a1c13b82f5067e4d3c759826f046208b4117857b055a4604360841f27160cd2156c3c1000246f404592fd002601140a282ad06660a3c2bb8316867f09dc05f900085eb02fc14382f504de4d44116885485eb09dc04c92a900861cb400d80bf01150bae50c82f517ad02fe70c80bf04ee021404380d5057a0f9c1e080f705d6193c0508597067e4acc19940bf87aa0a1c05f8335269e106c973433f8cca1dba19ac579269102fe05f82ea85db1d742ab42eb857a0f9c0a5c5ed24b902fe13b80bf050e18fc04283c101aa03dc327800104de08c415e83e702961184156853f07610ab615e83e706ee0a0c02a833282971784907805514cd02fe14380990f1e08b405f934f26a216fc31392e6817f02643c7822d04ee49741438585010a035412082bd07ce0f0400080f70142193c2cb81050242052c0c281b5017e285c86785bf05f6435c7b782ab1a961334541414b813249740508277010e0a1c3c7822d01ee035400092a107620a0c156814b0b7e285c17d84090a122d2a0b1d217262e058a157c2af05d50a1e13b826f045e0a1c8e6828704de08bc11882bd07ce0cd413b800105da485c98b89d70613083c184829305523b1c20d8ebe861311c40dd42ed857a0f9c2ec82c9045246f40458cf1008a299a175ceed05523eda157c2af05520c2477942af9f6a106c7dc4117907211d442a8116855b497406a80f72552433c0a58a16850f0af41f3833524ba0004137823101aa21f41148277045e0f0414341b7a42e4c5c78882930585045e2828117036e22741a08141142a1f743ca9186850f3604130c0f70e56193c1f0833283d700840a841bb9f2a0a5c75841b794020bd45be4171857a0f9c1e085d90596216208bc001071a0bc4179811682970af41f383c1051e05348e2414986f202260548cf080b7078c0f384d515ea479a00fc6ff0e061d0a000c01f00b600040448f5f0292011c111856726860a341434149803e016c00080891ebe05c40a4814b103105c600f805b000202247af81eb02e2052e67d856723c9007e04b8001011206dc0dd814b00b63d7c40c8097000202240db81bb260a052c7af91e50aca02cc16a88b5003d06de00080891a0e052c00080891ebe4d5a0a5c0010112025c0a581b70377011c11180b30ebe0b5400d9242836f052c98282af00b600040448f5f02e207348f28565016622d416a414b8002022468382af00b600040448f5f02e207348f2828723224bbc2b3903b1b31016e0008089209600447f692491ebe016c9908261052a0ab40a5405b83761844955800101123fb47af9357037618441e0800101123fb49248f5f012e0ab4a0281b706c20b4444a87ab0bb20bac29d805b110506de0dd8001011217dc42481bb0c220004044904b00a23fb49248f5f05d606dc0df84530ba506ee0008089209600447f692491ebe06ec99089fb169a2abc07d82010eb20eec07c8dc327ee22d400f8295058506ee00080890b3a025c19a81bb289a3f320b8c2af055a05c2143c2ed111a0a1c43f42ed852a0abc827903f050f106c9c241eb852a0abc2d641e1874229ea08dd2a1287904560ef81eb0201022608d8115011200049d3917b0ff2119208fc1e10d6e11ea08dc115050e0bb400093a7023502be2cb8663015d046e08d811f067e106c14b903085db045414a8287055a3b1c0008ec308364e9c75f4287850e022499082ed23790cfe40f8f0285db022408a82ec86133bb420d8ee885db4c840528d80850f022417682870c1a022408a828705da000420693a710310a1e08a808906120cfc99080a9050d0cfe000865b0236)) (q (ReplayFast.packedGroup 6 0x48429a805b167e04945e58bb922120fcc7b1405b80463dbc17d84d100b5052e000802300760714041936718ee1d7492980af036a03dc07a808504de07bc112814b000a06dc08f83290e160a1c1d886b703da1b94092c9f5167e0d840958ad2823f48ec35e868f047d02be991870d0249020e011826707aa31dc01d8087023e02bc000808304d60c9c18c821f064a0ac401189f5141a0d242498367078a4f5a158cb9f040600ec0118a0d06921d0424983ef219e13746484083804627d408f80af00024d449a782dd01064f5c28286a5230215cc13e850885573acc9a7803b00464b9c6c0841b27ce0cd42b383ee852f177c158408385e6170404141ef98ee00ec011826f02960aaa08fc1c52542047a0e2c03b0086008c0008c2327ba46f44eb83bb079e471a08fc3d5023e000416d803b0132030c10f831904d6084407a80f7010a0ec40b8872f24a6156422a91fb052d047e01d82db042203d407b8043015e026403a802300020e343fc93a1023e028423b81ed0512071409e8607029a0e941d182d913ea124c3a28367219e116c2a984f1253a07ba16dc3d505b50bd605e814c85b702bc011803b18ee09bc0a582ab044a001407a80f7010a010c00084930f4a0ec43f183070d6e0e2c39785090ab1052e112800501ea03dc021811f19f602840a542d981ea03dc021821509b2047c67d80a10e8607b42b78577029a1a6a168c3e705b6260214bc3bd0d6e07b41c587370dba1b6c2c082d90b710a4e36f93ea83df2df45e58ad317720fcc0f78686815f008c1338001015e1c0c3869252815f0f5405741d583aa0a4c2058f21052e4142149d041052e3c320eacf13052e411a08dc341067e102c7758297204902be000829300760214043859d0a2e4f340b885fb0bae0c9413593f718ee046c01183b10d5e07ec93581b9015e4efc22c81d505ba433a149c03b0236021c66a93f705a1065e0cb829305523b02168c0231b022e7c06888b526420c2208dc3d5000200ec011932318ee049438186ff08ba021404c845723f6046c1378319055e0b743728348855f433c17a8d451a9e106c0e9411b80021bfc381802308ba02641129317000a433c3a1811b05b9049607a80f7010e02149fb80c3017a0ec401583bd0d6e044c18683890b3a0492155c2ab20560a4c7dd42ab85563bd203bc04327ba01da0bec49f108e27f20b8c319071605f40bc86b8823717e42f882ac8077046c31c800105a20c9c0b882af00460b442cc811b13d61d8c006803b0ae20d1c22c9368868f046c01182af02e227ac3b1863d0c1e39842f98401052600649908e2685a3008c157817113d60b4408d8763001a17d42f785c683d700640f542d182e2026408d8023055e4aac4f542cba71e0b0e8df92ee850b0a1414982a91d7d0ac61bd828a837706ec14982a91d8d05c601182af04ee1674006811b0052026431e8731043a000413a946502e2089400280730b6e4e3c32c9207237e079c897844509090abe08d863901fa046c14cc45f26ed08f611e88331e3d08f614b82b1209d046e1ea811a839b116c9b441b78ac6435c31286270526413a0b1c0390471046e0118b4d0002046ca32827502c646fc9778171a74e39820b1c023169a046c13a93a700464e3c730414b8ade1dc208dc02304ee2d3202dc2f305be2d22011c05b0046046c0a592210121052e02d811b0046052c99d80908297016c01182bd07ce052c7e6412d8b1604b208dc17100020eac0b181710046016c7e6811b24b905c60e681638046485c7ac931700b6058c0b88f5f24920b0c14b823c82e3008c7ac8163242e4c5c0db845d02e20aa414b81bb032e105c6fd41638046485c02d931702c507361ea802300b63f3492e8a5d104616940b1c1631ebe0732130c2ad0e85018600c8060847b098479584231e1d088603f89f080470f54011409b8ae2486a011c09b004618e20a4c68f07ad026e02d809b25423f3208dc619075d026e02d8fcd01aa000404d82210761026e02d809b1f9a035439982d51b02030464991de813700041d2800106ee0a0c1bc837b02920af41f3811b0e32026c114c0550d79046e02d8fcd01aa0f0404c89450236080c01c414980b63f3406a83c101661d0c16a8149068e080c0f6414980b63f3406a80b305aa159411e88a1232239842d1859f27a1046e15e83e707821d0c16a82ad0b6a08f2087c3551611008e011800100b6412c0088cf1074e02fc28b402387aa176402d82bd07ce0f040008023074e1c0c2fb86ff0bf233c47e6811b00321eac3a19225055a08f2011c023104e03540a4805b0121008e02d8149012208a4165814900ce0b2402d810f000208841d88377268e283431e875b0e62016c1a68023055d08a60a4806705960b2402d810f0bb20af41f3800127ee3f3411480ff03f60ec41bb9219066509867838f09082e374a0a4c10f00b603f405f8fcc821f02fc22e810f00021cac1bb8cc90b320cca087c0010e560e941bb80a10292016c15e83e707824bd406a88270596043c31e873104c20f3c089863084c329241a691911cc1043e05080010e560e9497a80d5104e0ca49fb810f0596035405083c100c20982087c0d5104e0b2c08742858ed23e320cbcea9052e3e3a0b8d3f1052606ec9f68dc8824b0e2c19985990baa1b6c2c04061801e018208bd2cb0d2a160202dc05b017f) (ReplayFast.packedGroup 6 0x52e0a5908484af099412b8fde86ff3244674861723f5052e1bf814b21010dfe20c8353883e428a12dc25b1f6d0d0639192ac84ff1aa40ab8a4e84c31d4c3894249877e09820eac35f06a629a2087c10f06b1023e000808f009243648698249012103ce268827e811f023c07981d48623430c1e9837e8493198c6c04023866e008c19942299e7a133c85341fd881e425a0eac805269e106c22b41b5a0fa3ce4268906e824b41d415c8edc815f02bc235408f808e023c034915e803f06d400f81c481e700049a190d3012213a40ea867b02921d4c1eb86f50d16228409280f30b3617c42e341d5812213a45068d472686434c25293f703fa04947fb80f2824b1764990805507ee1e3a079c091141a13a486993431a8e07f47f68249094a0d048af8069011e011407981250b3219d42138310824b1b046758efe81e703cc0ea812483fb019c913823b045207f43998cf124b913ae2b485fa89d30f542744463884e118a16ac63305a913a67f684e8881b220c20644e9812213a46c080d101aa4c840e244e9812212946c092a1141a018c06880d527ee08ec990853925420d241a780230e6250b2259cc931149129e8328ecf20c241a41708f36894b0a1c04844a18ae6203a24fc0010f4d0f6e00087c282db152c0b6402586c60092077c48d01dd01761ed805c88f707dc23d449d8002403a0c3c037030d0e663a7839880f7000403d42a380020a8a23ac75108e91266000901a886b00046cf424d89261872122c4350499090e122824281cf039c143800c89271ad400643c5844a0f12247c4bf0bb9122600c946c88f713d447441918ea2064223cc39b12e511d62e193c888e350e432c423f800208fc83a44579f42422c15b8ed286b700042e541c383862de41ad8bc488a72cac58b83631495096e12d90e088931d1c275444596562c0c58b4435800a09441258c2c849b0014688824d185d09160028245049632aa121c243000910be04b866284ab4fec12a4383885e0e0a1acc35914f5043e0878a50885f2c2c1cf839116250e0e5548a9f15410c3618683828843021c2cb814d024213ba206d06322c641aa185c30b0c51045e08b874280730894002806705de00e2203c333074e0c5a121cd11048632ba1fdc137027200aa07dd371018603ea1e2c00524490ebe5cd8395159d0e9620b8e0885c312e417043978b321a02114c68f131e08a21accb1f06b22e021b3c36721650e2e2158e3686f712c49ae43798dca2aba1b3ce41082e424a1a3c00106833b4c7d0829d20190cfe7268309861210a420e90d4866b109475643099c96106c72842fb87620bce183838a85bf0a7c15b8ec681330ddc04c847a85bb15942b8868085b710a470242d9881e104470742999f4a41c415a90a485130a2414c8ac3072e2b5a168d06f084238ca159ceb1054a3e52158cecf20da0ae482d42af8e4a0004945920a855700048574299871e0e745654287850e0a6431c429b80024982143c0fd050e0a2e4db931885130e6c1d0839517410a1e31c800122be11649bb428585160a242b78a2e84db3b84769840b1da9099e0008ee1057242e2127d0711c661074837423fa1620ad47d4423d883641ba0f7c00119de0a6c65541c5800207140f782b305423e1a0f7c001091d075620d82071f5906d695a81b4838b000499541bb80021bec7cf8ed1056e41ea041c08307ed06de0008a96836b0004677932d18b1065e8068ed3054a422a0c1c0010de105f60009009263e41b20b8c03f1e4d052e2129088826b20241a641259f4a2884840405b81ee016a030c061262101de021919d00ed02a605493d4823701fc4f94077879e01da059cd3d035e111a057c535250502660fd83b080b703d408985968077055409a402999f6158a011c3070761005e34c86aa800300ec00b8091002e008c01d802900b618e45a683bb01ee000486c93432702471c0d283a30ad6060a02dc0170052008c22f805b26d22d3202dc299005300ec00b80910052005c01d802300024d0c02d8eb3051202641d18b4c813300a431c405b8076005c9a1802309d2011c7af82230ace02cc146805b07aa2d3202dc029047a00ec00b89b900464d0431b875b0236454a014c01700763fb44dc802326864c840574017802e00ec014800100b6049404c863d0e6a010c9ee91bd26190496006875b04d900a602d80290c71046e08d86a503a900a600b803b004600a4203803b041e06ec057841b00d247341424029807616741f7801700b600ec2ce800d005202649558001063209ac01d8023237a0074990806500d2046c1a4817c802f016c00b8856815f06ec0cb840f041d005e02d8c77004600ec042875b002e09bc08f80838cfa00a200bc05b00020844193844914da1a2400b405b8106008c02d91dd1845016e0418993024a020c02d93670076021c3ae9253141a0aac2838203015e00041938319064a1af43a08689245d0496041899301061d7402d8b9f04064d9c057803b010e0214000850719aa324409283250b3a0c9c35e83190e6e1a2438c85d902e2283492987410e1a12943f483b0824b020c011800104de0c24127811e815f0f9c16f82d080b700040a583270046020c0e29367007603dc9d4875d24a6116c35e8811223a021439b80f5036a11541fb8485055e1a3c39f8c77015e141c4fa821f064a1c642f180a10b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3b7c15b90b4888b03dc07a8113088a187a07fc63d018607ec1f7856d008a04dc33180fe8c7b01140458067274e187a31bc9d70c6b019c30f44ef81aa18321a2c4e9265d08ce5ec84ef04660d14522400b801612aa0f5c1eb02b9189e3228d0c8c4b0044a1045c78b3e21d212ed1bb0b8e200201dc25d0075130e261818f025d188e2ca803304ba086a1a5c9bd069510663478418862f000482c4233805608cc18b40ed83f203b21f0c3e103d9187e137808e8c3b1654334821a8c2f2784678461584ee0142140c2fd09221842117c22f04620a042c04605828613ec8c3430f811e0142174c0c90c0a0ba41874613828613ec7a4445588aa2e7a308c1f500fe14143a78363284e497a181c0cb23260c0c3bd460d811e0402305c3bb077e220a303c9772405143e19d87ba805300a44024087810e198c2cb80a11b01126e0488050887f173c287849b233610fa038c4e500e113868468e47084642ea0dec5df051906ce0fd81bd026e04e40d9415181424b8a038c07102a1105671d8413882e423a1c5c41508260e2a1f0c4e107c11806375883d217910be85a86e9216d08ae2d5822a836706cc21781a28523078c14893ac8bff1cc49e745fb8c461f1a2f9c7570e2102260dd8089038917b62b291e48bc74e9c19945e189520cca2eecf3920e612f483745c58b8a4fd21a9c3531f4110de21b91be89fb4c4c9ed84fc8aff30e46aa42d185a241d20f4cce906fe15d40f444278e6e1cbc21344159c86105484a42df8b8215fa159d0e505660b7c87245d783a203b22c2d0810b0a427a2a2d0db1f5907be0f78d12845b08b498242618a8a09822c2c4c71e79097e9a68a7084b73b6484c8f3d0b0a428212bc25f04ae096a12fd0a31f4a097c83145b98a4e279222bc00108ad124e2dc87cc85ab124c16a41ad804e06b20b5c49302d503be27d80ee88f70d8c23d42498eba0922111c74b0445175600682871349164e00682871259045608a85928427084c3b8430f89221f22140c30f0501172e2ff860110a5171e43384ea8b730d8c8f845b3871e2b1229bce9d1e3a12fc78b43f58eae14dc1fa45ad845a49422d2c5710d26512a257c4af20e10cfe398833e890748f427542ad855a1b3a201c4850906185c201408d80ce0232114c22921411616170909c8af7289c2458a1a8af3429c37590a08aef42a47a084bf216d15ce7238e41096e38f225ad317233e12d22aad0a7214212dc84e41a9835206848e3455380264f62243c0db090d0d4e25e8fa68297052c84f835321010b961728ed2849b09349c7454b8996081a29cc75d23a5093690b824c89d3507406e80e107fd093612693170aca311a0dfc541037d13560d1816e896b4bbc8db938e859f1374254424da42e4c5c1269087059d1116112800484b309642b941ab89aa0b4a06dc0db0fbd068e0d581a303d90df63978e5a86bb2c8429789ee867f1cdc39e873f022d0b8e2ef837d05c618d20e1c1c308890c2e19583250e2d0b3600982cc84931a34361415986da05620f0c1e106ba28f20f0c39b03c1056613a8639067e0a1c00685f507aa220c0ac830b049110161ff84050d85114e559856b0a0e220a204c9e3144a14ac514424991060efc3b08287001a17dc2f7815904920ab432b83070dc20d3c29a945a880f2e2c1aa8bc486db0a1c006808322910d9637e814486bb0e745214359a0fa41ec37390768563000415842f39bfa386c14e8dcc85cb3b842118dcc85633d1479882a51d250a9e400886719f9075625a8ab9147a0d7456a4159850e003444185ef0a9503e620383368133114c8ae880d06ca2f12028c0510132157422c882c813301442ae80f91ebe000404c410f86da0b9410d40f988b620b2037c35903aa043a028c00100a201bc2bb83d51c6a0a9c7af853901f20b1c2cd84590b7a154c1d893cd03b20bca037c00100de15747af8099a69e460421584f480df0004028806f0aaa0562037ce351ebe0dec02780a107aa13a41588409040629249e7877305de477c4418099069201bc62b415986f6252424e82ab02b206da158c0a10561102631c906720d641b48318621166a29342818b288563102491180c4854f0a9c3ab870d0aa10a9e2cd8cc901f3116462740518002014410182a701f2035406882b1264215540e242b1854e0ac22bbc45d1c690a9e02880c3000201448fb8e351ebe0dec95082a68ad74c5c2b542b180020ac2028c2c70b7a0142158c555037509fe00082b080a347dc2bb82a706f61674028827e854f0004153907920ea38cc82d81598d5205645274577800209fc2aa857684ff47dc2bc8001054e41e479c907504fe416a2bcc0010aaa0dea2bbc49925f206ea2b9cfa51c760974831456ba4a20ff490e85b3069d15760008e348aab3d7c71a454b855a0d2a28cc001211641bc15c8ed28a2f00448cb44f59c8a37f415b8dcc89df2f6418b41138226508a275c6710aba19aa111c001288501460288222870f1c8c656438581aa4f9a140c385070e0a0438f41cd8aee13aa047c08f012203dc0e684ef09671d74206c45b0aad0736047840d039a13ba206c091011e03dc9c0806900860004277845b0aae1cc4259840c89df023c9c08069071300048af41ad82f20e220d2c1ad034a07b2274c3bf11063442252c73f0e6a1af2213c599131e1be42fd44198ea61af21e9c53518dd) (ReplayFast.packedGroup 6 0x111c1478116804301842fc853f0b3e1c5c4f687570e1e1b5c1c68d8b0daa168c1f685670aca49dc5c992a1005a00841668cb113ee366404e8077087a06ac11d824b01f208a41c1857280431b1c0468f8325fa008421e82e2811b02345948b0d15462c5c1b48f82811b092c046837a81f32ca41ae8b16805b17e429f859f21f6168c1f692a1001a03e401686aa85c71354287857d0a6d03e695085690b3e168c171855301f10b8e2d1827680c317e429f859f13da1d5c3878d8b0b460fb45c992a118463f340b580610af20b8c199457998463f340d5855304ed0186030827689ab15dc25c84cf2159045e22389f71f050016002811683d700140f54233800a08ca0d4c005035101de0028076836700140d94113800a044a25fc00509a9068e00281a286cb00141b242e3800a0b8a252c00517b1109e0028426834b00140d24421800a10820b1c00502c5124e00287b0828b00140a2443d800a274a203c00514890f860029448877f00148d54381800a398a090c00502410a3600286308507001491b4231800a471a117c0050e8507b600281ec809b00141f0400784ee0014050800704ea067410a85df028a2184050832706420134049822f05de20ba117c005000e028413a819d042a177c0a2832709c60a0c14493a71569085610a828d04620152003c0a1042a0b746738d99051a09dc10f821d064e001c1c0822f04e90eee5fd8c031786148c572437383ea4a8a132c63324b9098e02d808e84ab035c306425386c62db2128c6770cfe1602125c241011e094c12882631c2e092c12a426384a2099412a425384a2098c12a425184a6095413482511ff5094e7098e4304a60952182c0011e710576002815c85fb01fc3ca87810bae461a12dc48d06e5066e17e920282b707c40cd879d0f3e1e443bf85d702b501e69d38fa51e7a19842cd845d19aa11641f78ed9089e003c0088013214208a471d909904b6063404a83bf102a01e42b08641087a142c255407990f60f742ca8661007a0824337857920e20eec2e485d120220a3c1b7837720a6042c1828d4b00f232f21ddc81507ba1eb421d85a708da10041dd43bf831a1e2c3bc87b7017204bc03e8784877b02d455243858f4620d208ac0d7022a4c5c1c243bba14616a484743578776361c530835710190eee2038a8c822b045407a80d7070a22d413a85ec870b04541c285a310e90e1600080f520fd04561dd83850ace15bc00080f503ba21d408a43bb81ea158c15583838852127212fc5130f66219c35284cf0dce13aa0f2c7b310ce189a0efd38d0ad24e4a0e9c3dd012a1db20e0c49304be2a12002c0011a22349c0e98005044a0ef40ef81e50776094c1df8d0f094a0704190831d04de344c66f83830cf6182a0e0c3bf1a1e12946468cdb1a4600142d581d31a5a161c3528627097e21e443d87890f6e144c65583191a26317462c845b08a211740e044a5800a089418f832304de18021dfc1d30bc64e64002833b04a6074c11283bf1a5a12943528b070be74e9c13745e3800a0cec17f81d30be618242f145f3991a001412985f28c134e2c0e945f3844a0efc13a8a471859074e00081d30be6106c68f413b808a04ea300c4a50c1517ce0008d268bb313441e5413b8aa604ea013c4dd27a5006e013801b026e205a2bfc2871499157e0008e468a970004719454983e6296226bc58d0cde49041ec44b381ae080c3064489881227a42948a32881b2c8c57d8aa5166e103458741058c8a312a02dc10500b501ae277806a881b000440d42e38e5e0b8a1e0c20309650c360828488837b06f4970417982f20c32062c04b018a069c08284d6803f007c7c142e38e720b8a1d2c44123f50e2e278899282bb0574146433f871638fa16dc2db07824ad42ec85f9042a0cfc3ab86f90e8614fc33b86330a950b6e1e087e705e90b662a483a505b20b6a1d2c3a51fad0f063ab853f07821034389454b8bb24c8c14687f90c490f0629f86d7078114de29b854b048a12e478c454b896e133c74d451f896e37ca287ce150a1e3cbc25c8fe68a1f12dc2678f28885f220c253440d874e0f06395920f0c4a33c217ac5bd05ea3322043c0870bb20e1444342f58b361572069c0010295021e10180d301aa0f0410a94151b02477c30680870eba1cac060817903da0bd42844371840e42021b4c2790a3d045e2fc8609022d0d66000905c85eb0bd450643178b6e187a15fc01d04e90a5619989e119b109ee120808e848b00047a34243a102081c7d241e383c607740dc41ef888e4bd20d7c3590c0210ba082c24508be06bc058840d020a0da419281ef0e7617cc12183bd07760a22121c0b1081a04141b483250002344a0d7c1df0e6a06c42ab4105820a086414a41058432090c058840d0ed6074c2af87b510061ebc08181af03de012c3e88005197204ec2bf8105057e0c5c13d8da8857f010400284bb0a1e34da14ac40d01620afa122c0b1081a074c0f78245052a0da40008d2d0a96349215fc1ef0ed60cba14ac295274202c4206876b03de001439d83bd0e6a0f0419287130c7a34446aa8d3f19e634c437582bf06e22d1a31ed3a1000a0ef41df80011a5a343c6778d1306760dc43758b74852b4e846818d25064a0a546ad42458482023c122440d8e6a077c20641ef86564e84194800103dd1116025813b088a154a2b6c0010ffa)) (q (ReplayFast.packedGroup 6 0x9961d386f684c328745288363163d09360a181f500fe093206fc48501be1202126c48d060509163a7850502bd08ee85182691c7501960318065097d00ee8318e3b1e7a420401d909c82d70a1c0b582be818b46f40a4931100c6031211cc20708ad03a66eb8e7b01d238e20e4c03d0391073e0008e3c83931e143da87890f5e20940e781c90a5646e211bc79307b108ce00084f48463003402191bd27ba0f3c11887eb005508be050931a83d70a1c006862883af0af41f38632838f3c9c7a282b50609000e00191c2838b000c43441ab8006075a0d2c00310b505d600092d882e305d40b88fa082eb010401e8f3a82d701a413a414980ca4c42044c19f02ea022208bc469241e3e0a08ac26b1f4904060d283b081f30b0c12640d9830a04ba04ec5990e0217c4249858081331c1c0a283968107141c29040038002000a010c6a5258e321200fc001013a2d240418b590ea2008452a8355167a026400389f903ea007c0a48b5d073a12b42f480d90fe218bc330838681b3007c0108a55013a2d241aa8b3d0d1e1d7435e4083813a2d2400f8a5500420d5459e814916ba1d2c3ad83e701065154363868f14da198400389f9073a12b43f888770dde1794994409da3ba007a04cc00713f21234248809916a50086010800713f229540fa801f078603641e487f30fee1e443c087ed00fe18145aa8507013a464c5a9801f0a0e21842de8db1155a13cc5ae8b57092a226204ec00713f212442468b530b7a027206cc38d003e0e741cd838f16ba2ab45a2867b0dae098200fcb5b000e27e452a801f16b20a04010401f96b6295400389f9003e2d4c065848d01b200041b9877d0f220f8c99b8b3c81b32d6c00389f9003e2d4c2468a55169203560008610803f007c04ccb590c1e026204ecb5d16922d6400389f9255e36c40008aad16ae02d42914099a6322d6200fc01f00430f545a4401f800e27e45ad828114a9001e00f80070042292c0fb828716522be4000809d0fee1fb49508b2d01aa2a8ca16875d0b8a026206ac5e9073a027c590919f086649bc6d88b26813f180c2459286813b088c3488b2d24ee2a8a04cca4b03ee0a1c594875107862cac04c850522d61fcc3fa888110da1acc95087270c5617a45964079822a0402010c287003e001c000802114aa2d640fb835f011e45ac94087f516a621b423a402583ee050c30984fb0f1a1e4441b87f309b61c741624007803e0f9c01280790002001a046c5df0289001e046800704ee4e9c7a5408d800e4e2c8c14007811a001c1018f92800f05ac1e183570cea19f433d800704c9023606a83c3271605ac1ab8675049219f4101826509d207ac16a8633042a177c0a2916c80f300941f380788103021c8f440798c7e03546c091df010209ac05e8203022601e42cb4081a3be021406a8d8104061e3c50980d90e7a1ccc210855907ee142203cc4a5066500a61cd85b2804b0004012801f050e2d643a88a5503ee00a493187f110ee31bc1e992a10a4a2d5c53e8b5c8053007c1ce8b5d07362ab4012801f071a0e3c5a281c70dae021c9984025803e0a1c5ad8b590b822954012836321c1009652a8b5b0a0a0a1c5ac85c1003e0d8c1f3848b16a6009459e820301ae439c284809f24a240ec1bc91bf1fc64d2c0608232804b0a1c5ac92a116ba122c5a98a550a0a170400f81f71ce600941cf80751aca2ab200fc029003e4d9c5a4838b050e2f0c00092a1178e17a40468bb30c06122c21a886b107601e43948bbe80f30a1c5e1848b01024a542e18078811b1ca41a2408187e60a1c5e1880d0c5a21ac403883b08624a54040807996f205ac58b402987aa20341438b4917861d342e0802102d62de4a00889d110a089443693050f1e2ecc2fe848b000246ca010c20309dd007e1ea8bc480231d5c008801f0bee4a8400686f30c75004600f85c7003e00a40088709274e3e0a008c01f2716007c01486fd274e0084950853f17261d5c03c808d002208bc1b28329074e483c43a850909be49441398fcd085d0046014801f0bb64acc0088c5a811b007c046819d00224aca046c757003e1bf41e28709004214fc1f0923109d901e69d386148053008429f8757005201e438a86d30dae145c1474079803e4e2c16d4029a74e14fc3ab80290e2a11740e24029a74e007c2138498803f00849c6853f0052007c00080778aee135479f84b7048900a60108029089e160c09193a7271a0cca014c0210a7e1d5c36a8d8b19da10f200fc53f003e00a487d83d68053007c010938d00f1007e9d3800125422e4c29f8029003e113c22e858300ee0ccc09184a711064f8413b407780424e3200fc7570a7e155c0ee802900424a84006927717261c5c387882b074e1b4c0468077003e32c48e6809d04ee08e204ec271110606da00fc53f0eae1c5c38783a70da602346c590fb003d023614784d9015a119a014c0210a7e4a8400687570aae076c04687170e1e43ec41594030da61b3c048834f0b6e08dc014829707b61044155408d82921d5c29f855703b6008404692a1001a2e4c2f8845d055a3f340488f5f05b617142a240798042465c007808d0a7e2e4c3ab92a1089e283c2a885570a0e0774201806100f2429a046c75714f2326203bc61905a5018612d857a805b3a34122851f1be900862fc853f0eae167c2d1856724ee4a84010870f0dae) (ReplayFast.packedGroup 6 0x17a404f40ff963a03fc25989f281ff2cd41cf807f0922066c29787f7164a1e043f68db10ff62ccc57e926f0866467a071c5c107aa008607182f90922008424d40bb84422932055d203073e4b6c24b407980f203f204bc1d71cc9021e00091d480e30f3493182c280c73e846fe84231f59014606d802b00a2121202dc635239901662cf865303d5014e9b98051815607b2022c6b7029a07b201fc21701ee02f4171403d800241e201dc001001100c69d3803127160cda018c04927164e9c6fc808f00761504018403b82920124045806303460124018808b00ce17ca018c0970d5e4dc200ec1e50f0900268518021213e007400490a7271600ca00ec42b1c75002600e825700623cf400e8fa5007a008484f906302ae1654353848f213a198419982ff099234743c2810f272a1ebc3da87b30012042408387c10f12219c3f0812f09d619b41b5860703e6480c2b0864306721fcc3fb82950fb606ac80883430582083200ec01d0042089c028401d81fe00c479e8021213e418c0ab86a70992007401f803721023b6485183cb20a60c6483882ad08b6428200ec2250496008484f80311e7a418c0ab86a70416414c18c9071055a4284264803b025e062c76c845b003a428a01dc021213e00c479e906302ae1a9c15690a109921e2443c84eb0dd2429422c814a806700840a540318042052c9d3803319c200c47d290a30b16008484f90a50076429c351804520a64e2443d87b7056e33fc76c8e3b054605d42b1808f20e2028402d8d58808b0c6c14c403ba73200ce12b8243006300840a58021213e00cc85084c1006100ce7d2845908b649ec8524031a732429a014c04110dd008601d8031004200a41388205006500c601880451e7a00cc01d8053214e08a4268908108b20412029c0290042009c00992b326c501168518021005238ec01d80872102077c209403b805204ca019d0a300521052018c045274e00c479e804500a6428c7d2906300664acc85340338b1600840148e3b0c461a943d988672712105c0199052806300a471d803102aa418a019c2cf211d00c6014803104b2292a018d3a7005200ea010d09d006201c40108ff92146429c7d28645005238ec831808704ee188c84087b310ce312c20b8555211e113425140218052096485190a71f4a165471d8033041219141ef8d1d0b56016483186230d4a00843d7861d0b961d243dc885304561b242f3833d038901c601890a700524e9c84e9081097600ee03890a280634274018803b06560a1479e403b80763cf40439399210100ee0148e3b1f4a09648318031213a049c0868155097200ec850845b214609dc76c8513025a1ebc0c5810320e2105c18e908f20a60444226833b09463fe2018c0311e7a4e640224031a13a04340148e3b0062418c0aa81310f0e1ecc851842319fe42049d38fa4808b4d8c014c0292716429c05d8fa5008a3cf483190a307de166c852825f2142041622d880481774e9c014d063008a3cf48408087214602ec8298029214e176407fcd191ff100a60228f3d0176420404390a3011e420401f82410052007205dd081010e02ec19090a6817742040228f3d214600fc268827b0039011602280872102338407f84451009011602280bb214e428c68c93a71ff2418c840915f0d4a0c7c829833b0fae31d484e40bba566420419580879f4a0fa405d8105011e187c63b806722be4c442db912b02163b6414e9011010e2012085c30d00b504161f492608177095c1358f3c80e3420471d803520c608ec00ed08100e23cf4930842322be0414853906304d6084410c8047011e04547fc814702160c048388069011e007423e80bb06ae0c542d840bb8e4207ec9e380bb05c504160388f3d24c2418c13582190642023c08a810b1ff101c6930814b22be31c403890a706460cac003861f057a0b2c8af4071811e0214022908120c631dc352915f020a3e9408a8325063e3fe4829834b06761f5c84e81190b7632e4038830d02e606ca082d0630432211430f87b3040a219c082909c828f38ec840840b211e01a4928808f13a20afc0a381e914190c0684085d90632414a142c4bd274e4202135d36304d63e9484090a3083e427c1b884bd213a33ac8af426b862e457a113c27702674e9c930410b844a09d4112826f20a6011c851810b02660c9c85341338bb24e94840410b824e0cc4112827504de00a483885ab20a60cec0858241271642042c4803f0816423c0998227057a09ac3ea830106de12bc326828484d700fc671413382161efc3de87890fa604cc1ca830080531684014804704d64e2c84084bd213a19448af806919d6137404585af276e47ec648426b824e0fbc2c24029a0a609ac7fc90a320c6049c1a28029271648ca014d063214609ac7fc9053068a428419d8127064e41c40c7830524ee2e4c55d853b00510c16193907104d63fe4831905306760d541ae853b06920c14539828886bb418c1ae8b9715825174325435d864e41c485086ed214a2aec9578ccc86ab24042718b79073a2e321a2c127214e08a41e54305a3ea0f443988890860710dc251925085c7165c07a84a485b7011c41042d58d764732169c50710c103c60fc80cb01e23222161c74f0e963052156c4c909861bac24142ab8a3a0df428d402980520eba14bc409091214b42dc4269950e2ef45fa84f917d5))) (q (q (ReplayFast.packedGroup 6 0x300c0008b9300362f0a012ca8b000e51745e180050042289c03f92771806009401b8bf900c2283c256810f0fee2f7c3c0822d0ff6007a030c4fb000e51745e18a2724ee300c3a58b8905e24b4a01bc2d3000e51745e18025144e03546004025800e0f545138539006e3a3c0124037a4ee300c0038a2704b636c45fd86cb07aa2f0c545853918020d8c16385090a86474c399807f000a00840ff81f901c24cbc0b0912b266a07b45d4816507262db421687ef02821f945c4837504f20b5a00dcc0100362a2a012cc0115160f545e1801b86c6001c51381f9180229643fb87ed0fe61e444d189a71516001400d8bfb0a8601fc1f1861109f23f3c8c382fd171201845fc8127020e00dc09e81cb027e41749d380250866025416a87671bfa463472140258022300c365800715160014010822d01620474936851515ca149424a81ff03c606e461a933505220c4c179401b9516001c5138c011b62096c308400787aa01c493b807103f6030c012853d0fd2001c5458bc303ee175460182230fde1f140488ba9010e006c09c8bdf01b6110404d40918a7a0b9a038c02515162f0c0fb8007057a2b949508c0304461fbc3f292bb175201c43fc853524cd01c6012800715ca4a846018bc3151607dc11187ef0fca4aec5d481810dbe1fcc3ed8c8305260bec17f8b8924fe0f4c6004025804a4a845fd8ae502d22f0c1cd800700022a2c0fb83b91346300c1dd8223023a14ac05b87f70fde31fc3d087c5054a48d464e812903a604fc06681aa804b2fec0008bc30a8200941738ba8804b2a2c0fb8007071e49f43f287ef25420edc0384005804a2b9408d8004804b289c03e835f048214e404885c51ca100161af8a2705ee07e4002877f0fea480c1e48549058a300c1c6839118021d145d4867b0dae04b2002ca2700fa0d7c17b818503f20f0c2ea810901da007c06381d101962f7c997919f0c360fc40128bf900ce110c0b087570a7e16f4128800509e21c5c1c68546823702d4513406797860eec0768db100cd042606483e4820b371c6ed8de302223722081c4dd026102ee081820f08360d1a055c539058e474c79291ed03c6142439884ab090a3a12053c46f087101069d383888043000401080a70dc6010405593b5011e02ec71940aba3ee00861ea8001071a029c02089f1149a2ca458d84ad011e1fcc3fb88810f4202ac55285390042199c281847b07322cbc582827d0176391a055c52d016a446a053c04113e229340fa8b29166e49dc552812b01562c6c053838d074e2c3c00083bd02ce064c3cd87f102120f2409d8020814f2cdc082867b01562c6c93b8aa5149a2ca402089f107ea2cc4294816901062cbc27b8143014e11e2082c0ab166e29340208b29163649dc55283110042140c3a7812b000202ec0af40ab97262cda020c041163611f40208b1b0746010458d81050156046c10082550819046e0208b1b0752010423e8b1a8157010499e8b1a80832ca40a38b0502360104587943b0e5e50b2020c147160a02ac010811b24ee2cdc333857f0a060f0c188820303ee164c36683930ab611243418527165e2cc40a787e902ee0a0c02041478156008408d9277166e199c2bf850307860c440fb868500022dc208dc0ab00420f0c950811a81572ca4101875d0afe155c8e9800124ea14d45528b37166205a4055413b875619ec20c93e2823b04749014137a78a390a032c065262104d69c5827682674f4c2f0400b83da0484005413187fa0ffc2b89462825f1dd4660412d8a7e1c4a08ed3b124dd046e143857f16362a9449a8b3680830e041fd4035806a01046fe4115835205ba088c4b70391043e27d824c8037004c00d4033823a00ca01fc03f011d042e3a882c2821307dc1294105840213ba002c5f10009040e000854481f7134412e40f18c9210fa071c75d0809019e0658bde803304ec988813700ce023c032801924ee00347fb81ff051a067c957826f043e322a04fc1cd27ee118a04dc4850e7249ca019c4e701363df2010c0210eca00cc8e98aa6806700040c2803301e22cd2019c02117262ce43a485e907424da459585250a6a2ccc0b49315112e1e8424b8a4e804300040198b1d16720e74081809f0a82040c59a8021020a441407189f3011e03ea010c103020a2c7459a8751071a2cac0198b39013e07fc52781f7079a00843fb89f3103a150492992230e5e1ccc28481090a4e2ccc0bb83a51e4a4a4436c8b25086601340639270821317a41a0862e806704140088032820b040c59a8491091627cc2598b248207040c9578aa68207061400080f1954e2cac14389f3020614942968529256e4da459c8b3303b22c742fb83c7002244546d8846b071a10cc59280b1091a03c2081cb2b154e293c3b0810302ce05a45888b330a6a4adc2a8936903b613c458e81051672515c4418307026904162fb83a7078d040e5958aa7149e04ac3b0828713e607c40818b330a6a4adc2a8936903b213c458e80ab167217dc1e380110daa05fc235838d0cc212540588199070a134a081cb2b154e293c095828713e607c40818b390bee2e4c008853f163a0eb423080b1086606543cc883f10a21c6c23c410396562a9c527812b050e27cc0818b1d0f9e13c405a83a10236056a04fc09f149d040e0b480ab165503fe2488008813f2a9c58e8b39166a0e7c07f8b250002) (ReplayFast.packedGroup 6 0x14e005814c808f000c4ea402b801600aa022c0031445010e00189d88083000c514403f8006282201dc003147100e60018a368063000c516400d80062862005c00d0007002c9d380028017000400540038062000c13b40318062080c03585b500060bbc27781630072080c00180fd1492101c0608470806300c40018a4924a20ed41a785090bfd00c600180fd007e00ec001803108ba117c9b4827311060c2201fc00301fa080c176800308be01e2018c203000601e2012c003008e022c03480408037000c9884017805a0082005d2610007023c00180170c3e0214124875d04064bbc0058388802f0214001824904060bb49d3838901c611541bf400b87824e2c8f9811e800700040048003050e006c1c4806919224efc2b5856f25424fdc16e800b08d611940578541004a111c27284e7002e0f54029400ba5420b741c480690406000407a80430186044c1ea905d00163bfc1ab401b81ae080c0018389173e023c02180a318ee0f541718597254200c40a880f90696006c1c6817901860a22018c0d726060114274401b81ae005c5cf83d5011e31dc000800302960e249c781510c3e087c28480d70406023c051859702424a8413182e3008600040b0814d06ae06b49f481010479005e1ac8003802e360400d8203002e47cc9d380d1000600fc1f7401b8406005c8f992a107aa4e9c23f82c708b200c41d8938b00364e34223803f8ace262200dc9e105660cd478a401787aa023c63b93a70c3e117402c8049050e005c01f85bf093a504411a801a807f117400090b9011e31dc00480f501ee122c01f80bd08b6114482a82630b2e42cc84d8f43024242ac25c812e802f0f549d3861f0002002407a845d084a103c00b8621212e00fc05e8451262e11dc07c4017850e023c63b93a70c3e03dc22e8059009216fca08823508a2006c1ed894906fe4c5c1df8016803703d407b808f0142006c9cb4059a74e000402c845d01ea0024835861f081e06dc82f80a108a211dc98b4059a74e02043ec4013803e004a029c0cf06ad00de00090571d9a0a9480340338002065a017c32906b500b600f8638804700441c4401f803e008c531844f0711007e01785f5000200b4011838907de007a017c30f005b008c1c4803b0046113c53185f5271a1164001845d050e4c6400081eb00663d7c01783d5256e016432e81db07ee129c9a5802c80674e9c13b4003a74e000a016c1c1091a2732011c02326724c5c14581590b364e3422e8459089e040c13a8001094e4c641ea84528007023c12080750005008e187802d0066008c25a844f01a500ce137802d805a167416d816a805b09dc9d3855c8047008c0398287262209da011c5b70bea17bc50380e6802700442cd8ce1274e00bc22c8013089e4da4a1e93cd006600b4155926700463362016c4590b3650f49e6803327ee4da48cb800f19c24e9c01783ef002611742278123005a467c06f806d184609dc03b84a70606070a016d43d279a00cc01693f7080200041b34033999a0514416402d852e00b42488004805b01dc075802c802711649fb81cd0b364f34a1e845d089e33848cb800f002602aa017c33307aa0cb4384802f08b211742cd8135089e00041b6839719ba129c05f85a5110500be2cd83ef065a1c24213943d199a051430a40258802080c29a856f00a6112a001d38b0005007e13a9317067d0076373824680371adc109400b8aea15c4019800a8007166c1f78459089e117400d8ce1004a000c2af801d003e0a74712401f805e165410d87af1016007c14e8e2b031a133c17091b51c520b3c70e401f9bea379c74485d108da03940818df2803b3384012801b0006157c22c844f003a040c03380011c8237a41708e3c803b113c8cf89e10c99000e012801b003e0094670801b08b2000c03084cf05523902001c45d19c200bc012859504361ebc405801b08b2113c01b8067012a000c6fa8df31be237b428680a6800702541ee859504361ed43c487af101608240c380711c9e310c73a8e811d0e11bc08691b9003a03c421d876700ba062434f86a10b9a017c001407185c2073a033ce7f1bde044473e403788ba338401780250b2a086c3da87770f12006c22c844f006e39fc6f780e9017100de01b82a91c6d00de04a8495005e165410d87b310ce1ed43c487af101600dc7278c431bea3a040c3846f087610e42b085cd0b9e144433687ed0d3e1a840d24037806e01861548de8806f00bc2ca821b0f6a21340c683330246142c298402599c2006c22c844f1c0e379470682e11c160b6466a84dd002604ca00fc2a91c8d006e2cd938d19aa11746f18dc91b9e00bc22c8ddd020a371c2678dd90026377c2ca821b0f66219c62586412436103c26e8dd4800f487c254832e800b00140308bc2800b001c00d8021000a2a2a00dc01f175201845e18a8b00361d740128ae5000e289c05a800100fe00dc60184ad0fee1e0403340378cf61b5c1d3812c803f0094572806117860e6c1d98a8b0036001c51380b5000207c40b38037180619ec0418bf9028601fc07784fb17be151c1b0822d003e03240d5807a80c3477400dca8b0036001c51383d500fe001c5138bc3095a1fdc3c086e3004a2b9405a800100cd00de0038a27178612b43fb87810f42009457280b500021b8c1dd83a103e2059c0c980671b62054c0b68bde8037)) (q (ReplayFast.packedGroup 6 0x9400a84a10062115c18d80330c8e00a40174025806e12848f48031001e000403b803b0071006e00d80248073004401680050bd230141b183d5178d006e01b8039094200240dd8031003600ea01cc037037600c422b800f1f06007c000807700220ca41ad8025097a1334673856d007a02a415b8fa70ca2153c0264025806e4d3c008800f000201dc00285e9004900a6018800100ee198401440258b823012010c24f056a018a00bc037037601ac24c400f8042003c27183270062000403b935508ae00942118232801f000403b8021001e47a40dd867b06520d6c0128233096209dc0aa80170bd22942012c021000201dc9aa938b0156115a007c0250042000403b8327055e0c8413f85a10cf600e47af86ad001e00fc1258901002e17a4037403f8cea007c000809700aa16dc83f4039803e0084157821d04ea00e405280ad007e022c059403f80424acc2e94039833a023410a4021806e12840dd8039063600c4000807706b61a7422b803b004203ea01cc4a10376000403b80330666191c018801508ae00a4017c0050bd2135a00fc01f005d00d6164815c80670004019401f806a009400f8001064e007471a401f80023b7401c907500ee0a8480a8025003d00f601e93a700020094172403d800200d476e85e503763a8401880151da63a4c01e84bd1db609b4102861f05c900f62f28011000a00b410385e904820104047807d0465005600085e500623b4c19483251dca3a8400d80148073000409240298bca010c014803f08ad00a602180390bca132c022803d00ca08cc1928028808b1794000856d1dbe0c9415c9076807b010c2f28423269e099c192803c8087179401c8037007500a600080290a9500fe192851880770d6c2688456807300042f284a1004a138201ac035006f0094004403589e200be04981bb0062000403b801108ae46048f480351d4200bc01b835b02ae08dc05a80430bd2011a01bc001006a3a84018845700ee460401783d91002219c8f4858f06521284353938906363e6a017c031005e115a01ad1810062115c01a802f898a131c01784a0806b0c3c120823880673e6c15b8ecc8063000401a8002805b2a3c010c5e90009004600880208047000400e40218a7e00840188023005a06ea011c53f00420c2c010853f0062008c1758021172614fc93b8001074e1b5c968826500ae09fc4ba81d480470abc1938319004500c693b806700be0a6a013c02720fd00b61d3811680470ac401b803302fa03cc0c14021804600840008013001201e4012805d066e0e9c67880ba80430064004400da4ee000429c800d007603fc022400d805a14e4a2e800124ee0084048800d05d21afc2488b511702029c13085ad045a09a40878bcc804300e401092770a7202dc000802d03ee0d8c16287f3110207fc027850509f20644001854123a61ac4018803f00ea01cc3998661029e01ec0288041024e012478d404f80720a040164039804249dc29c80b7000200b40fb8363058a1fbc3f287f30f221fdc0ff80390a0a13e41f18fcf0136461c0408059024e15046d880b1027a1a640df883101060e3402783510699008693b8539016e00b4000802100b6184401c405b804207dc1b182c50a0a0b7a01ac02500b500b60009277015e03fc02140098002000e0049261000600b409b93a700d100b6930802d0012000c03b84291dc24e9c15b8034805b171c00e4005805a001205cc02d0bd502de016810a816700b47184047805a011a01cc02d007102be0168a9a812300b45eb4083805a3042040c02d181901660168b94809f00b45d84045805a3052010c02d0089007600e80810432016a00ec081004241ac00e801300ed007685d8e430c461ed43c485e5056e3b84027845b21660a7c00e90191e860164267815501b10086016808104320dec13b80210012000c310807681034e9c0048081000601dc310805b00d102069d38fac806b3eb42148dfc80530ae46e6401d80ee024410c82b50bf601a200ac015003a06c4041401d80ee0adc1724015843200d403b858d002a00a41f5846910020adc23981bb10ce483c1bb801c802b0054014c4cb015e390200ac02d043200d403b80050166005415a849f010241da00ac029002a1b9c4008641109648b4041850b030a14ca059c219006a01dc0598015053e191480982b5010241ca059c077215239042f482bb20d102be20e800880ef01dc72290b90852002203bd0b9001202bc03b81fc815f422c85c80ab88360022038c0bb0002004a034c27706f6005a028c07100d20142053c5c10e9a1414053887311121532053c7830f2e0dcc0e8918681130684044401f803e0bd2051c01f2879027e00f81cc813b007c213400b803e002a04dc1f505f9025600081c680f70d8c1224079804a01e200ececd003a3b7a02ac08d00a9008e37c867700f6008a022c045007212345f940458922122c022401b822a006a049c0010296004e00480038006004a02dc00300b5024600180b280cb000c032400b8016027a00cc0030031014600580508117002c27e4087800608ba042c0030189020e00181ee8103000c6ac407f800608c203dc00b013901e6001863680ef000c18940738006154a038c00b090d01b600182cc80d7000c97c4067800632c202ac00b00a901860018c6480bf000c4eb405d800646f202cc0030125) (ReplayFast.packedGroup 4 0x1201e40018001006e002400c805d0c2e01c2000c0110006027c00080130b32027405180050132002c03c8008800b00dc00f80790c29000e003800f0b8e000403b800d0bd200140038003001e006c00b801d010a01cc00a817b0b210076001800100ee00dc0104017800e00dc0018499001e000400b806d010e009c00a401b800201dc01b80030932003c008823f0a0213fc05c91f710c2078404382d0801b003c01b8003093200240068086802b000c01b8095000201dc2ee82b506a5001e0078037000612640508001000e005c03081af0019001e00380250006000403b8011006e02540118eff02e200b400285e9008200a47cf8fa11f4e0a9c43740078002001c00e8014800f003c01b80030932028400b804b00c204640038089034e00ac02983f9037a03740f64015804a000c0008077002200dc04a8015005a00142f480410662048c28585350052006c7d040298006000403b82b520de081c120807d011e152a012c003000201dc01b907d056a3ec200dcf9f1f56063c3ff4015800600dc04a800100ee06d415a924680070004001807f001f004401b81bb1f06003c00d91e9002a02940f381dd19ce0c7401a828f069209bc1d18882802b00dc0dd800100ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28623 : (runProg 6 (evenMask 217) (s28623,get4 s28623 0) p28623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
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
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h76 h86 h88 h90 h92 h100 h102 h104 h106 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R Z7350 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),Z4827,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R Z5850 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2811 63),Z6753,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u36 Z161 36),Z3860,(R (R Z7524 u88 88) u104 104),(R u36 Z161 36)⟩,⟨Z1063,(R Z5031 u76 76),Z1063,Z1063⟩,⟨(R (R Z2024 u104 104) u111 111),Z6095,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),(R Z6865 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4148,Z7703,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),Z5236,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2257 36),Z6326,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3214,Z6987,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),Z4542,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,Z5607,Z1493,Z1493⟩,⟨(R u113 Z2540 113),(R Z6574 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z7177,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7423 u92 92),(R u65 Z28 65)⟩,⟨(R u90 Z910 90),Z4880,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u36 Z1833 36),(R Z5943 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2871,Z6783,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R (R Z7548 u88 88) u104 104),(R u65 Z226 65)⟩,⟨(R u22 Z1084 22),Z5062,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2122,(R Z6158 u116 116),Z2122,Z2122⟩,⟨Z3084,(R Z6903 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z450 65),Z4224,Z7742,(R u65 Z450 65)⟩,⟨(R u90 Z1323 90),(R Z5285 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2345 u111 111),(R (R Z6375 u88 88) u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3235 63),(R Z7035 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R Z4656 u106 106),Z703,Z703⟩,⟨(R u22 Z1520 22),Z5662,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2576 113),Z6659,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,(R Z7205 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7452,(R u1 Z45 1)⟩,⟨Z970,(R Z4919 u76 76),Z970,Z970⟩,⟨(R u102 Z1899 102),Z6011,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,(R Z6802 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z286 102),Z4020,(R Z7630 u116 116),(R u102 Z286 102)⟩,⟨Z1141,Z5126,Z1141,Z1141⟩,⟨Z2148,(R Z6206 u104 104),Z2148,Z2148⟩,⟨(R (R Z3121 u92 92) u116 116),Z6937,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4360,Z7770,(R u15 Z518 15)⟩,⟨Z1366,Z5441,Z1366,Z1366⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6454 u92 92),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3261 127),(R Z7091 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z723,Z4708,Z723,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5733 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2664 36),(R Z6707 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3517,Z7240,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R (R Z7504 u88 88) u92 92),(R u1 Z104 1)⟩,⟨Z986,(R (R Z4984 u76 76) u106 106),Z986,Z986⟩,⟨(R (R u102 Z1971 102) u104 104),Z6062,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2965,Z6839,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),(R Z4090 u76 76),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u79 Z346 79)⟩,⟨Z1187,Z5171,Z1187,Z1187⟩,⟨Z2219,Z6250,Z2219,Z2219⟩,⟨Z3175,(R (R Z6956 u88 88) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z590,(R Z4488 u106 106),(R Z7829 u104 104),Z590⟩,⟨Z1412,Z5500,Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6523 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7138 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4760,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5821 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6729,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R Z7276 u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R Z7399 u88 88) u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4837,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1820 36),Z5855,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2826 63),(R Z6757 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3864,(R (R Z7528 u88 88) u116 116),(R Z188 u76 76)⟩,⟨(R Z1070 u86 86),(R (R Z5037 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2029 u111 111),Z6106,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3045 127),Z6873,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,Z7722,(R u1 Z411 1)⟩,⟨(R u90 Z1264 90),Z5246,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6339 u116 116),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3221,(R Z6998 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z682,Z4548,Z682,Z682⟩,⟨Z1497,(R Z5635 u106 106),Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6591 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7190 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R (R Z7431 u92 92) u116 116),(R u65 Z32 65)⟩,⟨Z940,(R Z4888 u106 106),Z940,Z940⟩,⟨(R u36 Z1837 36),Z5963,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2880,Z6787,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z237 65),(R Z3946 u106 106),(R Z7553 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1088 22),Z5072,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2133 u106 106),Z6174,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3091,Z6908,Z3091,Z3091⟩⟩,⟨⟨Z460,Z4234,(R (R Z7751 u104 104) u116 116),Z460⟩,⟨(R u90 Z1333 90),(R Z5295 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2355,(R Z6394 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3242 63),Z7047,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z709,(R Z4664 u106 106),Z709,Z709⟩,⟨(R u90 Z1538 90),(R Z5690 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2597 49),Z6670,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z7210 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R (R Z7471 u104 104) u116 116),(R u65 Z65 65)⟩,⟨Z974,(R Z4926 u76 76),Z974,Z974⟩,⟨(R u102 Z1906 102),(R Z6019 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2929 49),(R Z6818 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R Z7638 u92 92),(R u15 Z308 15)⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨Z2152,Z6218,Z2152,Z2152⟩,⟨(R u63 Z3126 63),Z6944,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4428,(R (R Z7779 u104 104) u116 116),(R u79 Z551 79)⟩,⟨(R Z1388 u92 92),(R Z5457 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6471 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7108 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1627,Z5738,Z1627,Z1627⟩,⟨Z2700,Z6714,Z2700,Z2700⟩,⟨Z3539,(R Z7245 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R (R Z7508 u88 88) u92 92),(R u65 Z118 65)⟩,⟨Z990,(R Z4990 u76 76),Z990,Z990⟩,⟨(R u102 Z1975 102),Z6070,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2987 u26 26),(R Z6845 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z369,(R Z4100 u76 76),(R Z7680 u92 92),Z369⟩,⟨Z1192,Z5178,Z1192,Z1192⟩,⟨(R Z2236 u111 111),(R Z6282 u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3195,(R Z6972 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4502,Z7838,(R u15 Z622 15)⟩,⟨(R Z1416 u26 26),Z5507,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2527 113),Z6535,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z4767,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨(R u22 Z2768 22),(R Z6734 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3594,Z7285,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R (R Z7404 u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4853,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1825 36),Z5867,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2841 127),Z6762,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3874,(R Z7534 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1075,(R Z5042 u76 76),Z1075,Z1075⟩,⟨(R u36 Z2049 36),Z6118,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3056 127),Z6884,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R Z7734 u104 104),(R u1 Z426 1)⟩,⟨Z1273,Z5256,Z1273,Z1273⟩,⟨Z2318,(R (R Z6354 u88 88) u92 92),Z2318,Z2318⟩,⟨Z3225,Z7007,Z3225,Z3225⟩⟩,⟨⟨Z691,(R Z4624 u106 106),Z691,Z691⟩,⟨Z1503,Z5645,Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z6611,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z7195 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7437 u104 104),(R u1 Z37 1)⟩,⟨Z950,Z4896,Z950,Z950⟩,⟨(R u36 Z1843 36),Z5990,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2884,(R (R Z6794 u88 88) u92 92),Z2884,Z2884⟩⟩,⟨⟨Z247,Z3982,(R Z7559 u88 88),Z247⟩,⟨(R u22 Z1092 22),Z5099,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2139,Z6190,Z2139,Z2139⟩,⟨Z3095,(R Z6914 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R Z483 u26 26),Z4320,Z7755,(R Z483 u26 26)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5304,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6402 u92 92),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3249 127),(R Z7068 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4684,Z715,Z715⟩,⟨(R Z1550 u86 86),Z5706,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2633 113),(R Z6690 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z7214 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7487 u116 116),(R u65 Z69 65)⟩,⟨Z978,(R Z4936 u76 76),Z978,Z978⟩,⟨(R u102 Z1957 102),Z6030,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2946 113),(R (R Z6826 u92 92) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4048,(R (R Z7645 u92 92) u104 104),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z5143,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z6226,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R Z6948 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4452,(R Z7794 u116 116),(R Z562 u76 76)⟩,⟨Z1393,Z5463,Z1393,Z1393⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6486 u92 92),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3273 63),Z7127,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4743 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5745,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2719 49),Z6720,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R Z7250 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R (R Z7515 u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5004 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1989,Z6079,Z1989,Z1989⟩,⟨(R Z2991 u26 26),Z6850,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z377,(R Z4118 u76 76),Z7688,Z377⟩,⟨(R u22 Z1196 22),Z5191,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨Z3200,(R Z6978 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4522,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5595,Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6555,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7156 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),Z4781,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z5831,Z1765,Z1765⟩,⟨(R u102 Z2787 102),(R Z6741 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3615,Z7292,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R (R Z7408 u88 88) u116 116),(R u65 Z24 65)⟩,⟨Z864,Z4858,Z864,Z864⟩,⟨(R u36 Z1829 36),Z5903,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u127 Z2850 127),Z6777,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3879,(R (R Z7539 u88 88) u104 104),(R u1 Z212 1)⟩,⟨(R u22 Z1080 22),(R Z5054 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2104,Z6130,Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R Z7738 u116 116),(R u65 Z441 65)⟩,⟨(R u90 Z1319 90),Z5263,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2339,(R Z6366 u88 88),Z2339,Z2339⟩,⟨Z3229,Z7026,Z3229,Z3229⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨Z1510,Z5655,Z1510,Z1510⟩,⟨(R u113 Z2572 113),(R Z6630 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z7201,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z7444,(R u1 Z41 1)⟩,⟨Z964,Z4903,Z964,Z964⟩,⟨(R Z1893 u38 38),Z5998,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6798 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z4000,(R (R Z7564 u88 88) u116 116),(R Z269 u38 38)⟩,⟨(R u22 Z1096 22),Z5116,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2143,Z6198,Z2143,Z2143⟩,⟨Z3109,(R Z6932 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u90 Z502 90),Z4340,Z7765,(R u90 Z502 90)⟩,⟨Z1341,Z5312,Z1341,Z1341⟩,⟨(R u112 Z2378 112),Z6434,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3254 127),(R Z7084 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4699,Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5729,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),Z6698,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3498,(R (R Z7235 u92 92) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7500 u88 88),(R u1 Z91 1)⟩,⟨Z982,(R Z4964 u76 76),Z982,Z982⟩,⟨(R u102 Z1967 102),(R Z6046 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2955 113),(R Z6832 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4072 u76 76),(R Z7651 u92 92),(R u79 Z340 79)⟩,⟨(R u22 Z1183 22),Z5166,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2212,Z6234,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z585,Z4470,Z7814,Z585⟩,⟨Z1402,(R Z5491 u106 106),Z1402,Z1402⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6510,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3294 127),Z7131,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4750 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5752,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6724 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R Z7262 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z149,Z3848,(R (R Z7519 u88 88) u116 116),Z149⟩,⟨Z1023,(R Z5010 u76 76),Z1023,Z1023⟩,⟨Z2015,Z6087,Z2015,Z2015⟩,⟨Z3002,Z6854,Z3002,Z3002⟩⟩,⟨⟨(R Z400 u88 88),Z4140,Z7695,(R Z400 u88 88)⟩,⟨Z1200,(R Z5215 u106 106),Z1200,Z1200⟩,⟨(R u36 Z2250 36),Z6311,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3208,Z6982,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),Z4532,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R Z5601 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6563,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7166,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z766 15),(R Z4806 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R Z5840 u106 106),Z1808,Z1808⟩,⟨(R u102 Z2796 102),Z6748,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3619,(R (R Z7313 u88 88) u104 104),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,Z7351,(R u1 Z5 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4833,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1815 u100 100),(R Z5851 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),Z6754,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z162,Z3861,(R Z7525 u88 88),Z162⟩,⟨Z1064,(R Z5033 u76 76),Z1064,Z1064⟩,⟨(R (R Z2025 u104 104) u111 111),Z6098,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3024 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4158,Z7710,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R Z5240 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2258,Z6334,Z2258,Z2258⟩,⟨Z3218,(R Z6989 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z669,Z4543,Z669,Z669⟩,⟨Z1494,Z5626,Z1494,Z1494⟩,⟨Z2541,Z6579,Z2541,Z2541⟩,⟨Z3399,(R Z7185 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R Z7424 u92 92),(R u65 Z29 65)⟩,⟨(R Z913 u86 86),Z4882,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1834 36),Z5954,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2872,Z6784,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R u22 Z1085 22),(R Z5066 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2125,(R Z6159 u116 116),Z2125,Z2125⟩,⟨Z3085,(R Z6905 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),(R Z4228 u106 106),Z7744,(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),Z5289,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2347 u111 111),(R Z6378 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R Z4661 u106 106),Z704,Z704⟩,⟨(R u90 Z1527 90),(R Z5680 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2577 113),(R Z6662 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3458,(R Z7206 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R Z7458 u116 116),(R u65 Z62 65)⟩,⟨Z971,(R Z4920 u76 76),Z971,Z971⟩,⟨(R u102 Z1900 102),Z6013,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2914 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4024 u106 106),(R Z7633 u92 92),(R u102 Z288 102)⟩,⟨Z1151,Z5127,Z1151,Z1151⟩,⟨Z2149,Z6210,Z2149,Z2149⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6939 u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4362,Z7775,(R u15 Z519 15)⟩,⟨Z1367,Z5443,Z1367,Z1367⟩,⟨(R u112 Z2390 112),(R Z6455 u92 92),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7092 u88 88) u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1606,(R Z5735 u106 106),Z1606,Z1606⟩,⟨(R u36 Z2666 36),Z6710,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3528,(R Z7241 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u65 Z115 65)⟩,⟨Z987,(R Z4986 u76 76),Z987,Z987⟩,⟨(R (R u102 Z1972 102) u104 104),Z6063,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2966,(R Z6841 u104 104),Z2966,Z2966⟩⟩,⟨⟨Z353,(R Z4092 u76 76),(R (R Z7671 u92 92) u104 104),Z353⟩,⟨Z1188,(R Z5173 u106 106),Z1188,Z1188⟩,⟨Z2223,Z6254,Z2223,Z2223⟩,⟨Z3177,(R Z6957 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z591,Z4492,(R (R Z7830 u104 104) u116 116),Z591⟩,⟨Z1413,Z5501,Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z6526,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),Z7139,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4761 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6730,Z2750,Z2750⟩,⟨Z3586,Z7279,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7400 u88 88),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4838,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1821 36),Z5856,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2834 127),Z6758,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3866,(R Z7529 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R (R Z5039 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2036 36),Z6110,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3049 127),(R Z6875 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R Z7724 u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),Z5247,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,Z6342,Z2295,Z2295⟩,⟨Z3222,Z6999,Z3222,Z3222⟩⟩,⟨⟨Z688,Z4550,Z688,Z688⟩,⟨Z1499,(R Z5636 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2545 49),Z6594,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z7191,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R Z7432 u92 92),(R u65 Z34 65)⟩,⟨Z941,Z4889,Z941,Z941⟩,⟨(R u36 Z1838 36),Z5970,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2881,Z6789,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z238 65),(R Z3976 u76 76),(R (R Z7554 u88 88) u116 116),(R u65 Z238 65)⟩,⟨(R u22 Z1089 22),Z5091,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2134 u106 106),(R Z6178 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3092,(R Z6910 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z472,Z4236,(R Z7752 u104 104),Z472⟩,⟨(R u90 Z1334 90),(R Z5296 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2358,(R Z6395 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3244 63),Z7049,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,(R Z4668 u106 106),Z710,Z710⟩,⟨(R u90 Z1539 90),Z5693,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2598 49),Z6675,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7211 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R Z7472 u104 104),(R u65 Z66 65)⟩,⟨Z975,(R (R Z4930 u76 76) u106 106),Z975,Z975⟩,⟨Z1923,Z6022,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6819 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4038,(R (R Z7640 u92 92) u116 116),(R u15 Z309 15)⟩,⟨Z1168,Z5137,Z1168,Z1168⟩,⟨Z2153,Z6219,Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z6945,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4440,(R Z7781 u104 104),(R u79 Z555 79)⟩,⟨(R Z1389 u92 92),Z5459,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6478 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7112 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4736 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,Z5740,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6716,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,Z7246,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u65 Z126 65)⟩,⟨Z999,(R Z4991 u76 76),Z999,Z999⟩,⟨(R (R u102 Z1976 102) u104 104),Z6071,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2988 u26 26),Z6846,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z372,(R Z4104 u76 76),(R Z7683 u92 92),Z372⟩,⟨(R u22 Z1193 22),Z5184,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2238 u111 111),Z6286,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3196,(R Z6973 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z630 15),Z4506,(R Z7846 u116 116),(R u15 Z630 15)⟩,⟨(R Z1418 u26 26),Z5508,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),Z4769,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u38 38),Z5827,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),Z6738,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3595,Z7288,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R Z7405 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4854,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1826 36),Z5868,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2846 127),(R Z6765 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3875,(R Z7535 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),(R Z5048 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6122 u92 92),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u127 Z3057 127),(R Z6887 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,Z7735,(R u65 Z434 65)⟩,⟨Z1274,Z5257,Z1274,Z1274⟩,⟨Z2319,(R Z6358 u88 88),Z2319,Z2319⟩,⟨Z3226,Z7008,Z3226,Z3226⟩⟩,⟨⟨Z692,Z4626,Z692,Z692⟩,⟨Z1504,Z5650,Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6615,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,Z7197,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7440,(R u1 Z38 1)⟩,⟨Z951,Z4897,Z951,Z951⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨Z2885,(R Z6795 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u22 Z259 22),Z3984,(R (R Z7561 u88 88) u116 116),(R u22 Z259 22)⟩,⟨(R u22 Z1093 22),Z5100,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2140,Z6191,Z2140,Z2140⟩,⟨Z3096,Z6915,Z3096,Z3096⟩⟩,⟨⟨(R Z484 u26 26),Z4324,Z7758,(R Z484 u26 26)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5305,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R Z2373 u38 38),Z6410,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3250 127),Z7080,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4688,Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5725 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6691 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R Z7227 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7494 u88 88) u104 104),(R u65 Z70 65)⟩,⟨Z979,(R Z4955 u76 76),Z979,Z979⟩,⟨(R u102 Z1958 102),Z6034,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2947 113),(R Z6827 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4052 u76 76),(R Z7646 u92 92),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),Z5145,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2159,Z6227,Z2159,Z2159⟩,⟨(R u127 Z3152 127),(R Z6949 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4460,(R Z7795 u116 116),Z567⟩,⟨Z1399,(R Z5481 u106 106),Z1399,Z1399⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6487 u92 92),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 Z3291 127),Z7128,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4746 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1656 u88 88),Z5746,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2727 113),Z6721,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,(R Z7254 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R Z7516 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5005 u76 76) u106 106),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1993,Z6082,Z1993,Z1993⟩,⟨Z2992,Z6851,Z2992,Z2992⟩⟩,⟨⟨Z378,(R Z4120 u76 76),(R Z7690 u104 104),Z378⟩,⟨(R u22 Z1197 22),Z5209,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u36 Z2244 36),(R Z6302 u92 92),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3201,(R (R Z6979 u92 92) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),Z4524,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,Z5596,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R Z6558 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7157 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),Z4782,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1770 36),Z5836,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2790,Z6742,Z2790,Z2790⟩,⟨Z3616,(R Z7293 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7409 u88 88),(R u65 Z25 65)⟩,⟨(R Z888 u26 26),(R Z4876 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1830 36),(R Z5907 u92 92),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2852 127),(R Z6779 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R (R Z7543 u88 88) u116 116),(R u1 Z213 1)⟩,⟨(R u22 Z1081 22),(R Z5055 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2108,Z6131,Z2108,Z2108⟩,⟨Z3068,Z6895,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4202,Z7739,(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),Z5265,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2342 u111 111),(R Z6370 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3232 63),Z7029,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨(R u22 Z1514 22),(R Z5656 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2573 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z7202 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7446 u104 104),(R u1 Z42 1)⟩,⟨Z966,(R Z4908 u76 76),Z966,Z966⟩,⟨(R Z1894 u38 38),Z5999,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6799 u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z275,Z4002,(R (R Z7565 u88 88) u116 116),Z275⟩,⟨(R u22 Z1100 22),(R Z5120 u106 106),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2144,Z6199,Z2144,Z2144⟩,⟨(R Z3118 u116 116),(R Z6934 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4344 u106 106),(R Z7766 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1343,Z5432,Z1343,Z1343⟩,⟨(R u102 Z2382 102),(R Z6439 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),(R Z7085 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4700,Z720,Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5730,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2655 36),(R Z6702 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3500,(R Z7236 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R (R Z7501 u88 88) u92 92),(R u1 Z92 1)⟩,⟨Z983,(R Z4979 u76 76),Z983,Z983⟩,⟨(R u102 Z1968 102),Z6050,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2956 113),Z6834,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4074 u76 76),(R (R Z7653 u92 92) u104 104),(R u79 Z341 79)⟩,⟨(R u22 Z1184 22),Z5167,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2214,(R Z6238 u88 88),Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R Z6953 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z587,Z4472,(R Z7822 u104 104),Z587⟩,⟨Z1403,(R Z5492 u106 106),Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z6518,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7132,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4751,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5817 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6725,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,Z7263,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3849,(R Z7520 u88 88),Z152⟩,⟨(R u22 Z1025 22),(R Z5011 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2016,(R Z6090 u116 116),Z2016,Z2016⟩,⟨(R u90 Z3004 90),(R Z6856 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z401 u104 104),Z4142,Z7696,(R Z401 u104 104)⟩,⟨Z1201,Z5219,Z1201,Z1201⟩,⟨(R u36 Z2251 36),Z6314,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3209,Z6983,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4534,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,Z5603,Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6566,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z7170 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z786 79),Z4810,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,(R Z5844 u106 106),Z1809,Z1809⟩,⟨(R Z2801 u86 86),Z6749,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,(R (R Z7317 u88 88) u116 116),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R Z7395 u116 116),(R u1 Z6 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4835,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1817,(R Z5852 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6755,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z173,Z3862,(R Z7526 u88 88),Z173⟩,⟨Z1065,(R Z5034 u76 76),Z1065,Z1065⟩,⟨(R (R Z2027 u104 104) u111 111),Z6102,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),(R Z6867 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4160,(R (R Z7715 u104 104) u116 116),Z406⟩,⟨(R Z1260 u26 26),Z5244,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2262 36),Z6335,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3219,Z6990,Z3219,Z3219⟩⟩,⟨⟨Z671,Z4544,Z671,Z671⟩,⟨Z1495,Z5630,Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6587,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7186,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R Z7425 u92 92),(R u65 Z30 65)⟩,⟨Z917,(R Z4884 u106 106),Z917,Z917⟩,⟨(R u36 Z1835 36),Z5955,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2875,Z6785,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R (R Z7550 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R u22 Z1086 22),Z5070,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2130 u106 106),Z6163,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,Z6906,Z3086,Z3086⟩⟩,⟨⟨Z455,Z4230,Z7747,Z455⟩,⟨(R u90 Z1331 90),Z5290,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2348,(R Z6386 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z7038,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,(R Z4662 u106 106),Z705,Z705⟩,⟨(R u90 Z1532 90),Z5681,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2593 u116 116),(R Z6663 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3460,(R (R Z7208 u88 88) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7459,(R u65 Z63 65)⟩,⟨Z972,(R Z4922 u76 76),Z972,Z972⟩,⟨(R u102 Z1901 102),Z6015,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2920 49),(R Z6804 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4028,(R Z7634 u92 92),(R Z294 u86 86)⟩,⟨Z1153,(R Z5131 u106 106),Z1153,Z1153⟩,⟨Z2150,Z6211,Z2150,Z2150⟩,⟨(R (R Z3123 u92 92) u116 116),Z6941,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4364,(R Z7776 u104 104),(R u15 Z531 15)⟩,⟨Z1381,(R Z5447 u106 106),Z1381,Z1381⟩,⟨(R u102 Z2394 102),(R (R Z6466 u92 92) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3264,(R Z7093 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1617,(R Z5736 u106 106),Z1617,Z1617⟩,⟨(R u36 Z2667 36),Z6711,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3536,Z7243,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R (R Z7506 u88 88) u92 92),(R u65 Z116 65)⟩,⟨Z988,(R Z4988 u76 76),Z988,Z988⟩,⟨(R (R u102 Z1973 102) u104 104),Z6066,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2976,Z6842,Z2976,Z2976⟩⟩,⟨⟨Z365,(R (R Z4096 u76 76) u106 106),(R Z7677 u92 92),Z365⟩,⟨Z1190,(R Z5175 u106 106),Z1190,Z1190⟩,⟨Z2224,Z6255,Z2224,Z2224⟩,⟨Z3185,(R Z6958 u88 88),Z3185,Z3185⟩⟩,⟨⟨Z618,Z4494,(R (R Z7831 u104 104) u116 116),Z618⟩,⟨Z1414,Z5502,Z1414,Z1414⟩,⟨(R u113 Z2525 113),Z6530,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7141,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4763,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5823,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6731,Z2753,Z2753⟩,⟨Z3589,Z7281,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7401 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4851,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1822 36),Z5861,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2837 127),Z6760,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3868,(R Z7530 u88 88),(R Z190 u100 100)⟩,⟨(R Z1072 u86 86),(R (R Z5040 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z2037 36),(R Z6114 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3050 127),Z6880,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R Z7730 u116 116),(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),(R Z5251 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2300,Z6346,Z2300,Z2300⟩,⟨Z3223,Z7000,Z3223,Z3223⟩⟩,⟨⟨Z689,Z4552,Z689,Z689⟩,⟨Z1500,(R Z5637 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z7192,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7434,Z35⟩,⟨Z948,Z4893,Z948,Z948⟩,⟨(R u36 Z1840 36),(R Z5974 u88 88),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2882,(R Z6790 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z239 65),Z3978,(R Z7556 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1090 22),(R Z5095 u106 106),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2135,Z6182,Z2135,Z2135⟩,⟨Z3093,Z6912,Z3093,Z3093⟩⟩,⟨⟨(R Z480 u26 26),Z4242,(R Z7753 u104 104),(R Z480 u26 26)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5297 u106 106),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2367,(R Z6398 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z7051,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z711,(R Z4672 u106 106),Z711,Z711⟩,⟨Z1542,Z5699,Z1542,Z1542⟩,⟨(R u49 Z2610 49),(R Z6679 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R (R Z7212 u88 88) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,Z7481,(R u65 Z67 65)⟩,⟨Z976,(R Z4934 u76 76),Z976,Z976⟩,⟨(R u102 Z1955 102),Z6023,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2940 113),(R (R Z6822 u92 92) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4040,(R Z7641 u92 92),(R u15 Z317 15)⟩,⟨Z1171,Z5140,Z1171,Z1171⟩,⟨Z2154,(R Z6222 u116 116),Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R Z6946 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4444 u106 106),Z7786,(R u79 Z556 79)⟩,⟨(R Z1390 u92 92),Z5461,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 Z2492 112),(R Z6479 u92 92),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3269 63),(R Z7116 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4738 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1630,Z5742,Z1630,Z1630⟩,⟨(R u49 Z2712 49),(R Z6717 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3542,Z7247,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R (R Z7510 u88 88) u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4997 u76 76),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1977,(R Z6075 u104 104),Z1977,Z1977⟩,⟨(R Z2989 u26 26),Z6847,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z374,(R Z4112 u76 76),(R (R Z7685 u92 92) u116 116),Z374⟩,⟨(R u22 Z1194 22),Z5185,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2240 u111 111),Z6290,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3197,(R (R Z6975 u92 92) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z632 15),Z4510,(R Z7849 u116 116),(R u15 Z632 15)⟩,⟨(R Z1420 u26 26),Z5587,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,(R Z7152 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4773,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 Z1757 102),Z5829,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2781,Z6739,Z2781,Z2781⟩,⟨Z3613,Z7289,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7406 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4856,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1827 36),Z5872,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2847 127),(R Z6767 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R (R Z7536 u88 88) u116 116),(R u1 Z201 1)⟩,⟨(R u22 Z1078 22),(R Z5049 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6889 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4186,Z7736,(R u65 Z437 65)⟩,⟨Z1280,Z5260,Z1280,Z1280⟩,⟨Z2321,(R Z6362 u88 88),Z2321,Z2321⟩,⟨Z3227,(R Z7020 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z693,Z4628,Z693,Z693⟩,⟨(R u22 Z1508 22),Z5651,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2550 49),(R Z6618 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z7199 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7441 u116 116),(R u1 Z39 1)⟩,⟨Z952,Z4901,Z952,Z952⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6796 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u22 Z261 22),Z3990,(R Z7562 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1094 22),Z5101,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2141,Z6194,Z2141,Z2141⟩,⟨Z3097,Z6916,Z3097,Z3097⟩⟩,⟨⟨(R Z485 u26 26),Z4326,(R Z7760 u116 116),(R Z485 u26 26)⟩,⟨(R u90 Z1339 90),Z5310,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6411,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u127 Z3252 127),Z7081,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,Z4692,Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5726,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6694,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7228 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R (R Z7498 u88 88) u116 116),(R u65 Z71 65)⟩,⟨Z980,(R (R Z4959 u76 76) u106 106),Z980,Z980⟩,⟨(R u102 Z1959 102),Z6038,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2952 113),Z6829,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4054 u76 76),(R (R Z7649 u92 92) u116 116),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z5146,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,Z6230,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6950 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,Z4466,(R (R Z7800 u104 104) u116 116),Z579⟩,⟨Z1400,(R Z5488 u106 106),Z1400,Z1400⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6490 u92 92),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3292 127),Z7129,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4748 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5750,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2731 113),Z6722,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,Z7255,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R Z7517 u88 88),Z141⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5007 u76 76),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2001,Z6083,Z2001,Z2001⟩,⟨(R u90 Z2995 90),Z6852,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z380,Z4122,Z7692,Z380⟩,⟨(R u22 Z1198 22),Z5211,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2245,Z6306,Z2245,Z2245⟩,⟨Z3202,(R Z6980 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z647 79),(R Z4526 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z5597,Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z6559 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z763 15),Z4783,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1771 36),Z5837,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u102 Z2791 102),Z6744,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3617,Z7296,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7410 u88 88),(R u65 Z26 65)⟩,⟨(R u90 Z904 90),Z4877,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1831 36),Z5915,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2855,Z6780,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R (R Z7546 u88 88) u104 104),(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),(R Z5056 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2109,(R Z6142 u104 104),Z2109,Z2109⟩,⟨Z3071,Z6897,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4206,Z7740,(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),Z5266,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2343 u111 111),(R (R Z6373 u88 88) u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3233 63),Z7033,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,Z4648,Z697,Z697⟩,⟨(R u22 Z1515 22),Z5660,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2574 113),(R Z6646 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3454,(R (R Z7203 u88 88) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7450 u116 116),(R u1 Z43 1)⟩,⟨Z967,(R Z4910 u76 76),Z967,Z967⟩,⟨(R Z1896 u38 38),(R Z6002 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6800 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z277 102),Z4006,(R Z7566 u88 88),(R u102 Z277 102)⟩,⟨Z1129,Z5122,Z1129,Z1129⟩,⟨Z2145,Z6202,Z2145,Z2145⟩,⟨(R (R Z3119 u92 92) u116 116),Z6935,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z512,Z4348,(R Z7767 u116 116),Z512⟩,⟨Z1350,(R Z5436 u106 106),Z1350,Z1350⟩,⟨(R u102 Z2383 102),Z6446,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,Z4702,Z721,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5731,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2657 36),(R Z6703 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3503,Z7238,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R (R Z7502 u88 88) u92 92),(R u1 Z101 1)⟩,⟨Z984,(R Z4980 u76 76),Z984,Z984⟩,⟨(R u102 Z1969 102),(R Z6054 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2958 113),(R Z6836 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4076 u76 76),(R (R Z7657 u92 92) u116 116),(R u79 Z343 79)⟩,⟨(R u22 Z1185 22),Z5169,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2217,Z6242,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z6954 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z588,Z4482,(R (R Z7824 u104 104) u116 116),Z588⟩,⟨Z1404,(R Z5493 u106 106),Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z6519,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7135,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4753,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5818 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6727,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,Z7270,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7521 u88 88),Z158⟩,⟨Z1037,(R (R Z5029 u76 76) u106 106),Z1037,Z1037⟩,⟨Z2019,(R Z6091 u116 116),Z2019,Z2019⟩,⟨(R u90 Z3006 90),Z6857,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4144,(R Z7698 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1202,Z5220,Z1202,Z1202⟩,⟨Z2252,Z6318,Z2252,Z2252⟩,⟨Z3210,(R Z6985 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),Z4536,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,Z5605,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6567,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R Z7174 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z787 79),Z4811,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),(R Z5845 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R Z6750 u88 88),Z2806,Z2806⟩,⟨Z3632,(R (R Z7340 u92 92) u116 116),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R Z7398 u88 88),(R u1 Z9 1)⟩,⟨Z811,Z4836,Z811,Z811⟩,⟨(R u36 Z1819 36),Z5854,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2823 63),Z6756,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z179,Z3863,(R Z7527 u88 88),Z179⟩,⟨Z1069,(R Z5035 u76 76),Z1069,Z1069⟩,⟨(R (R Z2028 u104 104) u111 111),Z6103,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3037 63),Z6870,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4164 u106 106),(R Z7716 u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),Z5245,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 Z2274 112),(R Z6338 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3220,Z6992,Z3220,Z3220⟩⟩,⟨⟨Z676,Z4546,Z676,Z676⟩,⟨Z1496,(R Z5633 u106 106),Z1496,Z1496⟩,⟨(R u49 Z2543 49),(R Z6590 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7188 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,(R (R Z7427 u92 92) u104 104),(R u65 Z31 65)⟩,⟨Z939,(R Z4886 u106 106),Z939,Z939⟩,⟨(R u36 Z1836 36),Z5959,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2878,(R Z6786 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z233 65),Z3907,(R (R Z7551 u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R u22 Z1087 22),Z5071,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2131 u106 106),Z6170,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3087,Z6907,Z3087,Z3087⟩⟩,⟨⟨Z459,Z4232,(R Z7748 u104 104),Z459⟩,⟨(R u90 Z1332 90),(R Z5293 u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2354,(R (R Z6390 u88 88) u116 116),Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R Z7039 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,(R Z4663 u106 106),Z708,Z708⟩,⟨(R u90 Z1533 90),(R Z5688 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2594,Z6667,Z2594,Z2594⟩,⟨Z3462,(R Z7209 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7460,(R u65 Z64 65)⟩,⟨Z973,(R Z4924 u76 76),Z973,Z973⟩,⟨(R u102 Z1905 102),(R Z6018 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2921 49),(R Z6805 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z4030,(R (R Z7636 u92 92) u104 104),Z300⟩,⟨Z1154,Z5135,Z1154,Z1154⟩,⟨Z2151,Z6215,Z2151,Z2151⟩,⟨Z3124,(R Z6943 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4368,(R Z7778 u104 104),(R u79 Z550 79)⟩,⟨Z1387,Z5453,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6470 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7094 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4730,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1624,(R Z5737 u106 106),Z1624,Z1624⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,⟨Z3538,Z7244,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R (R Z7507 u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z989,(R Z4989 u76 76),Z989,Z989⟩,⟨(R (R u102 Z1974 102) u104 104),Z6067,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2977,Z6843,Z2977,Z2977⟩⟩,⟨⟨Z366,(R Z4098 u76 76),(R (R Z7679 u92 92) u116 116),Z366⟩,⟨Z1191,(R Z5177 u106 106),Z1191,Z1191⟩,⟨Z2230,(R Z6266 u104 104),Z2230,Z2230⟩,⟨Z3194,(R Z6971 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4496,Z7836,(R u15 Z621 15)⟩,⟨(R Z1415 u26 26),Z5506,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2526 113),Z6534,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7142 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4765,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5825,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z6733,Z2755,Z2755⟩,⟨Z3591,Z7282,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7402 u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4852 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1824 36),Z5866,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2840 127),(R Z6761 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3873,(R (R Z7532 u88 88) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R (R Z5041 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2040,(R Z6115 u88 88),Z2040,Z2040⟩,⟨(R u127 Z3051 127),(R Z6881 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4178,Z7732,(R u1 Z423 1)⟩,⟨(R u90 Z1268 90),Z5255,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2312,(R Z6350 u88 88),Z2312,Z2312⟩,⟨Z3224,(R Z7006 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z690,(R Z4622 u106 106),Z690,Z690⟩,⟨(R u22 Z1502 22),Z5644,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2547 49),Z6607,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z7193,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,Z7435,(R u1 Z36 1)⟩,⟨Z949,Z4895,Z949,Z949⟩,⟨(R u36 Z1842 36),(R Z5982 u92 92),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2883,Z6791,Z2883,Z2883⟩⟩,⟨⟨Z244,Z3980,(R (R Z7558 u88 88) u116 116),Z244⟩,⟨(R u22 Z1091 22),Z5097,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2138,(R Z6186 u92 92),Z2138,Z2138⟩,⟨Z3094,Z6913,Z3094,Z3094⟩⟩,⟨⟨(R Z482 u26 26),Z4250,Z7754,(R Z482 u26 26)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5300,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6399 u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3248 127),Z7052,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,Z4676,Z714,Z714⟩,⟨(R u90 Z1545 90),Z5700,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2632 113),Z6683,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R Z7213 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7486 u116 116),(R u65 Z68 65)⟩,⟨Z977,(R Z4935 u76 76),Z977,Z977⟩,⟨(R u102 Z1956 102),Z6027,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2943 113),(R Z6825 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4046,(R Z7643 u92 92),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z5141 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,(R Z6223 u116 116),Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4448,(R Z7788 u116 116),(R u79 Z557 79)⟩,⟨(R Z1392 u92 92),Z5462,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u112 Z2493 112),(R (R Z6482 u92 92) u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u63 Z3271 63),(R Z7117 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4740 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1631,Z5744,Z1631,Z1631⟩,⟨(R u49 Z2717 49),(R Z6719 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z7248,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7512 u88 88),(R u65 Z128 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z5000 u76 76),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z1978,Z6078,Z1978,Z1978⟩,⟨(R Z2990 u26 26),(R Z6849 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z375,(R Z4116 u76 76),(R Z7687 u92 92),Z375⟩,⟨(R u22 Z1195 22),Z5186,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2241 u111 111),(R Z6294 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3199,(R Z6977 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),Z4512,(R Z7852 u116 116),(R u15 Z634 15)⟩,⟨Z1447,(R Z5591 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6551,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z7155 u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R Z4777 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5830,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u102 Z2782 102),Z6740,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3614,(R Z7290 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R Z7407 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4857,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1828 36),Z5883,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2849 127),(R Z6776 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3878,(R Z7537 u88 88),(R u1 Z207 1)⟩,⟨(R u22 Z1079 22),(R Z5050 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2084,Z6127,Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z6890,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4188,Z7737,(R u65 Z440 65)⟩,⟨Z1287,(R Z5261 u106 106),Z1287,Z1287⟩,⟨Z2326,(R Z6363 u88 88),Z2326,Z2326⟩,⟨Z3228,Z7023,Z3228,Z3228⟩⟩,⟨⟨Z694,Z4632,Z694,Z694⟩,⟨(R u22 Z1509 22),Z5652,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2551 49),(R Z6619 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,Z7200,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7442,(R u1 Z40 1)⟩,⟨Z961,Z4902,Z961,Z961⟩,⟨(R Z1892 u38 38),Z5995,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6797 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u22 Z264 22),Z3992,(R Z7563 u88 88),(R u22 Z264 22)⟩,⟨(R u22 Z1095 22),Z5115,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2142,Z6195,Z2142,Z2142⟩,⟨Z3100,(R Z6918 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u90 Z491 90),Z4328,Z7762,(R u90 Z491 90)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5311,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u112 Z2377 112),Z6426,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3253 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,Z4697,Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5727,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6695,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R (R Z7231 u92 92) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R Z7499 u88 88),Z88⟩,⟨Z981,(R Z4963 u76 76),Z981,Z981⟩,⟨(R u102 Z1960 102),Z6042,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),Z6830,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4064 u76 76),(R Z7650 u92 92),(R u79 Z335 79)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨Z2211,Z6231,Z2211,Z2211⟩,⟨(R u127 Z3154 127),(R Z6951 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z581,Z4468,Z7804,Z581⟩,⟨Z1401,(R Z5489 u106 106),Z1401,Z1401⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6494,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7130 u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4749 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,Z5751,Z1659,Z1659⟩,⟨(R u113 Z2732 113),Z6723,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R Z7258 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z146,Z3847,(R Z7518 u88 88),Z146⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z5009 u76 76),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2002,Z6086,Z2002,Z2002⟩,⟨(R u90 Z2998 90),(R Z6853 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z390,Z4132,(R Z7694 u116 116),Z390⟩,⟨Z1199,Z5214,Z1199,Z1199⟩,⟨Z2246,Z6310,Z2246,Z2246⟩,⟨Z3203,(R Z6981 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),(R Z4528 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z5600,Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6562,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7162,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z764 15),Z4802,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1772 36),(R Z5838 u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u102 Z2793 102),Z6747,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R (R Z7308 u88 88) u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7412,(R u65 Z27 65)⟩,⟨(R u90 Z905 90),Z4878,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1832 36),Z5931,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2859,Z6782,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R (R Z7547 u88 88) u104 104),(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),Z5061,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2121,Z6147,Z2121,Z2121⟩,⟨Z3075,Z6902,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z449 65),Z4210,(R Z7741 u104 104),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),Z5267,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2344 u111 111),(R (R Z6374 u88 88) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7034 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4652 u106 106),Z702,Z702⟩,⟨Z1516,Z5661,Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z6658,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z7204 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7451,(R u1 Z44 1)⟩,⟨Z969,(R Z4913 u76 76),Z969,Z969⟩,⟨Z1897,Z6007,Z1897,Z1897⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6801 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z284,Z4008,(R Z7590 u104 104),Z284⟩,⟨Z1130,Z5125,Z1130,Z1130⟩,⟨Z2146,Z6203,Z2146,Z2146⟩,⟨(R Z3120 u92 92),Z6936,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z517 15),Z4352,(R Z7769 u104 104),(R u15 Z517 15)⟩,⟨Z1364,Z5440,Z1364,Z1364⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6450 u92 92),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3259 127),(R Z7089 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,Z4704,Z722,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5732 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2661 36),(R Z6705 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3505,Z7239,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R (R Z7503 u88 88) u92 92),(R u1 Z103 1)⟩,⟨Z985,(R Z4983 u76 76),Z985,Z985⟩,⟨(R u102 Z1970 102),Z6058,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2961,Z6837,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u76 76),(R Z7658 u92 92),(R u79 Z344 79)⟩,⟨(R u22 Z1186 22),Z5170,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2218,(R Z6246 u92 92),Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R Z6955 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z589,Z4484,(R Z7825 u104 104),Z589⟩,⟨Z1411,Z5494,Z1411,Z1411⟩,⟨(R u49 Z2515 49),(R Z6522 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),Z7136,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4757,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6728 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3582,(R (R Z7275 u104 104) u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,(R Z7522 u88 88),(R u36 Z159 36)⟩,⟨Z1049,(R Z5030 u76 76),Z1049,Z1049⟩,⟨Z2022,Z6094,Z2022,Z2022⟩,⟨(R u90 Z3009 90),Z6859,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4146,(R Z7702 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,Z5221,Z1235,Z1235⟩,⟨(R u36 Z2256 36),(R Z6322 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3212,Z6986,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4541,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,Z5606,Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6571,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R Z7176 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4812,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1813 u100 100),(R Z5846 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2808 63),(R Z6752 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,(R Z7341 u92 92),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28623 ok28623)
