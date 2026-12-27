import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939323436) (lf 57349) (lf 57349)) (node (lf 129204361715851) (lf 138550948364346) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174932113) (lf 129752305074271) (lf 16174932113) (lf 16174932113)) (node (lf 9445854497302812360888) (lf 14765162556) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11476885643) (lf 123154966773776) (lf 11476885643) (lf 11476885643)) (node (lf 102816485367955) (lf 8043708252224643252268) (lf 102816485367955) (lf 102816485367955)) (node (lf 123160135155868) (lf 134153237839922) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034785) (lf 1062970469747884074) (lf 8658034785) (lf 8658034785))) (node (node (lf 99516339626131) (lf 1008906378532012056) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 1116998268757803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 108807751488355205487820872) (lf 134155989409896) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424565)) (node (node (lf 1826977) (lf 7896044218846057807900) (lf 1826977) (lf 1826977)) (node (lf 17248559289) (lf 115457848500232) (lf 17248559289) (lf 17248559289)) (node (lf 1657395039200723048) (lf 1044912086343516172) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 864791194952532022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 13825065036) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164759) (lf 14966997028) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250171) (lf 134156257493100) (lf 16846250171) (lf 16846250171))) (node (node (lf 95118293049483) (lf 1008885487811231760) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025331) (lf 8264961099116549947444) (lf 134702591025331) (lf 134702591025331)) (node (lf 843877) (lf 134153237889080) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 990900782021263416) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 119852807815192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 131948912148552) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040960235) (lf 81372987752456) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 6509830169) (lf 1008892084881031196) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044231) (lf 747674510333100044) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990771) (lf 7453313345080875483148) (lf 1990771) (lf 1990771)) (lf 89619861962768))) (node (node (node (lf 9597689991) (lf 1008911880586788928) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 7084333445201925619756) (lf 16040452263) (lf 16040452263)) (node (lf 794697) (lf 115461540069414) (lf 794697) (lf 794697)) (node (lf 1153060609606975724) (lf 127550328635428) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9731956871) (lf 12080021528) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 1008905279020531764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 122609640980550) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 16376283196) (lf 3473689) (lf 3473689))) (node (node (lf 14698111115) (lf 94568469331996) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 1135039055815114824) (lf 33539064438813) (lf 33539064438813)) (node (lf 110016824881924623630630956) (lf 8560117987306438590472) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359055)) (node (node (lf 1400995) (lf 98967723868206) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 120959097995276) (lf 1663051) (lf 1663051)) (node (lf 139104933028021) (lf 134154512597004) (lf 139104933028021) (lf 139104933028021)) (lf 136350381572120))) (node (node (node (lf 79174032212100) (lf 1135039058432458864) (lf 79174032212100) (lf 79174032212100)) (node (lf 1080969475363537040) (lf 9297996777246626889772) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 121510733439131) (lf 909820589593149482) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 1098976176753754150) (lf 2105535) (lf 2105535))) (node (node (lf 9731940489) (lf 94563100622872) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 8855301948771138011194) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 134153975357514) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1062977070173093992) (lf 3326245) (lf 3326245))) (node (node (lf 720662262378037388) (lf 774704902646890524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 630578720997998600) (lf 1564735) (lf 1564735)) (node (lf 7584210991) (lf 1099005861554880520) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 1035923583015338118) (lf 136351522422836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497035) (lf 122607895740472) (lf 7315497035) (lf 7315497035)) (node (lf 16577880247) (lf 828755799857102890) (lf 16577880247) (lf 16577880247)) (lf 12483584058)))) (node (node (node (node (lf 155659) (lf 963864889196724268) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 123158187999296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16107815056) (lf 105014500835364) (lf 16107815056) (lf 16107815056)) (node (lf 1153058410180968632) (lf 134153707356230) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1155085) (lf 7084324422609508073488) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 8855446056262632734764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 122607895019576) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 134152364458034) (lf 8657838145) (lf 8657838145))) (node (node (lf 98966516703378) (lf 1008908577555300376) (lf 98966516703378) (lf 98966516703378)) (node (lf 1116998273120780468) (lf 1116998268757835840) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136905372803303) (lf 134156257165407) (lf 136905372803303) (lf 136905372803303)) (lf 3277113)) (node (node (lf 1826971) (lf 864776895194464284) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 1044909887320743944) (lf 1728707) (lf 1728707)) (node (lf 16175194345) (lf 6789149493632830849036) (lf 16175194345) (lf 16175194345)) (lf 3539325))) (node (node (node (lf 73733) (lf 1080963977066709046) (lf 73733) (lf 73733)) (node (lf 130303739125901) (lf 16107044940) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568553951382) (lf 127556167467044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732019261) (lf 93462515236900) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 95118293049477) (lf 10469212184) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152768102578) (lf 7896044232040197341236) (lf 134152768102578) (lf 134152768102578)) (node (lf 942187) (lf 111057050353724) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 134154512957496) (lf 3178761) (lf 3178761))) (node (node (lf 10330428900450345598984) (lf 113254932774936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 855786745484361882) (lf 981897974504865864) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040943819) (lf 765686706262540296) (lf 16040943819) (lf 16040943819)) (lf 3227973)) (node (node (lf 10805813393) (lf 100067101294636) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 860288693293219852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 909804095509331980) (lf 16443662547) (lf 16443662547)) (lf 1134996725959720976))) (node (node (node (lf 11208351879) (lf 136352529055816) (lf 11208351879) (lf 11208351879)) (node (lf 11745468561) (lf 810742495758942252) (lf 11745468561) (lf 11745468561)) (node (lf 598041) (lf 120957419905062) (lf 598041) (lf 598041)) (node (lf 1153060609204256988) (lf 1062958370958917668) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 13892706443) (lf 589848) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 9298167918430513791028) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 1062958376529264710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1062977062656868412) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635340) (lf 102265050841116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738221977629) (lf 1135020364117164108) (lf 35738221977629) (lf 35738221977629)) (node (lf 139104127639725) (lf 115457848213512) (lf 139104127639725) (lf 139104127639725)) (lf 3359067)) (node (node (lf 10773348927598900822020) (lf 113261375242286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175256455500821782538) (lf 1062954524816015372) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9298276040563618513076) (lf 1099008060846604300) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 810737553593761820))) (node (node (node (lf 1138699) (lf 79169669234704) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 8265006130714777223212) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 1062972119015325738) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 945866983562887206) (lf 2056383) (lf 2056383))) (node (node (lf 1187981) (lf 1116987273641295896) (lf 1187981) (lf 1187981)) (node (lf 66524279136309) (lf 963872580610621498) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040927463) (lf 127557442535519) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 990879889489035404) (lf 6715425576528734748700) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516143) (lf 105012487553032) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 828743704692326412) (lf 16175194319) (lf 16175194319)) (lf 3244397)) (node (node (lf 32438747504683) (lf 12214403126) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 122608835264582) (lf 1695823) (lf 1695823)) (node (lf 9150697582724241866934) (lf 1044932980017791026) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1335372)))) (node (node (node (node (lf 1204357) (lf 1116987276527599660) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 622664) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953375891) (lf 105015708942372) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255135803) (lf 134153975791690) (lf 8255135803) (lf 8255135803))) (node (node (lf 42334217805837) (lf 8264952072126085890064) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061901273685835922) (lf 810743595270570030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 115461069725752) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 134155183996978) (lf 17249050817) (lf 17249050817))) (node (node (lf 3691192343) (lf 963875879145439256) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 8855419045659984740416) (lf 1531963) (lf 1531963)) (node (lf 131957033582820) (lf 6789032397843495747592) (lf 131957033582820) (lf 131957033582820)) (lf 3522875)) (node (node (lf 1564815) (lf 9150449837458353291292) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854519879) (lf 134149546172424) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16175177961) (lf 765688906493804556) (lf 16175177961) (lf 16175177961)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 927843788759089210) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 131955220676686) (lf 25841409253391) (lf 25841409253391)) (node (lf 712777) (lf 16376127524) (lf 712777) (lf 712777)) (node (lf 139105067245805) (lf 1062942977795899428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 774704907479523466) (lf 837755296490422296) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339772796967) (lf 864790089602433076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 127556167467068) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 120959567183932) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 1135020364117164056) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 981902372551442504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772246187) (lf 1062924286098178056) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 15100813457) (lf 11543347244) (lf 15100813457) (lf 15100813457)) (node (lf 4899528713) (lf 122604942229516) (lf 4899528713) (lf 4899528713)) (node (lf 16846315731) (lf 134149814321164) (lf 16846315731) (lf 16846315731)) (lf 107213926793240))) (node (node (node (lf 13356032135) (lf 1117005968225271886) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 8043591158634331406380) (lf 16174669969) (lf 16174669969)) (node (lf 8120967193) (lf 134151559438374) (lf 8120967193) (lf 8120967193)) (node (lf 1007711) (lf 16376283172) (lf 1007711) (lf 1007711))) (node (node (lf 7600842263877932630150) (lf 14630469656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 9297996782744185028662) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 115462277685322) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 1062964974337228874) (lf 3473695) (lf 3473695))) (node (node (lf 1279055281669775372) (lf 113260167282716) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 68723839311901) (lf 1008926169741606988) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135039063399416036) (lf 134149545885704) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375457)) (node (node (lf 56628540203047) (lf 102266661453876) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 12819005476) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135043461982748852) (lf 14094073892) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 927831143905607708))) (node (node (node (lf 2885902347) (lf 94567664025616) (lf 2885902347) (lf 2885902347)) (node (lf 63225878437907) (lf 927836086473392172) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675162) (lf 1004403883919212594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 990893084500230186) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 98960878764056) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 1116994970222952506) (lf 35737953542169) (lf 35737953542169)) (node (lf 16040911047) (lf 129757339074668) (lf 16040911047) (lf 16040911047)) (lf 3375405)) (node (node (lf 221199) (lf 7896017197248293535772) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 860288693024784392) (lf 1564847) (lf 1564847)) (node (lf 16040911055) (lf 134150351847436) (lf 16040911055) (lf 16040911055)) (lf 3408241)) (node (node (lf 90068884532266470469812234) (lf 131953610063926) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 14094426260) (lf 16040714443) (lf 16040714443)) (node (lf 136905775554793) (lf 115461070159928) (lf 136905775554793) (lf 136905775554793)) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 864790095440904244) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 15033172040) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 14965768228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 129757137240172) (lf 16980598971) (lf 16980598971))) (node (node (lf 81000834017453136196747268) (lf 79169938063376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661834789) (lf 6863008549512073887796) (lf 33538661834789) (lf 33538661834789)) (node (lf 1585337444088922144) (lf 1044940129259290680) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248952545) (lf 120958627577912) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429642899) (lf 1135012667535654936) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 113254932774984) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925227) (lf 8559919828922833928200) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 4362346525) (lf 1008892084880998428) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511622) (lf 122605479755788) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 17248952553) (lf 8707628891700623392780) (lf 17248952553) (lf 17248952553)) (lf 774708755769425936))) (node (node (node (lf 1105927) (lf 1116994973108994106) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (node (lf 8120967255) (lf 860285396503117862) (lf 8120967255) (lf 8120967255)) (node (lf 141304224719069) (lf 1044936275599491108) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3154255887) (lf 1116978477548142616) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508503) (lf 9298023803242437673012) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990887) (lf 16375341116) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1062960569982206012) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 1080987063388209176) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1008926169741606984) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930637) (lf 990889783683596296) (lf 68727060930637) (lf 68727060930637)) (lf 3162443)) (node (node (lf 319523) (lf 123156845821996) (lf 319523) (lf 319523)) (node (lf 860233) (lf 909804096918732812) (lf 860233) (lf 860233)) (node (lf 139104933028083) (lf 990902978091761676) (lf 139104933028083) (lf 139104933028083)) (lf 117658683621400))) (node (node (node (lf 9740205138888510980100) (lf 1117010368419266646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817425) (lf 7084387488397454164012) (lf 16174817425) (lf 16174817425)) (node (lf 12765696389844702937114) (lf 860288695306485802) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105595) (lf 134156257165348) (lf 2105595) (lf 2105595))) (node (node (lf 1224996691971784712) (lf 16912449560) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 864793387868880954) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906709733) (lf 1044946177043005514) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 8707908148962381332554) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 138548935098396) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 9150593984532266614870) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135037413930598572) (lf 8707773004689676255240) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3514795)) (node (node (lf 127005875364007) (lf 113261777895476) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 105014770171946) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 91269397708838) (lf 16712130791) (lf 16712130791)) (lf 13087637548))) (node (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 1116987273641525292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709890977949) (lf 115461540167730) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 120957688053802) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 1116991671687872536) (lf 14161207443) (lf 14161207443)) (node (lf 11511308769138242404404) (lf 9298276008120105762874) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15503777959) (lf 129757136912479) (lf 15503777959) (lf 15503777959)) (lf 3457327)) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 1004411577682149384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 76969840771084) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 102815948431499) (lf 12482838586) (lf 102815948431499) (lf 102815948431499)) (node (lf 16040714383) (lf 14967079060) (lf 16040714383) (lf 16040714383)) (node (lf 141303956283577) (lf 134152767832120) (lf 141303956283577) (lf 141303956283577)) (lf 16912769148))))) (node (node (node (node (node (lf 90117) (lf 107213927022636) (lf 90117) (lf 90117)) (node (lf 6862972516324592599178) (lf 12885491776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079569) (lf 129757338566764) (lf 16175079569) (lf 16175079569)) (node (lf 1153058410315284664) (lf 127553281785916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (node (lf 133603213615283) (lf 9150512896649229615148) (lf 133603213615283) (lf 133603213615283)) (node (lf 138553297944732) (lf 134152364744754) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 8707908131370195288106) (lf 8658034753) (lf 8658034753))) (node (node (lf 99516339626117) (lf 1116992771199516696) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 1135012667535720512) (lf 136902151184565) (lf 136902151184565)) (node (lf 13282160193960349040712) (lf 134155988697183) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359031)) (node (node (lf 1269911) (lf 8043618171436002656284) (lf 1269911) (lf 1269911)) (node (lf 1153027620231119008) (lf 120959097962504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132507192107241) (lf 1062926485121433612) (lf 132507192107241) (lf 132507192107241)) (lf 3391869))) (node (node (node (lf 1089541) (lf 100066497495094) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059404) (lf 14362001484) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116066455) (lf 14765514788) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 765703198936973348) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321394720901) (lf 1116971880478736400) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702322573461) (lf 9150404814656219037748) (lf 134702322573461) (lf 134702322573461)) (node (lf 876645) (lf 134155385372728) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 8560181064089500958776) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 123151745351704) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 136347495530568) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846266603) (lf 115458654142472) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 4362346513) (lf 9298167905236374257692) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 860280996711710732) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255332403) (lf 990893082486964236) (lf 8255332403) (lf 8255332403)) (lf 927831143100301328))) (node (node (node (lf 10134560903) (lf 1080969474624847936) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 6715425585324827770924) (lf 131403384971407) (lf 131403384971407)) (node (lf 991329) (lf 115459861766182) (lf 991329) (lf 991329)) (node (lf 1153060609606975708) (lf 129749620326436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745239183) (lf 12214255640) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 1135006070465953844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 120959568175174) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 127558113624124) (lf 3391773) (lf 3391773))) (node (node (lf 14698373275) (lf 95667980976156) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 963883575726948428) (lf 68723570860077) (lf 68723570860077)) (node (lf 110016382146554406048989228) (lf 8707691939896383438856) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408207)) (node (node (lf 1466531) (lf 105564793733166) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 120955675074572) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905641205941) (lf 1044956069225103372) (lf 136905641205941) (lf 136905641205941)) (lf 136352529055768))) (node (node (node (lf 9195012228) (lf 702640708586242064) (lf 9195012228) (lf 9195012228)) (node (lf 131954281660560) (lf 864785691287486508) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139083) (lf 122610311839786) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 8707691956389057855526) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 927836086473162776) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 9150449853951027707962) (lf 1515577) (lf 1515577)) (node (lf 7047274567) (lf 14765670495) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 134155989647464) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084564) (lf 8264916049926136627228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 532543) (lf 105013293678600) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 81373255991308) (lf 7449731119) (lf 7449731119)) (lf 3178857)) (node (node (lf 1035927981061849222) (lf 138550545711156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996941) (lf 12819005500) (lf 5167996941) (lf 5167996941)) (node (lf 16577781975) (lf 93468420964394) (lf 16577781975) (lf 16577781975)) (lf 12886237248)))) (node (node (node (node (lf 9518673074317735018500) (lf 981879287706239020) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8633913991695749628042) (lf 131954281152576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406352) (lf 105014769303588) (lf 131956429406352) (lf 131956429406352)) (node (lf 2056315) (lf 120959836258378) (lf 2056315) (lf 2056315))) (node (node (lf 24740957921293) (lf 774698305577123856) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 9150593961442522431532) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 891817741928415288) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 1098987172675502130) (lf 17249050873) (lf 17249050873))) (node (node (lf 98966046916740) (lf 1135009369000722456) (lf 98966046916740) (lf 98966046916740)) (node (lf 136351858475188) (lf 1135012667535753280) (lf 136351858475188) (lf 136351858475188)) (node (lf 136905372803301) (lf 666609719791681544) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 1237135) (lf 7600923335263932383260) (lf 1237135) (lf 1237135)) (node (lf 630857) (lf 1062954524547579912) (lf 630857) (lf 630857)) (node (lf 16175194345) (lf 747674507984289804) (lf 16175194345) (lf 16175194345)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1116992774085738550) (lf 2483134469) (lf 2483134469)) (node (lf 15906218125) (lf 16643981388) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568553853078) (lf 129755190755364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711438235534573676) (lf 891806189405683748) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 6346382602072256233604) (lf 774704900767711256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134152566751380) (lf 8264979113515059462196) (lf 134152566751380) (lf 134152566751380)) (node (lf 13060808272824844976162) (lf 14094426172) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3211529) (lf 1044956072177893432) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 119852807847960) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 1008919572671742024) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040943787) (lf 74770817515528) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 12953329821) (lf 102266124582956) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 1004403881369075724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662515) (lf 120955674787852) (lf 16443662515) (lf 16443662515)) (lf 89620666875928))) (node (node (node (lf 13355835527) (lf 123156241842252) (lf 13355835527) (lf 13355835527)) (node (lf 16174669997) (lf 810742496027377708) (lf 16174669997) (lf 16174669997)) (node (lf 991257) (lf 1044940128051331110) (lf 991257) (lf 991257)) (node (lf 1056879) (lf 120959835652132) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 622616) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 7084387493895012302902) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 134153707708486) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 134155988697148) (lf 3359007) (lf 3359007))) (node (node (lf 1279055281669775386) (lf 105563585773596) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 68723839311925) (lf 981902372551442508) (lf 68723839311925) (lf 68723839311925)) (node (lf 139104396091621) (lf 120955406352392) (lf 139104396091621) (lf 139104396091621)) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 123156980039726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328513094859710474) (lf 1062926485121916940) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1135043461982863540) (lf 97866467393572) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 819744752848519196))) (node (node (node (lf 2885787659) (lf 85771570872336) (lf 2885787659) (lf 2885787659)) (node (lf 63225610018867) (lf 9150449846254446313516) (lf 63225610018867) (lf 63225610018867)) (node (lf 120410684874907) (lf 134151827873834) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 801734196187250730) (lf 2023663) (lf 2023663))) (node (node (lf 1187977) (lf 1135001672419213336) (lf 1187977) (lf 1187977)) (node (lf 35737953558553) (lf 1116994970222919738) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577798375) (lf 127558315819112) (lf 16577798375) (lf 16577798375)) (lf 3195179)) (node (node (lf 270363) (lf 6862999529118679597084) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 122604673597448) (lf 1581247) (lf 1581247)) (node (lf 16175194287) (lf 81373256187916) (lf 16175194287) (lf 16175194287)) (lf 3309933)) (node (node (lf 90067113590792198824411146) (lf 12214435894) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12322920488879339945998) (lf 111063493410890) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 134152365178930) (lf 2039929) (lf 2039929)) (lf 13825761358)))) (node (node (node (node (lf 1335429) (lf 1135001675037114412) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 13825065032) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113218) (lf 122607894986788) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 14765670548) (lf 16980599027) (lf 16980599027))) (node (node (lf 80999653353768227677749252) (lf 837748700360425488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 1827031) (lf 122609640865848) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 1099005864373452850) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838675991) (lf 1008911876090232856) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 9298167925027583557696) (lf 33539064487979) (lf 33539064487979)) (node (lf 136355080093924) (lf 630578718649188360) (lf 136355080093924) (lf 136355080093924)) (lf 3277117)) (node (node (lf 8191210140627507527822) (lf 9298023790048298139676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512367419398) (lf 134155384979464) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17248952557) (lf 7305676342096147333132) (lf 17248952557) (lf 17248952557)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 981886984287633466) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 123159664394326) (lf 61026049810471) (lf 61026049810471)) (node (lf 991319) (lf 16375341092) (lf 991319) (lf 991319)) (node (lf 139105067245789) (lf 134152364376100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 774704907278172292) (lf 864776894657298456) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796951) (lf 7896071253637961613364) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876163) (lf 129755190755388) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 1044943972181000252) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 1008923970718318616) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 1008923970718318664) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224444023324234301610) (lf 765686707470549000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227975)) (node (node (lf 15101075617) (lf 113261241024556) (lf 15101075617) (lf 15101075617)) (node (lf 7047028807) (lf 891817738975625228) (lf 7047028807) (lf 7047028807)) (node (lf 16846315699) (lf 8560181039900245147660) (lf 16846315699) (lf 16846315699)) (lf 100066497314840))) (node (node (node (lf 7305658333200028598407) (lf 1135020366734786638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953428113) (lf 8264952087519248678956) (lf 12953428113) (lf 12953428113)) (node (lf 8120770585) (lf 134155385225254) (lf 8120770585) (lf 8120770585)) (node (lf 974959) (lf 129757136912420) (lf 974959) (lf 974959))) (node (node (lf 1187857) (lf 15033171992) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 864791189114060854) (lf 135801968418983) (lf 135801968418983)) (node (lf 893029) (lf 122609641013322) (lf 893029) (lf 893029)) (node (lf 3490079) (lf 134154513104970) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 123155772080156) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661785629) (lf 1080987063388209228) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298240007368016167084) (lf 8560181037701221892104) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408225)) (node (node (lf 10847144907794593103878) (lf 105565196386356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439435) (lf 9932890148) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147479) (lf 127553281785892) (lf 8121147479) (lf 8121147479)) (lf 1008895937198424092))) (node (node (node (lf 5033517067) (lf 98965710602256) (lf 5033517067) (lf 5033517067)) (node (lf 92484965266054652776169490) (lf 963864884029227052) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029609626) (lf 105015306321970) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 8560118005998136262698) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 98961147199512) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 8265105217603160948794) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040911015) (lf 16376283327) (lf 16040911015) (lf 16040911015)) (lf 3391789)) (node (node (lf 778267) (lf 8264952078723155656732) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 105012487749640) (lf 1581121) (lf 1581121)) (node (lf 16040911023) (lf 747674506507878412) (lf 16040911023) (lf 16040911023)) (lf 3457393)) (node (node (lf 102816082665643) (lf 136351656640566) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893197967) (lf 14094073951) (lf 13893197967) (lf 13893197967)) (node (lf 136905775554745) (lf 120958628298808) (lf 136905775554745) (lf 136905775554745)) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 1008905283517022260) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 16107044936) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 108864469516324) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 16376365204) (lf 16846315739) (lf 16846315739))) (node (node (lf 81000834017453136398098436) (lf 927820693310603280) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538930286629) (lf 7084369478396991160372) (lf 33538930286629) (lf 33538930286629)) (node (lf 17248821469) (lf 1062954527768805432) (lf 17248821469) (lf 17248821469)) (node (lf 17248952513) (lf 1044936275599523896) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159239) (lf 5100863512) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 117653516157000) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315742795) (lf 8707493781512778776584) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 6509830173) (lf 1116978477548503068) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 105012755988492) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248952553) (lf 801717703512834060) (lf 17248952553) (lf 17248952553)) (lf 819744752043212816))) (node (node (node (lf 2617319431) (lf 105564055633984) (lf 2617319431) (lf 2617319431)) (node (lf 11745452175) (lf 136355548954736) (lf 11745452175) (lf 11745452175)) (node (lf 6510272537) (lf 860288695038050342) (lf 6510272537) (lf 6510272537)) (node (lf 141304224653533) (lf 1062950674377408548) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5301739535) (lf 1134992876326060056) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 98961147363380) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892547) (lf 16376389692) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 134153975185468) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 1117015860944044056) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1080987063388209224) (lf 33539064504365) (lf 33539064504365)) (node (lf 68727060930605) (lf 1098976174740488200) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 352291) (lf 131952938975276) (lf 352291) (lf 352291)) (node (lf 598025) (lf 115461539856396) (lf 598025) (lf 598025)) (node (lf 136905641320629) (lf 8560199054298754662412) (lf 136905641320629) (lf 136905641320629)) (lf 117660831105048))) (node (node (node (lf 9740205143286557491204) (lf 1080983768276009050) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105564794618000) (lf 837764093523214380) (lf 105564794618000) (lf 105564794618000)) (node (lf 12765696389844702937114) (lf 105014769451050) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105591) (lf 765703200144965670) (lf 2105591) (lf 2105591))) (node (node (lf 1224996691971768328) (lf 810742494416699416) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651925158) (lf 7600923351756606799930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443580645) (lf 1044946171204460618) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 1099008065007353930) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682645) (lf 6641602571436743295004) (lf 121506840682645) (lf 121506840682645)) (node (lf 95507501207548606221221916) (lf 9150593986731289870426) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1135039063399366828) (lf 120960373030920) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3539297)) (node (node (lf 127005338427527) (lf 119858847760436) (lf 127005338427527) (lf 127005338427527)) (node (lf 1053955576127045770) (lf 122606956216362) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130775) (lf 115459862200358) (lf 16712130775) (lf 16712130775)) (lf 11678277678))) (node (node (node (lf 13624254603) (lf 9664266256) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 1135001672419442732) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103053766813) (lf 1044940128856637490) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 1044928579018129450) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 837769590141796376) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750364184) (lf 105558217130048) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9076870068535266164902) (lf 16376365151) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506479)) (node (node (lf 1319063) (lf 819740899189112860) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601568) (lf 909832137216704520) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129856946281) (lf 891789696731217932) (lf 62129856946281) (lf 62129856946281)) (lf 3252619)) (node (node (lf 129205167038635) (lf 12482871354) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 127556167827560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641238713) (lf 108861583835196) (lf 136905641238713) (lf 136905641238713)) (lf 819749701120606252))))) (node (node (node (node (node (lf 90119) (lf 94568939356204) (lf 90119) (lf 90119)) (node (lf 8633913991695816810658) (lf 12885524544) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16107962574) (lf 16376127636) (lf 16107962574) (lf 16107962574)) (node (lf 1121531563521933496) (lf 129752305074236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13624500363) (lf 136349106503696) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 8265105209906579554348) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553499295900) (lf 134155385323570) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657969249) (lf 1098979476093993010) (lf 8657969249) (lf 8657969249))) (node (node (lf 810733704834072708) (lf 864793387331960856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 1008911876090331200) (lf 105565532897460) (lf 105565532897460)) (node (lf 13282196222757368004680) (lf 134155989672040) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424567)) (node (node (lf 1269903) (lf 8264979100320919928860) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 120955406639112) (lf 1630403) (lf 1630403)) (node (lf 16175194349) (lf 134149814124556) (lf 16175194349) (lf 16175194349)) (lf 3416479))) (node (node (node (lf 872488965) (lf 927841589735833654) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 14630469708) (lf 11611234445) (lf 11611234445)) (node (lf 1108007568553951430) (lf 14764728356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 1062940778772611108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 95117487743109) (lf 1134986279256653840) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025301) (lf 7084387492795500675124) (lf 134702591025301) (lf 134702591025301)) (node (lf 876647) (lf 108864469516348) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 990902981044551736) (lf 3482023) (lf 3482023))) (node (node (lf 1677910025) (lf 136347495497752) (lf 1677910025) (lf 1677910025)) (node (lf 138001260109979) (lf 138546787221576) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906726091) (lf 120956212281352) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 6509830161) (lf 9298275991627431346204) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 765688908842614796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577896691) (lf 8707691942095406694412) (lf 16577896691) (lf 16577896691)) (lf 981874338628845584))) (node (node (node (lf 11208302727) (lf 1135012670153392192) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 6862999537914772619308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794649) (lf 122609640718374) (lf 794649) (lf 794649)) (node (lf 1153060609606910172) (lf 16375054372) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13892722831) (lf 12482723864) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1008905279020564532) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 120959567388742) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 129757136912444) (lf 3473693) (lf 3473693))) (node (node (lf 8043618171440365453450) (lf 98966515908636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 981897974504865868) (lf 68723570860061) (lf 68723570860061)) (node (lf 110016824868412175078228012) (lf 891787497708158984) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490127)) (node (node (lf 10773348927599370608674) (lf 11677532206) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 58829174317131) (lf 1044940126306500620) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104664461493) (lf 1062970467734618124) (lf 139104664461493) (lf 139104664461493)) (lf 10940022812))) (node (node (node (lf 9664798854) (lf 9663873040) (lf 9664798854) (lf 9664798854)) (node (lf 131954281644176) (lf 7896071249239915102252) (lf 131954281644176) (lf 131954281644176)) (node (lf 121510733373595) (lf 1044940128319766570) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 1062940778772791334) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 963864884028997656) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 9298023806540972556346) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047274535) (lf 14967079122) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 990879889489084556) (lf 9150359765465805717532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516155) (lf 81372988039176) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 747678911399510028) (lf 16175194347) (lf 16175194347)) (lf 3211625)) (node (node (lf 8486322024707295297670) (lf 102266795671606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 14966489148) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781943) (lf 1062942980480794666) (lf 16577781943) (lf 16577781943)) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 1008900885470511148) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 16107962512) (lf 122606955348004) (lf 16107962512) (lf 16107962512)) (node (lf 8389615707) (lf 1044946174157324362) (lf 8389615707) (lf 8389615707))) (node (node (lf 42333143965709) (lf 783705504831881232) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 9298167914032467279916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 909832140437930040) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 1098989371698790450) (lf 17249050865) (lf 17249050865))) (node (node (lf 810733704834072708) (lf 105557948629016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261814) (lf 9298086860234290741312) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117024664621465828) (lf 630578717038575624) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391803)) (node (node (lf 1564823) (lf 7896071240443822080028) (lf 1564823) (lf 1564823)) (node (lf 1459221259950292996) (lf 1062924286098661384) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1974511) (lf 8707610877302113878028) (lf 1974511) (lf 1974511)) (lf 3383707))) (node (node (node (lf 106501) (lf 864793393975787578) (lf 106501) (lf 106501)) (node (lf 129753983303820) (lf 16912449612) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798001593970114710) (lf 129749620613156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711438235534573628) (lf 120957687906340) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 702640716170477700) (lf 810733698323546136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134152768102548) (lf 9297996781644673400884) (lf 134152768102548) (lf 134152768102548)) (node (lf 1892581) (lf 14966997052) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1062970470687408184) (lf 3293449) (lf 3293449))) (node (node (lf 3959660571) (lf 123151745384472) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 1117005965339246664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846250187) (lf 891787497707962376) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 15100813469) (lf 105564659515436) (lf 15100813469) (lf 15100813469)) (node (lf 598087) (lf 105012756185100) (lf 598087) (lf 598087)) (node (lf 16577880275) (lf 1044912086343712780) (lf 16577880275) (lf 16577880275)) (lf 1335320))) (node (node (node (lf 11208417415) (lf 981897979403911246) (lf 11208417415) (lf 11208417415)) (node (lf 12953444497) (lf 7600869300864496861228) (lf 12953444497) (lf 12953444497)) (node (lf 8120967241) (lf 1062954526560845862) (lf 8120967241) (lf 8120967241)) (node (lf 1056863) (lf 1062960569982205988) (lf 1056863) (lf 1056863))) (node (node (lf 13892706439) (lf 13825064984) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 837769591349788726) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 134153706922054) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 8707908146763358076998) (lf 3408159) (lf 3408159))) (node (node (lf 10478020867438799962124) (lf 10469572636) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 35738221912093) (lf 1008923970718318668) (lf 35738221912093) (lf 35738221912093)) (node (lf 139104396091565) (lf 1044909887320457224) (lf 139104396091565) (lf 139104396091565)) (lf 3490139)) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 12175328519691929477130) (lf 134153237528588) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1117027414004498612) (lf 101165002326052) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 837759151358033948))) (node (node (node (lf 5033271307) (lf 7084252365015470014480) (lf 5033271307) (lf 5033271307)) (node (lf 63225878454323) (lf 9298023798844391161900) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003407855771) (lf 134155385258026) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023647) (lf 1098976177022189610) (lf 2023647) (lf 2023647))) (node (node (lf 1319057) (lf 819754091852234776) (lf 1319057) (lf 1319057)) (node (lf 66524816023607) (lf 1135009369000837178) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257863) (lf 129756466503788) (lf 15638257863) (lf 15638257863)) (lf 3260715)) (node (node (lf 270351) (lf 7084360458003596869660) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 860280996443275272) (lf 1564859) (lf 1564859)) (node (lf 16040943823) (lf 909808497985142796) (lf 16040943823) (lf 16040943823)) (lf 3285391)) (node (node (lf 90068884532267570048622626) (lf 113261912113206) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12322920488879339913230) (lf 111060607295562) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440295481) (lf 101165002358840) (lf 66528440295481) (lf 66528440295481)) (lf 14362632278)))) (node (node (node (node (lf 1138823) (lf 819754099167117364) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 14362001480) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 12818284580) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 129756466151532) (lf 16980599019) (lf 16980599019))) (node (node (lf 81000834017446539126980612) (lf 8043618164838932889616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 95662612480046) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827023) (lf 120959098355768) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 1099008063396741170) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838921751) (lf 1080969471201902616) (lf 5838921751) (lf 5838921751)) (node (lf 33539064422427) (lf 9298239982621621616704) (lf 33539064422427) (lf 33539064422427)) (node (lf 136355549880550) (lf 7305541231908302716936) (lf 136355549880550) (lf 136355549880550)) (lf 3350935)) (node (node (lf 2214830105) (lf 85767007830044) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106405347334) (lf 105013293711372) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 17248952557) (lf 990885385905455116) (lf 17248952557) (lf 17248952557)) (lf 734172510832263184))) (node (node (node (lf 10000375941) (lf 1008908582051905594) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 131956428636256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 712729) (lf 16376389668) (lf 712729) (lf 712729)) (node (lf 139105067180253) (lf 101159096746020) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 774704907479523460) (lf 927827290380009496) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339772698647) (lf 8265006135112823734324) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876131) (lf 129749620613180) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 120959835652156) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 1117010363385823256) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 1080981565829988424) (lf 35738222026797) (lf 35738222026797)) (node (lf 1941613) (lf 8707628889501600137224) (lf 1941613) (lf 1941613)) (lf 3293511)) (node (node (lf 1008911880453062800) (lf 117659287601196) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4899528713) (lf 891789698409218060) (lf 4899528713) (lf 4899528713)) (node (lf 16309182643) (lf 8707754992490189996044) (lf 16309182643) (lf 16309182643)) (lf 105564055535640))) (node (node (node (lf 1122313) (lf 1008923975214694486) (lf 1122313) (lf 1122313)) (node (lf 16174817453) (lf 9297969755648862617644) (lf 16174817453) (lf 16174817453)) (node (lf 1794139) (lf 860285396771553322) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 16376365092) (lf 909407) (lf 909407))) (node (node (lf 1224988445433233416) (lf 16107044888) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 9150449851752004452406) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693605) (lf 120959836610634) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1044956073385853002) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230805) (lf 131951865233436) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 1135030259721961548) (lf 68723570810925) (lf 68723570810925)) (node (lf 1080994218402152620) (lf 8707754990291166740488) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473761)) (node (node (lf 10847144912192639614982) (lf 12080185396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461643) (lf 14966489124) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121147447) (lf 129752305074212) (lf 8121147447) (lf 8121147447)) (lf 1080953531236483100))) (node (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319406406334308386) (lf 1008900880974020652) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956382669815962) (lf 891817741525762098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 8707691958588081111082) (lf 1827007) (lf 1827007))) (node (node (lf 14161191059) (lf 963869282075574296) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 9150593969139103825978) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781959) (lf 16376389842) (lf 16577781959) (lf 16577781959)) (lf 3457325)) (node (node (lf 778255) (lf 9297969746852769595420) (lf 778255) (lf 778255)) (node (lf 11806208975238779568160) (lf 74773166522376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040714415) (lf 765688905285795852) (lf 16040714415) (lf 16040714415)) (lf 3482023)) (node (node (lf 96218878664843) (lf 138550679928886) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714439) (lf 14765514900) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 1044936278552674360) (lf 136905775456441) (lf 136905775456441)) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 1080962877555081268) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 16643981384) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804116164807) (lf 111063492804644) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 1062977065341255784) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321394720907) (lf 963849490866438160) (lf 86321394720907) (lf 86321394720907)) (node (lf 1387141674337476658) (lf 819754093060210740) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 15101304993) (lf 1062950674377728056) (lf 15101304993) (lf 15101304993)) (node (lf 17248821441) (lf 1062950674377441336) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429642887) (lf 113254932742168) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 119852807848008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 81372987555848) (lf 7315742763) (lf 7315742763)) (lf 3473729)) (node (node (lf 2214797329) (lf 1134992876326420508) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 76972189581324) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974505) (lf 1098976175008923660) (lf 1974505) (lf 1974505)) (lf 837759150552727568))) (node (node (node (lf 4764803079) (lf 927847087293972544) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (node (lf 5839069209) (lf 105014501015590) (lf 5839069209) (lf 5839069209)) (node (lf 139104664527069) (lf 134152767078436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301985295) (lf 11543085080) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 927840484519903284) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 909835989198389318) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 127557442535484) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 1135030259721961496) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1117015860944044104) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129722466349) (lf 7305739390291907379208) (lf 62129722466349) (lf 62129722466349)) (lf 3244363)) (node (node (lf 417827) (lf 136350985551916) (lf 417827) (lf 417827)) (node (lf 7047028745) (lf 115458116935692) (lf 7047028745) (lf 7047028745)) (node (lf 139104664576181) (lf 1098989369148653580) (lf 139104664576181) (lf 139104664576181)) (lf 123156241842200))) (node (node (node (lf 79174032212100) (lf 1117015863829921888) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281660588) (lf 837764093791649836) (lf 131954281660588) (lf 131954281660588)) (node (lf 121510733439179) (lf 122606955495466) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 8707628905994274553894) (lf 2105583) (lf 2105583))) (node (node (lf 9731956877) (lf 864785690750451736) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 7896071256936496496698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 1062960575552520266) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 16376365266) (lf 3260709) (lf 3260709))) (node (node (lf 121506840682637) (lf 6862963500321660567580) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714830349899919687724) (lf 9298240000213807661152) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1957999) (lf 134154512564232) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 819750800901554310) (lf 123157382692916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173196812426) (lf 105015307042866) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130743) (lf 1062940781457539110) (lf 16712130743) (lf 16712130743)) (lf 12080930868))) (node (node (node (lf 11476787339) (lf 9664299024) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 1008900880974053420) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103322218653) (lf 1062954527366152242) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 1062942977796046890) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 864791188308672536) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 927847081589669952) (lf 106115288719541) (lf 106115288719541)) (node (lf 1908841) (lf 1062977068226936936) (lf 1908841) (lf 1908841)) (lf 3522863)) (node (node (lf 1319055) (lf 7084387479601361141788) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705568800) (lf 909801897895477256) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13577380161132323242088) (lf 909804095509135372) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251)) (node (node (lf 129204227498123) (lf 123157785346106) (lf 129204227498123) (lf 129204227498123)) (node (lf 16175079631) (lf 127553281785951) (lf 16175079631) (lf 16175079631)) (node (lf 141303956185273) (lf 111060607123516) (lf 141303956185273) (lf 141303956185273)) (lf 837764099630121004))))) (node (node (node (node (node (lf 155655) (lf 927836092177694764) (lf 155655) (lf 155655)) (node (lf 8633859947400709554314) (lf 113262583201856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15034073232) (lf 16376389780) (lf 15034073232) (lf 15034073232)) (node (lf 1153058410315186360) (lf 16375775292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7453250302387237781643) (lf 138548129792016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 9150548925446248644652) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 105015708975160) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 1044932977064640562) (lf 8657969217) (lf 8657969217))) (node (node (lf 85771907383428) (lf 102259413696536) (lf 85771907383428) (lf 85771907383428)) (node (lf 1116998273120780468) (lf 1080969471202000960) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13282196226605860028488) (lf 134156257845356) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178809)) (node (node (lf 1564827) (lf 9150422815860589019164) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1044940126038065160) (lf 1663171) (lf 1663171)) (node (lf 16175194349) (lf 6272640659568023879692) (lf 16175194349) (lf 16175194349)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 1008906383028650038) (lf 2483101701) (lf 2483101701)) (node (lf 15906218155) (lf 15033172044) (lf 15906218155) (lf 15906218155)) (node (lf 999917328870719638) (lf 14967078948) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 828755793682972708) (lf 2072701) (lf 2072701))) (node (node (lf 95118293082253) (lf 8265123208911926280208) (lf 95118293082253) (lf 95118293082253)) (node (lf 101167217918100) (lf 837768491569725492) (lf 101167217918100) (lf 101167217918100)) (node (lf 942183) (lf 108858027065404) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 8707773031077955321912) (lf 3383707) (lf 3383707))) (node (node (lf 3825410057) (lf 138546787188760) (lf 3825410057) (lf 3825410057)) (node (lf 138001260044443) (lf 963883575726948424) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906726059) (lf 134150351814664) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 6510092321) (lf 98967589650476) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 860285394758287372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846332147) (lf 1098979473543856140) (lf 16846332147) (lf 16846332147)) (lf 1080953530431176720))) (node (node (node (lf 13355786375) (lf 117660831105096) (lf 13355786375) (lf 13355786375)) (node (lf 12953444525) (lf 7084360466799689891884) (lf 12953444525) (lf 12953444525)) (node (lf 991305) (lf 120959098208294) (lf 991305) (lf 991305)) (node (lf 1139548161054703836) (lf 1044943972181000228) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745222795) (lf 12885426200) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 8265105214304626065460) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990819) (lf 1044943978019749958) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 16376365116) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 1008919572671742028) (lf 35738221977645) (lf 35738221977645)) (node (lf 139104396091627) (lf 909801896486076424) (lf 139104396091627) (lf 139104396091627)) (lf 3539279)) (node (node (lf 10773348923200854310916) (lf 11677564974) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519692063703115) (lf 1044912086343999500) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1135043461982863588) (lf 8707908114877520871436) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 774708756574732316))) (node (node (node (lf 9664798852) (lf 864770297587499024) (lf 9664798852) (lf 9664798852)) (node (lf 1466419) (lf 8043645201829859950636) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 1062942977796333610) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056415) (lf 945864784539598886) (lf 2056415) (lf 2056415))) (node (node (lf 10805715085) (lf 1008900880973791256) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 102259682246714) (lf 31339772813337) (lf 31339772813337)) (node (lf 6912794663) (lf 127557443248232) (lf 6912794663) (lf 6912794663)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 9297933718055750565916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 122605479723016) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 765693309909024780) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 108861584040006) (lf 7315496973) (lf 7315496973)) (node (lf 16577650871) (lf 134151828308010) (lf 16577650871) (lf 16577650871)) (lf 1335368)))) (node (node (node (node (lf 1138821) (lf 1080958479508570156) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 138551351017536) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 105015306240036) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 1062960572666839114) (lf 8389615675) (lf 8389615675))) (node (node (lf 42334217707533) (lf 810727102596153360) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929061900174174208146) (lf 9298276000423524368428) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843423) (lf 115461540216888) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 134154512908338) (lf 17249050849) (lf 17249050849))) (node (node (lf 98966516703364) (lf 105558217064472) (lf 98966516703364) (lf 98966516703364)) (node (lf 136352328261812) (lf 8265105220901695832128) (lf 136352328261812) (lf 136352328261812)) (node (lf 1117024664621465828) (lf 6272523563778688778248) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506491)) (node (node (lf 1826967) (lf 8265006121918684200988) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 134153237495816) (lf 1630279) (lf 1630279)) (node (lf 16175177961) (lf 6789167508031340363788) (lf 16175177961) (lf 16175177961)) (lf 3473791))) (node (node (node (lf 303109) (lf 102265520750650) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 123159127523406) (lf 1433647) (lf 1433647)) (node (lf 794711) (lf 129757338239012) (lf 794711) (lf 794711)) (node (lf 14020102025499227553852) (lf 1044928579017981988) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 774698310208405636) (lf 819740897712504856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 864790089333997620) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 14765514812) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 134155184046136) (lf 3326217) (lf 3326217))) (node (node (lf 6107144219) (lf 136347495530520) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 1135020364117164104) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16846250155) (lf 1044909887320260616) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 12953329809) (lf 11543314476) (lf 12953329809) (lf 12953329809)) (node (lf 7047028807) (lf 76972189777932) (lf 7047028807) (lf 7047028807)) (node (lf 16577880243) (lf 1062926485121630220) (lf 16577880243) (lf 16577880243)) (lf 94568939094040))) (node (node (node (lf 13355901063) (lf 1080977171206242382) (lf 13355901063) (lf 13355901063)) (node (lf 16174817455) (lf 7896017206044386557996) (lf 16174817455) (lf 16174817455)) (node (lf 6510157849) (lf 134153237741606) (lf 6510157849) (lf 6510157849)) (node (lf 1007727) (lf 134153975185444) (lf 1007727) (lf 1007727))) (node (node (lf 13892968591) (lf 14362001432) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669463) (lf 9150422830154240180278) (lf 135802102669463) (lf 135802102669463)) (node (lf 860261) (lf 134155385487430) (lf 860261) (lf 860261)) (node (lf 3440927) (lf 1099005865715630150) (lf 3440927) (lf 3440927))) (node (node (lf 1279055281468424204) (lf 10469605404) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 68723839311917) (lf 1117010363385823308) (lf 68723839311917) (lf 68723839311917)) (node (lf 139104127590573) (lf 1062924286098374664) (lf 139104127590573) (lf 139104127590573)) (lf 3318163)) (node (node (lf 30239724199943) (lf 100067638165556) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694858) (lf 134149814607884) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1135041812513980596) (lf 9932603428) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 864780749122306076))) (node (node (node (lf 2885804043) (lf 702640711539064848) (lf 2885804043) (lf 2885804043)) (node (lf 63225610002451) (lf 94563100852268) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003407790235) (lf 860288695843356722) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 828755793951522858) (lf 2023615) (lf 2023615))) (node (node (lf 10134659219) (lf 864790088797028376) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 1008908577555447866) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 129756465823839) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 778273) (lf 810733699665920028) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 860285394489851912) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 1062930885316018188) (lf 16040943791) (lf 16040943791)) (lf 3375473)) (node (node (lf 90068884478223274941366282) (lf 123157516910646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 122609103700042) (lf 13893198023) (lf 13893198023)) (node (lf 8121032761) (lf 909828289731313720) (lf 8121032761) (lf 8121032761)) (lf 14631067738)))) (node (node (node (node (lf 1204359) (lf 837768497676632116) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 14630469704) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 6375833636) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 16376283284) (lf 16980599003) (lf 16980599003))) (node (node (lf 81000834017453136398098442) (lf 8265006115321614434320) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339638579237) (lf 927837185985019950) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843297) (lf 120958627864632) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 909828284765143096) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 1116998268757737496) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 9298276011418640646208) (lf 67624059232299) (lf 67624059232299)) (node (lf 136355549880548) (lf 7453115184498247565320) (lf 136355549880548) (lf 136355549880548)) (lf 3375425)) (node (node (lf 2214830097) (lf 927827290380369948) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504451858438) (lf 81373256474636) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1974509) (lf 8560054939110678544396) (lf 1974509) (lf 1974509)) (lf 10939924496))) (node (node (node (lf 81373256810629) (lf 1080966176089964602) (lf 81373256810629) (lf 81373256810629)) (node (lf 11142328850567594819598) (lf 136354475212896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272585) (lf 860280998456541222) (lf 6510272585) (lf 6510272585)) (node (lf 141304224719085) (lf 120958627545124) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1171471) (lf 1008892084880637976) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 9150449850652492824628) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925351) (lf 129757338239036) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1044946171204288572) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 1008926169741606936) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1117010363385823304) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129722712141) (lf 801715504489578504) (lf 62129722712141) (lf 62129722712141)) (lf 3342663)) (node (node (lf 303139) (lf 119858310889516) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 909832137485139980) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056519836713138) (lf 945866981818056716) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086818328))) (node (node (node (lf 40133852274697) (lf 1117010366271782998) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174653585) (lf 7084369473998944649260) (lf 16174653585) (lf 16174653585)) (node (lf 1558312547588464666) (lf 1004400584847409194) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 115457138689183988937637950) (lf 1062977062656868388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224996691971784716) (lf 16643981336) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968320663) (lf 1008906378532192310) (lf 135801968320663) (lf 135801968320663)) (node (lf 827429) (lf 120959835824202) (lf 827429) (lf 827429)) (node (lf 3178789) (lf 1062970471895367754) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230797) (lf 136349911810076) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 8043744299713359953998) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135039063399415980) (lf 1098987169856929800) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3490145)) (node (node (lf 100617059360903) (lf 12080218164) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 105014501736486) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130803) (lf 16375775268) (lf 16712130803) (lf 16712130803)) (lf 11544059948))) (node (node (node (lf 10403029131) (lf 102264245534736) (lf 10403029131) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 1080958476085690412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103322218715) (lf 909824987639660594) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 1098979475557122090) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013723795) (lf 1008905279020367896) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 9298167921729048674362) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781927) (lf 127558113624159) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 86441664369572614215221262) (lf 6863008536317934354460) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 891817738707189768) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8855513644349823500462) (lf 828739301008506892) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506545)) (node (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893165199) (lf 14765162591) (lf 13893165199) (lf 13893165199)) (node (lf 141303956283625) (lf 1062950677062189112) (lf 141303956283625) (lf 141303956283625)) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 837769597188259894) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 16912449608) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 14094426148) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 134155989057640) (lf 16846250203) (lf 16846250203))) (node (node (lf 95117487743115) (lf 981863889644355600) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740181) (lf 7896026217641687826484) (lf 101716973740181) (lf 101716973740181)) (node (lf 1153045214564941984) (lf 1062972119954849848) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 134152767111224) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 117653516124184) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 123151745384520) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7181262891) (lf 828743704423890952) (lf 7181262891) (lf 7181262891)) (lf 3506497)) (node (node (lf 4362346521) (lf 927827290380402716) (lf 4362346521) (lf 4362346521)) (node (lf 127007486173319) (lf 122604942032908) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105585) (lf 828739301277106188) (lf 2105585) (lf 2105585)) (lf 864780748316999696))) (node (node (node (lf 4765048839) (lf 981890282822516800) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 6641611587432091074604) (lf 11745419407) (lf 11745419407)) (node (lf 8120885273) (lf 909832139229970470) (lf 8120885273) (lf 8120885273)) (node (lf 9445872513900345131228) (lf 14764441636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731956875) (lf 11677319192) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 981883680853655604) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990891) (lf 115462009249862) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 129756465823804) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 1135043453861691416) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1117024657037197384) (lf 68723570860085) (lf 68723570860085)) (node (lf 68726792233005) (lf 990893082218528776) (lf 68726792233005) (lf 68726792233005)) (lf 3342667)) (node (node (lf 1368227) (lf 138550008840236) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 122609640505356) (lf 7047028745) (lf 7047028745)) (node (lf 139104933028069) (lf 1062964970176479244) (lf 139104933028069) (lf 139104933028069)) (lf 131952334995480))) (node (node (node (lf 79174032212100) (lf 1117024659922944112) (lf 79174032212100) (lf 79174032212100)) (node (lf 131953073684624) (lf 8043618180232095678508) (lf 131953073684624) (lf 131953073684624)) (node (lf 138003542139091) (lf 891817740988891178) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 801731997163995174) (lf 2105567) (lf 2105567))) (node (node (lf 1187983) (lf 94562832187416) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651826838) (lf 8265006138411358617658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134156258181349) (lf 1062960569982378058) (lf 134156258181349) (lf 134156258181349)) (node (lf 3309861) (lf 134156258001004) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 7084324429206577840156) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714816837451367415836) (lf 12819005535) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584211023) (lf 8707908112678497615880) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 1035927981531652258) (lf 131953475846196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 101165002645560) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 134151559872550) (lf 16577880279) (lf 16577880279)) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 119856431841296) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 1116987273641558060) (lf 133602945179827) (lf 133602945179827)) (node (lf 138553499295962) (lf 134152364482610) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034801) (lf 8707755008982864412714) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 963870381587218456) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 1008911876090298432) (lf 136901614297269) (lf 136901614297269)) (node (lf 66528037642313) (lf 1062977062656868447) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 1564833) (lf 837755297430192156) (lf 1564833) (lf 1564833)) (node (lf 12953526433) (lf 115461539823624) (lf 12953526433) (lf 12953526433)) (node (lf 1657395039200723052) (lf 120955674591244) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3187075)) (node (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101190289) (lf 129755191083116) (lf 15101190289) (lf 15101190289)) (node (lf 1153058410315284712) (lf 14094073916) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 864785697394393132))))))
set_option maxRecDepth 524288 in
private def p28343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cfa7a9c3871ea53c361b68f0c920711ec481424586e209121fdc49507f5080e0e08202840f07041034205838208121efc38707bd0f661c383d887af0e1c1eb45d18386174216dc36f05b50b7e1b782de85c30dbc17044138712104a198c36d06610cae1b6832a86530db419441e3837e078a0efc1bf03bd07960df81e48413070410448fd838223f2144c1c305110a360e1828c882b0e2420a41dd837e07721d4c385075110b6249842c8857124c2154429892610a216cc36f05b10b761b782dc8523070c148428b83860a2a147c1c3051d082e0e0820a874f0e141d343a3870a0e8a1d2c38507490f6e1c383da87bb0e1c1ee441987121062212c4930849109e2498426893f123c24f4475892211d2238c49108e111ce24884729deb0e1c77a43ab870a0eaa7d1c3891f453e2e0e08f8a9e2b124c78a4f3783863cda78fc36f1e3d3c4e0df8f1283c313e40f046cd8d9a05da7e9c4db0a1e12e42e447058efa1c127e8c1f306513f3e09b81609f9b08ec03e82069f97151c2a584c88283050408443ab80a213e41d54fc98386186430982909f8f032c06380209f8b280c46482eb13d13f0e30b847b0c85105e1c484169f83066419b8fbf825a052a7dec4d90a251b2639186c89f77186419549338896110c21989329f73159c2b284c89f6f3edc46382ed11853ede17b82ef13cd3ed605381669f6713bc2874fb1806601726dec3e107ce36f220bc5b5082d27ce4f988d69f5f04d405081609f5b1a342a68640882f03fc20b4fab870e14c4264432d86da0cb24f9ca0d05d627ca7d4c0f508313e9e01981071f4b005c02e4fa38922124c2094fa189ee13cc33b4277837a09da7cfc38901ea105a7cec61906593cee3468f3a87071a441c14f9b8712105a7ccc4e3007a141402d8f978ece1ab63a786ac9f2b00cc0314f93837e13bc0ef4f91817208da197c36d065d3e3e1b68619065d3e3609b81649f1714c404282089b73133c2824ab78ae615bc2644aa3837601ac0f848f9913226540458a6e91db36e41f08dc485d30ba447688f915360bdc55148f985d60bbc55b48ed85d223e447682ed11dd3e2633186590c0d3e1e1b685a70b560caa7c2c1bb00e607c2395c74f0e553e0e2cd858b0ced3e0625b84b90c491a9e27c86a69eff13642778f569efb19a4332866303b20b840c582449ef70dac34e81b307053de634886449eef15841b480b904693dd63c187850ee13dce24386850931192605380a10c9201240104f7189aa14740dd806b1e4e07bc78186d69edf3d5c34586769edb17d42fe86769ed7091403f80cf07b53da603981ee8dff1dfc37f4b559ed214ec29e8b549ed329f429c8a8c9ecf13242dc855085830d9c16046ab8d561c9a7b2c029071907860df8051048207827b1c2c50d4d3d8603d83d89ebf04e409a83d89ebb124c2ad80210266064a7adc7170def1e3437b4149890e12640a48f598ea61b0e3c286c29eaf185430984c8816b14a42bb40b18162003c05a4f55837e07827a9c07b07b51a9e0df86a69ea30dac1c14f4f89b617ec2874f4d82e2035a7a5c61708f6191222cc12f08b13d2603d83dc9e8f11ec3234f4589b214942aa4f43890e069c7a184990e3e1d5e3ac87569e87069c1be4f41806a3c140104f3f8c2204c418e4f3d86da188479dc5650ced3ce6248836d0c4619da79bc5b501fe0a320b4c5a5099217642e6416782ce05e40b44f3589a20722799c4e7007e0e5a798ceed1e5f01643c0c6d90d571e043554f2d845e034c12f46098c3219da302c6090cb61812795c7690db53ca635087249e4f06dc015821f03953c9628d85429e3b00c478e4f238156054c0ac81929e3b038c0574729871a151439487698ef61da2374cf1d0dd13c860188f169e3f179c08f82dc8e731ce478ec77f0e493c6e00a800f00c1071e01681bb0422135c0e34f19802a003c78bc0e300bd3c562f3811f0851043e2f885f70ced042630b847080cf043c008810880cb019c00680649e1f0e1c7874f1389de0b2c02681e29e233c140824f0f8a6202141ed4f0d8c420caa782c0f101de064a371cf050dc53c2e24a857507f53ba610b8e2c8c93054c0ac80a1032603bc77446478c8e19643244ee9837e02b4010815302b23ba2784c04f00413be60e182a31df11cd63a787348e5f1dfc39c46a18d421cba783c0f302153c163bf87629e071dfc374476589c60e52351c6a30ec93c0607a81069dff006c08347318d461cc277ec6790b011bae2ce85108dcb1b943c086ea95ab1dfc37147078dc61dfc38347558eaa1aee3ba86ba8ab7046408e80208aaf156c2578556922f046c08b80209207185c09c84708e9302e406c46a780a2078a1bdc36306f51a962b08685091202e40d284990ea21d5435386a50e921aec3b9845901ae0f942bf48fd80fa08ec10545d1853e03cc14645cb8ba212c42e542e99206245c17a82e911f9245e4818ad505ce245a481c2f305ca0bc44814efb888a110c21789349df303cc2d5828c9def05ec0c181649d4b0f8c7524ef5826a04e41ee4ea787c60f9c7534ef38cc2197c0aa815b03253bc60be818502c93bbe76283e71b553bb60db81c69c8b3bb47778e45052e3a22776ceed052a0a6c7194eef9d3e3bb671e82991d093bae0248ee9809a064a773c0350219342e6858025004e358a685cd1d0056342a772c1a706f1) (ReplayFast.packedGroup 6 0x42f62d5828aa17701ac04c50b98c4e173a359c6b30db542b60af8ee6a15316a431e85cea14f01e41014c3b876e138c01e8396953b0ebc2718db891e32a7447882eb155d30e661d90a7187130ee604836f06d642a461d836f139d42ae856830698770dbc1b5830521560dac8588c3aa16f0dc41b580eb216b167413150b38b523ea2858c8c105d6274a857c36f06d60c12856c66106de19bc1b583050c0142a614b90a8a157429c61c8c09053230f2854c3051875429e1b6836f20de2f5a852c36f06e201140ee50a38ac215fa850d0a1155e0ce455350a1867e0d2c56c47038e061c5a84fc6871fff068c7ff509d92de2b0c1a28aa6a1374024776502d8b6640b2317c60f0c5d42662938550a12f06a40b2509580b61e040e44f098326420c78450938286188c23850918d2a180a05fc0bf01820082847c6951e8142367f1837ca11717941704f41835a127a5aec917004209f416e46c58eda1b125aac07903823d02544cb5d16aa2a225aecb5516ba14fc5a95089888611044925087823e10b2842c60d1ee13b5e099816091db23b41f183e71dad420e07e80f9032542060b28f8d026a0822809c67d0c1a404a83fc36d026e064a7f0c137065d1c36149906f1c890c7e0d381e9066a18440988fe1063e1c3438c5067a0ce0e327adcf5b04691bd60d38fe08de307a419a82230de21bd437b871d046a192c1bd5051826e3e723b7c5ab0b991b560cb8679011a414228bc6d50edd145628a84ad0a2d3cee0cb86bd0d8e3cea80dd01b0eab1d5406b507d83e60cba823d04701ad41ee01880aaa0f313742e450778076075283ac195029541ce0cd901aa0e309a479f506f81e60a22836c11f08553dc633d8f70a0d704dc0b15069851e0b7222bc12f08ad1ade04a86b70e59419e28290658d461c9a831c21b1a61418627a83a8a0bf04e423c8164a0bb12bc25f85cca09f07e4827505b8abe02ec7e8cfd107d5416626d85cca0af0dec0a690558d8e1c7a829c0bb01ad414629c901ea09f0a140105019825a4062826c133026a008280cc3452031412e09c8164a09316a47cf50478d761b3a822c68f093d1d0e3a587428edf1dbc2bf5043826e3e3a352c1310c221a92820c65b0cc6191281fc615041608b281ec67d069e403281dc68f2073186432250378cfa0ce47ff503581ea042a819c74107d540c62ef8676a05f0f0c2b183eaa05b16bc33b502b8ac608d2814c505204f1a8c36c50258a5e082a811c61708ee1912810c3591b5d407e05c85611e613fce1a88ff29fa33f4406b501d8172035a80dc67b09314066307831ea02f149c10250158cfa404e1bd90118c5e403e3b08718a01b068c0478ffe9ed3069c7b44fe98d0e3fa2805c1711ffd4026370872ca00f1bdc35c50058c220f0c22d5003922e0b7a1f6c0bd07d91afe35f80d68587188c23a40a5839a0b0a04fc0a5013e0082800c03501593ffe1bd8fe301ad3ff62b08fe99fd23fee7ed857e8d931b243c44ff98262184418f4f7f9efe035a7fbc4ef008a3d527b8cf7109313fd62778f549fe719f41bd4ff1827211ca7f7c4f907513fb679585449fd7050c31184729fd306647f3c68706f53f96317864f0afd3f8e35e871e9fc31a241bd4f698d123da27efc76d0b013f76096814c9eb305347ac84989fb71c843bc4f4d9e9a01827ecc4991faf1d5c3bb4fd18e821ae27ccc0eb00c93e462b182369eff1aec3624f718c5e1d843a94f6b9faa1d5406c4f6986f63d9e38f875709313d36020804303253d0e26c850e9e773d340a64f3582ee1d72798c0d70afe1afe35f87789e4713647d944598c1a1162772c0bb01b11c46388875a93e703fc2da828e8f27003400b810c8c9300d43244791806a3c8a3c7c4dd1ecd1e361db8f988293066c0a4478b870e3daa3c2c0271e611e0e1b18f428eff0db47e8477d8c2a3cea3bdc3691f211dd67db89f28ee706fc7bf4759843e3dc23a7c51f1ed1116624484588e9b06dc79a4273837a09ca1bec36306f908d61b4823483db06ec0f641f1837607c20f7c1bb03dd1266243849885870d9c16141d5837207520e9c1b903a508de1b48236839306dc0e441c5836e07120f5c1bb03d5072e0db81ca84f306f413c4275837a09d2391c3631dc90de61b1837886ef0d8c1bb437586c60dd21f5c48d07d51b2e39186ca8e431c8c39047118e461c4237ec7230df91afe39186be82ef1d640bb46c78eb21b1a3a2c7590e891c563ac874c8d7b1d6435e46e18e2a1b8235bc7150d6d1abe38a86ae8d6b1d3c35a476d8eea1dca37cc7750df11bd63ba86f48e031df438047618f0a1e0a3a5c7850e951c363c2870c8de71e1437946d58f1a1b521b2c78d06c91d063c687408e171e3438547038f1a1c0a389c76d0e251c263b687088e7b1dec39e46b38ef61aca255c77f0955002e3bf800a8caf1e3c32b475f8f26195a3aec7910cad1b563c5865689571d7425546d38ec212aa368c75f095505de36981768d9f1b440bb46cb8daa05da34fc6cf02ed0d96365817680171a7c005431d86ca0c7218fc365063d116e244845a88af122422b43ed891a0fb27e6c1c11f99050624881409f770db47dd4109892204221c1c36b07053eae0e08faa9f3b0db47ce4fa987123ea27b1c4f91ec53f560d28f729f0b147c7c24f5f870e3d7a7b0c3871ec13d261c38f489e4f13547934f3f86ca)) (q (ReplayFast.packedGroup 6 0x171c25f855084df2f5c00590d704de332c6268cc284df2f5c00585070072138c01781c90dbe1ab436b86a104de429420d4c5b86da0dbc079829088372e3c6268b8284df00f46594039807209bc20d4c4d89ba0dbc1b8863d18ea171a60dc4dd0c7a171a20dc36f06d61dd41868c1084df09bc1cbcc31054a2f42137c5eb21ae306c61486610cde18042dd826f075e138c01e8a9d0ec62f44350839708363e7c60f4bb388ba104a01cc00b00723294618457b8cc219bc30341b7a162273a01cc00b0a0e00e41b7836b060a06da1e2c02f0af60722138c03d00b506de330866f0c0231344f040398016141c86b8039036e09c45fd818d0cde10ac8248ce684e300bc1b7836b18f2072431e86d90d462a742f5826d86120ba464a41b784e200bc26e850721ae0db466383bd03921b7c395838d04da317c65081b718e509b685f822921d62ecc1f18cbc8073435c1e2803904d90f168528b86836f0c4c5534039875e316c01784dd036e19a40c3836f06e2072436b86df0db21a8439586a3071a2a742f585cb0b9a18f425c85a1097e16a40f284ab08e200e400a8045072a0f741e28b7a98f3138c26e83b703921b6435185030a0a15e42f5855118ab12fc2e445078526141c62a8c0f18f230445b68c550526329626e8ca10c7a308a63cc29518293156149827105320a5c62a84dd18e631e2650c36f06e231d42e74c7d801a005c0854c798b9e16a46554c738c7a32ba62acb6d194109c628390d7190209c463d8c55005e31e47764c55841a42fc62a820f18e531e626e86d90d462a742f585cd0b5231e25b6c36f06d642aa2bdc6d90d462a720dec36d06de0dc463e81dc80170db41b78371001606f42bd8b6d18fb005c1488c758972077a5b6c36f06e207722bdd0d706de0dc463a8c0f18fa07745b684b7005e0db41b88015008a082c5b78c550af6084c7764b6d86de0dc40ef450786da0dbc1b8828b051212e400b81e484e30db41b78c75217a332a135d0d7075e0ef413641bd98f6432c673400ba1ae0db41b78371037a09c46638c2919fa42945c383b100162f141f38f650e4a1cb43708f2704d607740ef8015096e138410584ab0a3a3192005d0d7198e0ec401e802f06de0dc42838cd903be0db41b884b709c2002c63286d180f2082a283d0d7198e0ec401e802f21d6319410990d7198e0dbc1b881df0a0e1cdc37081cb053232c2283c4b709c23d4c1f48394878301ac04a42718a0e09c41e090a517150f061e086d1214a2dea368c36f06e207740ef90a5002a12dc5bf83dd08ba2e0a1e0c02f18b606f41e083e10a361b445b6826b0da61b847764c5ba1ae0dbc1b884e109c607940228b768da319a41b6867306de0dc410686d1096e14cc0f2801504052db61f0802f21ae072c36f872b071a0ebc136d0a516ed09ae1b6836f04da09ac56646d186da0dc41068213040a42945b642718a0e09be8528b68801714740de836d06de0f84039838d0e4a12ac005827104de2b32283d0d70da2306c664802f077a141c65e83e1071a1cb4370874d05323292283c3bd005e435c1b8836b21d6317c1098eed0dbe1b64356872b0d463d941f38bb30a0e15e43b3c0e904c5141e1b783710a06141c27081e50072112c02d46d198b630ac3b386d118391d9e01484e3076e00f41f0838d0e4a1cb439386a10d5e4392368c02909c60edc01e81bd21d6302c28e8ced0ece1b4428285a1183e439c1c687250e5a1a843578397087e016a873c36f06e20f9c6118b9b08ba01ec20c83dd002e12dc0f24ced8052138c1db803d0e6a1ab4659c397086a016a2bdc029076e1b7c3958f6507ce0f842bd4c5b99660edc62d8f649967009c27183b7007a0dc41b5872d0e4e1abc37086a300b23bb428180d3041a15e41304c5b804e0edc01e8ced19660f9c1f0857b0e9a3bb414c821318b515ee27183b7007a1b5c36f86d90d421ab4351876500b60164281819d017615ec7e84cb3804e138c1db803d19661b7c36c86ad0d46016c225850499671d3414c8cb299db138c1b6836f06e2439c8758cdd07c62f248538079041a082c77684b7097e1b5c0f286a1002e0e5c20d8f9b19d943ae1b6837121d314c4042820aa1cf0f9c1f090e700f202145db50e786da0dc410582030a6208945db50e58d460e5c02d843f0a09438e8138502a1c30dbc1b58774a1bf147c1e550dd896e0f6a814c4d120521d323c0c7811dd9436e24680bd02ed43661f480d30af2102286bc36f06e2313e27c805103c9313665085ef1a01312e1b783711f25311e02f8c41802a02b2604c37106d6165c11580e904c12f5e6238c0917ae0634337842b188241246274c3f824e016a604cc09189613b462784db0dd530e62ce8404986f0fbc7874c099882302426884fd186e2f5c61c82930cc219bc86b802f03961b7c39583b9071a313c15285a90c0e3ea42e3845d0c7a30fc1f08c4c8723138c1c850d797ae30242688c3718720a4c2588fa908ba30fc01781cb0dbe1cac604802f09a20ee41c683e1189e137462650d588ba3d22869c04707514346039851f0799433e03680989e2f17ec1864c3d808e3c5a61bcc37187943362d485c6a1970db41b790c981fe16d414850c78a4a1542862c6b3012930de604820d043a083c61b50c3844e42fa860c37106d642d2853c36d06e2429a61bcc4d186e42fe1b68371202d) (ReplayFast.packedGroup 6 0x3e146784cb7a05641bc65b821b185d09ae1de826aa0df088410f8c18a05706045f4906f20563e14610502ba056086c65d506f97d20604837902b186942a62938208a0df3e140158ceb09a2426c6698bf919d5333e0758406985716ac15182bc97f30f8c1dc838c83032fa40c0818901120584247849109012fa68378bf896cf0efc1d98b6718562fa2629c493092a314c1d58ccea14b03cc147508781a615e4205506f9f0a3392832c5ab01e60a8c147505789ae0712682c491092a3d82675cd05199633aa1cac03f09ce0e52615c493092a30aa0dec4ad037940ae31e900a87bf124424a80850a620f7a807c5ab051d402e247849108fd3fbe05e902a9faf3f5c24c4f5b817a158c7ad4fdf9fbe0df27ebcfd70b013f7e7ef871c9f47403c3164bbf9f0a2efa7cac0451f293e1624984911985332e2d48fa2998703d420a4caf8922125463cc52507ad30ae02383a498471a3c23e8f40983f02340cb867906a2402c82b4c1d8c46050c1974c0b86a20d144824c0980a23fba5ffc6930c0d1826346860897eb41942814bf18772133c2f7850497d713bc5664be3842234d25eec4ed074d2f662938554979313447764bc18b2e15525ddc52507b52eb629883dc974f409c7764ba384723d52568c51b07ca0f2c5688b9580da0f9404a4b5f88fe04e42424ad3827211d2568d0d90a850f2e036851b07952b3e27183b7007a0e52551c51d04322a8a566c2c503c5297e30c86409307139483b489589c60edc28246d387fe0e9a1e5c3e5079518a61d685a387ce0e322d0c6630cb615062e28640894f179c8434277895e12b41f783a704e700541ed400985461dba003cba7000e0a645d64007975a135c017827303961b5c36f8f030e56150463c8007054a2f045dd85a9057a2f241f0838d088e0ee44f085fb1789001e139802f09ae072c36b8f030dfe15045d190eb038231e43978ad5001619a433081870cde2ea4158800704ee12a425385a103aa2eec00283891f52115423983cd07c22f2426e85270c7a306c26485510a12181a003c1c10016002400381d51776129427084e5071216a47d48bc508aa136c1e684c907c2149c5e4454186263e145db8bc1177614de2d4845b88ba3ea21cbc01b015d0d861f08bc886bb066482b435b81d202c20dcc1b917c50af631e827989ba173a0dcc1b9172909ce106820f043a2e8c85f8bc88373043425581b884670ac417d41b9872e2f7401784d70526072436d87690dba1c4c36b86ff1e061b840dc820d041e429c5ec41b98372330c5ec41b9862606e40f681eb0952002413c41b9862630245ff851d037207c400482728373002c0e882bd057608c4119831316be06e41b0851d03e21b4c03885a306b615041ae835f0d0e066479a435b862614dc1ad867d00160af415d823104660c4c7c28beb16be0db41b0851d0c5207c45fa875d00e21c540bb8bf108b6068c22e898314be029c44a453786da0dac665439797ba0a641cb853695370ce452348fb89ba42a229bc4d7005e2f6487590a7195e14dc5f5820d17fe146425784bf07c2072c36d87690a8a42e4602439785320db454c410d97a212ac5cd88fb072e00d460f8c2301ea057c0864a99862627421cbc397182125ee341837c92ef0fbc03d845d07b123ee5cd88fb181e002c15882e3182a2a641538cc318160c4c4bb815f184523ee47d8c0f00160ac41718c15153225ec60f4a99852a002c158836d06de0dac54c8a9b06260cd46058225148525ee60a8c0f06da0dbc15382a90b822b3c4bd8313195e302a47dcbd111f6303c00582b1186225ec60f4acb895e12fc2e3497786da0dbc1b58acb15a20d444bb497b984616a407a84191856057c22e8c1d07c230541b6836f06d625ec5698337159923ee607906f181e002c1588caf18160db41b78c15062623ea837ccaf1816002c158836d06de0dac17b8acb0626305281bc0b91e57068c81b4db981c6311a255d0cb0956307a62dc22b015d2fee1f784088da32b540e944ab89ae1b442558c5b17f5341e00a80ae99db12e42588512988f00c46234ce78022006c0564ccb86a227da5fdd0c117f533262c7851498b71b440748b948da30dbc77c90cb19e514de1b683710da112ae865800b03720db41b784e5005e332477c8c5b01e641bc2d084bf09620a4c3a686d70dbe1b64255872b0d462eec01a800b09ca19a433083b9071a140c29b8579020e057c32185511a0d33268658bf0987b00c461e4cc7808e017a661c225214d32f6008801b196703a40564caf86da0dc429386d099570dc41b58262994b087c7764ca19e56150a64ac3b704e131ee02c8f970a0531e65d190eb176d31d627185028ddf1bbc35a90ba98e70dbc1b5830c989716a47cd4bd7839240241c6400b97ae312c005469f805e00a45b44507897e082a135c0290e5a1c9c35786a300b60bbc6dc41bd896e1562005c00b0073133c26b8c2880172f5c0058507007209ac85281bc878b1c1434f41bda1ae331c5c383b1007a00bc1b7837106d607740ef81bd002a12dc2708c7b078a165c12e43c586da0dc41058c65041a072c65886d706263c0c3508f85072a33641f483da84d72f5c01c800b0a0e0f141354c5f896e15421e2cbd70bd6435c1b78371214a077c270802f03920f1436c8b770d4609be1de8db884d72f5c135826e989b00bc0e4441b89ba))) (q (q (ReplayFast.packedGroup 6 0x12bc2bb517f8a520f6a03bc07700ea064a8bec00d001e03428bdc04b074d45e62958206a2ef02040c9517584f63e748b9c18305b945c62948f52967b11142248b3ca29b047c8a682e0a2df00541d348038a560812400c803100213228b6c4e90a21006600c83a6a2d703cc85645b7881e16da8b4c47d0c89459e25c84bf0aed459617889e0a2c704b486c495d92ba256c19b8a4492bb0d24199895ca2870b7416d811b1ea904fe09f82069517450c4748445151545862908552a2bf06fc0e182daa2bb14ac394515b8cca1974320515989d214328abc5210aa943c60138f2f1fe515b62b8856c91cb10c44724eb9a1e23ae28aac35712bd454e8a98a79089223a28a9c44b088e237a8a8c035020d453e2148425023a0e9a1c4c389070a10928a6c1c3071216d426447b18f5e1ec4264514b84fe0b72543c431088e2a1a8a4c3b11c8d451e27f89baa28b156c21551438896110c47351418272106289fc0d10325449e21591270849401603e82068e8740143a1902ea27b11d40c1842c8d9318b4364814aa27744ec17b82f311b544ee46e82f5148d258e1a889629fe311ec7f85139811a258289bc01b226b005c068513384f63c7a898c11f05c144be32e866b0bfd44b613d82aaa257112c2248b3ea25306a4431512782321062892c27b1f393f7613d8f9d03060b822eac1110ba93d9e0cd83411fb91c8e3448f670e45448e23b8472a2433c14090511f8ce619c433582e10642064a88ec2f105d6290a6d0cea71b4a0f846d0439989ce0e6288dc1430276106288cc0271fe60edc01e8f2ea22f047c16f46d18da21b5a766cd5f07623b321e0c02f07812a165428f32a22b3b641f18dc6a2271d2c38c509ba10610621e0d09b21ad05ae01583c10d663bb20a8c3bb075a35520a7c14f02d605422a0c6650cba1502000c0010719444602681e2a21f27cc1704e4d9b060f8c7264b0b8a762c2a886c53b0a7a2c92885c1430661026e04d8e52a21301447aa50fd809a43f2883c53b0a7a28b2882c03b0d551b8e272906f0dc6140a881cd57075e3582844c4452111018e007801500c5440617889aca1ff239c21c88e4950b114421f8a849e6723a4545843b150d1b961f08f6483a71b940e947358dce1cd479950fd8596078a87dc3bb075a34b27cbc0f30519392e7cb8058936b26e445e843b1369026e1f08e4a812f026c0018096a1f30a7c0b046ab805201643558f64a1ef04dc19649b7878626da87ac72b2155298687a834b0666298287aca59067e29b2879c9ad137e0ce44d54da987c236a26bec3e707c235f2878c3e31b5d43be03c80ae9db73b6c1f18dc894bb0cfc52e46a980520ef401d906f0d520162876c1a902c128f64dd8a290a7e28f2873ca0f068627da023c047074d2fd65fa838ca1cb283c1ac894aa1c726fc4a083511359436e00a8206959b12c425682c5159a005c1484649837e1922617c4cf185d001e255800697f300b45fc4629805a18a27fec6871ff91e2e1b8878aa0cf13a48334b5992662d62660c1a5198132960158ca48c130db430450af854a42ba86cc36921b540be05e902ea00b04c4802501d8346407286bc4d721b1417e10c90d69fe7009c5e4490383323fca3a7c1ad20bd06ee0dd874e8e471a2439144918922240a86cc02f071942ae26790aaa1af01ac28e81eea18311741ee50bf8066042a626c4cf189941b62f3906ca17713a42758676a17316ac15085cc84670a5c1194ba389de2e8a2eac5d5058142560f98c1c81cf006c00880e702ba02b2843c04f0749419e29084d9099140ae27883a6a01719cc3358493023a10ac77dc04b0325249e2208445124d3ad617f81de9a0b40b41474863892a03140c947bb837e0e1427c8f568f731ee43dd84c890bb06640d1819f10c5215e42b843b10b933c61f08eb499cb0ccc19b897292e30ccc19b897096b33bec49d8efb086a2d62669c531010a11ec1ee456d8ada1322660c0b90eaa3f523c1c6890f0532de29d86790afd32be0d9869d093d31b6041846507b931a603c820898c71974332863e98bb1a2c2ff4bef83563d425dfc4fd030202645df84fd03023e1427e8181091e12445f78ce48b9316ac2e44c5391a610bc4674c45a1c60722022c0451e41309e162828d002e2b32606c2a51807057c0334b9989c613946298ccb17312fbe0af84809733124c24a8c45075633025b3c29f1e0d1aa656a86a88ed703cc01a810a8e5301e410343df807642520c0c09917320f7c601848f092a165c0c043df99d62d9c5ea8099173233ac1ef8d0517dd0f7e01784d107c20e3439686e1179208745f2418181d2102a04cc181195e1dac04c818119d6309c1ef8c0d0a3a0864266802d07ce0ee43948627201530be1dc90668ed730bc04cc76b013233c46014c57811208b25edc03b0f09026604c818107be1dac65b802b19d613441f38ca50a3a123c24a86df0db61ad43b483c1210e150a04cc18107be1dac65b8bdb18d202641ef848f092212046314099828e00ac1ef866703120cbc62e80990dbe3c9c14c8c6d20ca315a04cc6b5092212541ec806907ce026265bc21f042231a23b5ccaf03032fa42488181091e40ac65b8cf119a60f94016806d0a3633ac26690b90c4e15143b586b50132051c24050b9a0162fa2858c0331f4a042a669cf8519a542ae1de8f64a0df139401d81d299e3) (ReplayFast.packedGroup 6 0x3fee3438ffb06ed466e2768510a30f136425b85231eda143a8b4c22717b1456619c8948a29b2d7c87684848f830fc47874385870a1f028a5c9f9129a0cdc5014adb93162b6c1a28b0ca247252c507834513ed2bde57b919a97f3133c5fc462989a618a288bc4d723f144260af91f490db067443650ff8c2e448a815c613230d160e2c191589fe317848a545d585de17521f6c56307d91d36013874c994b13546524fdd8c2e3fc27edc5e7222d3f6627c91089e130e147844f338aea15a412e4a8587ea40aa42bc58323e121567998a8521fd1f0627884c88f7b087c71344398872215c3e0443988721ef421f88548873114421c87b89c8735d47214d79929e27ec19b8a049aeb35d46bc4f2f8a520f5a741ce571d06371a6bac221042e08746ba4d799e5e35e41098d909e5f087c9074e73a29a3c5271cd189080915de274857697af39046d682111cf519c6075867095f3135c0178bd68ce3163433847e583321fca338c6710fca09241ff916723021974335918922da11dc8f391df224e10ca279c4f303bd296e3428fd90afd0bb65018a1d05da27a23f2c7e50cca19743208a3b8b822cf2519ca03143a0bdc46447e58fca47c48e18b3c8fe73f6c8e647e58ce2094c07482e3241208b40e087e523b210123f2c7e50f061fca4aac43514651f664aa8a0a8ce319c479785150ce2480412e920b0fb219c48e1920114b603a42ae920b22d23f7457c91e523c628ec1de8e39042639ca8f2c6712402296c074855d241645a47ee8af923570eec5f14a5b8ce248048f948e588922392338c671241603a48f2824d2356296a8f9c25d0aea10128f6ca630f0629d28f2c67101d22be452dd1ed14b646de1c589b094b70eec8f149b394061e0c50c4671a416476c332865d0cd626cc12681af060646ac32085bd05423eec06f8b3d22d211dc1ff91eb0ce248324d9d20b0cca19744d985c10c8126ce90580e923ca097457c80ed0aea26ca4dbc21b1b3126ce8ed840522d246dc23b8a5b17c635644d889b713653f7690291f294b71574335830d1fba0eec52d4671a05600543384a5b94b647ca909c8cb140a0bac4f54a3b9476484c29e91fca42726b445e82f713792be611e825c8fb31f643eb8af89ceb38ec6d282111ce946ae332865d2355483e10c82211c5146ae2958803235604fa8f1d20f23c548465028783144d483e10c821f1a5148368938934a41719ac904865d2312455c258847707fe06c4256900b224e47c48f38432a41319ac8f891e71679481e27883f50aed481650189af069a2532901cfdb1fcd28ee51d8a0b05ee235268acd15075e3462767c3bd07623b3a7edcfdb2391437e03990de9a1f083c687414182822eea900c1af070547fe10a8d28a3cb13cc8f28241035e0972511c42f144547f64658a2b05ee2812804d0572012435a8e3c2ad238e0aa28fdc2ad058a0aaa8fcc4d3099e395a8fbc4f304823d528dec4e5205119c63398671002e013c8de51f5806a3c028f9d1ed1406286c7f4894ca3e313a44ffc4d90a2125564ff833712a947be599843512451506332865d0c8215042de8fb8a3af0cdc8eb4fd78d0a3f5a499c933143947b65088a1b0a7a26ba8f5ca1d23d3112c46451e78b823172805c3a32056474c8ef846120154796120825d03be0bf41c151e39a1e084c6864e8384223a0a5f1cd1b17c634c28f0c03b03913cbe32e866b237d07260138f2f0391477e81591d3002e10628d5c2a10c8116d62da91aaa3bb246c2258b22a377171426f4a5b94b62624531834115b110ce49a8432a30b46ec8c251d98cca1974320854123b1476e332865d0c8947662de856c94b747641a6833714b547664b0833512fd475e096835c94ff29fc22888e0a32b067c17b91cca30b46548c24e7d9b5a087c7204e439b5e39f41088e42a3ab19cc3388b37a1061052059c013003a02ca219c433089610d459b51d38cd613c48a7918aa3a3067c3de51cf8ce619c484d4b3da1122cf4491844712754736343837ca397135c1e051c98d0e15fa8e3c0f3020d36ce1d88db2a38b2cf48448912a387197433591c18b8218028dfc5c10c0505ae108816aa37b05140c9413f9f7604fc7ce51bba32a067c0cc88b695ef2bdc19c835113092bde57b8337134546e60f98fe0a0330a441554af98cca197432085410b7a2ada388d0730e2240624c3caf906720d444c34af9934a0cdc57c45c989ba17228dbc65d093e11dc8c8c52907e20f5a7acc6730ce214ac105919100fa064a0eac1a5011a3d6201fc03f03a946d629c862e9d2f3a741f08e96a36700c4056486d833e065443651b18a4215428d7c54f099146b63b0862aa35703fc20c517384f645cc1964399807e0e6202fc03100bd46a61ce80528f031e0402d4b3d88962cf28d3c013003a02b2620c00d1881469619f897ea34704040b0513d8cca19ac89e41c5a04e07128d0c3af18e9467e19e8ad8a1f304dc87c832ca2d3199432e9168a32302048c8519d8d060de28cdc98f15be0d145895199867225fa8cbc5ab05191e1601e8784a32b069c0cd81a11165464e1dc83bb1a9910ce48f8433124924d62248447086224d28c8c52b0415463e8368b58a31b006c147518b89e20e8a8c4c1b1093d0306060811b00a546062569180a30f16f47d65145871245128c2c913032a263a8c1c0150415456626c9158a303)) (q (ReplayFast.packedGroup 6 0xac0e94ca1804e13546508eec8a87146c1f08542a55b09ec16d82d90cc64ab2372c4d30dc94c9e26b8eeca37f198c32c860289cf1a2c8df403f89ce00fa992c6630c814c8e0c1810b21d91d560d2875509314c862cb822ca6334c640b0531f859a078a98ec24f081518be29d862ea63705e47a85319826e0a4298bc1ab07054c561818f7a9a1f344c6878d0c8713176c1c45313830605ec0b153119dd23b1473c82131c7d3ba69888ee91ca54c46107821d1d014c3e34c8f409e17033c785530d84f64a22985c3010bba0dbc16e82db031e046c8fb8676a61304cc0808162a60f16c42094e4d8a72296a6becd7d1c9944ce17f9132a60b13742aa53038c2e10627f1cfe31bad4c0646d844f14914bfe33b846925894bf631d86350ced1136229844d11ed4bee1f78bbaa5f313d42f390d299bb0f9c1f18cdc9ee3066c7b84cd587c633524f3c2f105ce279a97bc5210a4619da89fc077227d4bd617a89d29ce7179c739444388862772979c2a5061d4bc62ee92ef8d16181a26fc5c309bd29fe53f8a7c98ab12bc62a52eda26203fe07f8f14a5d716a420c52e98cd6197430352e78b7216fc264529d8d2e4a72972ca271196114451552e3823210a2970c5db0bce0c2a96fc69114bd4b76103820325b714bc19650bf81ea42fa96cc5db08514b5e036809497eb133c2728bf4a5ab028477f52d38c7a49da7bac68b0c82198c62e462b8a4e08a4634457d8c563dd42be52d1935e21c402b88bca263179c8984aa388ba16d2377c6ef15454b3e0938270987f00ec61f52cd845a097a965c37f04c944e689c888aa59314b423183dca58f0fbc28552c58b5a1062961c07f07e60f62960c4b9096214328f2c46323c94afe232815509014af62ce8514a5770fbc1d352b98b52117420c4fe39c0e0a646f544578c9e115a2eacfe301a90f1608883c50ba9407e0cb808d203d4ade17587f2a4d71a2c2c4926aa56b12bc25f85cea567034c1315031892640c2958d02d05210d76258855082db02441ae40db847e3d5206ac0d502da036a957c36702221b2a956c18306594aae33e812f06b946d633c91b4a5531a5c0d78f50a54f12b425c85cea1b7077c0ee84b721b54a9634b8beea4eb1a5c93a52a38b2e155a1c6c1391fba11ec7a58163071a059284dc0cf0b5a426a8bbc20300fa45da950c303253f1704302529d86024a6e2ee8606a533117c2094a5d86aa2972479c8f322ca24ba479c2f305ee23ca5cdc52507b9001e0038b9aa24344840c95297898612d42ac52959b06083c6cc5293838208b2514c2211aed1ace51584ff1451024e01581cb0d66024a948c4d9251a1542947c4bd096a143a946c4b7095e143290fc1c1243d4a2e8368fd91fb54a262ee82dc9ecb41340b046d186da0dbc14f82888d6f46bc32044a58d6e3d92250c0eb04bd0f0626b83bb0781074e03584a5094612840e981ee894b3bb436886d7094a3c0c0f7528789a23fcc81388948da31b447765285827206b423c81628ed7414409b8f8d0ed6058a941c5db08494a061b885730ced49fe0d480a702c949f627683a2a4b700c492d527b80fe0f6a93ccf1f0b6a3c5293bc4dd0aa149d61808beea4e70bf47bd526f82860b0c20b926ea4e3050c937c62306591e263c4872106f540461a886c88b0f136c2e34387870e13742c34379a0220de2936d05506f148c691884c8a4d7470c33b442d831610b2161c1430585187e30d861f099149a63708ca4a4cf004c00f81069dff003c77f526589d6177c264526384723f62001c48d0912000a2c3c52509910f3e2c3867680e7123424480730a3e0f3a930c4b70aa9497e349925d8bb617fa62dc017020d0f268848c00871b01ec01a8c5a80071ccc350873d0e4a0f24001838ca4af12342449256a4b701ec0105259891a122428d83c6872312342458390a4af01b41e452558d4230ea83bc03d07250f3628d83cc80b3009402c426b89ca00ec392826b15aa41da391c1a70e45494e2dc85bf0ad949461b785dd0ced2eb60428bac8a17014492845098a16142426451498bb618021cbc011072d3bae009801d015d079677581e4a273023c89c4d2d9a5a0ef48a4487390e6015c460525189f20e9a696cd2f075e34b2927c5e30855493625b84af0a25492e816828a8b5b16c42d68676a49313bc0f152478b4e169433b5245832e0d64045814ca487186419852418c1a18aa91fc10102063f1a91ec1a3066a0dea7c8c0bd1f2148ee2ec85d7099146be2a491aea4731a5c1818bee9f971a4c7e585d70b721802846c1a3211948de2ee811f1fb610a417082ff13e5423684680d8a46b1a4418191c0a4670f4c1fd463f8d1618fa918c01d07b948be2dc8c5ca45b107c02783a8a457176c2155227896e12fc9135229895a12c48a79127244f106400b83a6a44b0e8c8c5922389ea19da910d0bb0a194866850921893bf13fc4ef521f837e091290ecf8b0489486e0d1837aa4332c0c1998aeca42f423406b52158b52104a00cc4bd0031483e9068a4914c60d2c53d520da41a2abc1a78ac2a41b0d1c1aa8b02a417157c7fd5209995e09928fcc4ad096e154a8facf7b04c947ce0c281629537291454d8a54a3e305f40c280a721da468c08180bea3cb14b41eb51df8a46154a887c11f20da3c547ec910ea3b30c3c78f51c38a1614247ab4f5b9eb61bd25dfcbbf19d5) (ReplayFast.packedGroup 6 0x66c3e782530f291a0634486810d0a210c42f87e710393f462b092029e5702dc3e7884303363642775cf690fc521860e181bf22621fc421dc7ed08761eb2406c31d03864d4c15347b190c2203426384b5098612f422287b0909f213c3d74d9b890e0d943a88fd4857702dc05c8369038606fc6c58d9b0576411a430c37b016e07a44db437b86f6218477582550fad3bae1bd8861016e1f5c3f887f504a61e5c7bb86fb0eae3f5271ec6171ef120563e5833d10290ace0e082b286f702dc00e81c100260dec71e87cf1082066c37a88430ac232cc52d4e3d936e366419b87c4996714d4659822c9b333da43f846f583824d6c18e437b90c2070c0e0831d1f7602dc11787ff101a096c12e87150d120dec38b86f70de936462b08a5a996f02dc117826318af070418e854d0565218643089b78386070418e8fbb0fc121863e28341041a07043fcc0b30fd202446c847a1838226dc718433183820d046c8808b01221e8218ec331063a08340e092970c5f390c0748eea863b1fe4198820d0c5e070c0e0834f06b20c7499687ce90b71c7c1ba4331866202dc0e0886110b6165c3fc87d70fc2095c1168797011240da42dc62f016e08bc42d825c90c318bc3f1485b8c5e02dc11784b509860704131855110a703a411646f59fde1004403437b86f61bd48e84851816e08bc12e433186621fe2422c01d002632ca198c1c303820ca409b862f06621f8c1a887c4866318bc3eb81c303820ca409b832b0c160cc43f187ef0f8a066495588452029213e21f88109063070c0df8830909b06ac82548458a6a315a418c301265d20963a283ec9027167412f47db8b2e390a317c62f0fa31eb422587f68c5f1f9c3ee81c3003e004c31742b3a34e08b205bc0b70fe21f6c3e880c3243e1574126824904a21fd43eb87e30566069c3f08335240614f43f447e7a472070c1819267054d10e626381c3096a130c0df84bd22621f9c17f84388fcf070c0df9131098e12d426184bd265e10e23e8c7db016e4d7420347c785c6070c15485c10ee91ea605d908c8f471f4c19b88348f3f1e7c3ce83370f291c5638a87c7066e1ff238ac335069a1f32262c0bb26a10fae0d191cc863b1ffc422834310590ace0e181c106520cac0c28665243d02de3ed935d037e07043f487e7098a093c125856b048a02dc0c28797098600741ed82b30fc6130c00e83db038607040d187d7011e40f406b87f90d721aec87f92430e821c743f787e1078648f432583ea8567070c0df81c10f46201c41e81a3011e4cec1b1903d0d721aec429870b0e3a43fc921884d106212240988611247a0cd4823831d0d060dd4159885105c64cbc41244c5898a091c3f3935d038612d426181c10f5214d42a88fbb18461c543e887c5011a1e9c3cf879d0abe0cdc7f447d18f4602343e847158a6a070c0e084b5098615447dd87f50f2e1f8c3e287e1066e1c523d4c4c5048e1f9c9ae92930112469c9aa8c230f521e9c4278843106e218405d8f2a8f5302249ae87f90f52157c3f547a98a7219e43f587970fc602ec0d18f308f4b062c122462fa6ae042c7f144c58fce130c9ae801d07b612d477585550c5e13143d48c231026216c3e3808f0f49216e9ae808d032e1e94403880b0abe02ec1e18fd090271e643ca80910f4b14f43d2471583461c5484f47a988ee23b23d2cd8303821e946cc44c5898612d42aa8eeb003a0f6c3d3884f101e023c263801f11da11dc42d8419098918be0e0862f0f4e203c430808f0a7e4d823d2c20f1c8518be409862f0fad1c5605b92030aba487a317d35d038607049b187a30f52157c33c8cb70eee1dc438a87610f4a1e54996879d068618ba3d2c6791c7a0d6431787a506621e729b1c1c1011e4d866cc8d83041e36ba8d5c0bb20791f9e128824901d21f9a409c53d0a72204a3f3c4c3096a15540e080eb0fce1f5c3fa853d23554d7e29a822ca6bb033c2ba921e978312d42618bc0a6b715341168257234d4d6630b8642a6af131c25a85cea6ab070c0e0932ca6a74c5c933450f8b3a143a198c14306614d46341908ca69f0bf45f7526b871249aa98dc6630cb64c6c196534d865a0ca4394c52f0e514d2e0af934980f640029a3c5850b26491a9a2c4e509a214128f9c5d909f53e8e0be91f286ef19f47d18376a6870e2430e86210a11225e0cd8199032e225a198c1c30382188c1984fdf8d0e3f7a9a0c4d90aa135361d883af1a994cfe69e83af1a814cf61d883bd1d454cee04780d6a67318f42ac51c18d1647028f1c17b1ea12f8e8f18be2a66f199432153358bba0b7a8d6c6191f593a967528da29db7198c321416d825e0d340b64dbd9b7a3b6a678ccf11d893efe1a08e429d77067c8e64db783160fea42cc69b17dd21261a28fbe908f46b43a947c38d2a127a381c351255513061a88f688977101420684b3818a0fea1c4c70309760e2425944bb8976130442c44bb889612ea3dcc67d21191ede0f3822c8e0710d438144c5878636da260c3890982112c224884889830e243e184bb888e1eda259c4c50966130425d88470f7139de1f18eba908f1124423470388621eda160c703058138f61e184589b4f38f473b82111b4d18b60cc812f02951836306867d0c59147e03682110a3e07c2999c1890ced4cc62cb8264a65f177416d532d826e0ca2995c29b20ad4ca62cb855083a7)))) (q (q (q (ReplayFast.packedGroup 6 0x3d720b4c38902d113261c48f5689870e2448b443b8712156a010c38900410e361c484c886f711e465743658426087c6c343319ae60864711431d9cba08446c64319a2620c3215fc5db17fd0aee0c393328463068c1be41e98d2e4c2a0eac02f264d072617f930c826316c494c41138bae48ba059c0f30da102ae1c4822f016e3f1a00fc4f12015007609991a28027070400e8113041a004c2cb862e803b1f5c009801f003a0ff43f8401f802609540898eea803b0c7405584c3003a0f6c7ee87e90fd61fbc4db8743016d004e05981d5136e02ac18e80b706d2070c0df81c10262072405382bb045a3f7429a87e30fea1f7c3f785610d0e44c400984890c221fb411887f6802702ac0e1801f037e004c2ee932f05c20bfc99141c981662142098c0b3016e08bc12e80ab03aa029c0e0822d0a6a02cc08980b70fc61fd42b08ffb05ca04c43ee40b383aa034c4db8113016e070c0df81c10fea02cc15f81e91cb639ac71481cf04d21f743f3928f0fee39ec26884ff039203ac69942bf83aa094c3eb40b38156075412989b7016e070c0df87df226249d405981e9109e2022059c0ab063a1a443ef934f0226007c009810b016508c62e98516822708c40898805098612d426384bd07162002089c2bf0af208c408980b7096a130c18c81e90aaa03a40e08d750f410c6615f85790462044c0e181c1063a3eec25a84c30aaa20bc29e80e90f42083c10a8d82857f0afc3fa81130156070c0e0831d1f760074261840104b20f6c7ee87e1016e0cd441d883d0e8620fa15fc231022602ac0e181c1063a3eec05b801d09861ff44078401100e0f6c4028fdd0e861fba15dc389063a02ac26384b5098612f477a923108f649fa118c0ab0226029c18e81c1045a14d412b825303863eec05b87f50fc21f8c2b083330fba04c43f9819f0f5904c6055831d038606fc17182a90c7a1f1c77b82d882270c7405b8369038207544db8797017208c40d183350576122409887d70a9a08b404490470f5a070c0df811102261f7c89887ec857726dc1188335063a075434680ab0fde3d2c2a687d684631f8c0ea8255136e1f5c19d82310fb907560ea89b68567023c29e8f3083ab1fd43cb865701560c7434881ab071a02dc18e80ab0fde1fa43528c230fe102ce0e08de281571f140ea87970156095c12981c1016e02cc3f187f501d24d7c7fe40b38156094c18e81c303823eec3f083370fc502ae05581c303820c747dd80b70fc61f843eb871503d21fe2055c1c303820c747dd84b5098602ac12c855501661f847df87d6815707540e181c1063a3eec05b801d00261e643ce80ab0661075600e801301a626dc0ea80ab0fae0cc405b41d581a60afc0ea82b30d0209544db812d032e1fd43f4808d08762ebc33f82bb0fee20c43ef41d5857e034c0e181c1063a3eec00e80130632315c05581d50fb61ff20eac0d30632315c0ea837b057e1bc40978489016e065c05c81c303820c747dd83690dea0d940bb86890e2e1bec38787fb24360dd479f864b05621dea37ac1c3037e1bd43fd91311012044c3d746f582221eba378c0d3003a004c10680ab0de1075618c837b01a6075400e801318ae02ac18e87950de21bd440546f1832e02dc05c81c1011635d43784795863a070c0e08fbb10661bd62cb83c48d1302dc05c8369038606fc1b281770e2e1bec90d83750c961a0c1718235265e20e40f488108d030074009822b01550f16347902286f7034c1bd81c303820c747dd882d016e007400980ab0ffe0cc60f48330857f034c15f83c5066e0d0465b87fe8caf02dc11782628877034c05b81c1203e469c9af443982f60b821e2c1c303820c747dd82bf105a1c541bdc0d3196d0afe11889b7067a1f72118c7e70fa107563f8843b0f621a24243843904a60afc11881d506f6070c0e0831d1f7602dc1b488370faa1e9c18a8313067a02e440e87e710be0f143df443b908a02dc2b087b10d1210ea21cc4390f62210415f884303821a243ca80b70ac210ee29a8a5a88730afc11881d50f62070c0e0831d1f7602dc3d18689087208b429a843b0faa158495b87aa887702dc19b8d91106d10e60ea8439066e26da21cc0e903aa070c0e0831d1f7602dc15f87d50f460224660879e86371c7c35e901c857f1bd43d8423183aa1ec40e181c1063a3eec118831b057e095441087cf105a0cf421c8818863708c40ea81c303820c747dd88350fa6209c420833d10360bf440642bf8f6208c40ea81c303820c747dd801d00260afc18c879f1966366a18cc0b7045e4aca15fc1d50386070418e8fbb057e207c40a87e7105611443d942bf838606fc898843a8463070418e81d503863eec11887cd0f960ccc21c87c88463070418e81d503863eec19b8349103e10e440b41d58f6221843f8823103aa3da441041d58386070418e8fbb103e1f2c096825304aa1e6c414868503aa208a118c1c303820c747dd87e10f6202dc11885610dea1fd2118c1c3037e08c472f826906f60c6c18c80b70f621fc4344848706d2366479582370df60afc0bb8681022209543da42bf8df61be40bb82bf0cad3cae3d887f10d120c7405b80b9108a14d42a68d9b14b61e9a6cdc2531e5521163d881c10f2b2114116423186f602dc3d887f104623bac05b868906d2094c12a87c50fea1e5c0968d9b02221eb2344c1a7034a) (ReplayFast.packedGroup 6 0x35b2714c4f1074d388e2f285e1071936d610484bf0521366e29686769b3317cc2fc86769b27149c1c64d91803604826c3c8170ba1360e1ac89189af7004c2648c9e9ae7049c6904423809e108a6aace9f0bde3b2a6a6c3ad07723aca683cb73077a32c2682c43b210d33d676683bd075e3552675c7150c01333e048808f10dd315e6a68c568ab320f441b85589997327c33191c09977186464f4cb780f24d341014cb389ee4c7a656cc530aa5328e0e6800b102e0b4c41e838c993f1704649c68b0c8132260f187970986064a642c6630cb2180261acc85186a2622642c34f069a267263dc15d02ae064a63ad0e5069a0d3c4ac4c718af231d262dc4dd2671315e75983bd1a890a1e143838c98a71c542e94c398c6e209a61ac3591605308601d84e518f5306603b80ae982701ec0574c0b97fe181426e8714980f039406e819297ab403c145811717a9110e22189e097d3021c0104be583f614ca5f0c0f702412f5699a82df09d614325dfc4d51c412a7e55988f505d62a7a5d8c43b084d2ebe01592d68cbf087c32f4bab8bb6453a5cfc81705192e6614c8e8e957f2afc5cc8db5042239fa5ccc213043e364a5c9c58b22d911b623682ba96f30c9c1044b6b864e082a5aec61702892d561b693430ced2b06036865e957f35ec72482191c552a467168d7f0432394a18fca49155e2afc5488aa7063e2b02211c42320c12d0604183dc966f30742da4b098f3645123f1c27b0fc52ade26c919a95631a3c23b849e953b107422f8461136f19dc04c8a84815702ac12249558472192a1d5c3ef0755245e02680490325244623092ea921f006c08548f382a6064a430c0810325217e0d58fce90a3213c53b8a6f0a7229ea427d10d164214fc5a0461189b218448ef45a789ba09e495a85a50b4e0f3c2a947c78bb6181a04cc0990f8d1f7e04c87de89e3026427843cf81320f3a422c099268d210e04c926a90830264925483f813244fa41ec09925ed20ee04c92fe90730264962483781324bf241ac099224120ce04c917690630264958482f81324a02416c099166d20ae04c8d04905302649104077813201da2d6c0990b59209e04c92469047026491241e581320792410c0991e99207e04c9186903b0264928481b813242ea40cc0991f05182604c8608902f0264816481581323c22408c09920fd1a0604c8680901f0264841479181321e423bec0990ef918be04c862e901b02647b645d38132174a087c099021d202e04c8f3c90130264788480781323c1233bc0990ced064e04c8192900b066419b926d1f812006489842f12211fee629844512a919d638a86028cdb02640a98f10892b02643e383a6891f1a5492e40998132123c24a8cce8ccf086c049465f9e4e00ac8624493897212c4288409981320b8c32f848f092619b45ac87fb0c0d063e36c86a318e902663338675031e2e4c4038b6b013217ac2fd8ceb173200bc814418f875a063a33ac675091e124c3ffd1ef085e111448f47fb891e125461c4675891e12541df8c3919d5199e3338be087bf009c1ef46679f0a324a287c4b90b99063e1dc8ceb0ff60eec5bc4181843e0f9c8e54099977e063c0c0809880b7009c01d805a831f33d46658f85180d026640280991945062600d820881332efc40084db100a026463885ab03860a4c5f486750cce063c32f848f092606243368ef901e6419461582df215a0cbc64f8c130012173c3da8bab043e0e240fd89b481332014149850f053230d46098099030317ec403409997d2060404c8c03173d143e133850f0ffe3062287c2930a1e2f945f4809918062ec2287c80519120a4c2fd84db20b212e42874807891e124c5ac4805900a332c610829b199632b2402cc35053632ea400cbd517c20a6c5f24105806604123ffccbb053232123fec4ef0a211fee249849524f91fa63f4899c8ff3003462d426b84d642aa17ac8f31612243c17a8ab080c300c468380608fef12fc25885548feb003468347f1844a43ba3f7c4190b52184c32147ed86da123c347861909e11fae2ba849506e2426a3f4d19913111f9e60588b1067222ca3f1c2fd263645cc16e865923c51f8634b91e325111656220844912590f3e2ca83ce8fbf00c47a647dd8b8616ec1c647db9fb241b23ebc0f30546042a3d5c7ab0232109a161c1430c463074196864b1e6e0b0a3eac08b20351f4e2b08e4c8fa3176c30147af81721eba3e7c5390fe51f3636192448f97136c2e747c989b2154a3e3c04f1df51f160468f3a8c9702142988206878702ec0d1808f201a0f0c06b864b20661ae23dfc55f0a7a480a3dacfa109de2efa3d9c34d1ed11ec605480a108751ebe0d28f6a8f5b136c2d485fb054a17323d5c42520da177c14647a7897a13bc276805300411e8e30b86408e6b1cd401f47a1805230ec01e87370d421abc3b1805b08962a72278c4f124450e261c492e68f3f0e248d7479d8712496a35bc3890d6d187e1c4861e8f370e24932479987123d923cbc38920991e561c491f08f1f0e248e1477387123f2a38ac38924751c3e1c4923e8deb0e2480146f18712494a284c3890a1115061c485408da30e24827456d871215b2352c38920cd02fe1c480be8d130e245ae468187122d5232bc389156d027e1c4809e8c930e247dc462f87121922308c3890ee5174e1c48f6e8ab70e243c745178712)) (q (ReplayFast.packedGroup 6 0x61c41b8402a21b1a2c88651d182fe0582827c5f9209d470e26e8637107a15528d7c4ad24c10d7625f835c9f4b00447d24de99c060a646f45027a04e072a8d3c67d0f51466e0bd816096ab1a4c5aa4fc1876a4b3a682c613260525ae0cf919a83a708440e9479980261e624aec96b12b9259e7e0896692d70d1c4b5461d80323412141c61d05051f8618087e0a347004c1c647b5839a1ed22bec6790af9404633e9010894b00a4252519b8ac24ada377c2190ddd443e2f3910e903f148440f46d183861b42344d15f0d111506009854094d72594535428782760a1a7c1c0131f0540b6096907495932b24816834b06a225ca7d0c9dd05e2234a16ccfa1037e0b628ccc2f71295461e25b9159802a3d5251bca09146e0bdc469502d956a0d5c4c74ac993462c4c1a48ac88deb457c37a4aa18b5a10a2480caa111ee0b944804aa185d60bc455048f1a05a23c2143c013050e0cba891c0fb03251c8e50c872314050a0e141832a9d3f004c05f4d43929a287c1a88a0299cb0f9c6a14adfa2464562555ce9f11b126164c28aab156a0cf456f4aab99ca0d245554985931e33944c25123a2460d4419b8a00a2b325648ac894aa2ef0a041944379833e0d2c33e8378865b191c3d18480850f07ec143832c9c7f38fc6a547e98fd20d4419b8aec9f0719247c14ac187ca2b026acc78f1f95345e6ac8d1707c2346a6acc3e707c635628b7c08104153ac64b78aaf06a22b0a71fcec31c7e4a1c7584847901e20e233dccd50371126633d8847093145568a68fb4a29f176c9775149869626fa89dd13b11d24594535513f8a1613b47ed83a2a243028c77b4e5b9cb619da54dc78f1019256e52a895b148d29b65308a9a92cf259c8aa8a6c94d31a34322496392c629a2886c7151e7e18c433b510b81060f62795c5a90555028e04e80a3004122ae45588dc880704e47954257a602294a128c25104ae100a547c82720b125964b28351151d256e1a8895a951b185c33b47738ee6332a4b1c963151944160808103004122ae475835111553cae0c382bb026e3caa4b0ca7b06a225824b3c34b0692259a201c40321cb26e422288bc935326b445e82eb13511dce3b985d923811ed600587b4a117421c7ec908b0745431647090bb888a29f2716c6930b1617d45aa47db8fb644c2699c2111a6535fe6bf82151c5942b610d820f1b2925d67e0896d069e25d284fc34112d9426e50f834f1405105e15584171c2d413e2f9904e92d70cd41a6896a9cdf367c71a82111cdd39e6197813b173e0caa6d5ce791b56084471f4007800e06e2841c36f098600840c980fb05c141fe26e9032a0cf4c6415550619192111450c504f907a1f72826c8d314120bac4f7504b900e041a81bc68323ad40ce41385c684a3165c12845e38bc613ea80dc36d0325389600983890c8134d6698901b1a690c7618e8e24a04700bc5fa4d29a04634a410b8d2aa047084c10e8d329c87201c8a84e319c864a5410a821b1c61407625684b90b8d406e1078d4e9eb7135c8824e83859e048256cc52f04092afe1ff83a2864f14bc33b431f8436369212cc21d043e367a128c0e9064e09442ce901d157e100c07582590b1a1a4c40e820d20361004721920d0c32185c18f833b068e2b62200cbe31aea0efc741432781d210040f3859d203a2afc3498403041a096412880eb01be1634076881d0a5e08141038327002a0e9480d8ffd1eb5406e2ee82ff0c0d2afe0748abe9b530f9c6d44abfa03a100480d902301d6096455f9031060a1ef2818c9d5140640b617289e8957f1674349830517c6181c1da85d90bb60e8c55f5023a036100c20081e704a209648118f5b93aa280c50c8a13138a0d1c7ad5023a03603ac2ce8259203a1a4c2008305204540a66ba8e82a037100c80e901b0b3a0964349902905c626ca814c6070bb61ffa80dd01b01d60eec5f1501ba03a100412880eb0b3a0964076901a990b32148a48822a0371a4c811820d23263ff47ea836d20360a942e08fcf18e9406e34985ff24be406a811c6071f1219bc2ed88231ff9407e74e83e71b3d40762018b3ca037198c411432786de047c2f38193064e19da806c50b0746421c845500ba262142c8364e759182231c17988d68f7b39d480582190f79402e6bb82131b1d400e58f8f6915f53ff66968cf5043e34527f4c11f0bce09ec1704fdd8fce22ea029c0530f2d3f561028203096e45ba7e5c68d0c813f1e413881705553f061a3835306aa264a2a5c5470a9613246d94fbf8bb604827dcc3bb1a4d3e8671182dc9f0b107433b4f838a660e327b7c08104113db626c85549e9f206c7a74f6b89de245c6444f6589ae134c72c4f5d80f60fea7abc66b0cba180a07fc0ff1e3d3976276924e90170db433b880b1cb93d36337818d08553cf63318f3c9e7f1c542ff4f3d8a66388a798c62322153cae41e8624908b137442285ce9e23137462a85529b2300546c84f098b5a3e6a782c4f109293bee04c83a89dd7245c0ee41e58f6a07926d9ce230ced345668a83bd1b653b3625c8f9a9d671a2c40e487590ca0bac43a4e9f85d627d273fc7b503c539ae33b87b51c46078a72fc2cd0ced1eae79b87aa9cbb18741c64e5ba062178c1c64e47897e0822587c3b9075a391a400c801088a10d458745b78c3e16da724c5ad1c57203c7cd4e0f87c6383a6b6cd6f07c2) (ReplayFast.packedGroup 6 0x43ee8f188c695434cbc0db479b9cba0e343cd8aa09ffb16b42094fdd904e161a571c1010c5d230e50189d505e628720dbc8c3036d242e57b87e708a2261a3f3c7e71fba246419b890a930f261c57140ffa54a03fc89f8695161e43ea4d4c01726a903fe98591f51ffa03fc952937504ca44fc34a88cf1f12181c1ff89a90bb6208c75189aea3eb4a947fe825101fe4b449ba913f119e2ffc4d485db1a820ee446f843514e544fe07f91529ffb4a9495e869501fe4dd42ce922104ca4d941ff918901d23ff48fa89a9227e41b447289aea3eb36844d84ffd8d2a4c2c78783db07ae28a400a846324d515f64dd9363137d03fe2be92a501fe1a547fe90fb8c0a3dec2cb82652312418e31e85569ffb15f4587c4d90b2248842aa4abf81d2369a2bed0fb161e03fc95286950afa181c2ed85d9119e3dec8318265157e3ff287dcb0f01fe4a9434a857d0c0e176c2ec88cf07fa0e8c7fe90639ef63f1412c4b0fa54a2c3c07491f4961f03fc95286950afa181c2ed85d9119e09441fe80b11ef60e8c611908f02be418c8c98cf5043a2c3a831cfc51406287c1a78dec8afb4dd498592a501fe1a542ce826526ca03a41ff918904b215f484891bf0bb6177432088231f8a28f487d83bb1a9e086c68d457d89fa043c3058633147a15f40938d4f20c6346a2bec8d511b223342af857ca6eb3dec95253739846155a9b8c52f0c494dbe84d91ea910b22142258864a137112422388d69b4f057c05840ff81fe4a947bd83ff1b4e1dd451984f520da24d227ac50b09e9369e07f92a51ef6096c06181b12136094498582590aae1fdc3478ab1093e306c6d3823d108e3aa284dc0e901fd3a5e07b828c81ff4a949b78f7b2616099412d86990ad63d042cb84791d2e09643ba84331e2a03fc41c4e97a54a4dbc7bd82650d323d0423c825b0ad64c2c1cb88391d2e1dd45198f1512693a5e9b792a51ef6099434c930b04b615ac7a08479072e20e40d683fd1ec2055c0af859d0b2e308c70b901d092a3a8c508909b1d2d4dbe9b780b1254a3dec12d8d7504b208e43ba8a331fb624d29b7d2a51ef64cc29b6cde31ad60864702536b88460fea9b4c1d704b54d9e2768efaa6cb3d5c26d916c84030804122521d8aea3c2c067921ca6c714e44d8508790360e3227acfdb0746421c27a82dea1eb0244047886a8dcf41bc35486e7011e43d29b0c575230d4d7e2ed83a8a6b709440585187819e091286dc865110a0bdc43c47e38472436c12d87e3040a461c101535788522d6286dc23921b517a633b84f10bd14d5600a8145122d4d4e71182daa287450c7c94e35a48a155a18fc52b0a5e043a12cc2591c6a0c7c71d4b0b96162c1a9a8c1850489389e10a8e2681cb03dc14840dd81ba0394403534f86420512514c2651452096a9a3cc1d1fc21202514c0df0489096671a825914514d160748d749677112459d5343888a1104464533ba62e099299cc4dd0fee17324f3c1ff04b5230e4f388c2a667004c1c45327847a45e2991c9171fe94c7e353911124554c6e29882448e931aec3a453199e2a1a9c212842709ee444269ec3bb075a34f2986d10725dd4c2e1b5837104b523d621b844f11e94c0e2278a08a5eb4a2c0ee8fd903be047492752a5a0c2112422088d2a20f176c3fd510181ee0a3a850d2a9254a02c274ed101134d38d66cf8e35043e3a7251ed10714792c0e3028b3c8fd31fa45014ae3a5ea2b8c1a28b1684bb428458183571311096e12d825104b94c0647690c4a09f317c82752ff8b82483464f52f78bf2209c97b4e7d9cfa3b2297ecb2515f60d444ca5219943e280c19c89f8a1430d2c1a4899c9587428490c8ac2988b13442728c449c6320f49a04d759aea38c297bc6251b3148f62a4923ca5eb261c4c852e78c6e18c46d942238122088a8cdc18323354b5e2928c6c8fa706843e952cf8cde19842ff4f3d8cd63cf2891c4bf22dd03de07b9122a387470c2ab52c5900e042a94dc6950d1e172a467c695253510c62248431119d4ade18783050d2a383e2ee85fe950f186440d48c391860b9446346018cde19843004a79950e29e26b6cd6d07ce383a2a9c4dd107a18c42a952b383b247ca958c52907ad11b62368846a557465c2d5901b81f603dc80d828a93bf27844ef89d48d671acc50852998a520f7294bd2d30c7a315294ac6f1225d4a4e3458600951b1a445464d9ba2ce209a294c5291b354a3e20892d8a203440445e516583523f3a5d3d34509a22e9a73ad2b524ed283673a8a0d05ee4592506d2f514194a067598304a4db18cc906526b903a39fa933c1130cae4432932c0130ba5238653e844f11c149861ac834d1571288e5118a26a4bb14bc2958d98a4b72074182525386de177441e4c5f895a317a928c5570d16470c2ff4a7994e6237c21f8a789d470ee41d68ea299d7153c675524ba4424d0280ac64f202943769108f6c92c32584531404787de437402352478d2a17fa922c68b0c8536ce1b78db297d31e5c5f45243a24e2d6291fd271175948f62a7910ca47719c48d852318ce220da917cf9b1c2d489640f8f6c95572aac50745078642141c14846898bba1a22911c9fb140a0ce45165221896e12bc288521f805a358a90dc13722dd483633186590bfd47c65d6927121d147be215842502324ae24fec33913f9478e462833911b1100e0d4816702c2))) (q (q (ReplayFast.packedGroup 6 0xdbc18c817f044e098c78480ed061e177462e8b5f18be3bec5bc524f89b214545c992210bba20dc2a851f78632089c78487fea237056c0aa81929f0b091c18c830e9e13443c2d88f14921f003c48743198632393e181936e977713ac41b4bb19f52117c7c2911a90c70eec1d68b76902b0c341e9cf1508650c660bf8013044e0c6417f8b371776040408183d304c60dc473991f72496317c89790fd01550f4e0bf822706320bfc59b8bbb02b6004c9c9810302aa3e64115820d10c6492c90692cf225e0f4c34a847907fe31e44238e4e87a7004c23f8405102a0fbc22e83d316f22ec43ff481595a6021c40a83fa9777089c18c82ff166e1fe40bf80131776098c7398c5f090a078c769d38b081139ce1b8854f0a9218d434592670e2a20bc2884bbb8632089c17f8b371dfe05fc7cc801304560834431924b090a4834967912f0d2a06c41ff867701be201c5dd85db1e12393a679d19308921f9a431c54f0a9218d434586711e7e20342498511031a13b49278f9f19e5105e19c8376863305fc769830d06de105c18c82ab1c2e0b1c16485b5250a218a18cc3190865105e0bf8ed3061a39cc1b78227090a120c24e849b27164e5c1558e17082e0b1c1648a9d08554e5e14f9395a01610ca739c36f0026153c2a486350c76388c9188263105e39cc2194ed39da605fa59bc2ab166e385a8fbc15b27293b4e0e6800b00260c348fd82cd0596218c24e849b1da6317c8fb939582aa4e4c0c951f7839a002c3fc84831eaa090411f867708ce064a769c1cd001611f441b87f923ed218e206840501da218c9188b5e9c9f37046ae8e511da60f8c1e04319853e0c626d9c6a703c236ca6c2ce4f1b094e0e9c18262a7271e5438782628b6f16cc7f044c383260c94880440f89860b820bfc5b7081e32bc611817f256e16dc2078f410cb6423c657822b035a059477b816700260a7c0818797061a0b840eb938ea7233ac42044e3193d2232450d8a0312d627120bfd2910d2a17d424f817f1c614e3e3ed8432a71b0a24420828b01ee0fe48b3538b87fe4dfe9b08262a23716b47cf440f8b6e32bc113840f26fe4dec76e440f8b6e103c1878695093e4624033817904c63f8c703877f1a85103e155938b0b6e089c0098edd1d8e16c44c38695093e05ec0bf911b0bb6103c2ff84931f51103e2ed840f0bfe20f435284d90f35261e3f3844b130d4e2e9c58e1b053e019a9c5c5b70d1e190c2a780130992089c9c583051efa4624131538b8b6e1a3c32186130c2e0aac7d48edca713091413153818cb64e02983c30d1e2a2d622dbc5b7044e3b742d88ec726fa4c1c22290faa60f16dc1138edd0b623b1c9be89fd947227f4504511b86ba3e7a2dbcedd0b6e08ac0b380f5223649163458b3ca2373f0c3f745b7844e3b742d88ec726fa446c2db84450fcd16de76e937d0026089c2a785b7060a0c3c9bd92450992185c9838f7d0fb54d461cd8404a237089c76e85b11d8e4df488d8af68b6330742da85b0a2374df42db830f00ce49149a88e068b6f16dc9bf82aa8b6f15242a7937d00260a7c2db8715248a317430984c90c2e13b489387fa8b6f3bfc1868b59044e3eec3ed82490b6d16c619583290b62446a9c3cdc307c63b529a8c61913090a0e00982830652195c9a845b7a262047c009854f0a92388c1b78263036a076411f879f100e064c2db8144a70b18644205383a6c2102a9c0c6630cd6396a9bfc29f1c354dee9bd85b4a6fb094c206537b983a27ca06ac08d01a94de60758262a6ef35ac1f18dfca6eb459c7e34e4f87c6393a9b8c6630cd619bc72d4b418a4a2d0280dd01b05194bf69b086a71e152cde59b90c89e5713c41c64ac78b6a3cac20c48f7958e10d447b5103a5fa400a042c0850646082a76cc3e307ce3b62854c15918313b3e0ae8157107d2d760ef87b50c32073400581df03ba3bac3da8015002e2d72607c2950536303a6a1c9d1128a0cdc4e94b799d9e440a589c08116f106262978323031220c223ac61f08e9268e50889af0a7e287a4c7c01521511b8e11786e28e47350c391496392c6268c5898359131d268e1a7834d13451f560d287d4a67f096c2c68244a67b0f447114d8389921902667c09903261254064802090c301f4430482b81e620aa47ccccf11f122ee6c188bb1165360e1a68d829a3316ac997427387460e9425b8272986b0eec1dc8d1892c330d44b05139a67a4cfa667cccf227124be1a78376888f1124223892ea6bf17649af536587e6064a8decc11053231ba8a4ca09069628e2478c8f1134e45244d64cb1801632c48de8c1491770d3c45d5363910e21e419c8876a6ab0c8c9b850f5a4e211fa69ad0f5129e022c43e4d299a5234d25aac69300262d54415487590ea21e28d4c5291e913ac608e8eb09ebb01d47ae50a782be4002758c0cd2351097612e8eb09d5b21e44358351110d0c9e853832718d133966728d1086370c6c118490180fe064a478c8f1141e0d1c4f148ff9b460f9c75648f589f6202a478c355069e274a21bc8f1120223d4227843705ca23fa971c24b1fb14a2e6738ee6a3eb0a4486492e2926b47d449a86930b3a181c2ed92e91f12207407f825508623f128fac9350b3a47d434986070bb6285650a8435119124d62ce935501fe0954125877514664a2c49a5355a3d647d61dc91e38776350289fc0770159) (ReplayFast.packedGroup 6 0x355a4adc97512b52ad674b9167147d29666f48dd288cb1194885495f94b20cf44af4a53883a24ca4b9cab514a60d344b94c09981209149b0918a9a5b36a475c4c579b860f9c77045538cc619642a9497d92fa291a4d2cd2d1a2a086c62b496592ca0d3c1a689a49cb313442668e58a28f02049a75103901a14527c2c2211b0126f64de9147135d382e50d8539143d088e29f8222973f19a43204507832603dc28347bf83321efa528ca35144e14e451c488390fa220c29c888694030cec1aa8a00949b3ce4164927087af0cd41a78a00818f0dbc95883d907ae0b340634a4b87c2382a3d5d06d0f5529161b5910292eb49844ba4a3f9f0a2e7a3a1ca4d149628fc5288743148942a6058803521513cae41e8f2aa19b01d40684f319e620b2479c485d90ba22ca7f8c18b1fe120be1c48715105d429e77b842893bb45244ee4af395e610d4484509da03a433423a4ef185d2321a27dc67709f6187a763d2d5214d399e2a48c52981716446054e559d5e3b1c14d8e5495bb27444f1833913a526364c6833d15b92bde3f3844515ed042677f8f0102122e6a675c4e509c6399a0e2c4d1038a14125f4c1671de204045f44c0f8a9218ec675454b86de152a336c1870cd91c36386904e8f3b31043ce470f80261c3a18cc1bf06312b9660791bc8a0f02042834ac18ae64aca344c2ff0d11298610f8ac08bc72b9453045718ae2178a042c53101091f1e34a87c6951b0dac546420184560d6a063c0c70401404605391648233046494742438a56090a6c9c1c11b253dae0df8f6a97ab16ac5ea4c89837e3222712c0a722a932163008c848a971a342a54ca38386328a336c1790cd91e861d987a08d6f004c35b4dab833e40421bcc2f106f11e963458e248ee7004c3b94189a64e062213fc27f1c460b7c32b87a49aff42746bf8daa9f2f47fc6954e6f8f2e05924bec35312ba0cec4be4ae5868e0cec1aa8ae48b6f03cc7cb85b70511389e737821b1c4d419e5d69066a02f149c09f9016a30f02344d84189831219da881c37104c10c268ec8308a13f16d42098419226208fc4074f8f8a4e405c8028e97027d0a2e146828b01f63e3a523c95d154a427c5234b418d1e11dc9ac424384864012480cb4112022e6a856c035072e042a84ed0ad1b55114646d845114a5014e7788ef700a60592833cc79173615d483391868c5f0734005862ea1173dec59e5067802a078a827cdf91f0f3e1c6eb4ac99592280419e89589f7307cc8524f878536381a143c28d050e0a2a559c0f705112aa609a808689e71a9c78584f292e32aa44b88ab29f0b0db41444f4f835a05823cec01319ce1e724d4c9a91ea93c26898908a9db70c8c4154b9997323942769c04b01a139ce31886371e9d38e6081843b22351c3e3878cb09c57193c52d467f8826385a2bfc67f0afd2ec62d68bb09a3b126c41e8550900b19f440241eb862607aa685c0291a393356918863b26e12b8e05080a900410c6631886370b7a0c62557c1cd00162b8a06ecee701ba4a2a4b7caa7155e0cdc4b7494986662522658c18502fa0582576c2c70592130c15d8192933b427457691a513392bb61ab833d15d92b261ab8ac896f320943bb44f39fb20774279804907f52b2619f89488ebb15843ae497f803a419a499c83d240e19da485c33312fd218e32e93368b8f094c18745bb81ee20c2201c65b1db505fe0bf85c7080639d42f985f90bf63e64009822b0a9218f431883890f6a16ec33dce39081116ee2a483890c7a1bc491e84fb000e3c241f78cd51421100e0bf85c70026170443185c7060605fc2e085bb054a0a8414985fb1f32004c113822b08063c24827440384c6342c2f985f90bf617ac26e867b25a646c441e8f0d08061fa4658467b84c617cc2fc81672312137493b90c7220619ec41e486386e2413a0a0c14118f1171e0bf8d850b8e3b4c5bc85c782fe361426e82a50b8e32bc56490cd1c25171e0bf82a512663e649be851523263614115816709ba089c43185c71f0e242a431c5151e12361426e80130a9218c42de863710c603b406f86711cb638ac709493382fe36144998e731da732bc1874e7392662de69be830e926705fc6c28933195e2de26c2c63d08352de620d8ac98026089c31e86310b7a18dc3cf91890f6a3b4a499c17f054a4df420d851509ba004c2a4886301da19c4973893309ba004c115863d0b7a18dc431923b080a059c3cf824916ba178e1cd85e2939315842af89c890c7004c11386310b7a18dc9c183198f6a1e7a0bfcf991b0a05fc564886324963c2418c8e73081a10249238b791f720fdc211911b00cd39ce739831904a60c12431c0130a9e152431d8f3f0e2a2e4c288883709da218a784c3bb07722e1a6c2cf09048e0e04129837f06d639cc18c817f1f32089c115820d081a2b244ea924f06ba492c906912f248e39e42ed938d1f0a3f8c033890f08f22e6c6c2524f87020dac009854f0a9218d479f8b93101947de63693649ff715847fd4f85a6f63e7c7f14f09863239cc1824d859aba36141e08e509b0b361473b82991b6139de74683e31b3936c673b8db0959339cc18c830a888311045644e739e120924123831902fe004c7c28e73081a1a5495b925326813e167c28f098632089c8fb83011e1210ca8fbc17f23ee0dbc92751f7a3ee0c6495b51f786de05fc92791f71f32)) (q (ReplayFast.packedGroup 6 0x18ec31a84d909ba09b416a836b049a10f4185843320da294c78a443d817e09b426c84dd0202165c2ab863b05aa037c07684b5049a03a41b584b1225e4a749288aed1f1e176c7f189d5149e10f225ac36b1c9e202216ac30f031b383c18241018202136426e920d0b2e38d2080c101195e2cf2080c18d0b2e1364136830f060a177492840bf8b2e155c08080bf02ce040405f924f1a66165c26e84d9096a12bc16a81371ede03ac77a840310c6317407f825b061e0c34514810303ae2fa216ac101017e425c699426d81d603fa0c6c4dd09b20dbc967826c820303a469940bf9a6603a469980df0b2e155c23d8d3324a643b405f890f1736136426e8c2309623ea40c6924f0352064c16a8c5d02010b5626c84dd184611ec2588fa9031a201c4878b9b18fa18d431d866b1f7e04068e2844312be4b941a38db0817f165c2ab8d3324a643b408084b5020602fc26c84dd184611ec2588fa9031a493c07582d4831b19bc0c692cf26ad0b562ab867121da040431a863b035248c458a82d521f203fa16ac2d505520b3c485830d1452263c7df42d585aa16ea929c5970aae11ec26e84b124c1493e699859709ba12c4074924f0aae11ec929926182aa04cc20c8e16a4a74c5c08590eca49f34cc07580ff0216059a91dc66b25f20fea699c5971a65406e081803695db2bb480d4c27896212b4613507f8c7a41fa90fc58f1ed93efe40e8fbe9e9b10947a691ff0ced48161dd8d16a3ff117c423479b8bb619dc3cd926c880f09440324405880e10128ecc57904c91f3e2af87cea1371494982410ba136042c18191ea868322a446283411179042e1b58e4f035e042a8dec15f01b9042e08580df100d467e72781af06d64b12527cc352326086c10a8a4f077e38ba84dce4f035e0dac06f880702160c0c84d51679846019a727d36f254a037c657838107fe46947278253006a0934008800f001a0dac128830100ce1d3c611911b22ce467c9418120a34b094c8db89aea33f38a41d38b1723f235d28c5cb170ced32b640f8caca28f35d4545512d8a3a07c27eec10f1fb91f2640f87c895432a845064d639ace35bc1098d6299bb00bc90f4bb7960a24b41788ac486c333741b08bb6a1d72ea46088c9b21d6298464650838a2a153c28884eb0d1619dc3188602a0cf019407f4bb189da4aea2ccc5990b122ec27cbc80f25713c2623c8f409e0b19dc16488409d6300ac7764781804e1e02203c251080d2a1e074840c948b0e345438c688847108c4bf85971489108e7588b0f08453ac6211858f02fd370e2a6817e884701946e1897f0846165c13283031b0a32ba6a9c3bb1aa5370e2cb840c9b6b308c20644238b2e05fc2cb84229aa70eb46a94d0f859a077a211c40d1a1e155c8d784090d1e4cc417e81b3195e097c5a086350aea033c833867707f64bf421181931b860aaa687cd0f0456343c2cb8d5b816234ce9b9840c9a1f165c206897f1a664c542cb85570fee2d047d491531a1e47aa699c97f2661343e8c98c3504363942585d2fd04bd2b1e6878a4f9f2e086c6994a3d9ab60ef4771497f8b2e05fa29fcb0b0a7e293a485c917196515f63538eeb030648aa23eca3d0af9020604081a9158e03a48768ed7027225fc23e82fd121511f617e825b21da04e40b3847d0936454c1558d75059208f479e497f810203a48768139233632c40d4830d070225fc6da86710c82211c33193569b6b43b45af816692ff020407481a9061a09341c0825107fe25fa563c0810352029c124816720220074876919b0272094c18682ab059208b47ac8b6b0936242e563930681032cf40d8890b05fa1a7406f80810ce24b7c2dd82aa8103242c17e808101be03a434e824d07fe06c412882ab26ea03dc1488eb122a635d44d28db506463c12758ca1110a2287c4d7894d01224082485c1b1061a037c48586710d1e2d044b3c84707a5242e040830d07fe0944155827b0f7e261c8c9408184a60c3407482490026094415591fb225a08b401b827d058e0b2406f80ed21d23d640c98b6b0102451c841890b080a3ac45ac490b878a126c485896723253b467ec8f089d3f081c101852f21ed2c5e2978206962b06a40b2810102063a7a208c41109052ad66df83e31da12646345915b270a324a4afca8b12be26d24b2c965162e0d644c84a4f8a7a2c52523d19b1066466c408497d858e2ad40c9443d9492236c21e8a4e92bf176c62e495d92ba25f44af8a469e7b205c9aa86769c974cf479e45059c9614128b7c51524423ae426c885724961c5441b51679f52459c41c50f5a0a243d274fce9f223525fe9ba897e9dc309247705005a00a4b6c41951659a5a0a6c6d051558c3245263478640a247181497785cea2171f2c319810e9aaf355c4ea4d2f8d1e46224bac4f1075125be1dd83b91a5d242e3f4890a92cf191c56f490b9a5a2842237c96f12ce0d24485414399863e7c0a1912285770eec4ba4083810611bc15d4c0f8c7a303a5b5c081057614bc5b54ee1a2de08b275cc4bd096a14423dfc94d1426286c5019205135e1efc5084e978a1e3d522f4c6310c6e17a272fd18122d9391e1108d2a9bd3020c1ed446f88de0f72287c4ad0a1d36d604080f7064236d26e1c0f7064220c26d4c2411cbd2ad604083211c8e44024c4c0f71569259e8cf898892b7259c4ad4d57935e0d4c4a64975875a) (q (ReplayFast.packedGroup 6 0x1c403783bd0f0243c40ce8125208d0be617782391cda38cc1da84b51c663e6469d82ef047239b41178ff30dae3c0c35081bb0cbe3a2c0c7911905f22b3c0ce905a8cbf38cc7cc8d3b05de08e4736822f1fe61b5c78181bb1d1a0ef425a8d9d00f608fc64084f921fa197c74a851d03de001487880d30f2237aa32fc07b25f512d67198f991a760bbc11c8e6d04220ef44d743b5841e3a22177c62905de08341da8e931c6612d47f986d70d424a1c17c843f1875063e2688ff3076e063a17cc4d1076e00f43c042ef8c520ed47498e331fb23a2c1778ff322321b6406982f885df0bbc4e98d9c8c533e6469d42f98d460ed47498e3309a23f64745825f076e31c2177c35b19020bbc7228fe302b2054c12d810b1dd60b2c85442ef876a3a4c71980451a763a24640874d0dba1c246f5815902a632dc9a68e6d041e18a474282a905f2313c5218e8b250e0bbc46d42f9855e0be489d8a6d08a3177494942f986e63dec22882f88c53096c4d382fd1dd512d67ec8e8a876b13bc0ef83b5096a096c17e82a8896b0ed425a8d9d1fea005c1558aaf22a10ed625a8d9d1fb23a2c7fa8049009a00347fb8d3b09de077c0df92bd19024a2418083b51d1218a4131858b153638b456146299902301c3368dea896b3fd40268ff71a7613bc0ef8c81096a02541f38e950b223ef4944817f244912d67fa804d09de077c25a8e951f7a0bfc94444b585263f647458e331e4e1b7c3958628812b38cc0138af51d2a12d47ec80951d163a1465286df0d5a3f0225ace3315ea3a544848f030dae329204ac09515ea022425a822d102512d604a90b509de077c6878c8106020dfc1c0932316d6162c28a40959c662bd474a821f09aa009c04a82491fb23a2c1da84b500da01ac74691f11cd912d606984a4812b034c7898e33043e32044aa865f012a1ac478189091fea096c02481af1d223f8c0c9815509692426117823912112556036806b1d1a25547364af589de2bce2c889fe93a71f7c71946eb89da1baa484d05f1cd923de64083e71b3a46f474847df84363a22389c3bb077235821abc71306ae0d444e94713928a0d2c4a546ed9cb625d21a2c60f068a3dc21afc6ed0e260d7a221d299003620e2143c31f18460a1c8a78b3c850f23dc611839f208219bc14380a708861f7c205444391ee19ac2218c23073e2d642df82870026198c38a8ef3063e2424112853292130fbc75187fe91ef0c7c61192ef16b117562ea83ea850f3bcc1cf831f18460a1c82092ef11fe4b92143c4431de6314c98b839f063e308c319890925de16fc2dc92e91d66176c2ec828714462004828901f0f0623dc400833315e52426779839f18462d2a221cef318a64c5c1cf831f1846191c3d39293088647149728f6b1b42407c669833320861e0c57a844b12113dae0af8df89e8f49e45ac4ef5921e3eba779cef318a64c5c0db4ef3863e4bc46298ee9a62e2832770c93504c5314e1cf831f19961e566118b3c8d6710a400987b123350e7e611854d081a153418f817f0026308c7708c23002606a40538ee90d66040c20286710f2a15242a7927f1cde061c77a83fb073a0e7c6298b588d67029c2a6831f02fe4c5c2a4854f00263bcc93f8ef50d661c5497746b3941a3a943598eaa9de7153418f817f0026308c7704ee98a9a0c7c0bf801318463ed4770cc0f16792e7e323911b1de62e7a6c1d1651af92a1e11293888f4f196c992431f863e16746118a868ab708fc7b544cb861e4494186431f8b3a145418f84d9095e12b43d2861909963dbc77090ec89971674611840d063e136411684af095a1e9430c84db09623d1c7d484cb041a051c0698249041601a44878293096739440498dc0863f167428a859d063e370c259916d1956420a259c013063e152438a8dc30d1616740d486030d16004c31e86310ab605940c3881a863f1a2c3d38013184608b47a58ee91ede034c1248bad096617042dc8c7d121e2e8c18f836d03f61864843431f8bf641941058aa1063e31bc6088c87053243aa259c68b0026456c6c184ed09661012774d317048e48e42fd890f19264b7c30a820a8f4f167461187a701d610323d3d2bd0d16059c2ce80130f4e15246e192d30ce91e9e01b92bd0d163ba48cd8cb1002608b47b781a921da40447d78ed71dc21e9c18f8d829edf16746da4ee9830e474271ac6390c66209c843467fa24e19fa699c03b0f0130260c281330f4d1f7e12887de97d3019449a4b4b845a334c6d092e48fbf05740ab87df1269294e7748cf09497015c43e498f98123c2a4b3ca4b1c31257e24584891695242e055825e84c3195c13040538026014a077c0ef180d218e1048203096e14ac1b885d28b771424906410183164daa05fc8630b7604044858423017e165c26e8557081a102434881b315621fac0338e1692170404833486382024cc22ddc59704be040607580ff0b2e155c16a80e901d6040405f84d9095a16ec8f385db0ff60ffc3df83a3134a23922ddc5970aae4c2c07680df020219c416a84af061a16ec1668837208a2cf22ddd30b0ce228a42dd8b591fd2047c7b781928b772ac4347896685ab03ac08080ff06060b5421ec3ff16790b562cb8101049a460426c80eb01fe0c0c0d7836b09ba155c2028691168203a406f884705aa454c52791ea85ab405c14f8e16820303ac2cb81010aae) (ReplayFast.packedGroup 6 0x77e0188cc680c309442bc824f00c2349c11c8de71c0e083c0ef8e1f031e382435391fb134e3f8c162904e83bf077c6fc82ad1d39077e0ef859d0621077e27781df058a01647fa80151c0e16740f687fd03d20c4c257820b1bcd0c460f68311180a08e41208de714aa290c02c41ed89de07b44ff8e2083db13bc7cc8d2703da3f640ef8e09058a07a41d885151d6a3f8c55341e989de077c1628fd91e2619fc28886651c123e646939181076214540f4922b04c60ffc3ff467f89de3f6468787fd0a2a12c42fe8f390cfd07b629a8f991a4e08bc11c8de70a3a375c0138bbf042607b478186d703960a4c3fe8c271fc529561628beb159a005c41885fd0b363eca521c3131c0d28fe4ab8781807a009c3c08eed250e1b5c21f92548c2300f40c086e51ae2385c70d84351c2211741c9807b07d20f620f7cf991a4d07869318de71fb208bc7cc8d2703c2387c108806b1fe6165c36b8f0303de146405f855483c330147cc85910c223c8c0f0880d01fd2556934873e921700c460946e79bbe1b9c137c02717921b6435184d109ca0ef4137844b1a651b9e6ef820d121625546b8821f1c42165c1de86e71e5a3d6a4aac20d147d242e1068ddf121625546b88a3f840238844abc21d1c0d08062cb820092ab1344013808f077a3082485c20d0af214f471082011ae2242610d8e068403155c0748db504011c36292845d2182464400d8419107212c431d8593218d10b689e8ad307f6198c216467387364a0a2c1c4d90b0614345dd8c5e80bf017c6238041008631ea337c1cd00163104024804d18f5198678f8ca31fb518067bd840c8a07057c32344aba332255a134d04123b6174a0c8c2691a6d04360748cab0b3a15e40c886690cc20224985820d04561904255810d0c022db414990571f32140c680460186da0dbc1b586010e1a0aa456e8ef08a07396400584e50db21a8c28183bd171d06467cc930b215e19bc00581cd0ce606441b589088cdf4c2c4aa8a3f21c242bc485866f23820a4c069800b06da0dac0538adf01c230546838b730072478251fc90b215e034c64c930b041a03843db83bd16e1255698580a700cd242e1b7836b1e2e242c07580d30016022407f820d014e043401781d50dbe1ab44e98b7112aa43824e9c4d707762f6a4aac00b06da0dbc1b581b705f2170456f8b7292170dc41b5890b0bf63e64770490b9f32242c1b592f29217002c0e6867303220dac07f8909926a2a1a21bc437100123de2f18bef10b2197448545e3a67e09921a1c1b123fe462219ac5e306862ae452a833515590d0e3138a6d06860d3c552407d80fa090c58b880c902704dc2db83288a03476428047df847a15da3dbc00b18222dc401c8bda8f230b34314824d06191d6640b8aec8e9b1d3410f821d1b151d36732821b1b191ba6974910c86cf06540cc88dc86c70d9c1b18a568d6306548b143d787ae43ca336c66b0cc6196c00680111f7d197e6c888608c53198c32d87b51a1d0b2632d82c9147d156e00985c11ab1150e2e0868b065912d604487b6876b3e24974926a85df08e4112864a84531fd476780b083a74e042124095849203fa038c523021d01be26e91df22c2366478840599c66074c74a84d5012a1b7c35a86ad00de034c07580e91a76367402c821f07ce3a2c038816b186e39b2037ce33005e074c74a84d5012a1b6c3b486df0d6a1b5c397806f1b3a060410f8ad11d1a18a41de83b11d263a2c2ce8bfa80df01bc01a8dea80df38cc0e98e9509aa025436d87690dae1cbc3f88e6d042601bc74683e10a86437c2bc83e9081101be3f8807b015e02b49968e911d1201ec9a592c91fc60aac0378fad04aa2b72037c0950dae1a840378e6108120fa41f78e8b075a0e520e9c59703a63674074822b1ab5074e11480d303a508a61778e931f3234ec71982291cda084404480950dbe1ad4356805900e23a2c97d80151761074e0378e61045239b47198f991a7600ec0e9822f0b2e0ed4742817f04bd0ed60378e611c663e6469d802f012a1b7c35682f9877630fa177c0950db21a8c36f86ad00de3984719862909ca0ef402d844b04dd08a604480950dbe1cac36b8ad500de398411382291d263e6469d90ab20de39dc117864a8453149c113921e812b38cc0ea8e33012a1f7c6ce40959c66075474480e91c6608741078e951cda165c04a41bb82fe356a04ac2290c5602c4828855680b300f41d8805880e336747198e8d1cee2eba037ce3305de01bc74984ef00e2092c4ff8e951f3234ec04a8d9d037637ac01a83bb21ae23dc5578f011d1d06ee038806f1d2613bc177824b049227fc74a8f991a7602546ce8e33004e08e4736851d09aa08341178c810e4a1cb478186e1037607bc0e58e8d00d23f8c01a934902b2054c2ad40718c5201bc74980710a2a01bc2ce8e9280e301bc749859d00de3a4c91082ef047e01bc74980711e2632040df824109de0be474a80951b3a0ed42fe85f51c6608e47368213045e0eec0418e8d03761ba437243b59902301c965819285f3164426c8cad1f79049602a80fe812b01bc74982ef047239b41178e3307ce1d64149809480e30bbc11c8e6d1c663a241548e45041e269a037c06f1f3234ec1de82a91c8a2752037ce331f3234ec26882ef047239b41178c8318fe0be4106824b1fe605fc36b8e951e06147448481ef000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436171803f0af6438201dc37106d63b82003c03b0052133c27283bd0a090016985803f03723e640028b8719fa08340038c2907ce0f02002cf99037208341b6837106d6001c044822d21d20d841358935021a0ac4131906501a600145b48b7316f62b94530426b83723e64003808906e20db411690e906c209ac63942b196c60ef48e58bd084d71a7c00584e50bd630ba086c00b171609ac64d4007821a001a0dcc20d007e3e64618800b1a0209bc5c7403f807e06e4608823312122da41b7836b07763f12119c25117d106e601f836f06d60c342fd8c30807f00fc0dc8007179900fe1b7836b12ee3c5c4bb84db12ae002c85b8b73126a2dc410d932b0dae1b7456a8709046614342768b77007e0ac45b790cb16fd08ce2f5823316c62e0c5bf91cb21660f8c22e8b7a93131494969423380160db42248b63046641945b7497792ae42dc5c7495780160dc41b5930b041a274c06990b492130dc41b5937883730224086c10d037123ce27791428c0f206c30348bb84aa4b42455d23f1f151f7e1f78f528103094428a80808d630f9479246ab877a2fd2098c1311c2d1a5e0d58160888711748c88442808f03ac78d80468cbf01bc03242c3807600a41de8c210a7a1aaa10bd36d042e08846b3424d843a374a103c2cb1dd506be6588a468217079c60e406f91564dbc03792a8820334347238d3080df01bc126836b035e4dbc34b82510202037c18089890216081c7f189d4840f042c037824d06d606bc9b7869704a2040406f8301131203a407582531fc6269c46089d9139e081c1618d75161e2692161c9cf022227040f38a471fde251437d81950d6243644e8812f0586276a103c9c113b202f424688c1071e1f7c1f689450e8e065437e92af1fde04ac09681e706522742037c36b04a6094445d806f26de17cc34b8101049a366c0d7830101d2173c95a92a72302081c6ba91a4840f08141038b6b0586197c24a91269177094c9b785f306d606bc34b82510202037c074919f11e6418455891c311762842479c24d06d606bc9b7869704a2040406f83011312467c2fd844911820ee452c48bba56235b2455c8bb26dd20ce1c58a2a8ce703ac21ec2e301fd0b566e3821b1cad040612982510202155c455825307fe4392080c43d07fe094c128836b020246bc4ff910724a104060d783830d220b5400983ff01be0dac08085f30de216fc54685d3108e19cc3ff4101835e0e0c18083030d220b54074824d04a60dac96f8991020235d4524810b1fc50406325883315b2200c080867691770c0c95442d587fe094c87282d5115703a46ba8253049a192c07580ff115603a40858d6c85ab0ffc07480eb04a609441b58781235e27fc3fb855717821a4416a838d107a293c54585db136922ae1ff8867944e111446547dfa1da04e46588a471f9e3b5c12884051846155c6ba87431fc64bac95a91d325ed08de2b0823688db0e34264883d0c8903c61f080f081df03bc8a840f181e236ec29a8ed8820f163420640f19daa383466c803502be041c077c0f101de339a0c3c18708d902ce0598d868d0314ac3ef42f980520be2334c0cf131d088e1ac8222898719a426142c9821a1a0206dc66b0591012602480da820319ac080481f85c63bca3c6c0c9246504ee09d91768f0309441ca46e782b20434479427f838609fa36cc4db17a919fe1b7909e8c2306fc6d9451d86da39e2236c17908d913360098e6e898716cc26140dd821a037225fc8bb11550cee19d8ff882c704dc1b681630d02204a252cd351282461c43843b7832a065c0cc8866872b089c1abc0bf22d10c461ab8a0f13c60d244ac427187123ef210ac22709ba2f620f7d30b244907b60bf855683c33604717821517ad07561818262831f08947e64061a1aa117425f92c30832039c4074059831e01847108dd700b206046b8418f877607ba02ccdd700c238847cc8d27077607840c78dd71f32349c1dd81ed00c238841f08e1101d2381c02c821d001a07545d886d70dbe382435086ad0e561844138418f9c3e0ee40c78d2701c200c402cc0611c42375c703821d23960f8470b8e1b0fe238442d88aa31bce01647f182ab1531063e6eb80611c42063c4ab8e090782385c1f08e1b12ee38420f6c02f1bad07864ab91ca800b0ef4267800480c3018418880eb1a4e07840bf8df91f0e0ab409388c083c30c440758061180a07847b6881f01fd078618880e91ae203ac6938dd71c3e07b40f04311862235c4100c22b04010c460328d271bae135c0178061094a13648b483111bce3bb436b86a10e5e018420487fd07d20edc6ef8e0907620e52252c0651a4e375c6028e1f077a129410691cb07c6385c708870d1c3512966eb80651a4e12940f6c90903d912960328d271bae01846fc817f235e356c5798d7103c2387a1dbc3e907de38441f190de8623018410891691bcd07b61718e1f0c0a17bc09388e883c337e437384d103c208341138ff31c0e379c36b806b1e0607b470483b70f0107b67ec8f63045e07ac02c41e189a21b9c0f08e09076e24243c041e98bde049c3c6418f899a0edc51f40058d56001425240619bae165c710818f1bce147426984071a4e15e41098ca103aa0f9c36c859d1ae21a8c70f91a100c21b9a0c7c5971c42101c69385790b3a387c6eb86e724c638244ab818e80c3382497180611fb1) (ReplayFast.packedGroup 6 0x185c3db49d1867a40b24e7c53b14b527062ce85fb0a2926de26a8fed1dd926a627289fe934b25040cc81971111110e2cb8409044e4dfc12a8600800b00142214207800a081a040c0050101181e002860688db00142364061800a0182072c00501c90d0e00283428e1b00143864991800a412a374c0050dd109a6002826880bf001402f4583800a160a114c0050451263e00291fe92fb001471a479b800a1e6a376c0050dd925de002907e83a700140e943b5800a0ed24bac0051fb916660028598835f00140d74957800a2c52499c0051e09245e0028974921300144be4759800a1d622bec0050af924060028f9691e300147214895800a45ba2f4c0050bd121b6002910a90c300146d4485d800a2aca423c0051e552116002910289f7001427d4189800a0622421c0051ccd21060028900907f001489f483d800a26a241dc0051c7120e60028d1c906f001466a4835800a446a418c005126520b600291f69057001491e4829800a20aa413c0051ff9208e00291a89043001463d481b800a306240cc005199d205e0029100901f001494c40f7800a03da2a9c0050aa52036002925c901300149284529800a14a2403c00524c91f2600292308f6f001495847ab800a366a3c2c00523851df600288468ecf00144224765800a396a3aec00520651c9e0028fc68e13001477d46ff800a38a20f2c00503c91b8e0028e7e8dbb00146cc46ad800a30e2351c00515391a7e00289168ab300142ac4677800a26da308c005191117f60028c068b4f00142d34495800a125204cc005013113c600284f0879f00141e745f5800a210a2e9c00510811746002883e8b93001441e45ad800a20ea2cdc0051071162e00288368b0f001441a457b800a20c22bbc005105914ae002882880ef001403b451f800a16b228bc005104d141e00288228a0b001441044e5800a206a25ec005103112a600288168823001440743df800a1df21dbc00510190e0600285d286f3001428b410f800a043a1b8c00510110dbe002880686db001433b4193800a064a1b0c0051c910c860028e6a85931eec30842c3800a054c882815901310aee676858685630014430820a84770a2c7dd41c183b2096a079c00518fa034496240ef800a03ba06dc005030a08ec802407d800a00fc7cc825b047608e418783050bf617d4406913105c2182c297818302f6046c164859d072a01f47ce93671156036c4788d2c81b70aec48d8b2515762bec428837880fb243c104403f807e0ac406d803f047a01f206dc005007e0ac4079829f01b6070434085fd05860c840bc817b06fe098c89480668643001401f82b101e60a7c06d81c10d0214ac2fe82c3240e0fe43d583210a0e0a7c63e8be0856300142fe829f101a20ac30c82b086430b1c162911f1eb10ac6002829f01e6036c059882b149a3cf201fc005053e03cc06d82ef05620b1c01f836105860db4960928d214a0c8c190867703260fe42bb436d800a162c76d881886c30a7c07980db05de0ac401f85c70b360e049608fb904c50ac614f82b107020c1a01fc005058e25f44308fcd047600fc2cd928c85df0dfc18741c1800a162c5aa407d800a0a7c0e0825b00fa0c041bf919f156638b412f42c3800a07cc11e882a85631744059858b25810a6e17b919c84e700140d580a90a2d09ae2de85c5071907c6208842883d70ea425e8020837f0fbc139412589ba06fc2d585c9071a18c431b87b480e3001431e84db00e1016e1d683bb1a89002e1358dcf005207ac70284d30016380c1de81810562084c6f1812521561c9439687270d422b5435786a303e237ec9318dd920460b0c837805b01723ddc0ce900701ad04960f58e050562084c6f1820d0016380c1de81811ad6134c1f0853d1bfa0bbc32586e31bb1002e0f58e05024a002c6f18213056104961b08124801716741dd8361053607ac702825f04ca08e411e83811bb20ac40c08d6b06da0a4c1818af9001614f4895436d8026381c00284db0bf63f4c413928d14890dae0028a8e86c30834158c005077607ac70283c103020f846ff8d6b1c0201846fe429b83d63814069829b041a134c6e780eb1a420d841588dfa86c303ac690829b0492373c10680d31fb2274c6ec42b187621e1214dc29b03d6381407483e71ad50a6e4d880e91ad607ac702821f1b9d0a568c883f108ee101213ac0050b1e45ba135cf991a4107ae700859703d6418c02c41eb800a07ac701820d0456373c7cc8d211fe61b7c39590ab26ee38043868dfe83e330ec64a843f112907ae7cc81eb1b9e135c1158cdd0b2205fc6f6820d09b23bb436f86ad0ffa348417c8dd883d73e640f580fe80e34b4c94891b100e107ae002859102fe1f247398e06839f096c037825e83730a6c14a8dca82d70da43ae410d8492102202ac767045900fe0028243231500ee0d583048073009c1df8ba6801713541ef4007876e21b442e4005807e001401c90c3021a01540dc803b2616034c106822b000e05ac5e2400780aa002c1b7836b077a001c7db87b682d7002c985820d01a631946148bdb071605aa0dcc0050b2e05fc985410d800a00fc086930b12fe08ac10690c3182232645b88c59190e2ea40178bc90dae3c0c35086ff0b2e03ac0dc90cb191d06e60358c11001631bc572831303d6147c0f88c8d095209d420481cf07d20fbc64583af0ec9)) (q (ReplayFast.packedGroup 6 0xe6c21640878c7a1374009909d0bb616a422f88fb0ada032408782a510760db45ff8809010e07f429b40c98316033406483f7220a48ac2e543af81160c4e24382bb925a112458f41738912121c045814196720e2c5a8410987320f8c66b408b80120e6428f808b07c60f9c66f8cd70c7a32a408483b90576336a084c51f0c7a00249518c2b18ee13741cc848b08b60ff493b90991b0a20e47868c610bb60c4c574408b8a3e1944244817302122c7448d808b08f211dc033899502822c92045c109091a2c641ff889909122c7400483990a3e3fac3a78067132a0a4c152808b1ef635e48048c168213123408483ff089224a2084c1090a3e0eec1d8847900ce0a941518f7b24e20eba1d8c0091fd632bc3a783af8ff235e47d88b7482830a946d58f7b1409042624486ea801312241d781090a1e0024019c92b08922c72004c0330e9e0ebc084850f006605041f783ff00120e6428f80670ff23ec414982a51ef649c46bc8ca7182e32d45ba821f076105060848033084e1d3c0a04427891a12245d68d75045a2a020a0c0090a3e0504938810900660f141528f7b0ca212340b9816f0c9a11ac213898b161a2b6c364446b8ca212340b9816f0c9a22d449887e70d91109e01983af0212143c1e2848d16920ebc084850f0ca212340b98dab133d0506033851f0066308c95a890f07b500ce1d781090a1e12342438b4707de0fc41d781090a1e298428f8487028242cc234878d10964b942ed810f228a00cc5158b1e82830fbc1d781090a1e29842448487084a4a0c2138663030611c42cc41098a3e149429b84dd075e05042d48f9f216611a423580130eca0fc4324917f22ae46c4007839f0211050628f8525028214de26e86370b2615420a0c51f075e05041f88537094e149426e86e70c62168e0098764894f122c24384a68283149426e8141265114de292851f09ba0ff41ff9277213605fc009868f0c621ab41c687b508850ebe28f85370b460fc41f785a507fa0ebc4c4873e875f0e641f3849b0a3e2a3c65f846308ee0ebc4ba8ce88e7f147c29b8cee8b4b122c24385a5094f129c59945a58b460fbc1f8851f0a6e0e648f792830cb625dc67783e725c9168e28f85370b9e168c787848d23de4a0c2d28c1b1aea08b4541844b11c5173e202846523ca127424d80990dfd168e246848b16860e2c59344a78916121c1c58b4c8013147c77c82a30012168c28f8537091a122c2538f15164d129e28f85370912122c24383ef094e2cc4599847900cd168e28f8ef920ca0024244848b0b46424c49b873f1661168e423851e8a1f0e641f38cf88013168c28f9065054616ac77c87d7001a003c01980090bba143c2e786190d163acc29483f107b5143e28f84dd09b633fc1de8b8c80130a8c2d5800920b2143c26e92bb19e9168e28f85a307320f9c3e54937891a12242458f1516ad1f2e28f90651df21f2c423c847001e1f5a423c2a30b563be47cf85e7023e211c1f7842a908f10141ed929b0a511f2e24684892126257c5a2873f87de129a2d1c2a30b563be429b8f070066168c5158f15037d168e3e59059052a21b21d7c399005a0ebc2d1451389ca144a375c449125516665ad844b126d116e328848d091205cc0b7864d090e2ca4595847908ee2c644cb8b2f011a1b2444d835104a62bf21c8c4db0dd5010e1c8804317110e661cc8bb5172e147c246848717862ef482485a92166107c22d8bb90b320af40338bcb106a11e4551459997862ef41cc8bb5172e147c00988470e7e1b841498b9d189a2f1c26d84ed0b3214421cccb970a3e0e64399873d17862ef42d4801308b62ee4536807317962e9426e863d18360af42939099054a302a1cccb97073200f45d08f9516c1211e5cb851f209216a4859841d08b6117c5dc8a6d00e62f2c5d284dd0c7a211c2c9909895470f841fb8b468dcf147c26e8597218d0aee26e858f2362163c15d93410a47148c0874043891a122c83b4041808601043734a9d844a0d6a54dc15f01dd2a665b28c0117da00f41f0800281c700a45b2405f81c6017a547c48d09122c745a283ad07de32fa530c48b090e2d321ccc48d09160e621d8c3b120111f467cc8b8c8b471f442d145858b0a455a3e8cf2907211cee34a87d08e630ebc1c8451f8a3e34243988201179d1cc6619873118d6147c68483958b2e0e52398c2110e6233847cc8b910e76333401e81c78e6e1b840e3473b9f322e4428f8d09258e4bec1f78c51002a2f741378d028e633e645c8851f1a120f8c92b873b0e5e165c3988725007a42ac6668ab71a05147e28f8c328b47134c2d1451f8a3e2f3c0c083bb14c1147e28f86d701d21cbc5368ce119f601849a58e16807b1234245803d07620e4a536c3e124b1147e530802709aa147c7764a619f322e424aac48d12aa0f2a28fc21d1971118618680fe8843167c2c6851f04a2127453085d1049611840c5841f08423d322e8c39701623c242cd446180ee11842cd91350ef9118623c846118821742530c4131f3611e46734a59836e4a245064a559022205a527c3e71c750fe62bb882707f210242b591d5226e1052524c9e30746141c09b8f80948f068c90b4a45876e4932282c03102ae1412521cb1915f62c9444c8a6f017619f41a78ffe947f4c3c9044a2b8772354a4f1c0990749276e2ec89fe93b302645ee49d386da) (ReplayFast.packedGroup 6 0x449c08f910f1e2a195c2da836d0f760b82000c00102d507a60008f34837b000495741bb80021b320bbc0010d9d05d6000817682e70004365416f80021d7a0b1c5bd0b8a15b20a0c10f06d5049e7a4880f0be6417204dc40507ee165c34982510fea2a1405881df019a093c850837f24ea1ca43ac8163024e2754084809b14ba2c92093d193013623841dd8d288137294c04d92d104ae0a6469c410999e22842071c33519e2464c80140cd84a2170409390ad04a216fc00985b90c92038c09386dd24da03347d180b0819b16fc00985b90c92038c2f981270b821b7412880130c921a4c1c081090c120c9c30b926d019a13e42f1837f0efa384a066c617070249b40668a2b224e32bc3ff41278b7e004c2dc82550496083432480e30be61b74304926d0b8217ac7cc8305221e049c515814118461ffa0a0c46f1c7d049e2df8251002616e432480e30b8217cc304824b04aa0c14887812702820ff462083a4828317042df80130b72038c2f9864904aa0c14304824b221e1fea093cc230ff5038e7c480e2821301140ef91f281eb00d405740e38b2e1a4c2df8251002616e4324836d0e2a038c07a8533044a01e483d893481eb09443ce893481c71a4c009864906da17642cb80e31f060a1c128890b01fd038e11280791e3a24d2066c25b15820c12043c66304a20e5c05884ad037a1564304862b0156091401a8fa28087284c43d89af142e28441e18a028043048411440098eb23f8a001c821188100060018043001200d400080cd02b23c02000c009002603d401a800100ea00840258086819b002401a80cd02a63c02066c0090a3e16a47cf80010326107c043d1091989010e00480e901c62cf40438b650776010c066810900022f9c001848d0912049c5948bf7093a126c351412780022f9c00483ef07fa2fb40dd8c010dca1ce4536410980022f9c32a848d02de05d4326848b090e2ccc593889d07de0ff45f68b3516360acc1f08a7302fe3002071c08716ca0eec02180cd021200045f3851f091a12242438b2b16720fd407186dc8213021c5b283bb0086033428f85f900060024244848b02122cc47848ce7189504260438b650776010c066851f0bf200045f38003091a12240848b2917ee12743514109810e2d941dd8043019a00045f3851f09120fd436e8a1701c7000c22f8bf6819b2ff45b2848b090e2f7c09385ef123e248c3e389248087021c5b283bb002600045f3851f091a122424384db09da03345ef81271242248c48e861f07ea0ff40878042819b270428f408780022f9c0ef80088007000c5f9404389b613b42864041809e005c01a815302b2206201ecf19236601047d8400380122a6c6714001891600f4000800317021e8467440038006147c02185a917ee0af401e800117fa133c0b94043800600f402184cf17f9010e00182bb17ee0004071803d16ca2ff40b981e908462f7a001c0010a3e16a400480351f3e42cc81a801322123c041528153000610ec2fe8086800700240a9803d00020e3c5158043090e01ec03c92d508e619641008f410006294c53a408781ea00d40a08021126a4e42000c03d001200045fe8ce9221233da000c7310d421d8c27180090a3e00045f98bf119223034671400180022f4c00491091849000628f85a900121cc439b86e1099e0eb401780631e3a08340e58293217e2fdc08482bd000200241e48cf88007335c399873d091a122400184a3078d00f628f80870b5200f42c8807380261a9403984b709d6317c29b863106d901ce35284db1e86148c1c6403d810e033400482bb007a01cc05881fd17190aee0748008807b03343e880cd010e00f439b86e11802083428f87ad193a30b49958cb480e700f4399873d00120afc66f807318ce0aec87742bf8012304c15dc0351801021e04380cd8012033415d805f19c50aee06680eb0012311c0fec0eb0a3e07f47d28c4a83fb03ac78d8013001200c428f84db071e3c748a28b09063e176c565410980122fb40308bf6819b0eb429a84fd0012147c06683e109a607f401e81090e6e1abc15d8ce318860be45f98c0d19210aee0fe803d0e6e1abc084851f02e62fdc62487ad05f2325a0fec00917022e140308b7c8213147c26d8109001207f46688ce326962fca0fec00902e6335c5fb807b028105ce1d6800900c2442454c4141806a03d4800862f015d042612887fc819b00240448655091a05bc0ba864d090e2c7c58c83fd07fe2c8444c86bf0b010006246848b09a60f8453680030e5e0e4c3928000810f00241008cee80670a8c8b540098a3e00cc0848087093a022c0048bf2811711749618900806700245fb8087006611dc24d80090732147c0b983e324ae1cbc3928bf9019a2fcc26d859d08be25d48d88399001230044aa8bd280670e64244817307c600ca043c0870626022c1cc8487011a0504128838b11410506202839907ce05041cc83e302e700245f641418212002428f845d07a24b4c70a408b890e022c4d0808b090e0e2c4cc410980122fda066c00917f9022e00481670a3e022c2028009094e033431e914d0819033631e84dd04a2164c2b485910ece1d7421182be8117121c04582ba8193167c1b6408b80120e641f38c00810f122424381408013022c202808b00120ebc084851f07320f8c1f38cdf0c7a2d7c2428173094e004c26e808708ea))) (q (q (ReplayFast.packedGroup 6 0x16743498023054a03bc0af925f1e821fea011c0230b3a092c10683031f320bfc149803d0d260944009858d0e4e010c06685c30be628ac04c81dd001a00543378c41228a3d043ff4099807a28ac2cb86930bd6004c27d88f51046449c2098dd11c2a026450f89e9138a280c4fc81c503a20ce46ec409981e22842021c023044a0bfc59b40238b3a1a4c2cb8251072e02c43fa83031f320bfc149803d0bd6022404c83fd184606b404d8a431e823c246d3842104b63d849418e1501e2048440d8821004608fc675804281373e6401e8a2a81331a4c2cb82510fea0c0c01e8405020e3d7412d8f0b019e137c00980990bfe3cfc659931a81330a8436e88ab25924c44872404b8b3a2ffa020c2fd221d00f62ce869304a2012c02082bd007a00d42cb80130bfe2ffc06682a518064a2c0ac8153211e19dc04c8107080a0fdc3f8836f0eb22b8c996809b01c5010600985d90566010462041098af60aaa025c04b002e1a4c2ce8109056617fa084c04b003630f41288397126a0b8c0b58ce700221fc409d85970b3a4bfc125801704aa1a4c2f982a1057a04244d99193089243ea084c59d187a165c349825107fa0424068861d104105ae1288017187a0e5c12a8693002616749718935060a383c0b592ed254e0ea2025c59d0026012c0ef8ae3058a1a4c15985ff019a4a9c1d383fd187a165c15d906083bf012c162869304a202c415985ff17fe09540ef80cd254e0b8c1d383fd0e4611048c942c58b3a1a4c02582b3057a0a4c2cb85eb04a2004c04485ff17fe479c1508c3d05fe0c0c35382c507fa0e9c1d284e10212108496c818305de11e43d8818b0bc6010c01187f08087445c15d8a430086374470a80f1043a409c28042bba3260aec4b7821d236d0bbe54e832919e61fa400541099e821f0c0588179044a0ca467987e902110b16025869305662ffc17f86a70606094461e85ff0b862a148f3836d002610141fb87fb07361f74405861f101a166c2f186b320c22bdc8c9404b84a21a4c027804b188220847a081410ff50afe2c6836c857b14a43ef42bb87760ee46af42b38cc6176c48b42999a36343410e8d128517111c8ee4003874e45ec08e8002850b05140c942738b7e16e432b8eb284c30e2c4ea42598d1600c47e142579a86095c4a5833d13ed095e1a4894883130a8448492aa818301bc150830f054203042d585bf0be60624128817f10a5070e58d84351235030615085ab0b7e17cc0c48305058a092401880670d163e640e1880d044a0e3401b8257201e186436884f10181095e00d82850415062634581c303120b1412d8079018620741228619231a218a0c4c28d0516006c0c4418f894203fa0b5c0cd0bba17d20aec4db09ca1442099c7b51ea901760188c230b56017425785c502ba27cc1478491003604cc0b5828704120f741cb8d7522763684862416b80ba17140ae813300620c3a099c5ab051e04cc8328c230d2e063c1cb415da08601742e280310b5605740b58ef9208601742e284af0062308c17782c710223f34979818f84aa10320b5c1370c32410c02e85c5095e00c42d5815d09960c2c7bc885f058e063c410415da62e308c1438b5904ca096c11c89351fb63e94146405d8062308c2d5816b0d1a057412b90b90b9a4c5c02e904304f6334c143877504b2368453f405d806216ac0b590b900ba0a443468f4b0062308c7a3405d8022005c02e893484af40e4832816682bb05ac346815d14d240e412b90bd1f920a841438fa501fd095e0ae816b0d1a40e483293130b56070c820846d04ae00c42e682a103830b7c14381c082bb05ac01890b902ba141449a4257806206ac34890b91ea105ae01885ab02d61732114c89106362a4a0b5c2a1262e0a1c1324141873a1012070c39f0c7a13742cb91690062308c54582011afd00c62df80310c62004c07085470e2a0f3a070c031002618c431e85b90b7e17043458c2301c2050436e836d229e17644158d9302d626d40748d7e82d71a2c2e080310c6203840a080130dba20ac99d40e1806216fc1cf915681b7004c3244079845e02dc32b4045847a200a018c03120861864022822500f23c7499386dd01fd011601890510c32004c61180451df23acc3788404808b00c42dc81370c32004c2df8c2321da011436e86f10c92102a022c031026e43b434b868b0b8216e481c90430c32004c2df8287008a4bbc4f38714806305ac143803101fd01162f884bd04c221b2018c0db02d61a2c2e09317006201148cd8f4b1f4a4bac8078a591be1036e0b580eb00e9011606d804500621a2c7a580130b7e1704611890f10c635d407085c1121e1a2c407930081c300c42df801301b601142e0890f10c635d40b5868b1e9616e46118633101e0db43788657218a360c3a140db808a41943458f4b002616fc2e086630cd6176c38a90410bba05540ad8c7d0b0e062c06d92c30a6501160b58286806300c4022816b00e900c60b5803100eb0a1c07f4031845205ac14380e100623c741cb807511ed08a60b5822500f23c7407f41fd860a0764514416b98461fec2f9868b1e96004c2dc85bf0b8205ac18281fd0de2195c32481cf1846094c20541fd8b721a2c7a585f3224e17042df801302d600ec18285fb18460db41c0863307360e84037931d03fa3bd4068877d04e6429a0fed0e51faa097c0668d7482d7) (ReplayFast.packedGroup 6 0x14a40414187830a061a07cc0f908051176070805c8537067c14d421584a208521b5c25106d5116e345879a88a32a1c13244479f7e0db2220c6ad0bd1031e79780c6887719944c7442d89b625f2214c1351811109e1718aa08843255c876441d90da4162072c0e50555100e20f8ecd24590e1e28b838687af20cc50e43d1a02a480a1e7c7d520e605c43e68752841308f4104861506d90f2646a88d709fe23221e3c87313a90f0e481835120aa41d20cdc359033614ec4e7864f1ee10f0609b827b0efd0ece033800a853315840cf8ebb1fbe1c7c1d9882482030a64080821f0436353a1dac3ef0b9d053e7bf814e876321045d6822c875f0fdc51543ad811a3702108cdc504223a0213cc51704f1010e02189f68753393c18743a78b7e20ba1d2c56b0ace15a48ac917e8743003c00a890f0f310e762ee827b255a45cc12488f31f110e6e3ba82e31f8a0e667c4840514561f1c34a85068727139c34585c10cc613ac35b438d8bba1bd21b5c56b0ad244da107ce271b1e35dc1078d9e86cf09440e743658cfa1e243064327917e0fb4466431b8b8a11b2189ce0b142107865eb81e1041e086c6cb42d59cfa0b5410e8f84849b002c1268e1c82ef05dc37c8234820718c408142f9811a023c4a042ef84a218ec31a863d05de26a430242ef821a480431d82ef096e12bc29084330cc21dd2177c313017e09440869201002618ec31a852b05f24804086863d05dd0c4e128810d2402004c31d863d0a92153c33a858305de0be6711877485df1f2409d410d8626043414382f90026303c2a785490c7a10cc41b80671bf10436189828705de284417c8013181e153c2a485970c7a10345a08f7b086604340e98395063635542d885b5055211ba18dc8a3167e2c044cd8687011a475c75485b115d50c4e31e82f90b2e1fdc5818b411d523ea46fc42f98c7618d42728af285df18ec31a82ef05f2136428942f985f20bbc751810d8c6a18f431d84f10d6e0c4c2a6863b0c6a162c41883f502190c4e2ef843285f318ec31a863d017e3a8c2c284f10b1603fc75190d3083a3aa2177c2f90c7618d426c84e5002618f41778f5710850be631e860485df18f4587860485bb019c02f42db80ce44ec02f42cb8aae17743c28450858f1a541da407380e64b042dc835c858b3e6407f42bd81e23872017c02f1a150aee5088a4b11950ace7c084e4842f085c6b18dd504223792148c88b0496223209dc13b141908fe07e914083ef0b2c51440098526002482740f7855a0aac07b82c70521077e940830e83a3259453541c598ea438a0e0c3d721ce43ca0b5c8d911aa14e4465411d8852109408e8bdc82a7117c23389d90849028e8368f150d4616d43ed87eb201501c613281f704c501861b2831c80bf37cc02f8df700c2163c0388df880c337d46e68f991a3e01846b481531bde0f8c855872d0dc2028c7f9415382a6017c6fb8df30a4a4b4c6fc415380be165c6fb406180be08046fb405f80c237346f6821d00be0f0468f405f9be6054c02f8d6882a7054c1dd808902d5028e6e6821f014637da0b5cdcd030235a20a9cf991a3d040e31b836c814708441ca8de080c30f9c1f08d691bde37cc0308df0805b00b4014802f1a19014627c80510c21021e1719317010e028c009810302a617d42ee81b682a70b8c04380310146040c98b813b88a206da066c01302764a4c06687a68277004c2c88d5882071dcc2c8855a8147028c171881f04d9028e1719317103e0992043c08718460b8c23d8f470275021e08180a3002604ec1719317103e054c12d82650d1a15ac1b68613010e191c02e85c505b60764236408782a61a342b5836d262e152c0e081d9010e3bda0a9d04101c2100a081c2e31dd1028e1719317141a04ec40f82e302d603840e280a30f920b4c15440a3802606a498b93090806054c0518167020613320e2c251103e05ac17193170ce21e04514416b82760b8c40f8c2302d611ec7a3418d8c6618e41b6416b802606a498b93090c8e41048ba816b05be0b74832816726d2028a0b5c013023644820a9c00d002a4da437a413b85c64c5c3ba40e3849e192a066c5471815026e0f982648087231417589e4807b00f41ff8042807b00f404d82510d0203a427489ff1aea439204dc06f1e6600f6074806f007a4af41f8866b0cba0944332815d0c060b8c27489ff1b7a4842021c03d01d213a4128868113fe35d4202804304a2199432e815d22da124c27489ff01be03b4611865d0cd609447849229239e3b7c472885080870944332865d02ba4af4037855d09fa010c04d894106ce3d5c1718fdf1359026e12884e913fe1a049a2404384a213a44ff868101d235d412891b714ed00f612882491cbd008e94185a9224d008634980230042167412a8233031a167401e823304a20194515858d0dba182c06682e30042095401180430133275450f834b1405010e50f8377140500862ce8043004209441cb87f5007a1a4c790840501fe3d7405780351456026428b85f30dba1ffc941922b224e11a46db40998d2617fc92f85d7245d010e0108251020d0086128839701621fd4011869307fa308c7848f411e42419c0218589225e4bac01040438046094405890670fea3c843498f4118460ff42e8859d004300f49418251215a0e5c3fa8a2b0086093c18080208087483c00540238466)) (q (ReplayFast.packedGroup 6 0x3e6407f824709b602543fe8145013610220a2c9c11f3203fc12384db0a2213b404a87fd0bee059c36c8ef92192170415981b5028a3f120dac9c11be1059e4e08f9901fe091c26d80950bee1ff40b381b50322170416e41b593823e6407f824709b614442768095056634f42068f090535059e26d851109da17dc7e284270b820acc0a2c05b15be3c2420640e78f8a216a056c20d0162040203bc2d3054d00d682083de80230ed469e400d806a1674129803500220c7c7fa800d238d00d600880ad00221364323825f095e0c7c56682ab1e26167403b8249047208b401a883f093a059a03bcff523060152008c4d90f4e456c12f84b1095e09f403b80111fea00542ce820b00a901de258825f09b213bc024864700ee0a3c40b80171746039c116407789b21e9c479824b04a5004626c82490962097c8ad87a704fa191c18f8011093a06d2008cf1309b208e411684b104be456c3d3827d09de012418f801100ee064c8ad81450c2e077a13ec4ef063e091c5468ff51f2620f400b804d06fe41a2056c24705fa3e4a008c4d90022006c00b8ff517460924056822c84bf13bc30c84d9095e1e948d6851484a714540fec24904a50426084830681ef0aac07b827d00ee0a12072c2fd01c907b6009878f021d05fe34a85db023a0d0c1b6416981721ee2070c169020502fe2ab80e1016101460f68dc302fe07b4611859700a21fdc21180bf061e0c2c0d980672672385c12f8b410cfd02fe2cb80510812437405f8357101215542ee8525161507b62cb81ec83df26bc5088a0310f6287c8d58a1282ff165c028840c81670c0c059416786fe06d207dc09d00cd0146128817f00a102be1b589c3128627243f2405180de1e04128825b01860d7c5148051015e07bc87e81670362064c2ab87f70b1618d431e81df19661e4407d87f90bb648ba0f7c0af04a21e04037835f1452096c0fe84f70f9247e20b3c2510f0201bc1af8a2921fa02bc128878100de0d7c514825b018603b40c98557080a4b5c2c582cd25f902be128878100de0d7c514825b02ce0c340ec81d7015e1b4c07492c71afe14544de938714fd02be0378167061a01447cc80af231d059e128835f03de1e040378a2902ce0bfc0288251235e078c3fc8e1a83df154c36e416784a21e04037825b06be07f44ff8a29060a0b34404830e826b257430c895a80a306a4128878100de0d7c514825b0186004c2ab91af03de038461190fd032604d409c8b9b01d2101425d84f30cd2050402882cd0b16059c8828c5d07510d7e1af806f1e6610121afc8570cd601bc12885570f0a19c4923830e867f1bc48ad4253835646fc64941ab835627fc2778601088609920d5c68b002606ac12f82530a4e172429285db0cd21022129c0130356097c3028631074d06ae2a4854f0dd106460c88db4832b00c418f8f7483231674018868b0b2e17fc01887a68137026c9b040fb830a05e41b780fb0555057e29c835f2259041e1fe913680e7164403940c9881a041c064414f86d602cc2ce825100ca0ff412a84a502be355c0a7415f804230d20a7c87b119225345098a11032a023405d814e81670dac010836b04aa057c93a885903561a4c12783a1016643940d78190816702cc10190e50323165c6ba415f86d632bc7bd830104a20194611824f04aa06ac349838f04c20cfc129815f057627ec0c889ea82bf1a4c0d58f7b0602094c23c839b184609540af839e84a7094c2e9439b873601ec1d0439f80423f8c95a8c5b1a59057e23c8c23121e057c1cd8d2d0b4e36c21cdc3fd07b1098613089d6871f1a4c1c7890f0167204c8bc80b31d3d0cfe50089bf067e26aa1c7c0211f9d02a61808f7a814302a4050868886d7286c22488d4846b1bdc25a8234864f175c26384b109724a4c1c088571af50a6e50f89f9129a20145014289801a00540eb86f484a70a241b5885c837b14bc58941a79f4e03fa095cd731bd902f61298251156e09241c781a711aa282c4e6819f064e0ffc0d884f5146227c405e83ed0e8e1c840de812b13c612543e38c5f07ae0e7c3f687d905350c9e12881a711aa113c51a41a784920e3c29a81a7064e4c0c29a838f0736069a193c5350492094455b83268737094455b83ff08a60f5c3e3869507463214283863118bd0c9e1c78253034e067c7cc8fd9064e0ffc4e484f507361fca193c1a7089e067c4e585611fa21fcc51b8fa108e617748e092ad13f9069e45f88c70ac247243bb87570e8a0c9c1ff88d3034e3dca239d1c916f215848e487790e42113c4b58ebb209a0ffc4f64461841e26d222cc60513c1105e3078416881f3e3404e906a85871904086864283a323642248a1e82b3240c889845881eb0f7c30c86090ace1e92057c0f507fe094405787bf04a214548c940f583621a3c69780eb0866028c23040af92c212fc22981d0813b03a40af8473015e4c3c04e8255061e0c341618b58813b027407a40af88e60274009815f02b200d4057840d195e127c187830d0cb62d9c557840e88e700840af908f08190276050809d02be11cc51f8b3c88e702748478021081900fe01f85b68587004c0ac906d023e01dc161421392fe08b2108ca910422084c10f8d9488e316d4155446d86920d1c4a043a78d160e9a235c62117c900a601486aa840f060c103443b8bb2181a214c6590875100e0c184288107) (ReplayFast.packedGroup 6 0x22e0088061003201bc1ff80eb145613d41cc87748023022c07580e9003201840089139012a02f41df8ce4812b006407580e900c200448f1408b80c200b403783ff04a2232c502836b14420a644e34061942201bc0308019011606c41288a331f8a1f0c44a88ce8117018429a806f005a0064128808b010238c2045c01901d200fc03082ef04a2106c030825118be27fc00c860523d501868f58061003201bc7e28081919e177401b909080c31a5400c802d01d206c41ff80eb04a2034c47f8da119ca045c8f28f0f08ca135c21d87bd016a2f6c40e81e501d9007e1f687351f21006601681b100de0ffc0308081003200f41db801f060a443c8368ed1064a276200fc1b100c21f0c1288019092602042ed83ff023a00f41db81531f522704238401980c206c43e180810116176c34a802d01d201bc1ff80eb04a2123c51587ab00320ed404a86a3083e007c9758fa9244e48a422d818721da07c204aca2b0bb6014478a8bab25b20c14278818323ce0a9487684830c4604aa045c061010206c43e1869500a203a403780b7091e022c78a9283060a0ed404a408b80a2022c0518305012b0a9404a40b780c202042ed81b10f86014407483ff04a200f424983b7023a28440a991e51f5235b204bc0f1222902566b68a10810310c450a406180de0c3c186802d00c20a7c9c7406180de00b4187830d03160a849c7402d81d6092407f806f005a0c3c18683ff00c20a849ca406180de00b4187830d07fe4e5c0c5402d805a01840d880eb01d201bc1ff80950f86014404b807d010218cc36e409781d601840d880c3012a1a541b083430dba05fa040c05105c601f401b86dd0c1647941288097010235f44b78b25125e2bea04bcc35109e36fa040c21b043e3afa03ecedf1b82087c728402d81d6092407f824922a6018407581b104a2092403780c3016e28a43c0808107fe1a540bf8361005a4834283920d04a23b7c5158c9310a100b634a81b101860184040817f06c20ffc07480eb04a2092403780b714523c3c3c080d3108a06f40168f651c2e39446e08edf03260dbc03e829305fe072c09086df0ff21ad40a38c23012e4814428417f80c2030c1ff817f091d02de07581b101d20254028824904a226c41ff8061031e02dc42291e5036b48144d740b781d609241ff850b016d063e02887c30a2a26f462b408181d60924040805101fd02061ff806101d601bc0c781b104a209240618a29006e02540c481b50d2a1f0c36e926d010206f40c989e3083e047c18282a508fa38520dac30d226229e20c7c0eb04920ffc2858037016f28ac4d74081806e09444dd81b1012a127c51582e30c66298c53888df14f629bc0cf87ce80c306c407580e9045e09241ff825101a619ac32e8665007a09042b9823d01021e1403080b70dfe125400b849f1222474a030d02917c61aa418e8061066102de03782490cca15cc2b78081031e08bc05b8c2304d60e9c18782da831f03ac12482510cd602043c2803d08fa33d44d7418b80de03ac028818a810303ac11e803d049201bc1ff8095256e44bc028830d01020a7c9a2900b14f1062e040830e82eb14e41e84167a4fa0e4439d415f813a3dea0aec19f07a10546128836a80d701ac0af86ee828b23641a588c08257059c00540ed9b120f9c73140af81da1274206401180220eec6884011807e004413a803e80230044753403f807e3a9447f8597015e13647a287fd088502be752803f11fe165c20483ef07d20e547cc8da31d423aac7388e371a7e071c567403f9d4a23fc3c0820f025600fc0578249135d02be47f8ea5025600fc03780af07fe26ca057c8ff080a3a9463c812b007e01bc3c082510a6a1d3c60e80af06d6280c8a58ffa8257094429283ef04ee19ec202868f0aa100fe7cc8d3c807700ec01b8058807700dc095830106063e64033890f18fa027401d803f2492167403784092442124c0a282470426082c9388fa91aba3b045cc83c6828b167402881cf019e15d49b083b7210210a47288edf1d8208747608b99134d04ae7bd859d2552103208dc11b12da22b417589688237046c45982e5115d046e17882e712f1045e5278d76813f05d437d8236806f4af42ce803680f31bc41c04073817208c452382350e2d00de2fb803713823d440bd8f7b09b6144472e87fa806f027c009807904c603ac01b85f709b62e4c288815d244201cc276812b0c2e045c7e28aab242604660a8853906d5045e2fb815d006e01e41318013013e136c5c98511244204ac276807301d617c44e081170232118c22f842501d2046a08cd1890ffe4a0c08c85ad097504ae27680eb0be217dc4e082b3085a17048c48023036e34f43ff4117938234f204fc5f702ba136c28884ed0be22e4c79c807904c603ac01b809f1382008c08b8215044a0c8c8f8811b240a484c69e411b9f8a36840e1411780f2098c04f80e900e608b204fc9c1031d00de4e085f122be01e42fb84db1f322e4c3fe851102ba488424980ff265e0b7c276818302f6046c08b81450b8209ec1518f510c4a098c04f90ed006e0e343c689c100e619ec8f2812b02cf35b46bc41459382136c3fe8511265e17dc0ae86d90c324a9a095c12b1a5a232a03cc5f11382136c0a280791f321ff407f8095265e0b7c123818b048a11440fa81f30dea419401b407980f2090468c41459382)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc01e86450c3203a44768d790765015600e806f00aa28340028287003a0b7202ac02d002200dc986402d805a00f40089245065900b6002803d003a0a1c0ca85c6800b19cc008800525ca19cc00288cb088a19cc0348005119609440088b531d761c5c385801d158a29f41a380550d1600b401e808714be03a406f8aef00fa18fc30b8b510676079c108407d88f62d4421a9071169a2b5c08f807c810f19cc0348005119609440088b531d761c7c363801d158a29f41a380550d1600b401e894f0c5a1e8c5a84005805a015401e86470122021c0168df9005a0154037801d060a0c3c34585dd000a385a048c087011700f40748d6c810f00b402a803d003a019c28180871b7a015401e801119a64d148724087807a00b402a801d00ce037c5cf8503035201bc1288c6311fe23b43b58f8b03ee0c12016c069010e1e0c02a802d00620074033806900de0044045408780de004402a802d006200740338069010e022e045800a810f0154016803100d2021c2368f68810f0244037801100aa00b4018801d00d200f44a280310026019c3458f69069a257409a80870c8a4d1c88e881d04e61f048ae8d6c812301bc00e8011119602442228bb681230154016803100d201bc00e80110f060ecc045c46d12e5021e46d87b3115901a6034806f00222c141c58afe80d31114465806f088a237402a803d003a004404380670352037c9a280692389021e222806f11ba094448a853d00aa00f40748d6f1ada02444598e1919a6085a03ecb9f001501a6018868b14be01141b78b9f121e31f43d384470412409202ac01110ce09b402a801121c901861da8a2a80ab094400880551512016e037801d002209444ee8a0911a628e40ae836a80ab016c128806f0a7e00f402a80e91b8a394c10d8ec480ab01bc02d8011100201540088b5f035201bc00e80df0326047c182405584a201bc29f803d003a256c0748daf012201544c9405b85c61e0a01ec05b007a014400e801104a239d4581405b807a03a4028802d00de1e0400e801104a2016c165914f086e118202dc0510a92153c027c0130dd100f6028802d007a1a2c12884d9006e3ae49108674807b0944925401d807a00742e0802c803b013c028803d003a0044128805b0a86145202dc04f00a200f43d38c5d0059013e07580ff005a00f41938393009d014e2a791ba809f4a7c01ec01d00a601bc0278151007a09244ac8011230a250c2b08e4d129d014e030806f141e007402d8adf00a5016e02d806f00c2283c027803d0f060b8c1ce8aaa80c3013c260806f140601bc027844f118d016e844804e80a73da4027c06f002228240088a39002200744a9835102a246141288a5107a100f6128804f007a004459d8938809f00f400e806f0022258c8c28251151228241e88a38807b01bc4938053003a0044128918500aa066c1ac9073009e1d4c3d98ae10de600f458390850446042c588405592960d3c7b44053937e00744a090730eb61c84481806f1359013e1a290730ea61b0c7b382190e2100f6128853e803b094400e806f007a11f4037803d003a0044128836b00aa014c07486710186013c028801d0352004412c868b0b821df403e90e480ab2a2c29e92e4807b00f406f804f00a206a402a864708f6016c41a8edf198610a408f8c9f00c1016e02780511c42015601e80e9009e014415285bd21da08fc70a403d807a06a4027840f002203a47e7829f21e900f60298055009e0b8c00e8011038226cc3fd804f01d60074074805126ba031417181a9002200f490e83ef1a5a484201ec23900b6075c0ed803c80b7406c02883790f2e2aa40b28193076a3c4c67a4055809e0b8c00e801104a20dac0e080551412482c517405584a20dac00887830115014e00e8366809f0074136403da63e0c3200ec01d0022025401e80a7035200748768139233601441d88d6c80872aac19c8042807b007403780111c4a021c908401d81d6004400e803d2326418201ec03d04a2014a01ec251244203ac01b801d01be06a412480112436064c830805b01f23b0200ec013014e037c0d4801104a2007401b8515007a3e3402781f910761fea027c213237e3f8201ec251003a488418f8037007a029c124820d028e0a4c00880d3009e4d0402a90e904163d9403484bb01f212ca02ac251003a014e18f9221014e4d04116404f84a2488407580a7203601bc0d4824908420ac420189ff00a9007605e829f05c603ac0768227222e004c053901b01be01bc0d48249028e0a4c00880d3003a1f6c186857d00a620ec03489b312de199c61a401d854a03ac1139117014e406c06f81a9003a09241068147052600440698117106a1ffc4b78a2b186a013c049806903d5045e93f81431db902f605b80ed050e03ac00980a72036037c03781a90492004497a8053107607e405e4053899a050402940ed814e084c14380a700de0044109802d1f123f8405ec9fd20c2113c87d40b780221fea05ac1bf11d902561438e248117283c4638a09140e26b40d0855f139d0186037830c805b004459e40238bb6008a00cd21106d614e45288783141d0046008802d06cd004600c806f0022018490991fd119e0064037921304a20252030c01100de02d40db82510116124c07583ff003214540b3806103621f0c1c9889502322aaa05ac2510116006404ac0810a29) (ReplayFast.packedGroup 6 0x165c3d3923525be093c12a8fcb15b21a342a08035055612a4003825106fe0bf40728d751f9247d403a404184aa093c2cb92df00263f2c30986150b7601541858041086501d6083885480ab0944833403584aa093c2cb92df000e1a34128858d00aa019c41490b1121e308c3d38e9f0bfe00d202ac255049e165c96f800725423f2c56c8d7522a500d612a824f0b2e03fc1858d7500822152003c59d04a2001c02a8ec70b1a01541128075000e127412a859707fa008401a825118823c84346824b219a11dc6738089012240ac49a80a70dfe452451582a11f7625341eb8a03206e27e2053c6190c6603dc084409d8266077431991fa81230c3c49a4075806a09446208035000e120403a805504a21a342cb8255044a00842028f210026185c3d180c90b8a24d4725830c80eb1a3401082511e4201d40488617019224d418585e7122e28aa048c05504aa008403a8091013a471417983d6813b11344f0409180aa094412a80210496022404889e1238a1e0c34182288123094404480350042015412a91c50f06254c3c1889706920dd438f86c71e76053409788a680eb015400f802104aa0bb44d94055a6b600d60108794800f001c01a840700e900d61288c41000e3c8449a40078b2e191c128859d006a02c46dc824b04aa0154150809107fa02740038ed114550276128803501620954010830c8123008459e405584a200d4058825500420c3a01ac5970c8e09448ed803504aa0274989845d1846008453486170d1a145c820830d05c24b8c9214035813a4c4c2cb864704a211746118021208200d451d824f04a21fd41858e9705c100d62cb864714d2186401a8c6904a21174010801304b6012e187830d1efa09aa00fc04b07fa001c7bd8301003e03b4596401f800e012c7bd830123ba2324002887b000e012c7bd8301049e0ff41578055033a0f5c4e28091003e0014069808f117502460ce80d9003f1ae437b8741003d001e0038a0280cb001443d894d14320f3c4d7404b8096001403282e320cd012e12a804a80cb001c501809100ca21645ac8f150d36093c2c680410fb629342da409180ca0c0442c4065809609540258b3d0602008434d800500ca4b44107824f0b1a207456c83230fc101960258b3d06020014032802111f23442025c007121a111457f400781ae28641b980050176001c02582e307fa030c053810b01221aec38e837512f6097417f83d6812302444a640a781860ff41b980050176001c02582e3014e177417f894d01be0dd438f86bd01aa024415d40d581aa03a206fc59701ea11ba053c0bb129a012c17183fd0186037c00282bb014e2c6206fc04b06e60c3c06180050176001c17180df01ce0cdc575844b120d037e34c8597224a40ec0bc80a30865030e1fe8373000a02ec003804b05c6165c43788991136030c06f88a30d0625ec38f8745078a227c0b6902f0521037e43482e30bba0bfc447834906ea1c7c363858d0c12274444940c3913221a44378699114a240c38f80c30d8e227c06f85dd05fe223c4e888930b1a3ce206fc8690896228a05dc0d71432012c17183730b2e001434c83fd184606b4075810b01e60f5c3418a1f01764234523903d01124b443a7822d0b1a092c06f87b716d605849798dbc817703ac1fe80bb142503ce02582e301d60bfc079410b800a0aec07ccb19234e2c92079cc2301e619f450f40f387fa03cc00283c70f522af2079cc23143e0d2c0d1837d0e361c0414e841706ee099c30590f713f103ae002887a8097035c1b982af000a012c2f58a3314320ff407988691136067c4bd80f901d6223207cc7170dee00147c881cd087e3f6c44e40f3800a1a0c1fe83730bd628cc079908d05761a0c1b985eb146642340028a47011e4b440d1897b0e2e1bdc38f87450496232450989c5003f10fc00f40f387fa02ec076c44b123903ae125906681d33b9458c40918122284a025c3d70096177406fc5e70865035e24b8b3d0bba1e0c171804a81a7015406b40c5800a1032061c1990e0605641a883e5202501b60028408808f082c00d8eff203100ce6ee82211ac900ae005803300562a6c761403384023b0c0238e4109ae36b475886d70e5e014474d859700663a1c14b80c30c7a137403690991cf5030e1548d5508b101b62cb863d09ba431c75b83e321a211548598ebc808f0e540f040339d9630ac019802b9b5a390476482d5005606048c980471a9900ae65286db0ed21b7c35a86d70e5e13540158eb701e201b428d8b95219e0f2c3588545079a065c097855f02961b1477e40c1901a417205eca0d036e3e2440e4095a6c6025205bc22d04b5029e2628b22812b21e47b48880812712ac4544091811a414a045c68f0585021e3cf90410d1e0c6c323407d86d205da037c0b902de07a437e82b50ef501a600986310c6e1394138405b921e03ca02ac0b901762a5a016c00b0372017a00ec01b001e02ac0fa82648023098c002c005049201bc00e802d016e4bd47ed81b7002100b61718010803338ac24c4011800a0924016806f002209441b580192422016c3c188c713861f4c507403d85c61814506402d800a007402a85c7000a092402a802d0be61a2c002803d00d201f4322861921d2214a03ec295031901a60168031003a019c02a80c100de0044034808b001612049388d7880d300b4018801d0d16)) (q (ReplayFast.packedGroup 6 0x4bac2da801b002e03f42088a850cee0fdc8bd8187031a3e04310806d0a1648a4953824b1f9a0a0a040c3b507ea0fdc0c6877d1c2e23c46de407586d20adc15c809e80d3089c9b0404f8b2e01440bb4035813a00d4024859700a2013c4ed9090809f332401acf990092014401a8e450e262752024c03f007b00f404e403f8b2e0114024854909ba0144034804f013a165c03680350c7a18dc24f817b05b202041748ea3142201d401f40818c6218dc26e83f50b461102024c5cb006e027402892e90d2a09e201ac09d006a012414691970b6600f402885af21220ba42cb805101160d72024c049002e00d40f184b724923cdc04e931900a20204163812481031814219404980a23e640a980fe806b02740288081119e00d40d9812b044e4dec1e94035813a014404088cf007a00d426e876e807b01447bd4035806a014404e8f990102233c2cb803d209e06044ef8d40806b027401a82d10b2e459c62f835d01aa012452a40d58b2e0274028916718be0204467803505a20b4c3c98f5500920904261836d093601440724035806a4a8c0288152806b00d404e808100a21a3c06a849f021a3dec09d40d580a205ec16f85e10bca03d41624035813a014404088cf0b2e13742d59079252e1a3c036849f006a03540be85e502da03d491d80fe810301440408cc881e3076400840e59caa278475785ef1dc501d62cb822b00e903760a481710ea902762cb80c4810f0824101407b8d16191203cc245002101761b480b902e500be2418f4f08fd002e1e2868f0c8a1854005903b1e92308c657846f1dde00ba005cc23001600bc06e88ec805f40ec611802f0765002e81d8c2300ba00bc005405da076308c6788caf08dd00be4a78abb067a2b9a009c4770d1e0174009807b024d004e01780070026017431985bf0b721b74030c0d500d901766118cbd1dce11dc347915b0b36385a009cc23197a3b9c23b80130e76105470b40139ef618cc6118db901ae1a3c003843b2666017403685b90b7e004c03c841d26be28aa02ecc2306b6001c1d9806d08de004c235404b9e92208c82e85f30bba3dec81882dc80731704017c433031e009e6dc80270b7a32f4028818b078a10643478a9d01ae17042e282a51382189c01c8633013a021c1eb804b234600bc06a853300c247a2017c51906b600bc1068f611ba2348c4db805d01e1027604e88610dc5021e02880270b7a32f40c583c508320a940288e1480bb0f841378e6880971a3c25b84f1026500e601385bd00a2062c347835b153a001c0438645096e32bc15085c100960042013c0270072058465e85ab051a0d6c1128c1d25d63c5201cc6190656414454e4027800e047c0088691023e064402e8cbd201e037410689c1000e189c028837f1b724b843ed8b5d061616fc2dc8163002645c401392eb15620212013c5eb2506348c6e88e1501ca146401389b7057a00e46ed41638b7e2704403818d0ae2127c042411f823e0c141238190823f064402e8cbd201e091c08f830925b234140b1405d80a200c402e8195048e0c220cac0310616014402e87da83230d6c0c7cc230317001c0624095803e0c2a009c013067d00d600980348097004c0254005800a025202dc00500b50076002801c810f004c0434079802601e20c4c0132529061e0028ed2830300141e3409b800a026a0bfc005259905e600281ee81c3004c0704177800a06aa0b7c005032105b6009838682cf004c1354165800a069a038c00500e1000e002800282c7004c1394161800a117202ec00500b905760098ae282b300144d24153800a110a0a8c00507f1053600981628297004c1904143802644120a0c00503a904fe00982688273004c3764135802616ea099c01303a504ae0029330823b0014441411980264d4a08bc00510e9042e0028eac821300149b14107800a2212082c0050575040e00290da81ef001480040f580261e7a079c00525a103b6002839681d3004c38a40e780261422072c01307090366002917c81af001462040d5802615b2069c0130991034600280d08193001443840c3800a21f2060c00510d502fe00288788177001444440b1800a21da056c0051131029e0028880812300144324089800a221a042c00508150156002887e801b1ff401b800c806b137483c856d020500ae6958085005604041ca8ac68057352c0428055005600d436f872b1a26464c5fc81811a8e35243868d4e810b08046a78089041a015469580851a8e02446a54085810a00aa048c0052696002a044c0910402353c00280b1081a308c04488508123001c1008d4f1346022602a9192810b0f841dc91ca80eb001405f4055806e3542022c00504c90106116808523e100d62688ff31d62344a019c0130c2a16fc1c487bb0ae21012016c18d13a623b2014c255005203fc12880291e363e941c18179049e00d401b8255262e001c2cb80330b72170494e8105051a00b496e8d75134d00ce845802984aa00d400385970b3a093c020837f008a0a9466e8d75035e1f8c32582d504a215e403a800b006600a402a40758526165c12885791afa1d3462283bd00ab3e6405640458b2e001c6ba80450d1a03047e682050eb204fa022c565008a090c0c4813e8083454c020803504a200c42f985b90b7e197c03380db25a206346924041806a17048a940358b3a00d402082ad0082) (ReplayFast.packedGroup 6 0x18f40c685a11f56002c0108161184602141ea803f054e00e4004403fa57e056c03040218c7218cc3da800702ce00a41ea82950a2e18f40c685a11f56008411680d701ee00e403b81e28053000c03640218c7a18e431987b5052a145c003818d0b423eac1ad8d750016454a003c003000e031200fc003008900261169146800f002c82e8295031a18e431987b5093a012416b9110800708cc004859d05c6165c9b7830300420ff4014824b25fe00fc00189c51426280c50f85630cfa01ca001c5970b3a3e6400f8007000600b201fc5971f32007c2ce8007000600b407540298b2e16747cc801f000e000c016800904664dbc181802107fa00340bc40218b2e1674004823326de0c0c7cc801f05c6001c001802d1365007e01092e50042007c46590bb001208cc1818a05004204142ce82e30b2e092c97f8595164a02b40b48a948043041446580090b3a08cc171859707fa0a2c1818a0525fe112407c80ac803f04140018597080e0402004c01f1196002412a80030b2e3e640828101089229ba00fc2330012167400185970af2007c7cc802102020b541df814f012900860048f9904aa001c00185970369007e0048255000e000c2cb8f99036a16740048f9904aa08cc01480030b2e15e408082d5077e025450f80b300c90026119859d060a3e6400380030b2e007c01684491195001e11980090042176c00383fd0ff50086004802104961a4c00385690006165c020836c8043002401f8303000e16741f783fd05c63e640108a2b23d900fe00383fd00424394003856900121a4c0018597049600fc020881c807f09541824009800e0fbc004825507fa025a004c00707fa0084545400780063c3c2cb822d007e016c00380090042096c181915280b73e640038f0f0ad6016c1ed84b70a5a01ec5228a2a80b715ac7cc8f0f001e006c055859d0a1628aa01fc021135d001e7cc8006801300241194007800e03fa004cf0f007e002402d856b0f1614b404f865b24b60c3a02dc0091e1e000c2cb80b68013008412a837f049e269c2c680290d36020c33192e10116020402d81851ebe019c004405b8052020c33192e10116020434d8f0f0042000c197893300fe028c06c80d100b61e4c7f189a681474b8434d800303260b3c185866d015e028c02dc05b0d2d028e3c980a2815f161c051c009134d022e1ed8de900ff005400d807f1d06064a041c69b0042000c3db852906da0f6c8f2800f00fe018c426837101e6349201fc3a501161a6c1bf824f0c5204642948083007d022e00383a51e1e008412d8f99061e0c142f586930bba031c40e8f310a52274c8f284690c36039c19a8f15075638fa003cf0f000d008600185971aea0834325824f01163c3c1068f8b175a188c1fe8c37013e08cc04b85db136600845114097a31e0c32045cf99041a10f2010c59d041a3e64001859708023c3c61b83fd01c600840478d14804302fc3c180a6800f4c84001cf990b3a008404b802101161a6c003840504aa32bc1ad80ed157e11e42c6859b1c2e40740018a2b23d5022e0108935061a007c51580072326022c04bc3fd1679022e187830d080a022c34c829f04f6261c0d69285261e028c524408ba0164032040c6dd18a901ee285917b0489018634f8142809f287c4a68c1f14050126636882d007f49ec0c94033a57a28aa018c00b0c0900b60458096803b002c3458e17245e2ecc413813d21fe0312006c00b005a00340668177199600ec02281fd0021003600580510c8e324c30a8613005a32ec8ad87a70d161e8c181816f241a04d40a08045001a007401888fd00da00cc96480af020a02041fd403380a200b41818f990016324c3238cbb02de184c30a81350282456c9068045001a0074018822500564b2468b8d7880634d84036402d8016013c64986150c2618640b78067237e483409a803b008a0c14006923701a9002e01b802d00c217040248e3d005a01842e08049195e002c2dc85bf017617cc09f87fb26a2449a016c5c1006200b430c8257076500b62e0803f00c201ea005c00b006201842cb9041000e00a42e080bd00c2165c34586450c32002c2dc85bf01b607b400380291f3200c48c98a2b1af200cc05a400b8b7216fc06d81ed000e00a42cb8f9900c21704018868b07fa40ec820800b005a35e48c940bd81be3bbc80140bb8b8200d403085b90b7e4104891406180c2170401883b280fb0bc43c140618b7216fc03e80db00c101f631986dd00fa3dec345910706d901f6319868b06da176c05d85bf0b822074092807d0dba00c416e811b153e02f41a6911d11b502f621a88ee817701f4319868b06da176c2e0803112e202ec217898481771704319868b06da176c05d810f0dba11dc90a80bd1be102ee2e0803100cd01f62df86330d160db42ed85c1006201f42368333069204944c08435023d01f6319868b06da176c36e881d0b7e1704018807d024a263416e811b067a10d4482407d8b7e18cc345836d01d2176c36e881d0b721704018895d0476079c29881ff24de01f41a9811b05b901f64a08a4106c602ec0ac8a5714ca299c05c8115025e06ec03e874b08ad049640e836d0a3a07ec074411f86660d24458411982f6081a086c051021903f62cb8c5e81eb18c481f40e584fe0462001c003074503560988e1a813f167c15f408b877e345a00bc5db0d46))) (q (q (ReplayFast.packedGroup 6 0x3da400f8001021600144ac85390031001604680dc800300740058013033e00840a38003004a0bdc7b4800d00c20014000801b04c20b8c17583d7004e005c2ee828901420274014823903ea4cd40a1919a8053177414480a10459009e03083c1237227d430585390931001600580130006067c0108025001a098400e80050192045c1e08010804b01847b9875b0e4247340094021801a09840058013033e00740018061007e289c51c80a71372307c00883d112a627f409b83c103e60ca482689ef04ce1fcc1f581110ca60b02006c00b0026067c00180610526003401f8a3913ba0f42006c07d0025000e001800c801f003c4d7400ba54a002c01282470041009600580030026009c87d814511b2018404888cb183e0092013c09103462364030804907a10096454802380120042010c023004200360068b3c8043018401188d30042006c2b088d91c9a232a011c8cb0122001c001801b00c2012446c83d70ac215fc36a86790ee222a43b0837b24822342010c1a50342024200dc0110036272c00383d7089622fa00dc445117d005e009904d00863da200ac35106c9004e46384491405003e00785eb26dd003e1eb801d000e4a92005c8cb00c202449a18013002e005400d8021001622cc489802300062462005d343002a006c01080170122004c005893b116e003c011c67906b21f143bb87871fc9002e9a180150036008400b801306b6024417c8003000e4a8c45c90210015008647388dd000e23a200ac0170029006e1b9801e802f4d0c29c853d11ce000c4754015a686234c00192a30bd6024400982f906b637146e484830b9600dc6e385ef1b4a0a846d792710681004e00f8013002a000c46c4015a686234a009d34311a622f431392a3002617ac29e8091011e016c95e8dc702be0932009c3d72686007c00388d2801f003449e400b927e000c49d4009835a04dc3bf907d078207cc140866500122044122804d2222057407e822c8013032c0ae870e80033dcc3a886f70eae1d6c2b08a5b1fae1a1466087af1eee1dec012806b062a0c5c02e800100de048c2f682fb0e0e260a003cf7b01520c0c7cc803b00a206cc34e8003000e03ec65780090016120c1d98a9d183a267451586a31a462b240c0400b8bb600ec24781b30d3a000c1bd8023002e1acc0208e14801303ec7cc805103661a74001800906f6055c0a88e171c2a4a9c3848a2b009500260148f9903661a7400184830766035c65e8a9d024230744ce83af1456064c2338916800f32bc00480a906063e64003803b00a206cc63e890f00ce0dec0aa800b091e161c9618dbc80170dec00192b521660f74016804b156900260148303000e014434e800300b24ad42f98d6d07e231b41b68463005d001e08288cb1f320c0c054800300560b8c51680c313d6275c0ce811106aa04a44d882470d821d244e340039846000c00980270d1e003c32086130c2a006c3d3800d22ce005477f8a9b000e49cc0108009010e4bf40144007801e001c001868f08ee004c005800d1029009e0018069000d006e0098003001e11dc3478c230f4e3bfc407401580264552003c68f001e000c0099167184605940068f7b0ff22a6c95e8053002a00a40038633029a08b4022801102723c2a00ac00f00061a3c23b80130016308c77f8a9b22aa1e9c7608d79101e36f2009c003001e11dc24e8c2300a2043431e803d006a003454d91fd0eea040c04980150759002e7d490b30c261902001c00300164dba001c003001e11dc00940158b6a3c7c2bb8ff10825004e2388e168007000c00692bc8007003c01a8015002600a424e868f000600342198d6d000e0ed414a83f30f4e3d32001c00f00520a2c0058189091e044c00140158062017c00a8f7b05e9005602f80311ef60e2c461400f802a1a3c007806d078a41044118967001a005481d800f00c600e46118647004e253c46583b3008e10fc038400f802a191c347864500da40ec1e2800f003601da01cc06d002a191c031868f0c8a40ec1e2800f00ee00e400dc0f500361fbc709406d80c600543238069854a459a031cf7b001e004200ac00f007a0042007c077001e0f145a085490a9e00a42ba806906320382007cc2300f601dc0148575019e01a400692bd0a9e152403c8f7b0d1e0b2478583dd001e005400d806302961fbc331863101a601b403980751322017a03dc0790d1e308c32386450c2a01ec2e2816700fe020465e80ef054e3f240ec80e4810301fc116807680ff40ec03c8f7b00ee00346118bad044a23b46bc91fd1d3101ee00680791ef6308c50682dc80f301443238077001a091c03c822d00720c3a03cc077048e1a3c02886472082003411c830f0542127c21c830c80ef32bc00f4075947a0bb2039c17b085610ca038c44b169d011e4f0833d15e100869398f7b048e00840238247061901be2b080b906d201d4037401d841a007a001c003003901b600180f080cb000c04d406180060daa02dc0030791012e00183128093000c0b54045800601c2020c00308f900fe0018a508067000c08e4007800618f414a8007007e11dc5d692c3048a05fc020803f08ee18e47b083ef1846002c6dc80390066012a020c03f1ef6000c14a8007007e11dc9618bad00f100fe0058b3c8023000c0084021845a002600181ce800f000c31c86330f6a001c0b382950a2e) (ReplayFast.packedGroup 3 0x1844ac8a2d155602342ea8057143d002600e80c9000602240058013033e018400880091fce1c643b08015016246d4061401581124254019901300a90026001801300020054008801d019202241a5800902110056008800b0026000c04480c1033e007406483c3002a04b400b400d801a041a004c00904c1005e02a909501610036006801f07ae0184005801308a6000c50f8001232a1c743b6819f0d0e012c851801b07a248640048098801b018400583d708a6000c0278a10800b09ec0e48183065100060098003001a0984010800125ca4844909800524463da2002d13314450006010800b0026067c03086870006)) (q (ReplayFast.packedGroup 2 0x28b2008c01d0026002c0cf8005001a26c44a780611fce1c7c36380110c5a2124512909513f500360ba8060800b0044006800b0026067c001806106222b7c0e281f3000a00541a8894f128e14e417581110fe647343e786530e36254438280a500c90056006800306222b7c0e2801103e6001400480130016) (q (ReplayFast.packedGroup 1 0x600980090696098419c8001000a000c008800f004627e2008c4490015002600181d0800b00240058013033e000c03080051fce1c7c00889590f8a) (ReplayFast.packedGroup 0 0x24a94003936e8003002c009819f0012000400684491421)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28343 : (runProg 6 (evenMask 217) (s28343,get4 s28343 0) p28343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h34 h42 h44 h76 h82 h84 h88 h94 h98 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u41 := (R u44 (R u42 (R u34 Z2138 34) 42) 44)
  have u46 := (R u44 (R u42 (R u34 Z2147 34) 42) 44)
  have u58 := (R u44 (R u42 (R u34 Z2150 34) 42) 44)
  have u10 := (R u44 (R u42 (R u34 Z2151 34) 42) 44)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4274 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1065,(R (R Z5257 u20 20) u84 84),Z1065,Z1065⟩,⟨(R u104 Z2066 104),(R Z6163 u10 10),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3119,(R (R (R Z7124 u10 10) u46 46) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4780 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1267,Z5392,Z1267,Z1267⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6446 u58 58),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R Z7484 u46 46),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z491,(R Z4987 u76 76),Z491,Z491⟩,⟨Z1427,(R Z5715 u100 100),Z1427,Z1427⟩,⟨Z2668,(R Z6706 u58 58),Z2668,Z2668⟩,Z3566⟩,⟨⟨(R u79 Z746 79),Z5132,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1650 88),(R Z6007 u41 41),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6914 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4426,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1096,Z1096⟩,⟨Z2231,(R (R Z6212 u41 41) u82 82),Z2231,Z2231⟩,⟨(R u127 Z3165 127),(R (R Z7172 u10 10) u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z281,(R Z4864 u100 100),Z281,Z281⟩,⟨Z1318,Z5517,Z1318,Z1318⟩,⟨(R u49 Z2509 49),(R Z6490 u58 58),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7656 u46 46),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5016 u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R (R Z5758 u100 100) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2727 113),(R (R Z6737 u10 10) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3619⟩,⟨⟨(R u15 Z765 15),(R Z5161 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1811,Z6039,Z1811,Z1811⟩,⟨Z2912,Z6974,Z2912,Z2912⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4538,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),Z5316,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z6270 u41 41),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R Z3225 u94 94),(R (R Z7245 u82 82) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5547 u100 100),Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R Z6580 u41 41),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,(R (R (R Z7722 u41 41) u58 58) u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5057 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R Z5787 u100 100),Z1508,Z1508⟩,⟨Z2775,Z6826,Z2775,Z2775⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5208 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z6086 u46 46),Z1871,Z1871⟩,⟨Z3004,(R (R Z7026 u41 41) u58 58),Z3004,Z3004⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4726,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1232 88),Z5362,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2328,Z6319,Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R Z7331 u58 58),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4943 u76 76) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1393,Z5660,Z1393,Z1393⟩,⟨Z2594,(R Z6627 u58 58),Z2594,Z2594⟩,⟨Z3496,(R Z7849 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R Z718 u94 94),(R Z5078 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1553,Z5955,Z1553,Z1553⟩,⟨(R u63 Z2815 63),(R Z6882 u58 58),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R Z966 u84 84),(R (R Z5233 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u34 Z1930 34),(R Z6124 u10 10),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z3057 127),(R Z7070 u10 10),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4206 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4290,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1074,(R (R Z5264 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6170 u82 82),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z3123 u108 108),(R (R Z7144 u10 10) u58 58),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z247,Z4788,Z247,Z247⟩,⟨Z1282,Z5412,Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6452 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7587 u58 58) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4998 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),(R Z5723 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2678,(R Z6711 u58 58),Z2678,Z2678⟩,Z3585⟩,⟨⟨(R u79 Z750 79),(R Z5138 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6019,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2891 104),Z6920,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3879⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4458,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1112,(R (R (R Z5282 u20 20) u84 84) u102 102),Z1112,Z1112⟩,⟨(R Z2238 u108 108),(R Z6222 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3186,(R (R Z7191 u82 82) u94 94),Z3186,Z3186⟩⟩,⟨⟨Z290,(R (R (R Z4904 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R (R Z1336 u82 82) u94 94),Z5526,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2518 49),(R Z6503 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R (R Z7677 u41 41) u58 58),Z3351,Z3351⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z5021 u76 76) u102 102),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1494 u94 94),(R Z5763 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6749 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩,⟨⟨(R u79 Z786 79),(R (R Z5195 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),Z6054,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2946 113),(R Z6984 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4584 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1211 88),(R Z5330 u100 100),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z6279 u46 46),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R Z3229 u94 94),(R Z7263 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z4927 u20 20) u76 76) u84 84) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z5583,Z1371,Z1371⟩,⟨(R u113 Z2540 113),Z6594,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7730 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R (R Z693 u10 10) u46 46),(R (R Z5061 u20 20) u84 84),(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨Z1512,(R Z5795 u102 102),Z1512,Z1512⟩,⟨Z2788,(R (R Z6833 u41 41) u94 94),Z2788,Z2788⟩,Z3733⟩,⟨⟨(R Z888 u20 20),(R (R Z5214 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1893 u33 33),Z6094,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z3013,(R Z7036 u58 58),Z3013,Z3013⟩,Z4134⟩⟩,⟨⟨⟨Z194,(R (R Z4741 u76 76) u100 100),Z194,Z194⟩,⟨Z1236,Z5369,Z1236,Z1236⟩,⟨Z2338,Z6344,Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R Z7371 u41 41),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4950 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1398,(R Z5666 u100 100),Z1398,Z1398⟩,⟨(R u113 Z2621 113),(R Z6663 u41 41),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨(R Z723 u94 94),Z5102,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),(R Z6889 u10 10),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3813⟩,⟨⟨Z1025,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1025,Z1025⟩,⟨Z1977,(R Z6136 u10 10),Z1977,Z1977⟩,⟨Z3068,(R Z7104 u10 10),Z3068,Z3068⟩,(R (R (R Z4218 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R (R (R Z5268 u20 20) u84 84) u100 100) u102 102),Z1082,Z1082⟩,⟨Z2122,(R Z6186 u82 82),Z2122,Z2122⟩,⟨(R u63 Z3140 63),(R (R Z7151 u10 10) u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z267,Z4822,Z267,Z267⟩,⟨Z1287,(R Z5421 u100 100),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6471 u41 41),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7629 u46 46) u58 58),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5006 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z5744,Z1447,Z1447⟩,⟨(R (R Z2696 u84 84) u100 100),Z6719,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3596⟩,⟨⟨(R u79 Z754 79),Z5146,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u33 33),(R Z6027 u58 58),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u88 Z2898 88),(R Z6935 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4482,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z5289 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u44 (R u42 Z2244 42) 44),(R (R Z6230 u58 58) u82 82),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3208,(R Z7200 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z297 u102 102),(R Z4909 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1343,(R Z5533 u102 102),Z1343,Z1343⟩,⟨(R u113 Z2527 113),(R Z6522 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R Z7701 u46 46) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),(R Z5035 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5774 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2745 113),(R Z6762 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u34 Z1822 34),(R Z6060 u94 94),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2955 113),(R (R Z6991 u58 58) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),Z5335,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2261 44),(R Z6291 u58 58),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3239 63),(R (R (R Z7282 u41 41) u58 58) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z349,(R (R (R Z4932 u20 20) u76 76) u84 84),Z349,Z349⟩,⟨Z1381,Z5597,Z1381,Z1381⟩,⟨(R u49 Z2545 49),(R Z6607 u41 41),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,(R Z7806 u41 41),Z3464,Z3464⟩⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R (R Z5065 u20 20) u84 84),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1516,(R Z5807 u102 102),Z1516,Z1516⟩,⟨(R Z2800 u102 102),(R (R Z6838 u58 58) u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3758⟩,⟨⟨Z935,(R (R Z5223 u20 20) u84 84),Z935,Z935⟩,⟨Z1911,(R (R Z6102 u10 10) u82 82),Z1911,Z1911⟩,⟨(R Z3017 u106 106),(R (R (R Z7047 u10 10) u41 41) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4768 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1254,(R Z5374 u100 100),Z1254,Z1254⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R Z7430 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4969 u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1406,(R Z5678 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2632 113),(R Z6668 u41 41),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3527⟩,⟨⟨(R u15 Z732 15),Z5109,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5982,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2849 127),(R (R Z6900 u10 10) u58 58),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3827⟩,⟨⟨Z1048,(R (R Z5244 u20 20) u84 84),Z1048,Z1048⟩,⟨(R u104 Z2006 104),(R (R Z6146 u10 10) u41 41),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3099,(R (R Z7112 u10 10) u41 41),Z3099,Z3099⟩,(R (R Z4238 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1086,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R (R Z6192 u82 82) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z7168 u10 10) u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z272,(R (R Z4859 u100 100) u102 102),Z272,Z272⟩,⟨Z1293,Z5509,Z1293,Z1293⟩,⟨(R (R Z2478 u40 40) u46 46),Z6482,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3298 127),(R (R Z7639 u46 46) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5011 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R (R Z5753 u100 100) u102 102),Z1464,Z1464⟩,⟨Z2700,Z6728,Z2700,Z2700⟩,Z3615⟩,⟨⟨(R u15 Z761 15),(R Z5153 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1791 u33 33),(R Z6032 u10 10),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u104 Z2902 104),Z6944,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3986⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨(R u88 Z1156 88),(R (R Z5309 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2248 44),Z6242,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3215,(R Z7235 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z308 15),(R Z4919 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1351,Z5541,Z1351,Z1351⟩,⟨(R u113 Z2531 113),(R (R Z6531 u58 58) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7710 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R Z5051 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z5779 u100 100),Z1504,Z1504⟩,⟨Z2767,(R Z6814 u46 46),Z2767,Z2767⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5204 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u34 Z1832 34) 44),Z6071,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨Z2992,(R Z7012 u46 46),Z2992,Z2992⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4688,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1228 88),Z5352,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2319 u46 46),Z6302,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3248 127),(R (R Z7292 u58 58) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4936 u20 20) u76 76) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1388,(R Z5653 u100 100),Z1388,Z1388⟩,⟨(R u113 Z2568 113),Z6618,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,Z7815,Z3489,Z3489⟩⟩,⟨⟨Z708,(R (R Z5072 u20 20) u84 84),Z708,Z708⟩,⟨Z1520,Z5858,Z1520,Z1520⟩,⟨(R Z2804 u102 102),Z6861,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3763⟩,⟨⟨Z961,(R (R Z5227 u20 20) u84 84),Z961,Z961⟩,⟨(R Z1919 u102 102),(R Z6110 u10 10),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3049 127),(R (R Z7057 u10 10) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4773 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,(R Z5380 u100 100),Z1260,Z1260⟩,⟨Z2378,(R Z6426 u41 41),Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R (R Z7440 u46 46) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4977 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1416 u20 20),Z5707,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2636 113),(R Z6695 u46 46),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3540⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z5996,Z1629,Z1629⟩,⟨Z2859,(R (R Z6906 u82 82) u94 94),Z2859,Z2859⟩,Z3832⟩,⟨⟨Z1057,(R (R (R Z5248 u20 20) u84 84) u100 100),Z1057,Z1057⟩,⟨(R u104 Z2013 104),(R (R Z6156 u10 10) u46 46),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3110,(R (R Z7117 u10 10) u58 58),Z3110,Z3110⟩,(R (R Z4250 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4276 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1070,Z1070⟩,⟨(R u104 Z2076 104),(R Z6164 u10 10),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3120 u108 108),(R (R Z7125 u10 10) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4781 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1268,Z5395,Z1268,Z1268⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6447 u58 58),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z7486,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z502,(R Z4989 u76 76),Z502,Z502⟩,⟨Z1433,(R Z5716 u100 100),Z1433,Z1433⟩,⟨(R Z2670 u20 20),(R Z6707 u58 58),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),Z5133,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1655 u94 94),(R Z6014 u46 46),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2886,(R Z6915 u82 82),Z2886,Z2886⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4434 u102 102),Z35,Z35⟩,⟨(R Z1100 u24 24),(R (R (R Z5279 u20 20) u84 84) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2235,(R (R Z6218 u46 46) u82 82),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R Z7173 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z284,(R Z4866 u100 100),Z284,Z284⟩,⟨Z1324,Z5519,Z1324,Z1324⟩,⟨(R u49 Z2510 49),(R Z6492 u58 58),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7657,Z3320,Z3320⟩⟩,⟨⟨Z573,(R (R Z5017 u76 76) u100 100),Z573,Z573⟩,⟨Z1491,(R (R Z5759 u100 100) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2731 113),(R (R Z6742 u10 10) u41 41),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨(R u15 Z766 15),Z5189,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),Z6042,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2930 49),(R Z6978 u46 46),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,Z5327,Z1171,Z1171⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z6271 u41 41),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R Z3226 u94 94),(R (R Z7246 u82 82) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R Z5550 u100 100),Z1366,Z1366⟩,⟨(R u113 Z2536 113),(R Z6586 u46 46),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R (R Z7727 u46 46) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5058 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z5790 u102 102),Z1509,Z1509⟩,⟨Z2776,Z6827,Z2776,Z2776⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5211 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R Z6087 u46 46),Z1873,Z1873⟩,⟨Z3006,(R Z7031 u46 46),Z3006,Z3006⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4733 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5363 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2329,(R Z6336 u46 46),Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z7341,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4944 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1394,Z5661,Z1394,Z1394⟩,⟨(R u49 Z2597 49),(R (R Z6659 u41 41) u46 46),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z7850 u46 46) u58 58),Z3498,Z3498⟩⟩,⟨⟨(R Z720 u94 94),Z5084,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5958 u10 10),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R (R Z6884 u10 10) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩,⟨⟨(R Z967 u84 84),(R (R Z5234 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u34 Z1931 34),(R (R Z6126 u10 10) u94 94),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z3061 127),(R (R Z7071 u10 10) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4210 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4294,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1075,(R (R Z5265 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6174 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3124,(R (R Z7148 u10 10) u46 46),Z3124,Z3124⟩⟩,⟨⟨Z261,(R Z4789 u100 100),Z261,Z261⟩,⟨Z1283,Z5413,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6458,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7604 u58 58),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5001 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5724 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2684,(R Z6713 u10 10),Z2684,Z2684⟩,Z3589⟩,⟨⟨(R u79 Z751 79),Z5140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 (R u34 Z1723 34) 42),Z6022,(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩,⟨(R u88 Z2892 88),(R Z6921 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1118 88),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2240 u108 108),(R Z6226 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3198 u46 46) u58 58),(R Z7193 u82 82),(R (R Z3198 u46 46) u58 58),(R (R Z3198 u46 46) u58 58)⟩⟩,⟨⟨Z294,(R Z4905 u76 76),Z294,Z294⟩,⟨(R (R Z1339 u82 82) u94 94),Z5528,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z6510 u41 41) u94 94),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3352,(R Z7682 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R Z5024 u76 76) u102 102),Z618,Z618⟩,⟨(R Z1495 u94 94),(R Z5764 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2739 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨(R u79 Z787 79),(R (R Z5196 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,Z6056,Z1817,Z1817⟩,⟨(R u113 Z2947 113),(R (R Z6988 u46 46) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4606 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1212 88),(R Z5331 u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6282,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u63 Z3234 63),(R (R Z7268 u46 46) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z5587,Z1375,Z1375⟩,⟨Z2541,(R Z6598 u58 58),Z2541,Z2541⟩,⟨Z3460,(R (R Z7731 u58 58) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z5062 u20 20) u84 84),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1513,(R Z5802 u102 102),Z1513,Z1513⟩,⟨Z2790,(R (R Z6835 u46 46) u94 94),Z2790,Z2790⟩,Z3735⟩,⟨⟨Z889,(R (R Z5218 u20 20) u84 84),Z889,Z889⟩,⟨(R Z1894 u33 33),Z6095,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z3014 u106 106),(R (R Z7040 u10 10) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4751 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1239,Z5371,Z1239,Z1239⟩,⟨Z2339,(R Z6347 u58 58),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z7412 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4951 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1400,(R Z5670 u100 100),Z1400,Z1400⟩,⟨(R u113 Z2622 113),(R Z6664 u41 41),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3519⟩,⟨⟨(R u15 Z726 15),Z5103,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2841 127),(R (R Z6890 u10 10) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3816⟩,⟨⟨Z1044,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1044,Z1044⟩,⟨(R Z2001 u40 40),(R Z6138 u10 10),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,(R (R Z7106 u10 10) u58 58),Z3071,Z3071⟩,(R (R Z4222 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1083,Z1083⟩,⟨(R Z2130 u106 106),(R Z6188 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R (R (R Z7159 u10 10) u41 41) u46 46),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z268,(R Z4839 u100 100),Z268,Z268⟩,⟨Z1288,Z5427,Z1288,Z1288⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6472 u41 41),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7631 u58 58),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5008 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z5749,Z1452,Z1452⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6720 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3602⟩,⟨⟨(R u79 Z757 79),Z5147,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u33 33),(R Z6028 u58 58),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u104 Z2899 104),Z6937,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z5299 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u44 (R u42 Z2245 42) 44),(R (R Z6231 u58 58) u82 82),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3209,(R (R Z7226 u58 58) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z298 u102 102),(R Z4910 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1344,Z5536,Z1344,Z1344⟩,⟨(R u113 Z2528 113),(R Z6526 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7702 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R Z5043 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R Z5775 u100 100),Z1501,Z1501⟩,⟨Z2750,(R Z6782 u94 94),Z2750,Z2750⟩,Z3645⟩,⟨⟨(R u79 Z794 79),(R (R Z5200 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 Z1826 44),Z6066,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2956 113),Z7006,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨Z139,Z4646,Z139,Z139⟩,⟨(R u88 Z1222 88),Z5336,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u44 Z2262 44),(R Z6292 u58 58),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3241 63),(R (R Z7288 u46 46) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z353,(R (R (R Z4933 u20 20) u76 76) u84 84),Z353,Z353⟩,⟨Z1382,(R Z5599 u102 102),Z1382,Z1382⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6608 u41 41),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3465,(R (R Z7807 u41 41) u58 58),Z3465,Z3465⟩⟩,⟨⟨Z702,(R (R Z5069 u20 20) u84 84),Z702,Z702⟩,⟨Z1517,(R Z5811 u102 102),Z1517,Z1517⟩,⟨Z2801,Z6853,Z2801,Z2801⟩,Z3759⟩,⟨⟨(R Z940 u20 20),(R (R Z5224 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1912,(R (R Z6103 u10 10) u82 82),Z1912,Z1912⟩,⟨(R u63 Z3024 63),(R (R Z7050 u10 10) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4770 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1256,(R Z5376 u100 100),Z1256,Z1256⟩,⟨Z2345,(R Z6406 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7431,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4970 u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5694,Z1407,Z1407⟩,⟨(R u113 Z2633 113),(R (R Z6670 u41 41) u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3528⟩,⟨⟨(R u15 Z734 15),Z5111,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,(R Z5986 u94 94),Z1606,Z1606⟩,⟨(R u127 Z2850 127),(R Z6901 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩,⟨⟨Z1051,(R (R Z5245 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u104 Z2007 104),(R (R Z6147 u10 10) u41 41),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3101,(R (R Z7114 u10 10) u46 46),Z3101,Z3101⟩,(R (R Z4240 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4406,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1093,Z1093⟩,⟨Z2189,(R Z6198 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R (R Z7169 u10 10) u46 46) u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z273,(R Z4860 u100 100),Z273,Z273⟩,⟨Z1299,Z5510,Z1299,Z1299⟩,⟨(R u104 Z2494 104),Z6486,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3299 127),(R Z7640 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R (R Z5755 u100 100) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2706 49),Z6729,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3616⟩,⟨⟨(R u15 Z762 15),(R Z5155 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R Z6034 u82 82),Z1808,Z1808⟩,⟨(R u88 Z2903 88),(R Z6960 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4518 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),(R (R Z5310 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2249 44),Z6246,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3217,(R Z7236 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z309 15),(R Z4920 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R (R Z5542 u100 100) u102 102),Z1355,Z1355⟩,⟨(R u113 Z2532 113),(R (R Z6532 u58 58) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R (R Z7711 u58 58) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),(R Z5052 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,(R Z5783 u100 100),Z1505,Z1505⟩,⟨Z2768,(R Z6817 u58 58),Z2768,Z2768⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5205 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u34 Z1833 34) 44),(R Z6078 u41 41),(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨Z2995,Z7013,Z2995,Z2995⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4698,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5353 u100 100),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2321 u41 41),(R Z6306 u94 94),(R Z2321 u41 41),(R Z2321 u41 41)⟩,⟨(R u127 Z3249 127),(R Z7296 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4938 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1389,Z5655,Z1389,Z1389⟩,⟨(R u113 Z2569 113),Z6619,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R Z7817 u58 58),Z3491,Z3491⟩⟩,⟨⟨Z710,Z5074,Z710,Z710⟩,⟨Z1521,Z5864,Z1521,Z1521⟩,⟨(R Z2805 u102 102),(R (R Z6870 u41 41) u46 46),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3764⟩,⟨⟨Z962,(R (R Z5230 u20 20) u84 84),Z962,Z962⟩,⟨(R Z1920 u102 102),(R Z6112 u10 10),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3050 127),(R (R Z7062 u10 10) u41 41),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,(R Z5381 u100 100),Z1262,Z1262⟩,⟨Z2384,Z6438,Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R Z7441 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4979 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u20 20),(R (R Z5708 u100 100) u102 102),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2645,(R (R Z6699 u46 46) u58 58),Z2645,Z2645⟩,Z3542⟩,⟨⟨(R u79 Z743 79),(R Z5118 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),Z5998,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2860,(R Z6908 u82 82),Z2860,Z2860⟩,Z3854⟩,⟨⟨Z1058,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1058,Z1058⟩,⟨Z2029,(R Z6158 u10 10),Z2029,Z2029⟩,⟨Z3112,(R (R Z7119 u10 10) u94 94),Z3112,Z3112⟩,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4278 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1071,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1071,Z1071⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z6166 u10 10) u58 58),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z3121 u108 108),(R (R Z7126 u10 10) u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4782 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,Z5404,Z1273,Z1273⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6448 u58 58),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),(R Z7577 u58 58),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4991 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5721 u102 102),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2671 u20 20),(R Z6708 u58 58),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),Z5134,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6015 u46 46),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2888 104),(R (R Z6916 u58 58) u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4438,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1105 88),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2236 u108 108),(R (R Z6219 u46 46) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,(R Z7186 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z285,(R Z4867 u100 100),Z285,Z285⟩,⟨Z1330,Z5521,Z1330,Z1330⟩,⟨(R u49 Z2514 49),(R Z6498 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3335,(R Z7663 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z5019 u76 76) u100 100),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1492,(R (R Z5760 u100 100) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2732 113),(R (R Z6744 u10 10) u46 46),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩,⟨⟨(R u15 Z767 15),Z5192,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z6043,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2940 113),Z6980,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4550,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z5328,Z1181,Z1181⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z6272 u41 41),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R Z3227 u94 94),(R (R (R Z7247 u58 58) u82 82) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z5555 u102 102),Z1369,Z1369⟩,⟨(R u113 Z2537 113),(R Z6587 u46 46),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R (R Z7728 u46 46) u94 94),Z3455,Z3455⟩⟩,⟨⟨Z669,(R (R Z5059 u20 20) u84 84),Z669,Z669⟩,⟨Z1510,(R Z5791 u102 102),Z1510,Z1510⟩,⟨Z2778,(R Z6830 u94 94),Z2778,Z2778⟩,Z3686⟩,⟨⟨(R Z886 u20 20),(R (R (R Z5212 u20 20) u84 84) u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1874,Z6090,Z1874,Z1874⟩,⟨Z3009,(R Z7032 u46 46),Z3009,Z3009⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5367,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2330,Z6338,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z7351 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4946 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1395,Z5662,Z1395,Z1395⟩,⟨(R u49 Z2598 49),(R (R Z6660 u41 41) u46 46),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3500⟩,⟨⟨(R Z721 u94 94),Z5086,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5959 u10 10),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),(R Z6885 u10 10),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3794⟩,⟨⟨Z969,(R (R Z5235 u20 20) u84 84),Z969,Z969⟩,⟨Z1934,(R (R Z6128 u10 10) u94 94),Z1934,Z1934⟩,⟨(R u127 Z3062 127),(R Z7080 u10 10),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4212 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4298,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R Z5266 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6176 u82 82),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u63 Z3127 63),(R Z7149 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z262,(R Z4803 u100 100),Z262,Z262⟩,⟨Z1285,Z5414,Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6462,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7611 u58 58),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5002 u76 76) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5731,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2694 u100 100),(R Z6714 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3591⟩,⟨⟨(R u79 Z752 79),Z5142,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z6023,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6930,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3881⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4470,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z5284 u20 20) u84 84) u102 102),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2241,(R Z6227 u82 82),Z2241,Z2241⟩,⟨(R (R Z3200 u46 46) u58 58),(R (R Z7198 u46 46) u82 82),(R (R Z3200 u46 46) u58 58),(R (R Z3200 u46 46) u58 58)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4907 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5531,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z6512 u41 41) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7683 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5025 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5766 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2743 113),(R Z6755 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u79 Z788 79),(R (R Z5197 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 (R u34 Z1820 34) 44),(R Z6058 u94 94),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u113 Z2952 113),(R Z6989 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4630,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1216 88),Z5332,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2259 44),Z6286,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3235 63),(R Z7270 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R Z5589 u102 102),Z1376,Z1376⟩,⟨(R u49 Z2542 49),(R Z6599 u58 58),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,Z7794,Z3462,Z3462⟩⟩,⟨⟨(R Z695 u46 46),(R (R (R Z5063 u20 20) u84 84) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1514,(R Z5803 u102 102),Z1514,Z1514⟩,⟨Z2794,(R Z6836 u94 94),Z2794,Z2794⟩,Z3739⟩,⟨⟨Z917,(R (R Z5219 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1896 u33 33),(R Z6098 u58 58),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R Z3015 u106 106),(R (R Z7041 u10 10) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4757,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1242,Z5372,Z1242,Z1242⟩,⟨Z2340,(R Z6348 u58 58),Z2340,Z2340⟩,⟨(R u127 Z3258 127),(R Z7422 u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4966 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1401,(R Z5671 u100 100),Z1401,Z1401⟩,⟨(R u113 Z2623 113),(R Z6666 u41 41),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3522⟩,⟨⟨(R u15 Z728 15),Z5104,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5970,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2846 127),(R Z6893 u10 10),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩,⟨⟨Z1045,(R (R Z5239 u20 20) u84 84),Z1045,Z1045⟩,⟨(R Z2002 u40 40),(R Z6139 u10 10),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3080,(R (R Z7107 u10 10) u94 94),Z3080,Z3080⟩,(R (R Z4230 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4370,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1084,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1084,Z1084⟩,⟨(R Z2131 u106 106),(R (R Z6190 u82 82) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7161 u10 10) u41 41),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z270,Z4844,Z270,Z270⟩,⟨Z1289,(R (R Z5464 u100 100) u102 102),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6478 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7632 u58 58),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5009 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1455,Z5751,Z1455,Z1455⟩,⟨(R (R Z2698 u84 84) u100 100),Z6722,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3613⟩,⟨⟨(R u15 Z759 15),(R (R Z5148 u100 100) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u33 33),(R Z6030 u10 10),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u88 Z2900 88),(R Z6942 u46 46),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R (R Z5307 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R (R Z6232 u58 58) u82 82),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3211,(R (R Z7227 u82 82) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z299 u102 102),(R Z4913 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨(R u113 Z2529 113),(R Z6527 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R (R Z7708 u46 46) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),(R Z5045 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,(R Z5776 u100 100),Z1502,Z1502⟩,⟨Z2753,Z6791,Z2753,Z2753⟩,Z3649⟩,⟨⟨(R Z810 u76 76),(R (R Z5202 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u44 Z1827 44),Z6067,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2958 113),Z7007,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z141,Z4678,Z141,Z141⟩,⟨(R u88 Z1223 88),Z5339,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R (R (R Z7289 u46 46) u58 58) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4934 u20 20) u76 76) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1383,Z5606,Z1383,Z1383⟩,⟨(R u49 Z2548 49),(R Z6614 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7812 u46 46),Z3467,Z3467⟩⟩,⟨⟨Z704,(R (R Z5070 u20 20) u84 84),Z704,Z704⟩,⟨Z1518,(R Z5813 u102 102),Z1518,Z1518⟩,⟨(R Z2802 u102 102),Z6854,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3761⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5225 u20 20) u84 84) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1913,(R (R Z6104 u10 10) u82 82),Z1913,Z1913⟩,⟨(R u63 Z3025 63),(R (R Z7051 u10 10) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4771 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1257,(R Z5378 u100 100),Z1257,Z1257⟩,⟨Z2347,Z6414,Z2347,Z2347⟩,⟨(R u127 Z3262 127),Z7432,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4973 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5703,Z1410,Z1410⟩,⟨(R u113 Z2634 113),(R (R Z6672 u41 41) u58 58),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3531⟩,⟨⟨(R u15 Z739 15),Z5114,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1627 u24 24),(R Z5987 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2852 127),(R Z6902 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩,⟨⟨Z1052,(R (R Z5246 u20 20) u84 84),Z1052,Z1052⟩,⟨(R u104 Z2009 104),(R (R Z6154 u10 10) u46 46),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3106,(R Z7115 u10 10),Z3106,Z3106⟩,(R (R Z4242 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4410,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1094,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1094,Z1094⟩,⟨Z2229,(R Z6202 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z7170 u10 10),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z275,(R Z4862 u100 100),Z275,Z275⟩,⟨(R (R Z1311 u10 10) u58 58),(R Z5511 u100 100),(R (R Z1311 u10 10) u58 58),(R (R Z1311 u10 10) u58 58)⟩,⟨(R u104 Z2495 104),Z6487,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3300 127),(R Z7641 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5013 u76 76) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R (R Z5756 u100 100) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2707 49),(R (R Z6731 u10 10) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3617⟩,⟨⟨(R u15 Z763 15),(R Z5156 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z6035 u82 82),Z1809,Z1809⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6970 u58 58),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4522,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R (R Z5311 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2251 44),(R Z6250 u94 94),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3220,(R (R Z7237 u58 58) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,(R Z5543 u100 100),Z1356,Z1356⟩,⟨(R u113 Z2533 113),Z6570,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R (R Z7720 u41 41) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),(R Z5053 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R Z5784 u100 100),Z1506,Z1506⟩,⟨Z2769,Z6820,Z2769,Z2769⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5206 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1834 34),(R Z6079 u41 41),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2998,(R Z7015 u58 58),Z2998,Z2998⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4714,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5354 u102 102),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2326,(R Z6308 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3250 127),Z7305,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4941 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,Z5657,Z1390,Z1390⟩,⟨(R u113 Z2572 113),Z6622,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R (R (R Z7839 u41 41) u46 46) u58 58),Z3493,Z3493⟩⟩,⟨⟨Z712,Z5076,Z712,Z712⟩,⟨Z1522,Z5870,Z1522,Z1522⟩,⟨Z2806,(R (R Z6873 u41 41) u58 58),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R Z964 u84 84),(R (R Z5231 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u102 102),(R Z6118 u10 10),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3051 127),(R Z7066 u10 10),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1264,(R Z5386 u102 102),Z1264,Z1264⟩,⟨Z2390,Z6442,Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R Z7442 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4980 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1421,(R Z5709 u100 100),Z1421,Z1421⟩,⟨Z2647,Z6702,Z2647,Z2647⟩,Z3543⟩,⟨⟨(R u79 Z744 79),Z5127,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),Z5999,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2881 u24 24),(R Z6909 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3861⟩,⟨⟨Z1059,(R (R Z5254 u20 20) u84 84),Z1059,Z1059⟩,⟨(R u104 Z2064 104),(R Z6159 u10 10),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3115,(R (R Z7120 u10 10) u94 94),Z3115,Z3115⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4282,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1072,(R (R Z5260 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z6168 u10 10) u58 58),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z3122 u108 108),(R (R (R Z7127 u10 10) u58 58) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z244,(R (R Z4783 u20 20) u84 84),Z244,Z244⟩,⟨Z1280,Z5406,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6450 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7585 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4992 u76 76) u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),(R Z5722 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2673 u20 20),(R Z6710 u58 58),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3581⟩,⟨⟨(R u79 Z749 79),Z5136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6018,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u88 Z2889 88),Z6917,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1106 88),(R (R (R Z5281 u20 20) u84 84) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2237 u108 108),(R (R Z6220 u46 46) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,(R Z7190 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z287,Z4894,Z287,Z287⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5522 u100 100),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2515 49),(R Z6499 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3341,Z7665,Z3341,Z3341⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5020 u76 76) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1493,(R Z5762 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2733 113),(R (R Z6747 u10 10) u58 58),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩,⟨⟨(R u15 Z768 15),(R (R Z5194 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z6050,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2943 113),(R Z6981 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4568 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1210 88),Z5329,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z6278 u46 46),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R Z3228 u94 94),(R Z7262 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z5573,Z1370,Z1370⟩,⟨(R u113 Z2538 113),Z6590,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R (R (R Z7729 u46 46) u58 58) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z671,(R (R Z5060 u20 20) u84 84),Z671,Z671⟩,⟨Z1511,(R Z5792 u102 102),Z1511,Z1511⟩,⟨Z2781,(R Z6831 u94 94),Z2781,Z2781⟩,Z3688⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5213 u20 20) u84 84) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1892 u33 33),Z6091,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z3012 u106 106),Z7034,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4126⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4740 u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨Z2331,Z6343,Z2331,Z2331⟩,⟨(R u127 Z3255 127),(R Z7364 u41 41),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4948 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1397,(R (R Z5663 u100 100) u102 102),Z1397,Z1397⟩,⟨(R u49 Z2610 49),(R Z6662 u41 41),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3505⟩,⟨⟨(R Z722 u94 94),Z5087,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5960 u10 10),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),(R Z6886 u10 10),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨Z1023,(R (R Z5236 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u34 Z1943 34),(R Z6135 u10 10),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u127 Z3063 127),(R (R Z7081 u10 10) u58 58),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4214 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,(R (R Z5267 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2121,(R Z6182 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R Z7150 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z263,(R Z4816 u100 100),Z263,Z263⟩,⟨Z1286,Z5417,Z1286,Z1286⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6470 u41 41),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7622 u41 41) u58 58),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5003 u76 76) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5739,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2695 u84 84),Z6716,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3595⟩,⟨⟨(R u79 Z753 79),Z5144,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z6026 u58 58),Z1765,Z1765⟩,⟨(R u104 Z2897 104),Z6934,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3884⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4478 u102 102),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1129,(R (R Z5288 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6228 u82 82),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R Z3201 u46 46),(R Z7199 u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4908 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1341,(R Z5532 u100 100),Z1341,Z1341⟩,⟨(R u113 Z2526 113),(R (R Z6518 u46 46) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R Z7684 u46 46) u58 58),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5027 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5767 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2744 113),(R Z6761 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1821 34),(R Z6059 u94 94),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2953 113),(R Z6990 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4638,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1217 88),Z5334,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u44 Z2260 44),(R Z6290 u58 58),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3238 63),(R (R Z7271 u58 58) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1377,Z5596,Z1377,Z1377⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6600 u58 58),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3463,(R Z7795 u58 58),Z3463,Z3463⟩⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R (R (R Z5064 u20 20) u84 84) u102 102),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨Z1515,(R Z5805 u102 102),Z1515,Z1515⟩,⟨Z2797,(R Z6837 u94 94),Z2797,Z2797⟩,Z3756⟩,⟨⟨Z934,(R (R Z5222 u20 20) u84 84),Z934,Z934⟩,⟨(R Z1897 u33 33),(R Z6099 u58 58),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z3016 u106 106),(R (R (R Z7042 u10 10) u82 82) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4758 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1251,(R (R Z5373 u100 100) u102 102),Z1251,Z1251⟩,⟨Z2341,Z6402,Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R Z7423 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4968 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5676 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2624 113),(R Z6667 u41 41),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3524⟩,⟨⟨(R u15 Z730 15),(R Z5105 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5978,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),(R Z6899 u10 10),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3826⟩,⟨⟨Z1046,(R (R Z5243 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u104 Z2004 104),(R Z6140 u10 10),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u44 Z3091 44),(R Z7110 u10 10),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R (R Z4234 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1085,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R (R Z6191 u82 82) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z7162 u10 10) u41 41) u58 58),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z271,Z4855,Z271,Z271⟩,⟨Z1290,(R Z5465 u100 100),Z1290,Z1290⟩,⟨Z2454,(R Z6479 u46 46),Z2454,Z2454⟩,⟨(R u127 Z3297 127),(R Z7635 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5010 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,Z5752,Z1456,Z1456⟩,⟨(R (R Z2699 u84 84) u100 100),Z6723,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3614⟩,⟨⟨(R u15 Z760 15),(R Z5149 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u33 33),(R Z6031 u10 10),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6943,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4502,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z1154 u24 24),(R (R Z5308 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2247 44),Z6234,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3214,(R (R Z7234 u46 46) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z300,(R Z4917 u76 76),Z300,Z300⟩,⟨Z1350,Z5540,Z1350,Z1350⟩,⟨(R u113 Z2530 113),(R Z6528 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7709 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),(R Z5047 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5777 u100 100),Z1503,Z1503⟩,⟨Z2756,(R Z6807 u94 94),Z2756,Z2756⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5203 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,Z6070,Z1828,Z1828⟩,⟨Z2961,(R Z7010 u41 41),Z2961,Z2961⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,Z4686,Z159,Z159⟩,⟨(R u88 Z1224 88),Z5341,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2318 u41 41) u46 46),Z6300,(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,⟨(R u63 Z3247 63),(R Z7290 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1387,(R Z5621 u102 102),Z1387,Z1387⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6615 u46 46),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3488,(R Z7813 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z706,(R (R Z5071 u20 20) u84 84),Z706,Z706⟩,⟨Z1519,Z5823,Z1519,Z1519⟩,⟨(R Z2803 u102 102),(R Z6855 u58 58),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3762⟩,⟨⟨Z960,(R (R (R Z5226 u20 20) u84 84) u102 102),Z960,Z960⟩,⟨(R Z1918 u102 102),(R Z6106 u10 10),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3045 127),(R (R (R Z7052 u10 10) u58 58) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4190 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4772 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1259,(R Z5379 u100 100),Z1259,Z1259⟩,⟨Z2377,Z6419,Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z7433 u58 58),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4975 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨(R u113 Z2635 113),(R Z6691 u46 46),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R u15 Z741 15),Z5115,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),Z5994,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2855,(R Z6905 u82 82),Z2855,Z2855⟩,Z3831⟩,⟨⟨Z1053,(R (R Z5247 u20 20) u84 84),Z1053,Z1053⟩,⟨(R u104 Z2010 104),(R (R Z6155 u10 10) u46 46),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3108,(R Z7116 u10 10),Z3108,Z3108⟩,(R (R Z4246 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1095,Z1095⟩,⟨Z2230,(R (R Z6210 u41 41) u82 82),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z7171 u10 10) u58 58),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z276,(R Z4863 u100 100),Z276,Z276⟩,⟨Z1317,Z5515,Z1317,Z1317⟩,⟨(R Z2503 u108 108),Z6488,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3317,(R (R Z7642 u58 58) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5015 u76 76) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R (R Z5757 u100 100) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2719 49),(R Z6736 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩,⟨⟨(R u15 Z764 15),(R Z5157 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1810,(R Z6036 u82 82),Z1810,Z1810⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6971 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4534,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),Z5313,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2252 44),Z6262,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3224,(R (R (R Z7244 u46 46) u82 82) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1357,(R Z5546 u100 100),Z1357,Z1357⟩,⟨(R u113 Z2534 113),(R Z6579 u41 41),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7721 u41 41) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),(R Z5056 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R Z5786 u100 100),Z1507,Z1507⟩,⟨Z2773,(R Z6825 u46 46),Z2773,Z2773⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5207 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1838 44),(R Z6080 u41 41),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z3002,(R Z7025 u41 41),Z3002,Z3002⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4722,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5358,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2327,Z6314,Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R Z7321 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4942 u76 76) u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1392,Z5659,Z1392,Z1392⟩,⟨(R (R Z2593 u82 82) u98 98),Z6623,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3495,(R (R Z7842 u41 41) u58 58),Z3495,Z3495⟩⟩,⟨⟨Z715,Z5077,Z715,Z715⟩,⟨Z1525,(R Z5883 u10 10),Z1525,Z1525⟩,⟨(R u63 Z2814 63),Z6881,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R Z965 u84 84),(R (R Z5232 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R Z6123 u10 10),Z1923,Z1923⟩,⟨(R u127 Z3056 127),(R (R Z7067 u10 10) u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4779 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1265,(R Z5388 u102 102),Z1265,Z1265⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6445 u58 58),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),Z7459,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4985 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,(R Z5713 u100 100),Z1424,Z1424⟩,⟨Z2664,Z6703,Z2664,Z2664⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R Z5128 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1649 88),(R Z6006 u41 41),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6913 u46 46) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3866⟩,⟨⟨Z1064,(R (R Z5255 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u104 Z2065 104),(R Z6162 u10 10),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3118 u108 108),(R (R (R Z7122 u10 10) u41 41) u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4270⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28343 ok28343)
