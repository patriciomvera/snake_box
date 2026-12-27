import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s29430 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 1135043453861691408) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 945860934235734024) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 14496628744) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 117660831105048) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 14967046180) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615675) (lf 846777889042399268) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301653) (lf 14631329882) (lf 31337759301653) (lf 31337759301653)) (node (lf 139101174472891) (lf 9150512897748741242926) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 114361155321906) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 1135039058432458864) (lf 1564823) (lf 1564823)) (node (lf 5436399625) (lf 1116994970223116346) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 1098989372571549770) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 7674755365147364638780) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 1116988373152940056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 747678908379611156) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798484) (lf 1062968268442927112) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706443) (lf 981891931620196380) (lf 13892706443) (lf 13892706443)) (node (lf 31339772715033) (lf 113260972589096) (lf 31339772715033) (lf 31339772715033)) (node (lf 16644776148) (lf 1099000915765919782) (lf 16644776148) (lf 16644776148)) (node (lf 68727329366077) (lf 1098992666072973348) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 963877534855512118) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 136351925076026) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 882808887433527356) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 120958896275516) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12953329821) (lf 11274616848) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 981897974907617358) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 122610043732050) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408193) (lf 8117513262709334491216) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 1135012667535654936) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 945860935041040404) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 14496727060) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 927848736896958504) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261800) (lf 116559775957036) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718605909) (lf 12819333180) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 7674674288259443916838) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 1135009371618508858) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118368) (lf 138552290541646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 122610043617348) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 14497169482) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 13825064976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810629) (lf 1117012562409160794) (lf 1810629) (lf 1810629)) (node (lf 7449927727) (lf 134155385634932) (lf 7449927727) (lf 7449927727)) (lf 3457353))) (node (node (node (lf 2751602697) (lf 105564055535632) (lf 2751602697) (lf 2751602697)) (node (lf 133603213598867) (lf 105563585773596) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771093) (lf 1826852) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693419988264583224) (lf 828755793682972708) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85771907383428) (lf 11678277678) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 1116987273641721900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 16376127604) (lf 14832803997) (lf 14832803997)) (node (lf 2105595) (lf 120957688315946) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 981901280086278228) (lf 778273) (lf 778273)) (node (lf 15369674949) (lf 16912449632) (lf 15369674949) (lf 15369674949)) (node (lf 16711983273) (lf 990900782491205702) (lf 16711983273) (lf 16711983273)) (node (lf 3178789) (lf 134155183489116) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707362447522) (lf 1116998268757737488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532684431) (lf 747672311309844488) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200723024) (lf 6272640657369000624136) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 85768349646872) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 118756383383560) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 7674674271766769500168) (lf 16846315731) (lf 16846315731))) (node (node (lf 11611119749) (lf 131954482479128) (lf 11611119749) (lf 11611119749)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 134148203995172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 1062950674377408548) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330320810210796666888) (lf 1597536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115557073053) (lf 116560447045686) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892581) (lf 891817741928415288) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 108863999754296) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 100059182202896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 8855365002464456196160) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 945870277333106768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 972886384317087812) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 13825064984) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206032956583854226) (lf 860285395295158292) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 936830091722522644) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837190347636870) (lf 774711505823563816) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023593) (lf 11275075624) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 1004410480452206634) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 6936741474914936373286) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 117660629778496) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 118759873044540) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 114362363281476) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 1116985074618007568) (lf 319523) (lf 319523)) (node (lf 1712331) (lf 1135020364117311566) (lf 1712331) (lf 1712331)) (node (lf 132507057823917) (lf 1062964968028889170) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522881) (lf 1098997070293794896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 119853210615832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 122610043224084) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130803) (lf 972885281584218132) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 1135014319756378152) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 131952938975276) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 14966882372) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 8117414160427787976742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805813397) (lf 1080969474624847936) (lf 10805813397) (lf 10805813397)) (node (lf 1153027620231119008) (lf 136353669906516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892551) (lf 1098986074036666436) (lf 1892551) (lf 1892551)) (node (lf 3490073) (lf 14497218640) (lf 3490073) (lf 3490073))) (node (node (lf 30239724199943) (lf 786448) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 1117024657037197408) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1099008059235991647) (lf 16175194319) (lf 16175194319)) (lf 3359055))) (node (node (node (lf 92368171745412) (lf 131952334995472) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376418857106) (lf 119857237147676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406084) (lf 107758515421220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130777) (lf 12348489764) (lf 16712130777) (lf 16712130777))) (node (node (lf 116558702747780) (lf 12215148598) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738222026797) (lf 102266258800686) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 6936804527508742930474) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1135023667417153620) (lf 188431) (lf 188431)) (node (lf 5839118407) (lf 7822257256844736544822) (lf 5839118407) (lf 5839118407)) (node (lf 131956832239784) (lf 1098987168514957382) (lf 131956832239784) (lf 131956832239784)) (node (lf 3309861) (lf 972892980178993202) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 1080977167783411728) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 1004400582565707784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248952557) (lf 6567806576947399835656) (lf 17248952557) (lf 17248952557)) (lf 3178845)))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 1138823) (lf 1138823)) (node (lf 129204361732267) (lf 11274616856) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 1062924286098661384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 8707709954294892953608) (lf 2007157) (lf 2007157))) (node (node (lf 94568470102148) (lf 774708756574732316) (lf 94568470102148) (lf 94568470102148)) (node (lf 9076653869361651925158) (lf 9298239962830412316700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 882796792805621798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 1062957271447273508) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 138550679928886) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876131) (lf 1004417078461595704) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 14497022008) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 138546786795536) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 1116998268757999680) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 122610043715664) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 990910678431400004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 15906349229) (lf 786456) (lf 15906349229) (lf 15906349229)) (node (lf 64327672045651) (lf 1004410478975811604) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461525) (lf 93468420816916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1225023081257508878) (lf 11275624488) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 136902151184567) (lf 864783493874843688) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 118760074985514) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180221) (lf 103365233573926) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 927848738104918074) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 136352327729216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 1004411581708681284) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 129755526299716) (lf 3408145) (lf 3408145))) (node (node (lf 1400995) (lf 94564442800144) (lf 1400995) (lf 1400995)) (node (lf 1810635) (lf 8855419056655101018196) (lf 1810635) (lf 1810635)) (node (lf 16980484325) (lf 1099000918718709842) (lf 16980484325) (lf 16980484325)) (node (lf 3260741) (lf 1098997070428012626) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 92369915805712) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 136347495694360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1062972117538930708) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 990910675210174484) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 13087637548) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 7822239236948668891180) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043740) (lf 14966980688) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872510601273245884) (lf 8707800042780114944038) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14832378013) (lf 981897979403911246) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 136353804124246) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 936857586962661446) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 14497235026) (lf 3473693) (lf 3473693))) (node (node (lf 100617059377319) (lf 864791188308672528) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 1564767) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 7674512142180183867400) (lf 16040911055) (lf 16040911055)) (lf 3162451))) (node (node (node (lf 1138699) (lf 286744) (lf 1138699) (lf 1138699)) (node (lf 65424767508531) (lf 138548935098396) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 122608834625572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114361) (lf 13556596772) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838921751) (lf 12886237248) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 131953073193006) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 936853737799548978) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 8707709972986590625834) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 927841585239539766) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 8707800052675719594040) (lf 3260711) (lf 3260711))) (node (node (lf 31338833158153) (lf 116554675683344) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965263) (lf 882780300131205128) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 97865662087176) (lf 1990771) (lf 1990771)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 864785690750451736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211795902611) (lf 1099000913752653832) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306045013) (lf 972891877848776712) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3154239499) (lf 837759151358033948) (lf 3154239499) (lf 3154239499)) (node (lf 1515577) (lf 95668786282536) (lf 1515577) (lf 1515577)) (node (lf 136354006221012) (lf 945847187588923430) (lf 136354006221012) (lf 136354006221012)) (node (lf 2072701) (lf 945870276460675108) (lf 2072701) (lf 2072701))) (node (node (lf 6107127819) (lf 864791194952532022) (lf 6107127819) (lf 6107127819)) (node (lf 1135011022429847708) (lf 117660227125306) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 1062954527768805432) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 107764756545596) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830169) (lf 981870486713761808) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 8043735292514105196622) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590572) (lf 1098992671106433104) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 990910678565617734) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 61026049810471) (lf 100062001020952) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 1004413777510744084) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498644) (lf 107762072190996) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422724115) (lf 878301994170105896) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780456) (lf 100067101294636) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810525) (lf 1062942977796333610) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 14496874534) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164982626875818004) (lf 981886984287633466) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11806492703664705568800) (lf 119860592590926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 1004417079266902084) (lf 2007269) (lf 2007269)) (node (lf 3522833) (lf 120959567364166) (lf 3522833) (lf 3522833))) (node (node (lf 88255274378863047984037892) (lf 95663954444304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712325) (lf 981902372954128470) (lf 1712325) (lf 1712325)) (node (lf 7584211051) (lf 129756868477023) (lf 7584211051) (lf 7584211051)) (lf 3211591))) (node (node (node (lf 13745036271623) (lf 1597456) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 94568469331996) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007239381) (lf 91265840758820) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577650871) (lf 846767993437601828) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 981879287706239020) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393259) (lf 9298023798844391161900) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 1827032) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 107763548586026) (lf 1007735) (lf 1007735))) (node (node (lf 14832607389) (lf 1080977171206242382) (lf 14832607389) (lf 14832607389)) (node (lf 1663171) (lf 136354072559706) (lf 1663171) (lf 1663171)) (node (lf 16175128745) (lf 1004418178912763974) (lf 16175128745) (lf 16175128745)) (node (lf 3408159) (lf 14765719644) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 1135009369000722448) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967695) (lf 1004384089891045384) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 846751500763168776) (lf 1974385) (lf 1974385)) (lf 3293523))) (node (node (node (lf 1269899) (lf 107214866432024) (lf 1269899) (lf 1269899)) (node (lf 30239992635415) (lf 8043708243428550230044) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 122609505796132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16711884985) (lf 14764703780) (lf 16711884985) (lf 16711884985))) (node (node (lf 14429642887) (lf 14228676692) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 9150404811357684154414) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600452128) (lf 118759201955890) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958111) (lf 8117504234619358806058) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 131952334995552) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 9150666024534118629430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 990902975072010314) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 9003074058645175894072) (lf 3326251) (lf 3326251))) (node (node (lf 11342766217) (lf 131948912312336) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434513) (lf 1004411577682149384) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 108860778528776) (lf 7852679219) (lf 7852679219)) (lf 3473761))))) (node (node (node (node (node (lf 155659) (lf 3195235) (lf 155659) (lf 155659)) (node (lf 58827026571307) (lf 10469212184) (lf 58827026571307) (lf 58827026571307)) (node (lf 16174948559) (lf 945830694914506760) (lf 16174948559) (lf 16174948559)) (node (lf 16443662515) (lf 120955406614536) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 119859854393368) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 981870487116922908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 120952655151140) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 882806686598234148) (lf 8255135803) (lf 8255135803))) (node (node (lf 31338296188949) (lf 786467) (lf 31338296188949) (lf 31338296188949)) (node (lf 103916399599773) (lf 981880382721572910) (lf 103916399599773) (lf 103916399599773)) (node (lf 942181) (lf 882810542673657912) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 14496972850) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 92361661284368) (lf 1826967) (lf 1826967)) (node (lf 5436383241) (lf 1135009369001033786) (lf 5436383241) (lf 5436383241)) (node (lf 16846250187) (lf 1098989367538212938) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 8117504244514963456060) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 12214255640) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 1004393986301149204) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250566740) (lf 9003001974662858768392) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222791) (lf 89620667432988) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136297) (lf 116559507521576) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 12819185706) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 1062970465587003428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 981884785264377910) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 138550948364346) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1004410481660166204) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 129754989428796) (lf 3162371) (lf 3162371))) (node (node (lf 12886220956) (lf 864783491727163408) (lf 12886220956) (lf 12886220956)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 990907379560972370) (lf 16980484331) (lf 16980484331)) (node (lf 3440961) (lf 8707809073069113884752) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1135020364117164056) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 1004418175557320724) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 120956211920916) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 963877533915988008) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 12617244732) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 7231970444888118886438) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 927847087293972544) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231151800) (lf 119860995244116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 990899676537126980) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 120959835799626) (lf 3375385) (lf 3375385))) (node (node (lf 56628003282983) (lf 14227767312) (lf 56628003282983) (lf 56628003282983)) (node (lf 1941701) (lf 1135026961187078234) (lf 1941701) (lf 1941701)) (node (lf 7449731119) (lf 1062970465587028060) (lf 7449731119) (lf 7449731119)) (lf 3162443))) (node (node (node (lf 2751668233) (lf 113260637044752) (lf 2751668233) (lf 2751668233)) (node (lf 837769598262853778) (lf 113260167282716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206597) (lf 122607492284452) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756623416) (lf 909820588183601188) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 116558702747794) (lf 13087653934) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150619963546) (lf 1135001672419639340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053717661) (lf 16375513183) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105591) (lf 129753781469226) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 116559172075604) (lf 221207) (lf 221207)) (node (lf 14295801989) (lf 136355548954736) (lf 14295801989) (lf 14295801989)) (node (lf 16712081577) (lf 990900776048754758) (lf 16712081577) (lf 16712081577)) (node (lf 3195173) (lf 134156257230956) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 1135012667535654928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297862) (lf 12818907144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657395039200706640) (lf 91268592222216) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 1116978477548142616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 122610043125768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 972878683709046792) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286277) (lf 138549404860440) (lf 1286277) (lf 1286277)) (node (lf 101717107859607) (lf 1080949679992864796) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 134155384815652) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1098979471933243428) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598996) (lf 16107462768) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472877) (lf 12214599734) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 1004411580903374904) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 111063023042616) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 105557411430416) (lf 1318945) (lf 1318945)) (node (lf 58829979607051) (lf 9298113881832055013440) (lf 58829979607051) (lf 58829979607051)) (node (lf 1941613) (lf 1004418179583852624) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 972891881875308612) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 14227767320) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 1004400583371014164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 91269397528596) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 878296496611885096) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023577) (lf 131952670539816) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 909832139498405930) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 8707628905994274553894) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 119859653066816) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 990895278490615868) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 115461874925636) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 11543085072) (lf 352291) (lf 352291)) (node (lf 15906463941) (lf 9150666037728258162766) (lf 15906463941) (lf 15906463941)) (node (lf 16980517101) (lf 1062972121699680338) (lf 16980517101) (lf 16980517101)) (node (lf 3547567) (lf 8707854109065387671632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1117012562409111576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 990873288258060308) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 972891878654083092) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 11543085091) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949019) (lf 136350985551916) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057693) (lf 14966898758) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 8707709970787567370278) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638229) (lf 1135012670153392192) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 138552693194836) (lf 1597507) (lf 1597507)) (node (lf 1892519) (lf 1098986069003329604) (lf 1892519) (lf 1892519)) (node (lf 3522841) (lf 120960238452816) (lf 3522841) (lf 3522841))) (node (node (lf 56628540203047) (lf 16107044880) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 1135039055815114848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194287) (lf 1099008066416705644) (lf 16175194287) (lf 16175194287)) (lf 3440975))) (node (node (node (lf 92368171745412) (lf 138549404860432) (lf 92368171745412) (lf 92368171745412)) (node (lf 8929061901273685835922) (lf 10469769244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 122608700391460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130745) (lf 12616957988) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 105564793733166) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 1004410480989077554) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 7453313361573549899818) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6912925767) (lf 837769592691966006) (lf 6912925767) (lf 6912925767)) (node (lf 136354878750888) (lf 1099000917913403462) (lf 136354878750888) (lf 136354878750888)) (node (lf 3326245) (lf 8117414170323392626744) (lf 3326245) (lf 3326245))) (node (node (lf 31338833174565) (lf 1117005965339246608) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 860288693024784392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177937) (lf 6936741458422261956616) (lf 16175177937) (lf 16175177937)) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 92365419511832) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222074355730) (lf 1062972116733624328) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159701) (lf 972885280778911752) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9298275991627431346204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1004410480183771174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 1098986069003108388) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 16912769148) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730668) (lf 105565599039546) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925351) (lf 1004418177973239864) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 120958627840056) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830173) (lf 10469212176) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 1135012667535917120) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 110016824881924623630630956) (lf 990906273606893648) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359035) (lf 1098997069488488516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (node (lf 129754989961386) (lf 16107044888) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995624981) (lf 891817739512496148) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513108) (lf 97866467393556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035389081661512728584) (lf 11274838056) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 136901614297257) (lf 927833888658145320) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675162) (lf 118758665084970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 107763280150566) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237069845) (lf 954865386523361338) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601592) (lf 138551351017536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 909834883244310596) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 134153572876356) (lf 3440913) (lf 3440913))) (node (node (lf 1466531) (lf 1080958476085461008) (lf 1466531) (lf 1466531)) (node (lf 1941707) (lf 9298140914424935563348) (lf 1941707) (lf 1941707)) (node (lf 16980484269) (lf 120960776134748) (lf 16980484269) (lf 16980484269)) (node (lf 3293509) (lf 8707854110164899299410) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 107213658325008) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 138546787385368) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1098983322371915796) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 1098997066267262996) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 9150404810258172526636) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 14094426194) (lf 14832853205) (lf 14832853205)) (node (lf 1056891) (lf 8707854085975643488294) (lf 1056891) (lf 1056891))) (node (node (lf 12684861589) (lf 981897981551394894) (lf 12684861589) (lf 12684861589)) (node (lf 680003) (lf 138552827412566) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 936857580520210502) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 120960372670546) (lf 3490077) (lf 3490077))) (node (node (lf 96218610196615) (lf 1116992771199516688) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300559) (lf 14497079391) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 972858892499451912) (lf 16040911023) (lf 16040911023)) (lf 3195219))) (node (node (node (lf 5033287691) (lf 1335320) (lf 5033287691) (lf 5033287691)) (node (lf 31339772698647) (lf 819740900531290140) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 122609103093796) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641107641) (lf 13959299108) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159251) (lf 13087801408) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 136351119769646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 945860937054306354) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 7674728333653995716650) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 119857706958938) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 981884780768084022) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 118760813355082) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 1062968271664152632) (lf 3424553) (lf 3424553))) (node (node (lf 1333088032240467976) (lf 1135023662652096528) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465169) (lf 1004410478170505224) (lf 5436465169) (lf 5436465169)) (node (lf 7986913395) (lf 101164197019656) (lf 7986913395) (lf 7986913395)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810658) (lf 94564442800152) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361361107) (lf 105013292859412) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582389332) (lf 8707800026287440527368) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723143) (lf 864780749122306076) (lf 5301723143) (lf 5301723143)) (node (lf 35737953558569) (lf 100066832859176) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564376788) (lf 1004418176765280294) (lf 14564376788) (lf 14564376788)) (node (lf 68727732019293) (lf 118761215098916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107389979) (lf 927841589735833654) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898615964) (lf 119859250413626) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990891) (lf 1062972119954849848) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 108864268189756) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 85768349646864) (lf 4362346513) (lf 4362346513)) (node (lf 13893197963) (lf 9298113889528636407886) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314358828) (lf 1099000918584492112) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522875) (lf 1062968272603676742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 11142112669538808283150) (lf 1080963973643681816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045637) (lf 936853735786283028) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 108861583835156) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570207763) (lf 837761900606865448) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 102266124582956) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555817045) (lf 1098983323848310826) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653501) (lf 120957419880486) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280084) (lf 102265520914490) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 13825212494) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876165) (lf 945863680263340100) (lf 1876165) (lf 1876165)) (node (lf 3178773) (lf 129755660517446) (lf 3178773) (lf 3178773))) (node (node (lf 10773348921001831055364) (lf 12214255632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1810641) (lf 9298140915524447191126) (lf 1810641) (lf 1810641)) (node (lf 7584211047) (lf 129757339123820) (lf 7584211047) (lf 7584211047)) (lf 3227975))) (node (node (node (lf 13745036271621) (lf 100066497314832) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816619585683) (lf 95667980976156) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510599237781) (lf 122606686879780) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 936839987327189028) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 94568939520044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 8855364991469339918380) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 14765514844) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 108863060230186) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 1080977173353726030) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 138553095848026) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 118760544919622) (lf 16711999657) (lf 16711999657)) (node (lf 3440927) (lf 15839461484) (lf 3440927) (lf 3440927))) (node (node (lf 127005875364007) (lf 927847081589604368) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 105012487553032) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 936823494652755976) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342675))) (node (node (node (lf 1400971) (lf 105564055535640) (lf 1400971) (lf 1400971)) (node (lf 65424633258023) (lf 927827291588378652) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248573974) (lf 122609640030244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812229816) (lf 15838576676) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905047) (lf 14362632278) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 7822257252446690033710) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695200) (lf 990896933328093234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 101167015591986) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 131954482479200) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 864793389479493690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 1062960575552520266) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 972885284268572732) (lf 3359023) (lf 3359023))) (node (node (lf 12416524425) (lf 136347495694352) (lf 12416524425) (lf 12416524425)) (node (lf 7584096337) (lf 1004413776705437704) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 111059801817096) (lf 7718199347) (lf 7718199347)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438613270539) (lf 864776894657298456) (lf 32438613270539) (lf 32438613270539)) (node (lf 16107839694) (lf 1004418174752014344) (lf 16107839694) (lf 16107839694)) (node (lf 16577880275) (lf 129751499767816) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286283) (lf 13087014936) (lf 1286283) (lf 1286283)) (node (lf 101717107957927) (lf 8855419025868775440412) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 129749620613156) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 936849882931986468) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 1335392) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021037) (lf 102266795671606) (lf 139100906021037) (lf 139100906021037)) (node (lf 942187) (lf 882806688410271800) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 103366441533496) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 94560952975376) (lf 1564815) (lf 1564815)) (node (lf 180325276237832) (lf 8043708263219759530048) (lf 180325276237832) (lf 180325276237832)) (node (lf 16846250155) (lf 1099000918181838922) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 8707800054874742849596) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 12482723864) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043744303020015894674) (lf 860280997248581652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028083) (lf 9932406804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 107212853477404) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 117659019165736) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 860285396771553322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 1099008059235991588) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 100066497658934) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 113262583201856) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 945860937725395004) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 134153036005436) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 927833887449874448) (lf 1335331) (lf 1335331)) (node (lf 14027415749) (lf 1080977167783559246) (lf 14027415749) (lf 14027415749)) (node (lf 139104396091621) (lf 990907373118521426) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 990910679236706384) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 1135023662652096536) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237843) (lf 118760074805268) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798679) (lf 129752305074196) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 981877088682983464) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 119858310889516) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 13154902084) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 7453331373773036159014) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684861595) (lf 981890282822516800) (lf 12684861595) (lf 12684861595)) (node (lf 9445602264933595545760) (lf 14227865684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1958119) (lf 1062957271447494724) (lf 1958119) (lf 1958119)) (node (lf 3424537) (lf 134153975529546) (lf 3424537) (lf 3424537))) (node (node (lf 30239321546759) (lf 14362001424) (lf 30239321546759) (lf 30239321546759)) (node (lf 1941725) (lf 9298239996915272777818) (lf 1941725) (lf 1941725)) (node (lf 16175194347) (lf 1098999268176199772) (lf 16175194347) (lf 16175194347)) (lf 3244363))) (node (node (node (lf 92368171745412) (lf 117660831105040) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376620322978) (lf 116558702215196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330671253) (lf 122607894986788) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756607032) (lf 936842186350477348) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 116558232961156) (lf 878301994572759086) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 9298276000423524368428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 860288695843356722) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 134151828045866) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 116561319559252) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 138554572243056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549855972) (lf 1062958370959122502) (lf 136355549855972) (lf 136355549855972)) (node (lf 3227941) (lf 8117414167024857743410) (lf 3227941) (lf 3227941))) (node (node (lf 8486322021408760414342) (lf 981897974504865808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8191291231262545068174) (lf 14966390792) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194349) (lf 7674593206973476683784) (lf 16175194349) (lf 16175194349)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 1134992876326060056) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 990896930509520904) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 7674692286165279014920) (lf 16309182643) (lf 16309182643))) (node (node (lf 1417349) (lf 138551552344088) (lf 1417349) (lf 1417349)) (node (lf 135802102669479) (lf 1116978477548699676) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 12819152934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 936852081955274788) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598984) (lf 16107724912) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139101174472861) (lf 131953610063926) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 909832140437930040) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 114361557975096) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 6442647568) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 9150566950839874437184) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 118761216008272) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 8707800059272789360708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 12684992683) (lf 14362001432) (lf 12684992683) (lf 12684992683)) (node (lf 1744981) (lf 1004403881905946644) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 7231871355800711905300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035389081661512728584) (lf 878297596123529256) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524279021593) (lf 136350717116456) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733439131) (lf 945860936517435434) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 97867675353126) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 12885688384) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1062952873400983612) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 14497120324) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 864785690750451728) (lf 417827) (lf 417827)) (node (lf 1663173) (lf 963886874932985940) (lf 1663173) (lf 1663173)) (node (lf 139104396091565) (lf 1098993770618060882) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 9003074071839315427408) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1135026961187029016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206611) (lf 1062954525352886292) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 8707800032884510294036) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 11544059948) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 138550008840236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 13960208464) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 8707745999584586399782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 954876383787122766) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 14362083414) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1099000917779185732) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 129756331606096) (lf 3375389) (lf 3375389))) (node (node (lf 88859811084653856798556166) (lf 16643981328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 1135043453861691488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 81372987424776) (lf 16040943823) (lf 16040943823)) (lf 3457359))) (node (node (node (lf 11275411590) (lf 89620666875928) (lf 11275411590) (lf 11275411590)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 108864469516324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249018101) (lf 13153894436) (lf 17249018101) (lf 17249018101))) (node (node (lf 3691192343) (lf 12483584058) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 116559910174766) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 891810589130145842) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 8707691958588081111082) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 117658683703382) (lf 1319067) (lf 1319067)) (node (lf 5839052807) (lf 864791190456238134) (lf 5839052807) (lf 5839052807)) (node (lf 136355549855912) (lf 936859779543466058) (lf 136355549855912) (lf 136355549855912)) (node (lf 3162407) (lf 8707709980683172020280) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 1135020364117164048) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1004403881100640264) (lf 1712209) (lf 1712209)) (node (lf 17248952529) (lf 7674611221371986198536) (lf 17248952529) (lf 17248952529)) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 11543085080) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953392339) (lf 1098983321566609416) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 8117450172732132589576) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 94569274638376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1004411579695415334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 936857579513495588) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 16913031292) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 113262180548666) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 118760075100216) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 129754720993336) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214797329) (lf 837755296490422288) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 1062963868517261392) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 9003074065242245660740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 16643981336) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 891794096455729172) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 101165002326036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1225023081257508872) (lf 13087604776) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 136902151184553) (lf 1116985074618466344) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029609626) (lf 990896932791222314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 108862791794726) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 954870335869190202) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 116562057658446) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 1004413780731969604) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 114362497499206) (lf 3457297) (lf 3457297))) (node (node (lf 55528357437477) (lf 1135001672419213328) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832771269) (lf 1080980466318442580) (lf 14832771269) (lf 14832771269)) (node (lf 9298240007368016167084) (lf 120960775348316) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342661) (lf 1098999269853921372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 94568939094032) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225878470707) (lf 1135043453861691416) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319253) (lf 1098959680724262932) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 8707854076080038838292) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 837764099630121004) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 864785692898099244) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 1769663) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 101166478721066) (lf 1056887) (lf 1056887))) (node (node (lf 14832345237) (lf 113260637192270) (lf 14832345237) (lf 14832345237)) (node (lf 1614019) (lf 14630518874) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 945864786217418822) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 129756465823826) (lf 3522845) (lf 3522845))) (node (node (lf 127005338443943) (lf 864793387331960848) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967751) (lf 860268901815189512) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 765686706262540296) (lf 16040714415) (lf 16040714415)) (lf 3227987))) (node (node (node (lf 5033517067) (lf 548888) (lf 5033517067) (lf 5033517067)) (node (lf 65424767508519) (lf 837755299040804892) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 114362027737124) (lf 1761367) (lf 1761367)) (node (lf 17249018073) (lf 14093533220) (lf 17249018073) (lf 17249018073))) (node (node (lf 14429642899) (lf 13825761358) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 138550143057966) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 7674737340853250474026) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 119859854442586) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 1116992771199860790) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 118760812568650) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 8707854095871248138296) (lf 3162411) (lf 3162411))) (node (node (lf 1333096278779019272) (lf 119853210615824) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 62128917192783) (lf 891817738707189768) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255348851) (lf 103363220307976) (lf 8255348851) (lf 8255348851)) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 1116987273641295896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410819158163) (lf 81370236092436) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250681428) (lf 8117513223126915891208) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558553) (lf 102265856147496) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354006221012) (lf 118758396649510) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889558109) (lf 990906273405468708) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537361555) (lf 927848737836482614) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 12483035194) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1098983324787834936) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 114361826410556) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830161) (lf 1134992876326060048) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 963883576398102606) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 118761350226002) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 972891882277961802) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 105559559241752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 936830092729516052) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982748884) (lf 114359142055956) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3422740499) (lf 878304193193394216) (lf 3422740499) (lf 3422740499)) (node (lf 136351858475176) (lf 105564659515436) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 12819251250) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 129753513033766) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10478164998020239958042) (lf 107214866743354) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 141300197728441) (lf 131955220676686) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 1004418178778546244) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 134153707094086) (lf 3277077) (lf 3277077))) (node (node (lf 10773348923200854310916) (lf 12482723856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1941713) (lf 1135024762163822678) (lf 1941713) (lf 1941713)) (node (lf 7584211023) (lf 134154915668084) (lf 7584211023) (lf 7584211023)) (lf 3375433))) (node (node (node (lf 22541666230281) (lf 107214597963792) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213631667) (lf 100066027552796) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771141) (lf 122606955348004) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693423836756623476) (lf 1062940778772611108) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 117108525670547) (lf 1080958479508570156) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010609527555859234970) (lf 9298086849239174463532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 14967079004) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 114360618450986) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 1135020366734786638) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 16107044960) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 118760544133190) (lf 16712081637) (lf 16712081637)) (node (lf 3490079) (lf 16376332404) (lf 3490079) (lf 3490079))) (node (node (lf 127005338427527) (lf 105559559241744) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 74773166325768) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792662171728) (lf 990866690986508296) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3424597))) (node (node (node (lf 1663115) (lf 113262784528408) (lf 1663115) (lf 1663115)) (node (lf 65424633258007) (lf 8043735265026314502172) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 14497079332) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 16375513124) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 14362894422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557187757) (lf 9150449847353957941294) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471084095471648) (lf 1062954527366152242) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 103366038880306) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 138549404860512) (lf 1826971) (lf 1826971)) (node (lf 5436399685) (lf 8043708259921224646714) (lf 5436399685) (lf 5436399685)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 7674737350748855124028) (lf 3408175) (lf 3408175))) (node (node (lf 101166412513416) (lf 138546787385360) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223377) (lf 936853734980976648) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 114358336749576) (lf 16577896691) (lf 16577896691)) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 981870486713761816) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 118760074706952) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243))) (node (node (lf 1417355) (lf 131952334995480) (lf 1417355) (lf 1417355)) (node (lf 101717107957911) (lf 9150566931048665137180) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 129757338239012) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599019) (lf 118759604289572) (lf 16980599019) (lf 16980599019))) (node (node (lf 84626873552489231146975240) (lf 786499) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 105565330604086) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 1004410481391730744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 107764488110136) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 196624) (lf 1826959) (lf 1826959)) (node (lf 180325276221448) (lf 927847082797678656) (lf 180325276221448) (lf 180325276221448)) (node (lf 15772246187) (lf 945870283775557712) (lf 15772246187) (lf 15772246187)) (node (lf 3195187) (lf 9002947960054632546364) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 12885426200) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929188018558074372242) (lf 12819005460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 828743699055018004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892968591) (lf 1134996726765027356) (lf 13892968591) (lf 13892968591)) (node (lf 35737953443865) (lf 119858042454056) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 860288695306485802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 93469628776486) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 107214598307894) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 116561118134336) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 1004418178241675324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 92365419511824) (lf 303139) (lf 303139)) (node (lf 14832771275) (lf 1117005965339394126) (lf 14832771275) (lf 14832771275)) (node (lf 16175177957) (lf 1062964973599031378) (lf 16175177957) (lf 16175177957)) (node (lf 3506497) (lf 1062968273274765392) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 1135024762163740696) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 118757188689940) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 134150351650836) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1134999476013858856) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 11543511084) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 13154115652) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 7674692302657953431590) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345243) (lf 105564055797824) (lf 14832345243) (lf 14832345243)) (node (lf 1153027620231151776) (lf 131955623329876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2023655) (lf 1062972120760156228) (lf 2023655) (lf 2023655)) (node (lf 3473689) (lf 115462680232016) (lf 3473689) (lf 3473689))) (node (node (lf 56628540153895) (lf 14630469648) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472298791108) (lf 9298276025712291807322) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175194343) (lf 1099008064269221996) (lf 16175194343) (lf 16175194343)) (lf 3293515))) (node (node (node (lf 9195012228) (lf 10939531280) (lf 9195012228) (lf 9195012228)) (node (lf 1089971177395601554) (lf 117658213859356) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 107764957872164) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130805) (lf 11945787428) (lf 16712130805) (lf 16712130805))) (node (node (lf 954848892909928580) (lf 878304193596047406) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 1004403883919212594) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105567) (lf 7674647268860702900266) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 1080980471888609364) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122792) (lf 1098987173548294214) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3260709) (lf 7748515314347014651954) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707295297670) (lf 113256140750864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297806) (lf 860285394489851912) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 93467615510536) (lf 16175194321) (lf 16175194321)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 96218878664843) (lf 774711497837576216) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 990866691188293640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 972880882732335112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1417373) (lf 756694358065217564) (lf 1417373) (lf 1417373)) (node (lf 7010591510958326464662) (lf 1134992876326617116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 14966636582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 936856480001851428) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345582600) (lf 16644333688) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139100905906333) (lf 136351656640566) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876163) (lf 1004413779926663224) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 115461069619256) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830097) (lf 136347495104528) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 1080969471202164800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 118761215221840) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 972892981386952772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 14630469656) (lf 15906218155) (lf 15906218155)) (node (lf 51132995625029) (lf 882786897200971796) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 7305658332095684329492) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1225023080250851336) (lf 11274616867) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106115288719529) (lf 138549740404776) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 1004418177033715754) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 101166210285606) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 891820484734795844) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 120959433146436) (lf 3375377) (lf 3375377))) (node (node (lf 1368227) (lf 927836086473162768) (lf 1368227) (lf 1368227)) (node (lf 15906611403) (lf 981901273442500692) (lf 15906611403) (lf 15906611403)) (node (lf 16175177901) (lf 1098993765584724050) (lf 16175177901) (lf 16175177901)) (node (lf 3227973) (lf 990910679370924114) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 10938941456) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 131948912312344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 1062930883168428052) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 972892978165727252) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 11543273516) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 7084369473998944649260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 13959422032) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 8707773021182350671910) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684894365) (lf 963883583041880142) (lf 12684894365) (lf 12684894365)) (node (lf 581699) (lf 131955757547606) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 909835982755938374) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 134154378182736) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120682653817520134) (lf 16912449552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 9298276037806919712880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 6789068426640514777096) (lf 16040943791) (lf 16040943791)) (lf 3490127))) (node (node (node (lf 11275411588) (lf 94568939094040) (lf 11275411588) (lf 11275411588)) (node (lf 31339772796967) (lf 136349911810076) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 108858027065380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114393) (lf 13288128548) (lf 16712114393) (lf 16712114393))) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 11677728814) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 1004411580500721714) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 8117414162626811232298) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 117660831187030) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 8855301946572114755638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549839528) (lf 1004417079669555274) (lf 136355549839528) (lf 136355549839528)) (node (lf 3211559) (lf 9002857885863061717048) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174537) (lf 981901273039798288) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223439) (lf 882810539452432392) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731837136) (lf 8707628889501600137224) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3293533)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 129205167055019) (lf 819749693805658136) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 1098953083654496264) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 972886380290555912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 819744752848519196) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 9297933724652820332584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 936839988334166054) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298289549712696230074) (lf 936859778536783908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127827) (lf 837769597188259894) (lf 6107127827) (lf 6107127827)) (node (lf 9298023808194401632412) (lf 116560715481146) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892547) (lf 122610043519032) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 134152767569976) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346521) (lf 864776894657298448) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 9298239982621621616704) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314407980) (lf 1062972121565462608) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 972891882009526342) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 16912449560) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 1004411578487455764) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863572) (lf 103364025614356) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1204243) (lf 819747502097350696) (lf 1204243) (lf 1204243)) (node (lf 105565532897448) (lf 95669054717996) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956382669815962) (lf 1062954526829281322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 114360350015526) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478020867438799962132) (lf 963872585778118714) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11806492703664705601568) (lf 117661569302606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941733) (lf 936856481008582724) (lf 1941733) (lf 1941733)) (node (lf 3490065) (lf 14497136710) (lf 3490065) (lf 3490065))) (node (node (lf 10773348923201055662114) (lf 11677319184) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15906513093) (lf 1135023662652194900) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 129756869156972) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 9003074078436385194076) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 1335312) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 92369446043676) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510599237829) (lf 1099000914557960212) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 11140382756) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 864785697394393132) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 9150449846254446313516) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 1769567) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 103365502009386) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 113262784675918) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 131956025983066) (lf 1630403) (lf 1630403)) (node (lf 16712081639) (lf 945864779774967878) (lf 16712081639) (lf 16712081639)) (node (lf 3359007) (lf 134154512400466) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 102261024309264) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858267791) (lf 666607518017028104) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 9127100424) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277139))) (node (node (node (lf 1171595) (lf 1597464) (lf 1171595) (lf 1171595)) (node (lf 65424767508503) (lf 864776896805077020) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 114355585286180) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018041) (lf 1769508) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 7822239238048180518958) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 118760075051058) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7674755355251759988778) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 1135007169977778230) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 122610043666506) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 9003002001051137835064) (lf 3309867) (lf 3309867))) (node (node (lf 12416524455) (lf 1135026961187029008) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412305) (lf 891787499385962504) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 107761266884616) (lf 7852679251) (lf 7852679251)) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 11677319192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 122605478903828) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316500) (lf 990910674404868104) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222795) (lf 981874339434151964) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023607) (lf 105564391079976) (lf 66524816023607) (lf 66524816023607)) (node (lf 16644776150) (lf 1062940778773078054) (lf 16644776150) (lf 16644776150)) (node (lf 68727329366109) (lf 1062963868517138468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 954870335600754742) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 131953878499386) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1099000916973879352) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 14497054780) (lf 17248952513) (lf 17248952513))) (node (node (lf 6510092321) (lf 774711497837576208) (lf 6510092321) (lf 6510092321)) (node (lf 14698504331) (lf 9298122896727891165262) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 118761349439570) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 972892982192259152) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 1080969471201902616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 1004417076045676564) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 115458653700116) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 864783498371137576) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780456) (lf 113261241024556) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555816989) (lf 12819300408) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 134151559610406) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361557) (lf 1080966176089964602) (lf 10537361557) (lf 10537361557)) (node (lf 141300197728417) (lf 136353267253326) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443547845) (lf 118760409915460) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 114362765934666) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 12885426192) (lf 1368103) (lf 1368103)) (node (lf 15906611397) (lf 1080983764853325914) (lf 15906611397) (lf 15906611397)) (node (lf 7584210991) (lf 134154915053663) (lf 7584210991) (lf 7584210991)) (lf 3424585))) (node (node (node (lf 1677860873) (lf 102265520603152) (lf 1677860873) (lf 1677860873)) (node (lf 133602945163411) (lf 102265050841116) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311307415701) (lf 1564708) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070710259515448) (lf 11408850980) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525670533) (lf 1135001675037114412) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029098) (lf 1080958476085887020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353237) (lf 15839256684) (lf 16980353237) (lf 16980353237)) (node (lf 115457138689183988937637950) (lf 14496907306) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 963886881576763476) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 16643981408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112361) (lf 122610043633734) (lf 16175112361) (lf 16175112361)) (node (lf 3522847) (lf 129757136912476) (lf 3522847) (lf 3522847))) (node (node (lf 6715398561535624495238) (lf 1080969471201902608) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717199) (lf 122604673597448) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242064) (lf 1062924286098178056) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359063))) (node (node (node (lf 11476787339) (lf 117658683621400) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 954848889352650780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 14496292900) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615707) (lf 936846584397053988) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 14631067738) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557187741) (lf 927837187193028654) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450596896) (lf 1098983324385181746) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105473) (lf 107764085456946) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 138551552344160) (lf 1237135) (lf 1237135)) (node (lf 4765294601) (lf 1080966172667281466) (lf 4765294601) (lf 4765294601)) (node (lf 16040943819) (lf 1062972121162809418) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 972886383780216892) (lf 3457327) (lf 3457327))) (node (node (lf 1400875) (lf 1117024657037197328) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 936823495659749384) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 115457848393736) (lf 16846332147) (lf 16846332147)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p29430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc7e142638366098a133c1b304cd10ae1ad842a884b0d6c21241df835e077a1bdc35706f5125627a8494892713d4249449189ea1242147c32b051d0a4e19582928c7b027c31e4fc986523f22135c1b304d509960d9826484d306cc1344221836208821bcc35706f10dd61ab837486ef0d5c1bb442986b610a2246c4f50919123e27a848e86870c9c1a14345864e0d121a0c32706813f2e2e48fca896f13cc25b44b389e612ca258c4f3096112d627984b4a1530d6c85450938362424a292c525216941de0d09076a01b13d4806503d836640f280dc32b2035165e0d78596a1e714e431a50f19cfa110473650ef822604f2876c10b21d71fdc3a2c8310e8909360ef81e50a9e0932874c0c701cd439e0c386fc8eb31d640b550e58a2a18d23b9c8310ee51e3e418878ea1c7187c3d98826a1c306841a350df8e7e209a86ec59d0b4a149a123c6fd048e062286dc0a3013e008a86cc517002e078a86bc4eb0e2613ea86ac2eb21a9393e7278439086a3922727ce4f08823e3a213c35b084d435626490b8a1a7044c09d50d18a6e15aa867c1930ffe04ec3aac7ab0ea942e60cf90b8a19b046c34184090949432e34582dea193415409c44ff89d613fa1b2c03706c9431e2a5856aa18b171c2e28526a1871fdc417c831105d43062758193099213ea85fc6e30dd61b1a213c60d084d11be1ad835508dd42f638b85ad0d9142ee7998e47086e3d5a213c0d1084d42e6275871309f641347e350b786b2161c29350b58a2e005c0f242e186520b82859c04700c91de63ce8778a163031c21450af801e005c03250ad80260192855c04703c942a627984f50845429e2a9854f0df9429610682de84af06b412b50a386b6031c21350a18d160b82821c7172085427e38c8344a13b0d6c213509b806a01aa84cc3570a920de27f4c1af0a9607823bdcfe90ef5425e04a823e85c70ca4171509586521a2c17150938b0e020c10f424f865a093a848c32703420d02847c24b0ba7174c2e78526a11b42348478b0705562c3a847c29d054a2cc2846ca3514460a7c513508b8e061a9a1c8c3510aee0e44105c1ab00ea082a844c6370c0211aa843c52d06bd1ece3f887b28e7f1fc439f47d78a66069c3eb87d1102620dc3b3882103760ab430f50858d86388e22c86368e831e743a04e1d9c3a388c21a8e14a107144c28a86969f9b142c28686968de315547e641dd8de21bb40ee8250a1031c64366507f8802067483ec09520f71fe439ac81b0e6a02c283cc5bf064a025411e5077861a41d638c8346866f1c1418f819f05ee0cda839c5bf0b1e177a838c707066941be275870f080213f281bc52b005240da7f2c52b1fc941b63ba87609f2b417438a86fc9d2719ac33b86fc8f0b20dc3c24e919d2214cc2978f949d233a442958e929d6739b40f68eb2a0d70344215427f864609fa824c31f20913b9e0d581ad1dcd41a61428fcca0cf008c7e9825f0525419627a8fd5004604740c4506390861dea830c4eb09fa04e482fc7f50e9f20f43a7505d8d0e1a14293505b9ce63adc0f68dfc83c706bc0f14fcd835e3f321a4c3270e3a0ac41a4505983da3a7a82bc327069141560b280b0a0a716fc2f043e789ee029c1f350518d1a106c259504f89d6067c82484fd209b1e9c3fdc7fd0ff5412e18586c8a093067c19c504780723fbc011504586521a4c821c5c50df9410627983290d2a1bf281fc62d0d9540f630680d104cd2036283880d0b3140ee22080b901b540e62e585eea06f069c81ac22b037940ce01c815301c140c634586fca05f1c5c363502d901e1d92815c6890d8d1d0e3ef88430e8520364068837100140a634f843f0c41409e2b98594a04b024409f81490311408e0228043000e407c16b8188a0431ebc407c82b101d407e0a78090a03b1a8431047298e522094310501b8cb203ec14947c38f8620dc3d650198022002403350178a6200bc220835ea02b17a42f286fca027182c34a8268a02310e405d80daa01f14cc0de500d8cb203ec248500b832605ac27d875710861fca804c0db200f1d9c39ec8130e794016333866d0df9400e0778641200304347ffc6630e921ff44194ffd88063fee2e485ee9ff305c40b7824f0de60a527fbc5cb049d1e363c68843105903a634484b281c703a400580e280df01ec048406d80de001c0364ff58aca166e33486750df9165e2a581f70516013c0f245018b3614042cb4ff39fde03827f8c5730b313fbe06180c103110f9e2ea83e69fdb0cb412646d189ee17541f546cf8d9e1b843684feb89ee0f9a7f4c84310291ede41b87c28e4b1c943db4fe787860ee474f4e638aea15cc7314775906e1dd27f2c6a10b313f8e048801901c11ee639487d68f131ca43c447278e4e1ee2396c7c510561f521c8c3910e5a1dda41cc7c3106e20323e3c7030bc11dbe41c876e84930cb4124472d8e5a1f1a7f0c45f1fbd1db641b876c9fbf0d541b24fdd818e112c0734fdb816a3f663fc8fd790361cd27eac0f501f2008a7e9c0f701e6008a1a3c327068d3f46344812309653f3e04a80b29f9b014c0f24fcb89e6100c1cb83e69f930bfc0d083469f8f0c7c19b4fc5818a099a31ec6e90dca083c12646378c7a143431b4fc3835e090410c41b9834e06e27e0c6e90dc204841704fbf8096013c0c44fbd8072039a7ddc2290456397a7dcc19f0669) (ReplayFast.packedGroup 6 0x45761138ea6a2932d7c5b3870507962ab41f689cd033a100c59f8061012e448605990559fae1fe427f500f96be067438282e7099613f43fa87f90e9e3f5c82a813c902f2cc48908aac8bb7152c0f143cb955a0b9c5b1900f0dfe2d7c1e5914916610f2e2ed8b5f201e1b8437f8b6305ce1c6418482ff16ce2b2c590858f0d0245742ee881d102e1f3c41286a90972131c25e8b4916b2048c25984b5082a0e241cb8b51167e0da42de83caa1df048c25a45db96be403c37f8b6305ce29bc0c985db166245343d387fb22bd176e5af8a6f0326403c37f8b630e322d9c26583fb09fa43bc2ed5161822a1314891c67f094d176e17385daa01f2ab41738b63201e448c1868b310e222d7c8a4c19f1f8e1e9c39b91491399448e5b182e714de448c59881910e2245343d387fb16be457e1fd84fea2b30e5c25a512394de4554891514183264502891cb6305ce403c1808b2116be448c25c84c9097e2d245ac8689228615ba891c1930e1e044c89f84fca24328d416082a71e19403e5b3912122b12056340900f0b7e080440a90630f26448c11e515d880227328adc195146945665b18b670e060b9c537915516be132c0c984fd226e176c59890ef8b1e43bc5655157903a17828aacb6307f62d7a8a9c39722a304b434a84b4a29f035c09d45e3859e07fc7f645dd8bc61b5c2ee514d8322452a2edc7f50ff2209440c86a90db6176a8a5c7111f8d452620080610169451e39b87a6a28b1c4c7e351438b6218c43635141a0de44fe82f813ca2770fdc200913aa27b0fec1f7913b96c62cfc89cc5ab1ff944de3898fc7209a13f289ad1290bc144ce29c856aa26320642f0512f8d1212d2896c5bd06d20f3a87dd0fb016144ae3d4881ea253447427f512196be1c1455682e7146a018c0cc89cd07fa13fc3fb87f90ffe1d147eb87a922422cc405981690342415c14c810ca24f1d243d3512586d20e12891c165059d448615387aaa23f1024252511d8ff6207288dd0a5016544663e4872ea22f172c7f6508f955a28d4036908ea22b17547f651138b8608fa888c53b0a9215aa877c7f50e9e0b9c17e90ef16414426884813ca21f02cc886d0a50bc1442e05a91099fae1d42883c7b90f61441687b87fca2071aa4880c8250fe943fe83790fd9fb202ca87dc097167d1de63bc875ea1f3068482b50f7808601140c4475d800a1d722b3c5370acd3f6e2008fdb20dd43d60b58808a19b02c42ef90a58e72207a84bc01100c9423e4e6805d1bad421e04b80b2a0e72c3c0e08af2a0e339b42988e7ca0cf1c1426590d6a0c310d471c504f8b96092a3cdc79b0ffd410e068860d04d140fe003801301cd091e1968246a04b00e4812503b8656419a805c4eb2015408e0089022849b06bc1265029865a423a80fc19320c113ee38584faa01f1c0c8394ff98a5640a27dcc5332039212618f904e908f13b486648458d0e410a1c8c0750721210e192909690830cb4852483d863e41c241dc34d210d20de38f85ee82e705cc7fc4831805a403a415c033203d206e017903a8ffb00cc03447f18e2a40fa19cc31f067108f6192823c872b0d441ca47e783363f3a27ec4eb09f90a061918280839f06a40e741cd8352073211fc325047d08ee192823a85070c8c14141bb834e06ea0dbc1a7036d06f60d381bc84b306b412c47ab863e3ee219ac31f06690cce18f833286630c7c198435f869a0d7a207c353081d0dbe1a7836e88170d4c205441386a6104a206c3530819129e27684a6879b13c41e6475b8f561d6a3d4c7ab0f511e6e3d5879a8f231eac3c847838f561e0a3a5c7ab0e951ce63d5873882d71ff40b547538ffa1d4a3e7c7fd0f9d1e763fe87e68e6f1ff439b47498ffa1d223b5c79d0ed51e2e3ce878a800b1fc400247ef8fe21fba3ecc7f10fb1206640d88188f9b206c3e647c190361f023bfc81b0efd1f7641887dc8fc320c43f047bf90621efa412c83d10751f9641e87e48f2b20f43ca48079086201a395c8430e551f8e42187e28fbf210c3ef47c990861f223c9c8430f25204e40988248fdb204c3f647eb90561faa3e2c82b0f89200641b88008e4720dc39147d1906e1f4236fc8450dbd202e42486de9013211c36f480790821b7a283c8070a0d201640285069007200c28348019002141a3afc80b0a0d1d76404850682d71d740b5475b8ebe05aa3abc75b02d51cae3ab816a800b1cac00247238e46001281ac1a70a5640d2166c32105990b3e19082ce894b13b4252447989de11e223bc4ef08ed11ee277847a879713c41e543cf89e20f3a1c7c351071d0e4e1a88392871b0d441c6441186a6104286bc4eb09f513e627584f8a197067c86b50b78652432a1b2c35506c903a627980e8a13f0c9c84f50ab835e42aa85ac1b1216d428619490a0a1630d6c85850698aaa41a2837c19d20dd41263899048841715dc10541dd81460772835c60d20d5405e1a69016a02706cc809505189e641427fbc32d1fed3f8629d8fe09fa313747e8424b865a092a128c32d04a10fae27b83ea843306c410c421d8362087210dc1b1043512be27984ae87470d641d14fc583663f121f2c4f707c90f8e27b83e287d313dc1f4429186560a4214ac32b05290a5e195829688470d6c21142e586520b9216fc32905bd0b7619482dc83cb06bc0f241e1835e07820f3c1af03cd087e0d8821e9f87)) (q (ReplayFast.packedGroup 6 0x23c0744af38e2e16b481c40e994de085c59889cd22b61d1c1e58f1d05f20bac5b38b2101d22bcc106909502f23fb42db85cb0baa2d8c59f8711012e28d688680b081d3273453782171662456c5568fd70ff22d7c1e587471e3a0bac59082f916ce1c4c27e84b9099212fc09a8b4916b238f42d9812d01d211543674217939a1d1c1e58b5f146a068483b91bd068e2d9c5b186e1011e2b2c83e858f1e3a2bcc7a682f11642048417182170b6a14f47a786a321f528d64e683cb14de41cc5b1871f068e05b451a8a6f15961d1c1e58f1d05f60bbc5b38b210b56425481c85ef00f6171410e4a3596c6456c5af871f146a464c3fc8fd700be02d28c9d18b16ce16b48d3507394de0f2c5af89cd0e8e1c3c8c98acb1e3a0bec1778b6716421c6451a8347068605b414c909500de00cc01c8dfd1c7a03fc09a90731e95403e807820d068e05b40b891a2a11f1bb4847519394de47545798b5f21f6132c5b385b3232543ee8ad874720de3d2c3fc83b11fae0f9c87d51d596be1c3c8ad8095016246b47eb858b0ff241bc8c58b6723271c648c951d38fbe1fcc27f519d84b6008a08fc1132339047608e811f0045474622584a0a33b0bcc8ce51cf81da04328e6c6dd08f5472e03085dd214a02d28e4c061221d47160909094a36f047406e815a821f43ac087507d8e1e067483e84fea36b1b8c37586cc8e8f27343a38b5f230a472456583cb237a2cc4389915b236e46d41748b6716421a2c38b83cb238a16ac36651c9811e1d1a8e3c2011dad46d638991b4a38b12e4272913705ee2d9a8e1c6510df947062e183cca37f181c37e51bd834246ee38f8346a373170c11e51b7a2b645f28c2cb5f16c61c3c4e6915b230946d68bc8336a3671b9412751b18092019a8d7c585044146b604a85bf219946ae17c87071f8d46a60c79187a31645ae179916a955b0254058474796be29bc3a389cd031e461c5568fd70ff2462c5b387170b56469e8c984f8a317132c38284fc955b100c59f8097155a0184056518796be2d8c4e68a6f0e1e461a807c20d0dc21b941718179211d1d1e5af89cd0e8e2cc4389818f201e2d9c8c584030e2e16ac59f80972326469683d84fca3270f2c25c84bf0d9a1a245ac518b96be27340c783cb16c6462c17a82eb15962c848c98af3012a41fc83784bf01622d64397812d20c642540ff9078a3271a2c2d9820d212a05e41dd908f0dca1b328c5c9cd16c62d7c389818f2315403e0c782f9099644da587c20d04651d1e0c783cb146a403c5b3871906860a641578b0f01da464c5b18403167e017c04b810d0e8e3f5c0565193961e03b4387918ea01f464c51a817102da063c1e584cb0e0a13f43fb8745234a2d8c38f834300be0a64157900f021946961e583bb234e0bec1798acb164241fc8d28af2a34f132c1e58f20a34b08348d1d08f0dda0b8a8d0c4cb022645028cfc113233b1a04167519387960d1c1a086ff2325466e2be821aa32314fc7ef43cb87962d7a8afc70722fd0f2e8af83caa2ff3f1c35488250f410f2e4e683cb16bd440e0e8829502fe3fda5a8c201059d0f2e1e58b310e2606748bf43cba2062d441e5830d0e3e068482b8b6705320abc51a8705232146663f0847a8bc7024c0b285e2a2072d8c5af870f07f62d44881830d1662067c173918aa32f1a240919158a32b44a42ef510396ce2d8c5af870f05ce27340ce91031662462e8bc914aa2071c3c5a883cb05ce2444487830905fe06845658b210b1e1a0440a8af3220612e426384bd16922d64091808b2316415c8c9ca3505320abc8c8cb0f01da463e0ce805f231b13fc875810ca3171b8437284b50966424c20e90db1fd9440e387910320dd4626124824f0b9e087a89dd1310ff141ce0c984b909be13f45a487f701ae41ca5a8cb5116bd403e0768b0e96a32734807918916c61c5c89d89cd201e46245b187170b563ff459f8097201e13ac537818f07960b9c058872f1fae1e4c3fc87a5228a2cc41808b21146a0c84089872b01d603bc0768b51161e13fc32c82af05261b4c12982cca31329bc3878401230f063c8c2ca3520ab017c82a80b4a307025410080b120f24606831872ea2ff0b9c8bed179228945ee7e98294a2f31e9c3fd84fea2ef02741e75175880213fa8b9c695096d45c6173916f89fa1fd43fc874f1fae04f40b2916d80be02b239ac193080241bc8a087f902ca1cd22d4c5a90a4d45ae08984cb22d3064c89f5167880244da8b1c09522933f1c884d1470161423e1068feca0e71d1408547598e9e1d6241fc755107d205e08d8683059d0f2e1e588170e2e423c5af8aad05ce458c2d5907314de0c34183830f16622b2c0cf9169228a1e9c4e6873722cd41ce40b83cb0b561c5c5af8aad1222243c88484b9099212fc5a48b5909e61a248a49143218a431c2b585470dfa0cb41959073191944265af8193102e0f2c2d591630e2e423c55682e7226e2cc4185830115962c840899169139a44248b351699e9a40e42f782270b8a086c76e51638796205c89ec717227a2d7a8a4c4b909921b1c3148b48902f458c5af91491662067c1e58aad05ce45143d38737139a205c8b3c403167e018484351658236129a8a4cb672292458c8078aad03420c9c5af8159139a3d2c25e8b59024628d4668805d220a37f2807d16316ce29bc80789cca2c72d7c8afc3fd1399) (ReplayFast.packedGroup 6 0x1cfc3d98813202e2fbc29d8c071fbe10b42238457180230342fb80bb20221884262841097eb0cac646832d1fd207a40fc9291182a31f42998d5b1fc22fbc5fa8d6703761da43d9835f06fa10ec5fe83bb18193f8660a8c7d0a660cac646832d1fd207a401481bb18fa00a46ad8c150a663234195832d0a96079c00980070ed21ecc66292b306bd356e646832b065a152c0f380071fc2356c603c32b191a0cb47f481f9180d356e1dc8d5a9b1b1a7c9454d5b991a0cac196854b03ce001c7f092911ab60e046c652ad864e423263ecc8d06560cb42a581e7000e3fa40fc929118da4ab46338fe118f930561958c8d065a152c0f38007182a3f846de8013000e119c0724c15998a30546464d5186fe0e0c6a84d67806200ac5ed4c1586560cb42a581e70026001c7f481f91ace30540728461180d4ad623092b18cde12826b3d29125620dfc6b352b3885a0392958c32b065a152c0f38013000e4a441bf8d5b08c20392957c66f0ac94aae1958327180e4aac60a52ad86fe2f6a955c66f21194aa62f585649a130cac1968fe903ee07e45f5929106fe34223bcc5770ef2082a567c2a505562b3a946c32906560cb410d928d04314a9e05f8722a54b1ec42fc92a39026187a923d24715354a86003801301c9352613282630a2a004c0f34ce986520cac6a4927719d14a7e03d8220a53b0ca4196929b8b0e020c1105299a4aa3fe294bc5f90bee33dc2238cf2983700a40138c1aa52b1c8c3b081baa52713c404e816a9313262414f898aa5230cac196928f8aaa014c0f3528d8a2600440f3528b8a5e06f48168ff0a51311f4943c04906f54a1603a857707251b1623e849a862f1b140ac8316a5071ecc1af528182621a6418b527f8c0218ca93ec32906560344306826a972b00f47f04b6f972a0a945b7527b86520cb49324ad395ae0a74569527981b2437c30f52778c06099293ac2eb164549ce00c80e4a4e31a6431d4b31807a2cc2937c6730575495e92b81baa4db14ec7ef526b8a7218e2934c6010d7e18ea933ca6114be0bb4538526580f60862803c02d01b2401c0dd526388fa428a930c47d24bf15241bd525d8bf602fc207525b818e0392517ca2f097a28da1b2c53f08ba0d92598c53f166149660de92578c3e49564098766a4a700f47ef52518a7e0d92927c6c10625493629d8364a497180485852499fb2488a923d24705360a84513524794220a7454f524586421a0440352438e2249060cd9148884314541bc8420a47f06c40d7824a8843108424a51bf8c1646fa91ec6810d51083e01190db041d48ee7f6824f0422075429351c1813a470291cc32d03110f360ce8097079a13fa91bc12d0d2a12ca91ad147067148ce08992318d020b32917c657052d48b638284bd09f948ae3899222a453063c87e522786120d1a912c19d07ee085a911c19d07fa13fa140c64701e20a02910c2b52435467e17d8201233d487e265813ca43b03bc3208478a4371c7482b52198196008a90bc4ff24261e443ff504780f606c48235215898a130c5db513f8326045425f913f21ad482e152920aa4270a9407686430501484607d8494941b12f4506520f83320432906c6410cbd482e076918c8197033c0658188a41300dc035518d8e1606648c6520783ee15aa902c329024206228e7c12105c52eae38f8ffc974f048c1ce84b493ff017c8e7447782f20d9c1ee8477080e12c24f5c9eb179227fc1fb8baa93d727ac20083f9174d27ae4fd83f513d545562ea80a707d144f689e9154a4070ba4900c201102d47fe1678fc70f2a1e828fec07b0afa08728fdc07b0439471618391c4a28b067c8a251658d0645928cbc4d9232d47e64fd83f3174d47de09090a0a347180c31c456f8d06468a2b6c56d0a1215ba8fac097031e0fdc83d918a96b31c3c0ce8b58a3e7028c0ec824ea3e3067489051ef80660242885d10b026d469e2ea91a6a3db09240bf8296a3d7017c08651e98b0a087a8f3c67f0d514436886813aa3cb1bac3298659214612ca845c4c72115478e01a8066879b0f343e6c7cd0ff147860478312a3bf031413151dd81f6124a880c4c70d02422e845910120dd2c0604b80951601476e2158470a3b338141bf8f3aa39b1f243ef91cd079d475e86d824ea3ab0d6c1ac84b0a34f029c12751a3840241e487d82cea33b05a4059439f873e04ac25a5199806a019c8c9c01301c146161cb91848eaf1d5c08647cba3321f2a88cd1190165461637086e522b712d48acc1791fd544de1579057222b1b8c372900e907f20fc09e510d8ea61e6287dc7950ef91d5e3a28756a1bb00e403750cd80720242107c20f1fd9430619087930e560b340758253052541ce0bc84b499a3074412582490de63342807c1d1049e33460bf8294999b1554029837a96cf0bf480749cd814e4452074c0e913992d8e01a90f700452d7e3a287a306712d263449158821f064c06b810f218103a607483fd16bd2cc62338fde9643067c89b4acb818a0392537c50b0a3618e2488c2132339243e84983c68fcb035c09c47478fca1fd2303c05d01650f2e7e3813d0ea61e9a10bc097016103a63a383cb1222243c10b8b3101d22b2c6688ccd1e3a0bd417b82e914de2d9c59081210d164254850807b169208748c285cb0e2e40e437e86070a8e43725acc5bd012e43325a4c57d167f3d341158e7281d3))) (q (q (ReplayFast.packedGroup 6 0x30562a58b6897fb1a242574beb8d3214025f3c123096d2da614281e495f711d424e4af78e820362568c40f0c3e11d432d849c8ec71964908475d8376073c3b78762862f1da43d981c5806214d41af407398be07146628073198214d4018842d182a30920e4c71309f901ce66281c518be01cc29a8031085a305429a8c6c80e7317c662853500620714216807317aa2b44118875d184e0c5c23981c91a062f9c0f68c32839308c43ae8ce1017208c45ea85f9039207b46818be2862f08c41948327062d2b462168cdf038e14d40188c1517d606f23aec329064e493a0e2c1c51989165629985f90376095c3c28760839300b429981c9037507162ca8c5f00e60712103c673210907160e28207087a10ec2178c5318820f2c6224207838a309c21b8441040e37146d18db3079714e4300866f0c71081e2208c2919c1072e0c883ca838b07140e38ca283930ca419387690ece1cfc40980db250218820e3c22d24f5071665e8c27038a072467041c5817214d4018834d17aa06a4194832d0bf2305441881bb04462b440e281c703822bec10282070eb9072629a803106520c9c5fe81c906be1ed43b58cb10446089c18986c11899072603a8bd5065a32ac63e80b903962b44576853500620d340d481c103924a52568c32906560cb45b48af704022b4263ec329064e31f467e4bfd996a14d40188cb717fa35ea65bc329064e31f265accab0766337a0e5c53500620d3411181ca97fb089c5fe4809817e2022658c535006206f2655c227194d072e0de81cb0ec1329e29a8ca580622ff2614c329064e05643618314901317ec20845958b2a330212ad2931011072e5ea81a906520cac1968b09162e2bb412a81ca8b2b317c0398595198930960de8223044a49ec6514bfd982a06f22cac59506520c9c58b8b2705d20bac56086bf811e29922cac32b064e1654614844119fe33dc35f926f19c91afe614844119fe10dc67b843d19f614d40188bd503d606ec3b2880f17fa089461286990d7e33f4633c5750b313096337863697fb33fc6798601194a2ff493d8c6719fa088c2b8850b1ac218ea2cacbd506520cac1938fe1184a10dc220843d0b2a09bc5828b071aa20ba40478ab88b2b2ff429a80311956329c11581bd0eca203c2ca4cad85da2af25fecbfd197632b465a853d24d1329e6e38d191b4e36dc65b86010ce6329c63345958ae61652655ccab253a319c6c08d731a1a142c28d86730c7132ae65a83b11955329e28586388b2b166434c85951976329c65886730c6d16562cc86990b2a176463385130a16146c31d8d1d1b7a19e42b24c258a6a00c4612927b17fa319c1118c4d0ae2142c28d81bd0eca203c7f2859924e2314a7f0c225184e0b141948abb144a035c0478a5e9f731c3432f83391b5b1ea441a4811902620426cec0332361361e12c875f8f161d7a6b3c58b0465358634c85989ab7036c39e87b106bd355694188269aa30ca41958327160a2c1c1758a5c99d3128c2084c7d8d8208c4189431d8a924a22039cc5f04a601cc29a853319d101ce63e8cc5184e01cc32d927d063a110480b87b11026187c2fb8cd2863b00c493e8d5106be1ed43b58c6d063a19e46de4c6d806231b40dd4d51886e36743378dac80e749f4039843708820c746d6407380e631b4692c031186531b66368bd498030d7c810859480e701cc18e8ce080e70ca419580730be2099215cc1ed037501ce195832705720a64018927d06520c9c0f481fb037601cc3b38c01102618841c1837f0d32361c6aa8549094e369c7dc8ff91a4a368c0ac831480e706ec3b087d1017601cc2fb84ef081d342660a81b880e701cc0dd4d0383f60cac1938679057d129e29b92a8863b0ca4195927680e717dc21c80bb06a62f540d4831d0ec21da43b387d10e7e204c20784112022036430f86210c8203bc33f84c5022a06343808663200620cc01f879d02d61c8c03984a6991b10e42fb901c98fb0ca419591de8397072c104880098db07ac65f4c6786520cb494f4c33982a06ea60dc4350c3d3056941876897fb0ca4196857d253d2fd60db8befa05a16525f5c22719452f6e02391e297ab3234948832b065a3fa40fc8bd518da2f6c1bf838118ce0ee463a4bd597aa14d42978cc50786337a5eac32b191a0cb47f481f917ea2f540f48beb03752f560168c1b17a92fae5f78c8d06560cb47f481f703f22ff45f54c0d8c024272603c53908ba3f7a5f5d2ab17d52ff63b487b317ea32349488c1b17fa0d7c1bf8d51186610f41dd8d6097fb32345fa8bef0ed22ff4195832d1836152c0f38007198a1cfc29d8fdf181a10b46de8c4508a204146038d9c981b10b422e844718a636b40828c07817603625fec32b065a3fa42a581e7000e07dc68e85391a12340c7ef845d1a292fbe5fa832b191a0cb47f481e917de306c0dd8bf517de1da43d98c0d0ece204c1958c8d065a3fa40fb8c071a0614ec1958c8d065a3fa40fb854b03ce001c7ef8d15085a2ff2606cc8d2522405c1bf8c32980f1d9c4098cc5191a0cac196854b03ce001c29d8fdf085a18441958c8d065a3fa40fb86e90dee0c9c5fe867b21192ff629d832b191a0cb40c0854b03ce004c003929106521bdc7ef8447092a127c32d861f0be209ac94b4bef97ea3234195832d0a96079c0038fe903d207e45ea802d03761d843b487670fa2) (ReplayFast.packedGroup 6 0x29b406b8b46a6b7296406b8ac0a19f433c27e5359a0be435a907c04907c920ce0768709241e1d2441992e88f971f2c1e75357812e47c29a6c40908f12de6155829d16f11d0e077934d0e8604329aac40726a70354238535181ea10a29a6c0ef26994d3e0bb829684ff03b413f52178e16485a9a6c36908f7190423d52178332485a9a5c70f09fd4d26018835ea68f190c1528662a68b0fec6e25343819a0622800c64301da40029a0d20b15714cfe14e8ab89eef1a943508f76a67b128420a849e86df150c1b7533b825a0494214533981f60a520abc45b02ad4cde01881baa66b4b340098066a6670ff438591f0a6630fec1ff89b0a65f0c1c36641cd8a860732996c1d1057526be1ff83f1135d4c4e0669312907b064417c883ca3cf032c214483f822a20fc8f35315a62a12d2995c6790ad94ca601681b88eab13ac3aa921ea64f058c09d53258882329a991c37901460922970d30300a64b82990c15906354c7e0748987054a26ea98ec04f03c94c1603c930487bf0f7c1e3531ba0860a5a98cc04509294c5e26c86c6a607014c0f152fd809e4c0a7ffc6431ffe27fa620c09f25f90cd6620833497130fcc5c45315825a048c18c448580a212141bd531385a609a2988c0e90c86066438792eca287450c250530f8c8603b487a530d8b2e0622985c70b2613066427f4cfd800e33f2983d01923dd4c160a28090a5e700e4979530385160792980c6730581449621684a08f7b0da4892847b0fbe1ef250bc29f142d4bfe38592eca5fb01ec12452fba1da13fa3d5c19f0f554be607492f7957a0aac50a52f582a6038a3d5c71322f21eaa979c1531fc54bc600c8090a5df032c21552ed9b6613fa975c67309414ba63218662a5cf012484c4adb87ee2b6a972d0c309fd4b8e09082e0a5c3175496152df87aa4b0a96ec0b92439361e1a98d8697eb14bc5fa477986a21de2107d23f041d48ee2e9923aa0ab065482a503b8a4240ea811c22d20451d1e25d8746a2ff10cc8bf461b8a56186a27dc70109f50f361fb83cc96b30fe45ac521f8326487a4ffc19513fd20561788814a2c7066c8b1518f87fa463a96dc19d20f54a2625f9288a5b300b40dd4ce9886633a2612c32918494b5e2968ff0a42b12fc90a514389be450a896c3f12259459e0ce9166a59707e496552d58e3e415a95fc0f7257d498e17a914ca4670bcc919524b8896498a5d3c4db174d46ae0c891aaa317064c8c54b4989b22d22418c1a710611eae38987aaa3fb08bc8fe445588aa492a7e8c4f31fa14b4e96992d512820bac45352d585da0be444c52d3925a252c179889aa5a30c4c18d812105c9329629a843d194936de21c8db6a59f462410c52cd806a03928eec65923b94b2e29c866f218d489e2a285470df93e260d0922689af135c7c4427f8c8609fa964c303041a30ca3e6c4fd0f9a0f3a7c4c4151c2f048c25949e593ca0ff41f98ba093cb27d41f789e49c27145c287856493d31a344f44ba580a20dda4fcc9f907060e047c449f99c2e0df470949e98246107c26d84b28843004c07a842093cf27a44f383f307fe2e924f3c9e913ce0fc44fc52c78afe0e8a4f4c3fd07f60fbc4f452c583f601b2961c54d06f14b060268188a57f075c14a52bd87e62e1a5b8c3f316e14aee05c8a7ea57326ac55f83f7158d4ade5ea81ed17c522068df826890ff21fc4408526a567298459380d7144d4aae1758a6aa5531734293529d8dda3faa83dc095080241ec83748498e26212294bc09707f216f41e7529580f6087a949c6e50dda1b1a948c1a106894a2608a92768e8f211c3a384f8a507064c09d5281833a0fdc9165277832604f2938c29f053a2942906c70b241936de0168db6a43b17e412b51d38e1606648e9921c99d302ec674526f82a601ec11690cca013180c31a4a7f805a40240dd4a7d94fa29fa934c45d19f520b63ef882c98f30ef463c524f886636826bdc1bb0ece204c6bd5211860e1b2a8dcc1532199465621c861ea2ff04d43518db6a29349540dd51318c5a0c6a86fc02d01b1432e4078590a1532e642638ba2a10b011c904415782ae038a7edc19d1fb52f166bf84a31b552a465e28a909b0f02fc2fd8d868eab1d54405461b8d3e186a073c01901cd2f165e284bf179541ae06280e0a063116c67d501d8afa087a649c26f1925400e0cf8713067241348654d6189ea13cc2238d609fc313d424f4dc7885e33ec6a04dc58e1e46526dec4a3101136de2fb8ce5202136ce86186629b4f17e43104da3855a400a6c0c4f51af7314c30f47c38f8620ea6b9c1590d91358621290a9001614347ef4d5189ea13dc62647298e521ec268ec45318f92a062798a81176612fc5db4d1989e613dc686c0830b0e0e8a684c60304d133fe57b87b499fb00440484cfb89ea126a67bc4f509e631b2679c0311a11339686f862094930fdc0ce80972291281e5038ce51492132c5264ce5897e13145294cdf813a46e265dcc6d08e132de89d84fc995732ac19c4cb58e1e100489d906e995744c43d24c7d89ea13cc63e4ca38c0242a263ec0c7084931b61ad906a98a7196c24f4c4d80920dda622c6410e1a0aac19c8c418f4620bc3314a7d950212f453e4c338d2a04b41714c298e0e19fc8bf4c018ae628362968c0089f713ac263861709f6430c32f4a07940e28345044c258e2e40c20e6c0410399)) (q (ReplayFast.packedGroup 6 0x390aa13c30f0b661b3aa12c18f05f620fa3aec29d0eb9508e27186cea843137c36751358e120fec89a531b81f6477480693032635507e3869179833e45e2a0ec6ed0dc217baa0dc55d0aae41728ffc2e904021c442df941b047a057c0b291fea8371df483187950f3e0b3c0ae914aa383337c8e087cf0f0150662ac855f20b9505e2a48568a82b07dc9954cb78e1e064c65b4f67817602e47b34a778a8a4aba2a6c3570a9929d653a8a76a8031c3c3828b96a7ff2efc5e584c5151536de2998db6991b14ac64653e782aa50029e9c58b27cd4e960ca93d2971f1c245c7427f854a09fa8bbc5c322ed1086328842089bb1a2426e53398cb24ce2981c55526052e9e3488ba6a3ef0c1c8fb51c987fe472298cc04926314b869d2934a8a9f153c97053f18bca4fc2893c049008a43ae24a849e8a9b153429350ad833243aa198c00b215907d60fa87730f4504360869127066142ee02394088fd71fac3d75061a7fe418485d5413a826391c21d8e38a82710fc21e8f32a8230aa452850598a9e0782775c5730aea3baa768ced120b2386aa07c43b06bd31160cb8c44980300ac600540d83e2378aa05c5331ec550262a781e2a80f3d8c2208e44a0e341c429985351e65501676f82271eb5500e7ae84411c81500601c844f21d14ffe85d843908823caa9fec5f70c414fee70293f99bae089c6f353e5a7ca3ca49fc8df6a7cb4f949fc837d1bf14f969f28dfca7f30e041c18f26a7ef380475c81ed1ced4fd679b8f2d06fe38029f6d3ed1e914fce7a682271db945a60c99168a7e31514760c5370ad138263b1849e943b0bac50e4de59c123b046f28dda9d8307bc0f88e5a9c133b0474281ed1c1137960f58de4a7df090c9cd53ed9c020e0c79653c98c1a4f229f5c52f03754fa6016928aa7cf14b474853e586fe3cd28eccf071e120dfc6f94fbba3b23cc2504ca0927c93b8e76c82271cd93b6e73782271db528267dd8ee3044a39ea502ca0914094f9676b8f23044e39aa567cacf14314e96387913aa6d3064c7cc4a1d8226072a50bcacf142e28726d6c4a126d2127a502ca0527492dd63868dad067128ee14f82ab147528e69388b75055628e28f3c6fb0df2479a9f1c71106714f8605c8594a0c3418471f511da23a17728bcd179209145f60cf871322f94f7e8269144a2570e5c1f24b83a256452a504ca05032e06445044a7597060bb417c8a7497072e0c1758a8e8833128420c849ea7bb083418282328f37462c3cd811e96eb49c45ba53db8a7a4022906c70b25ca48328a7c99513c5135626a86c69b5b36b433049d5a0861d8a0e7c041039d265e266914e932b26544cb82f313a94f66265900aa7af025c04a8afea7ab05bc1a3499585da0be44ca53d3832e06344cb53d1833e13fa876c30b0b66420209cc19909f204e487653cf861616cc26f9080a79b43f427e53cb818a4e0a6d9c70b1b654f260688428a78f03a44df82ab130d4f1618a823293a718042248638866b190c14f833486df01041b749d18066019a4c4c9d313120aac15289d093a727844c7829d13a54bb60ce870b07fa4bb29e1c37300a94f0638593bf80be0ff48c791f182d247c2825c6ed0dca412a4f6c3ef13d94af695e89dca77b031c23453bb89be18e29dcd05702de0a529dbc3fd276b0fcc59d53b387de27029d8c3fd07e625529b7c9cb07fa2d729a1c6ed0de64dba7ccc11322d12dee37d86f901924d0a53bca7716f60bcc5c94b8f8e161c345c743358e1a0cd25bcc6ed045a0b8470c4b6f96f22dba7cbc419092128160cf81930332281270fcf911c3e0dfc7cc4e198b0208824fcc9f91c323e2c1bf8f96a75f14e49c053ad8a764e029d5c54d06e94ea600a8011000e075c7e98054a0774afc81d46d595a61b529d3c8f301d20aac43b53a5947a063453b53a381c211c29d0c6fb0dda1be437292272702142c2eb407980f201dc0c4539f807602424d2c9a707de26929cec04d06f14e6e2c0821ca73305e4172539789a612ba9cac0eb052d4e4e25f811520154d661528ae68c831904331521f89964d6490f41638b02086a09cc7f502c61d3c09c53918dda1b9436483c50d95430e15290c29b674d943208db2a3db06c40d781b323d94e3e2a28568a507132406b819500be0ff427c937f0fea058c94147cb813a0fbc3e5478d8f1a4ba29c6c1af03f94e2e0ce83f709fd4e26149829101ee078a861c19926ca430c38592e8a70f16ac3634d87835a361a9c2c41b072e12ba27dc19909f54e0e01c80e0a64f06bc0d98290a1af16048fd410b831a435c3fb87f50e8a1d3c993810aa21b48cc179811322194e062a28564a5531744954537f8992035c27c90eba1d604229bec1d1056607f29bdc61910194de6248848d01f20de2569c35b06ae1232567cacf15a544de0d9835b0c1a149a0b9c2af226e07440b9512d8f9e44b2252c683023612929bbc3f3012e1f2a9add35b14291b567ea84928ccb180431c46618cca1b5433053758c2e1a9a9b9c0a9031145a68b484f8a6a3124c9a8848ca6e301fc10e536f896e05dc24a536d81ae296a9b5c19901da43b2941c74f25051f2e07883690c8e1f2a877c49f21de12829b4c447092943be20a876289bb1374877536785a2086a9b2c70b09fd4d069a080e8a6c7006400980a8a1db43b427c536181f60a5a9afc0f108f131066209188a6bb) (ReplayFast.packedGroup 6 0x12426e4d03502c20fb47ff86010de62b4c2e685d11b92149a81ac53902c13ffe37989d709220f6c25b4dc98b9213ac9a14d298a2a14641b88bca97cf049c011439d873a4e5a5e5d2a907c60fa41d0817f28fe149a0b0c16119ad2dfe69f8383181112de0bb817f253a12da527c3971fd527c60bc83dd096d275e247848d02fe1bcc1f446c5854a3ffa241c3990a4d058627684eb02c22d5220fc3e307ca1bcc1cdc17f092905868868d29073613bc2758161083e0d6c24186c5177a25f488346c5a21a34a41f686c509b241ca362c41f13e210b4362448389de13ac1f68feb07c605e423e8b491779107e0b0910d1a520e6c27583ed083e36fc1ab84831fd637240bc897d0d1212da241cd2907da44340b0917309d6120c1ff84d913f9120e694910d0b9205841f6917309d613645e5441f87da45cc27784eb09b22ef20b0c4ef09d62d34694841f07da0e6c88684eb1b7e0d5c0b089051b9105861cd89f1221a0fb469492190972107c8748dbf06ae120c3768be702c20ffc4eb41618b921bb40b084eb12f22dfc54592a9206a293a4ebc6ed02c213ac433899b13ae4aa44c690358c1e035c81a441f87da0e6c694910d09d60d6c92f847d083e0f8c2e492a92687219c1ff8978a4bf13bc2758b4ca43313bc275917320e611f45a6507387c60f943769072a2e712bc25886ed22b1443627884eb167543a6096917293e313b42758b5509e213ac59d83ed073634a487484eb13e23fac1f1817906ae11f46e484b1176b134c4b149f19a5243a437689f1082a4e5a4f8c5c909d62ed41ff89f0a20f107c95450e989de13ac5d684ef09d60fb469484f1173a0e6c8748feb07c6029492f50e989de13ac4b684f1173a13b45dc896f0dda4aa420d9396a06b094c8864dc987c63fac23e837102f236bc25b4dbfa6860f8a6d7c68d0d22149a6c1c5c91fd535a629984310d464ff26a7c717270d352e27684eb16a934a62758d2909da2d52694c4f109d60e5c59d40e78012039a663c5470ca2149a644c7170bdd31fe01e84531fbd1f6621d8db48aef00ec7ef43958fb2209a03ac4f109da01d42bb8394873714ec1cd4c55871a526c294472d82a64f2a1cdc39b0e592fde0aa90cc97af113c8584bd3817209bc90e452989da13ac6b444ad89da13bc2fb840a87370e6c663448b80fa008a1cdc5110a1e1434294850909d20e0c1be8c8917ae30246ae8bd318fe4b9c024803118aa367c245839b06be405c216843b188e42c46da8035018e12b401180a103120534874439b8092144428787ad0f6a1edc3b5838d206a35d469483dd17ee311c01a80c70736008a5fbcbd30a22143c2748831044600cc03e882b24312f5e286850909da13ac6a58bdd17ee00c462a8c03249611f45eb837b0882405c00987b1213a1fb42228d69181d315627684ef18a9352e27684ef1b3a31bc0188d4b1aae315621a85f718aa20ea6a5c03109da13ac6a5883b0f5a1ec43db87ed071a353c1d88d631ad31a7c2674d4b887611046b193e71869322629b85290a1213b42778d65190a30446dc9287006211f46d484350bee0d7c62ad1070815305e03e8fea871b13c4276857307191cb6a4b8c550e5a352c017838306fa305c6df8d690a924a1c23e8daf086e52743dc87b106be14d4644472da92e31546df853b00760f0c6e484f109da3f7c1d6842d088e360c6d78573071a1cb4a4ec4ed09de02ec206549b8f6e1fa2a4cc0c70045525ea4b949b2932305aa4dc03506fa46c46b454998706525e6a58b951b7d52562fd8256a84f1394a1354938e320d0a1c9c5730725524626582f922cd523e38784fc82c7058c94d8feaa91b189431592a88b530cac32786fc8b4316842d44da3832a01746d1548b8e22514aa41c053290552262ae85570a4d3efe7df81e6a90f2684a42c05f1421520e2aa8378a903018c0308986a8ff195424942d985b247a2a38c5cb1fee51c4125547d8a26142c2b5547ba37e099292cc53324b151e648a947711f14c369868ff6813f004404f81e51fed51de30b80e8a8eb0da45d146058c12181437e54738ca21bf43048494a8e3027c10f539da13215249ce80531fed51be2a581e4a8db17fc2fe86fca8d707dc8635469831e0bec09e53858d1a4e12a33c19b05ee3f1aa32c0dd01be436aa31c71b2071444e0cd82e91f8d345e04e91129a2b345c68a8188a8c314dc2b2545f8c9619242934b5f867205a43d1874523d527fe0cd829d16be27fa91ac19b2469443e0cd80970e2216f41fc910ea8bb066c02e9235a46a02ca23dc0ef08f544a68949052a3d706548f551758e1e45d291cc4f7014e48e2a2dc7150d8d5166384840122ea1fdc3fc882f10321974a2bc6dd0bc145d60ce9174a8ab0aac824448b891601441bd481b8a62206c2fc8ce4a8a716fc04a91c8a4db00ec9365451a44e1592a1cd4390ad9513e1bf8f32a89b3c4c78a869f1e2d512e666824f0baa4eaaa24d23f0046436c023824ea88f06bc1285445921624342e9544383363f1aa20c7090bc150fe29c8565287b1454935543b86b20d5428e850f0b6a0f1aa1cc1fd0a961592a1bcb2715820ba458b5403a8063cb2a1ac5152739504ea098f2f1ec211047215433887a3caaa18c5090a2616d2a17c069008601241f4542d87f2490a9bbc5bd26ed50ae1bd804d1fd532b655d8cad159950a67978f53086e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c642d990ed221a0c2c1a386ed0d9e05c412781e5056218e28eac8f3003a003c048889517fa47524bfc405078d25de4bb897ea3ab00841aa8517001e0d6c8ea8bb9274547560108355001e0d6ca585141a96a08b48ea47518a1e145c2b54217831e085c8c8893d23ea24c210bc18f0ea21d3c7eb87f52316085c4ab4bfd96ce242447794ad12f622948a084bf122a2ff44805141822613ac0b9818f295a4504173927709fa1ffc47588f710ee025c3ad52778dfe1c2c1a182b501d14506089818f228249dc3a787f509fa1c2c07494b78ac624324bdc35506b20fb41e385af12b625ec1fc895692b70fdc200895aa3ab0d641ad91d5095e05e43768feca96b0d641ad91d5095e05b4370834692ef12fc4bb4247851a091a5fec35906b62ff24bac171222d22968b5918a9143228426284cb12e9228645284bd114152ce0a98470a963038423554af9fae1fe48ba54ad8baa0d5c1ac80a707d552ae0bb816f02b552a6290850f0c75529e1ab83590b920faa7d7cfaf1f2210d47da51138e2648ac8269112a94b17241f1495f8246475248fc35706b603b4077891e8da3029c368491f923e1d8c4af54a385620d0aa50c2b10c9e0a4c0b78348a93f1824211549b8e3e0b02a4cc9631fd9525e17c9266a4eb49d493354958806520a9b9c4df08e110a63028428a6cb17bc2a490d08ffb01243fe45798af215ec37e535d80f24dca56fd365068d2b6e9ae8a32936726cc56d8adea8af2c34519829d165d511e30084289f2f19347cb542d8c4a18ac293540d861242429cbc64d0cb20af29c3c4df08e54e163278296a67b15f499e536582e2093a9b0c07b04654d0e2d68232a67b407410d807f049d4a760c984bf09f908be2be822f2529283e1fd934b0fee1efc50751298e1e0fec8944a0f87f60e124cfc19d26c92616507899f00c62612507c06100be283a93cc65926c1497e2ae945ea43314542868564a39707947f4804b1fd901ae02381f900d512a62548428a28f451c05751c385d645328c8c11305e604f241fc4c5107d460e2e4837307d146061ff91ca93ab275480d4163843202840b15089a11218d2884c09707f244228b9c4f52385456e28a850d0ad506160d08184a2b317dc05d9278824f049c20e84b082bf3fbc07240b5806a5262057c0af02be02d28a4c7090f461e9441788190cc7515c331475b864603b43ad513b8e0e045426281caa267025ca1651198336025c88c9296a25716ac7fd511d8e3e0d0a840c68b210144361859492a20f100488e906e99f31c7467c5085838202542df8843230202ca839c1eb03da37ca81ad40d1d5d3ffe2df870f22ea100489d4e23831e460a6e4c5130a3609a49c44dbfa7921d8a6cfc0bf29292b3e2ad85610a4d285e50b8ace9a97144c28585649a5306c4a234cb38c9e0a4a5f3c019001203825e5c71b0bdd285e1978a16977319bc899498d832e066c4c64bb5853607047574bad8cde12625bfc4f509ee107a527c1f9210927c6299914927f9275e05d843912db17dc2084963a606029ca4147d5a2ea41349f1454d80be042225bd1f70242056c01c8aca89171934246444d8c5e189c293441f8a920dd2095c12b17cd0e6e019848a82c305848864185861246ea0b0d03507da06146a5839b02c2461435b84d30c750e6e6a581610c02061437286e107da0e5c1f189f11fd50e3e1cd83e8830b05841f6896d030a14342ff86010bfa0e3c20f8d4b096e27c42488feb0b9229da1c7c4ed09d60e5c5aa4185871e05842a6818508b213ac5a24185a06a0fb44b6844d0faa15341c784e909d62ed40c247d586b60d641ab8dbe830b4aa46948bcb1b5e149c1d08feb030a293c37e444d8a9a25b41c7816109da13a427583ed12ea2ebc4b9844d08b2275c1b890352552149c3ea86eb0dee1934a28859f1ff51f56248817f03023fac2c186fc8a9b352c4b6838f02c213ac1f6839722e641cc1ad8601082a0dc44b1854d22b61a446d787d50a7a0f1a2a6c1610b9a14e42a6496d96fe0e3c27584ef175a25b44b784ed177205841f68d9f270a0e5c8b98451078e14f495491591965367e27684eb09de2ee41cb84ed09d613bc5dc83ed0a9241ca67cc2b1252132ce6d78527074212d25bfc4ef09d60e3c5d684ed09a62ee25a4c5ff0c02385a569c12d0d2a0b821c7c38f24bd0f6e2a49286871f10b41c7817f030a0f6c569816109da13a427589f517820ffc5df85c928da19bc3268161092210a400591910b920fb45bf8563285d2b4e1ed838f085a058429c818509d2058427684eb13ea0ffc5df85c928da196c89c8632949f1bac24489f087b70f6c1c7817916920614274816128da10b424183db07da0e5c1f1837106ae0e3c0c284e902c251b4052842d0c9a1bf434887d50cde27445bf43db871e05fc0b086f307c2124c33786f3071e05fc1f08495267a124a1c7cd4b07da293c1c78d4b15a611f40b083ed19660f6c8b984d91c4532ce1c7866f02c12b4e1f6912a8fab14fc7ef800d0a4d120e29c8632871f058427884ed09de0fb46e484830de617342ea8ad30be2180c30089d709220f6c0bb8d751b3e33e405f84130faa1f1403a838f196601c45bc91fa95a71bcc5698161220e14e495444839b92058427483ed1fd60fa47ff8371220e14e41ac8482a20f13b427589729b930fb46e48a4e9fff51b430085fd0302) (ReplayFast.packedGroup 6 0x48ac493409b9fb21f9a02cc46b295a247402c805b8ac624aa02cc85d032e1c441fc892727161fe47eb897b01650016341829d11d6216404d8683054e0a6410b8005079211ac327835706b61d8c47e88b52206243449a871107f244b48ab4005842e026c34188e3000a1c4c484400586b60d6487483570ec6258447e80ef12020c7c08a8117023222540028cdf0f021fec11e4005858607fc8e280050ff208f2002c9150b86212c1a58fd712120f344b483f704161f9c3bb805900b6001218fc197063e1cac3f9823da716242210bc09b0d060a9c14c8645116a0d6c1ac90e906ae1d8c4b08197063e238c47e88f701de085c08881790e560f94397875c842f11ac11e817f11ce06fc3de87810ff61cdc3ae8217121a45d4484475d87da1d723dec46b047e16fca5b423d86ae0d64a5383eb121a16dc37687110f7a1e043d3823d288607fc17382e28f7b0d641ab83e507da1cdc3aec05f0fcd1916a5688f68137026c341829d11d5026e235864f06ae0d6c3b18683054e33cca56816905321484287835511fa22d447b81d1201e440c04d944503fa015c1b483f10f7a3ad47378f270c8a00c429a875c99e7216404a88e28d070a6423588f30e3a1a0c1a148e78c9e0a52341c35b06b243a4479829911ce11ac38e8cf305ce225448a8901098a242434188590e6a2432679c2ff2521306e38e82fd0685239e4798301292511ae2358017001e12844734bfd8f5a405a12ac32504a913ee32184fa92ff1a2c18290bc92ef1bac36544fb854a13ea49ac90d0b7a23da3abc8e311d6070445a45df8e121b12292c4010bbd11ae07489090eae11ac4bb88770a4a0fb498587f7105e0d5c1ad87630e160d544bd80ed054a24d406a86430cbe18449b9497b80be2172292c90906ae0d6c23587631c2625dc43b83ed2416149442e83ed0e164d5c48e49779c2625dc3ab493583324bea235c46b11f9138e271847091cf019c43c446f86420c94473446b92f6003c01080e108ea127c1aa835b08de24d4235497b8eae21dc4bd897f07da242442c840112ee24324bfc75709c62424077835506b61c2c0cc920d25f618449a9497b853222349d3497786aa0d642d584df078d1d5e3ab891492df0bfc47c48c99daa39a41138f148eaf03a4464835706b621dc3ab82a51c1223aa3abc87701d2242424f870106ae0d6c3b188eb01da463c42c4683921222543ab868292d70ab407449698e0a519c826938a92cf16fc89a49658e5e02b24b0c4ef09da25aa4afc2f321a5256e1ab835b123a1d8c4a7424786ae0d6c12342558b8609524abc7110bc1254e02e9084929b193c33d493da80a39da49ac5210a1e4eec31a49318a6a4cda3c5c5310bf2367c3c588291835247e32782908f0f09bc6cf87870ede073a47cc12105b9104e27784ed0825232643c8017001e019a461c53519e52306a4b92749113404c2574885805214bc5f781b891071c1490f487f8e3a0d0a43ec8c306d2230243cc35506ae4fd2432c53503711f9637586e10cf5073e2a181ce8eb3393c7c98e53086e3ec23abc3ed042e0fbc47b468385ce063427c87f50e9e0d641ad868321d24a24480468391de0b9c0c68f988a4b100c10bc35706b2529209cd4ad11e6085c25c885902721a0c29288f7121a16f465a89088ea350347c4871d0579149613688950e3e14740d081851f924b54a3881f70a491d360ca86068d0704e447982170d0621da3a3c28d03c91d0e0d092208d072164a56835706b6225447b88eb0ec605cc47e88b50d0603a40ac8cf88d0701740ca82ad0e8504e6479821710b204e43418b6710ee1d1c4758521004209a4a56835706b61d8c0b994a10e9a017445a474d831e23dc47788fd116a03a427880970642044c07782ad0ead1d1e43b868316ce2164a56891511de03b4191818f02260bcc47b84f1012e1d6c39587ff0e9a265c47c84d312124a044804683826218e600e800f012104e6098801d001e02444798719061644341a3817102723fdc0fb852505621d4209cc8f30e320c2c1a3816f221a0a645b3821710b2063c25c94ad0a42143c28e851706ae0d6c26c84df0eb213ac4ad8639012e04e44418889145621e43a386830e1e16f4837832110c904e609c896112ce24d448f81150e1e0c84805413981ae04e23acc18f12ae24f4442896509e2025c190811310fa1d643f2487d86ae0d6c07680ef124e1d8c4b7486590fe1fcc24a863f100d18e61ab835b1262255c4a9887d129a1d1c06b894f26d61d8c48e424790ba1d8c432421790b223cc10b90771192091c31c81a12442384a31cc51d0e3e061431c48c9848e257c1968521002e007428e85171192172c38f81851f92087c34b94711fda079414690e69193023ca568405287522867ec9224848f091c0d083410a42143c1aa835b114218d4a5948a18342486a446c1a1061a427a123c88d011e257c0d08521002e007428e851720ee22842e5871f1f92415c10f869728e24bf47f681e502f2061c12348a1811e143c28e90770b6a52b41aa835912fd22360d09077244251e4290850f20ee0684910863312be008400780e506aa0d641ad94131e8a3d847ab84a312c118e67e481f728e1085e47994ad003a003c0488b67112a2ff44bd914123aa18e445082168c7318e4a54897712d223241aa835b215e223402e8e1c8c73148400b850f0a2e)) (q (ReplayFast.packedGroup 6 0xefc7628ec3041641b46584345825a0b9626584c512e50b2e0b3812d036606c416e81211ace0b1646b88d922762242148c1b3035e20b213cc1b3035e06c416f82dd0dd64d3a0b3c0930366144428f81b1058a0a44489816704f224a4165896f122e0b942da88d30b1e0bc41008ef085cb023c165c91302ce0b14148827912521c0c42d80930362225c0c787bd0466249402dc58b00b509e614880590eae234a0b3c167223a244c4858703012616fc42b8905012a067420083430e3a03a4439834504f1059e48982c501260c9415a82e50b7e1c0c42b80e910e60254321819505960d14476868106b2059c36f880b0efe1e4483c82c704fd0d6604985bf012a06541928cc3261d0d160498325036606c409682df05ba216447f42cb90ae244c04982cb11260bcc476812d06b24b6c48242cb836606c44b7808f05950b96485805905c90a460d981af055e0a4414786e302de0d1242cc67d022213b49874853856a21fa162c093120a0b1402c885310d63ffc4c04853858a0164485890510ae024c2df8705012a06742008a3486b70bcc8d042c5920a024c288851f03620d6c2da8a091152237c42a88dd0e0a02542df8401058920b6158891e86b70d6c416875700c222a2416c82d10a10d6e482835b0e0a003400d885910a6024242cc09310aa02540ce83fd2241214e0d981b112de003400a806911da024c0d882f1040237aa1adc00d002a01a40498905036606c443588df06b606741fe8fcf0e5e418c3de896f128208046f68cdf080625723dec01b001a02423c5c015035e00347358eb100ca07b46fa4059836201623abc22305cb006c00691bd01210b2e46688ed05e2244a162c5e1103a21bc39b874c812723843ab809310ba101213cd30b0fee1e3c3ff87f309d60c8c321827f0eb623b4165880681272384482809310a621dc1fb885d10d1024e42b885911622384049923f0de647b40d881af049205c437686f90dca413c196851104f22464910945084f32384482809311e248fc0d881af049205c4372904f20ae488414c890b262221ca049c905033a13ac4708757035e06c43c582e5058a4514884923f04921bcc2db809323da09e448d42c58f1606cc0d88f01058a3b72172c2c3065e06c442e887905ce0bb43de82e5130121e691f86f323da24a43d5829d110d1e2e47089050f1606cc0d781b1247e413c12486ed273224fa43bc757035e06c482789588f1706743ab81b30f162c848a29109125e04b44a884bf097a22748fb895c8f171d5c0d882e70f1624bc43b88d50466162c5ac487783622d64164c2290456399213cc323036606bc0d8871103363c0476e8eb7058e0b2413c827b21e921760d781b1209d216647081af0362413c288851903d215a2429c8e10eae2164429886690b323843ab840107f22552429c3f510c5213e2658b2090970bb446a482d80c2018c42747cb91ae252c178892c8f7b23744a482e9127d1e2e0d981b105ba0b7c0bc86ed1a511dde17694428ebb0a9ca2e4757814e175469446a987fa2c8234ac1b10466162c41f4693836606c418290b6860706cc0d8830311f11a0e18581b1268519160d882e58b6608ca083c19500ba041a096c12d05c919061b491cc8c73003400a80668137026c91545218a9607e4855451d88fa333228bc2e105ba16148fd447b8c8220b423d450f9466163c51b446fa3c640640228043204911ae5a2840113850f36002868f0d2652221adc8c700c221aa1acc893120a12fc47f4357898613342648bc286ab0bcc59942e5836606c434a82e4848f132c3544185820a380209cc7111955003e00286270c5e48ea002c909000a04e400788591ffe238a002c19f001e001442c87d51211016e20091ac802f0ad4886400f921a016c007801700d2091c0c2434b8b861f2a123c8790cf211aa10bc71322f10616857800506aa0d5c8ec411786fe2fb2059c22d05b1016e2b1846a80b316bc1194005800a21da010c459093500768399034800b0014287851700b2016c01080b3054e23cc2b4829908d60074007871b20ae068404840b3803a14741108017001e019c45e8853115a22ac02f82011bcd008602c80b3004223cc153805f10a5008600b800f00ce21e423586750a2e016428785690166041402d90d9053200841aa835720ae06140b780e111ce1d5c716837f1c5d02ce02c850f0a2e15a402c805b21b2005c0078067053211ac38d80b311e6415c0b788e70eae378a059c05900b6436400b800f00ce0a64235835706b60a7415388b91bf21d8c473887d02fe529a02dc05902720a9c45a4059800a0a642358521004202cc09c829d00b2045c4bd4059827252b41ab835b00b6091c10b895b0ec6025c02c4217827252b42358921129e193c881910f12e1016e09c94ad08d6085c48e885d07e60da488c805a842f11ac2908021022f074408b40b3842e02cc00b800f00ce21e4235866f04da001432d852100420d541ad82691be237fc6fb878b1c0d0c7e9ef922a847b1bb4365421780be216208bc269123d02ce42c88e3000a02cc47988eb01da005c28b81e700421484135800f00ce017c235871d003a1474110846f0532045c10b9291061223bc10088d0842f025414c863911de225488681131212245438293d8822f37a41378de0816711ac14e897b10ba239405987e707fe016a059cfd70ff2) (ReplayFast.packedGroup 6 0x1a9e02c82e70126250c4a58307061e24b446b82012382337c1c4877d09ba1e5490089448cff016417380930cfe251c38391628cff0164173917d033a250c33f892d025a2514450922c8cff0b0c34c91e100b1170e3fd938a8a830164173917c8357024c2e184f11126063c489805905ce0c9418d831511e2088c161812d0e0e46ac47f87a70f3e1e8433f84c518521e743e79063100e2094353852b22c245dc66f85410be606aa40ac815127518ee29c863a9203014496048fd898a509247cc0830b0e087247bc0a5004523ce17a8b2091df10040ce90fe8ca312348ee865104cd104605d841091d748dc1d890e891cb2754a41933891c7149c42285648c83025c077805f0c822592470c19500be446ca2048dd8a9606bc29c866d200a51b446cc5850a4d0016002942c91ab00148eb48d3800a497a05ac005016923460028ace889b0014226439b800a0e6a463c0051b5d23160028cc68257001409548c1800a512245fc00528c90476002811c917b0014a0c48bb800a506a45cc00528bd22de002917a916b0014a4648ad800a52222d0c0050b4122ae0028910915300149d4489f800a4aa2107c005041d2276002923a9137001482345d3800a174a44cc00516c5225e00290c4912b00148144891800a3e52447c00520c9221e002905c910700147e9487d800a3f52011c0050045149e002852690f3193c24b931a90ef00148028585089921be34f850090db00b42fc9258821b065c0864869920a12f447f4865836606bc9c2485b8326220a419c2a5106521662df895690a30cbc460484b85f244ea41ec1992251135634484d48fab067c3ea482d8336522a3e5c53914ed09ee03d827a84f3148c13c4791806221923c5c4971f2d1dfe38993d08ef71c74a514779a56e317a3bbc0a523051dd638f90388eaf067c4c6475583364f8a36fc713280102ce03d80b28d2b058461e464582c2333a31cc1611a6d15be0b08bfe8a4b05846c9451f82c2325a26dc16118ed11de0b08d94875f05846b6435982c236221a2c1611aa50cde0b08d8e8667001411a809321b50b960c990ce859706749e642c5831a4dfa13ec18d132d09ee5bc90d684f3194c81d41ab83561de2123c3fd20a9071e0e3902283df007472b8e6903de375a11bd3f31ce5046e02c830f036647dc0b3811a841714b42c84167812623b4091c2011199046e0f48015035e06c40068e5f1d4e03c60f680691bcd016604981b100b2082c8e3816680b7046c2b7405980b603c409182e900b22332091c23711e103c60d981b101e242dc02d812311aa16ac5044123824604c40d981b101e242dc162405b824603c483b805a846f03c483b8122841706cc0d880f1216e23b202dc1b3036203c485b88ed11e2024c0d882e9120a215c466890b0416067c02d823284171c3c48541238246059e466864501e1048e11187bc822316fc38790790ef61492078c0f1048e0444489820b0126048c44c84cb127503c6049820b01e2048e10081b1046e3b5a078c20b02ce04444968913048e088c288851f04f216d449d8337098e0ccc3d187a71266048c3f0873710be12e40d981af07660ef491284b1096a24bc20a86eb0dda3f2c1f1893702fe11dc14b80f1122d091e10581b10596059c088827b125a091c11b89131e42136c49d8939033e30a213dc2370416024c0d882011dde09ec0d882cb0415091e08882370416024c0d88247238e2262123c1111226082c0b38093048e24b4089919f0f321d4ca34886084f70f147784247822208dc489820b012646ac3cf8793233e42e449d4111836606c416e8121025a244c08882e504f504460d981b105ba0484105824712261c1c08882df0cfa08dc0e5827d0597162c504427da2be065c436427b868a227a123c24704f3082c0d88a08848f06cc0d882dd0242059c44d8913025a251426282791232044416f867d046e024c19281af078a3d947778ec9128e09ec11c87050ea908de489820b0446059c0d981b105ee0bec3e588f91135082e466820b046e09f4489808f0e0e0a640d882330b160b2c4498191107a1a543d0882511fe04b44768681048e2412165c2f9112509f60d7863903f908de0b388f08417059c478827d0416059c16588df11aa21541ac87070336510c66182368597059c3c5808f25a509f61058093064a06cc0d781b1118e22ec165870710a23ac46618ed71dfa02540cd877704720b1c3d3879f02d64914075827d0c7e0a5c45b43599096235a11bc7a70f3e024c19281b3035e06c47588ed71dfa070411c8237058e234c922816b0c7e4e52199c941097a24e2165c8c705da22ea162c08f1131082e48981b303620b7409088930126059c0d981b105ba048416282cb04f20ccc0e0812d05f225142628359035e082c1e28eba84170b0c0d781b11cba3aac76983b11d9e082c3ba8761078232c4766435982ce0be446b81b11acd0cce48c82f9112d0b2e45f82f9111d0b160b3809305960b140e0833311510b2e0d981b105ba048413c812d1232248c89d8896858b06cc0d882dd024204b40b382c505960cce0d981b105ba048409688bf118a223c38381910d290b2e0b382c3025a06cc0d882dd024206bc754811101260b2c44d889f0e0e0a6c19987a70f3e1e748318d17068a0e448914345897a228a165c1af1cb206c475482c305963b2c1a28ec9075e))) (q (q (ReplayFast.packedGroup 6 0xa4614884c309e613dc53c84c917410e460e0820909e613dc1c884c309920fc45d043918382082405883f1052313cc27b8a7b097629e2104c3b7052231f41c8843f04110e4662b8d9b087a0e421dbc431085e366c1c8c3b71a990a466d88d8b08760edc69e41c1816213cc5a28b43097e2992058c4f3072202c426381ab89822d52058c1ab038202c45b0830d165902c614889c905ce13d40cd8409012e490405886d70e5e1f241e7851186d22d32204c4f716750a4627b93b5139107061c884f30976271c25d81c1035613cc27b829117460c1c1868b7d22262e12148c1ab05ce025c1fb8291097606ac2798b5b061a2caa1c8c303035613dc5a28391164e0c345a5439185ce1c4c59a8a4913850c0e5a284f3058f12f45a142918e264902104c209189108e629890e32691082662b84310876310c6b08c30838308240d581c1061e2b1a0e0c1c1047213041048b60847308e4104c1c1035613cc26384bb16b60c3c56241c189e62d0c0e08b4b03560c3c56041c1897a2d120dac679058106ae0d581b50382131c25d84f316b507060d581b5038212f45a541c189e62d0a0dac1ab036a070411c84c1168906d60da81ab097205d40be815b18fa023c6938d8b04720ea41de8bc50d4a2b8c1158c7a836b06ac0da823904122d1211cc4f316a9082627b84c103872ea41f989fc838313d42798bbd178610245db41b589ee06d425d84bd17360fdc4f941b589e613dc0da83f7215106d64f784c713ed06ae25c817502fa056c63e86ef0dce13dc366858b077a0ecc2d583c30356279c27984f71ade34e46c584a3085e2e645d88b5913dd06ae0be84b902ea1bbc37386cd07860ecc1de815b18fa13cc0d58d6f1a72362c251842f175d06ae25c86ef0dce1b342d584f713cd06966bb84a31b41059e00d8b6082c317dc2fc8d3d19ee33aa0aec4df0c5a42fa09bc1950c8104b62af88970bde15642d041238e0a463a08dc64726bd04462cf85a70a4d03fe2d185b1117103c6193871f0c0902f6082915880cb14c421d869f0e5220ea00fc65101ea123a00dca6b098a2d52006c1b1035e024c00d80ff122602f4466800d11d207047538e5702ce089c0968ebd11fe0f1475d84bd120900360d981af24f202f4466801b0126215c0f485230366007c00a81af03620034032887300ba37c46eb8de71bc606d40b382010406070c6c3812d085637fa05ec0ff1226215c00d81b3035e02f407888e924f20a4447d80e910e61c046d140f18036024c42b81e9002a06bc00681c100ca21cc02e8de2817b03fc489801b0126215c0f4805905ce06bc478819b0e0e510c3d3879f022223b405e826d056e2ed205ec0ff1226006c0498857012a07a419281b3002a06bc00688e924f223ec27780bd01e208e4922863f052e03ac0b5806510e60b1c02e8df081e3006c0f48015036200340788e5e817b06bc0d988e924f223ec2779063122621340498095064a148c28881a503623a9c756884304120b1c2e0872b01d602f443280e90c6a3afc2fc921d0c2a1d7a088c12d060623fc425889281ff006c07f811b112503fe0918857022203fc0d5890a822304c43de401b90ae044409180590036003409b891302ba23c4186809082bb0574389890482bb0cbc02c82e728861e9c3cf87530f2605744498311025a23fc944890482bb23340498059060e23b4901919711fd04de08889130722242c07fc059061623c4187889305ce45343d387370ea60c1447681130336024c04a832502ba05840b58137015603fc4394391824606ae38b85ad1ff9044642b8123022206ac1c885af1ffa1bfc478809300b20b9c8b183fd12090e460d581110246088c04983c900b20b9c48588f10336452c3d3879f0f3a418c83c808f0d32016418a8893058604b41c8916111fd06ae45886c51216241420081aa822322c402c80930d521b143ca82ff121623340b3858f022224123cac6c50d32016448588cd0632224c381858f025a23f447f46c5802a06bc006856300ce07f40748873055e1c0436288e88d531aa43ca812d10d11e5602c869906251aa6478805905ce1aa448241ab8d321e540ce819b031e06ac40a479592161c0c3ca87fb244624123cac90500b20b9c3d3914b012616fc47891350f2a03a240ac19510f51f3e34493168f43193433d4795802a003415a8067271906ae0d589788efb067405841238efa4ec4091477d8246218c1f788668cff319c41c92848247215c482867f02451a4e2df8dc48d07132c96d467fa0fa024a2e1c7a70a831fec8ba41ab80b2024c4be88a306120bfc40a88da82bb024c04a805905ce490a091c1230a82215c0ae890500b2170c0d582fd11d906ae4a1892d0d2606aa2a0c85702ba048c4858093012a24140ce867f0d0602c47eb87f90a821a0c0ce88a70d4f1c1427f467f920a23c42e1c09300b20b9c38991628a8346a4489415d8f7a048e02c80930a820c2417f830d024621ac46f894112ba25f4100819d19be1e0439b908700be222a091c0590a820bfc184815d120a016417f830911da23d404985c30f02048c66f45c38e0a170a0aec05905ce024c431886710aa217c38286810402337c3c0877d0ff61e545a8815d09fd150602c82e70a82219c8be88608a830164049867f0d4e15044be8955060e0c3c49d88db0402470466f83890efa13743ca920312e5) (ReplayFast.packedGroup 6 0x40c66c80b1008e117c3208101022e04cc6094117822e3364058804708be04040d2825704d60954204426b808e040c1d68bfa84ab190408283ad1a1d0696080810319b202c4023845f08ba190437f81330d3e347c0828c56826731440828d1a82033364058804708ba1b9c37784b90d8e045c22384f309ee0ee41d6813302021a7c5e289e51b2d04ce02384f3075a0ee408b84f71486294c52683ef0c29045e66c80b1008e117c3208103088e11745bf84b90dde1b9c27a84f71ab2310c6898c05020a045c09986c714860da4523411799b202c4023844708ba36c434f83c31b55040e66c80b1008e111c0d28c7b034a040c08b825704a906960588cd9008e0d8c035844708be11745bf8641085a06946858d6b186e356464a802d020607ac4f841a58162011c1b1806b034a04cc1358103062e045a135c02d0c821bd40c1829519b202c4023844708ba10b46898db1193636ac29981eb0d3e06ec1c887610ed21d9c3b28d270eda1cfc409880f039e188431185230f3a17c41528cf5195e437c16880b704d506960588cd9008e117409981a4862f095c66c80b1008e117437386ef0972162c3638317075a361218bc0bb016210b427b85f71b6e3fe441087d112da103c25f83f084af3364058804708ba1b9c37784b90b161b1c22f8b7f09ea13cc27b84a317462eec1b48d6b186e17dc67483951ff1095602383ad18e5045e08b81338786011a08bc10319b202c4023845f08ba10b46e58c510bee321c29993fd10421f441d68ce91afd040e023810302021a7c1e18c8682073364058804708be190421683c3075a04042fb869f18a2346c6bf80bb005a33a43ed87d715ed040602383ad07723364058845d09e613dc6cd8d8509462792023ccd90c8202c421684f50202118422580471a7a35342fb8103006a127c32d8c6b0a66187c4108785022e41ac09986a302a6348a099c10119b2040c01a8641008e02c42258d3d08c2353463585f709ea127c32d842d0a66187c4108785022e41ac0988823101e209c3f784d1094634d468c8ca90f3a0ecc6a341179a0e060c37a829319d614846498d9e8207011c5f98cd9016204042308d4d089634f42fb86411a0e10b427a8c6b005214cc0f88d7a8037006c26584bd14d1011e0808117006a01ac081810102660c5c2988cd909ea127c32d8047016210b462d861f0a8606a418b8531069e208440083cf190e0df463c413399b202c42308c8a822f040c023837f17bd040e058842d0a6a349408181e903e22f9466c80b10202118401a90b30b41040e0808cd9016211843208d1f0896344c2fb842d09ea127c32d823918c904060238641016212e43ca847119ee332408b873b005e040468f8ce70bf201941be8d1b077a3442080c73b005e060c32086f519ee0a4c29080b1085a04046808ca104de040c1af85351915040e05c84f509e61eb43b68785039e095c0f485f1066210aa080c1830c821bd467b82930a423364058842d09ea13cc29890170f62204c3cf8101016e10ac28a85f10a1a187c32d856b03d234946314101816210b480b87b110261ed43a08531005e1be40c384f509d213cc27b829101b604040818133026a127c32d861f0c46093c2fa85f30d3a1a7c42d883f160609545d0479fa02e1eb43c280b90f791cee0c186410dea33dc1498521016210b46168c571856308c298826f0e764d2460f473b8bf213d427987ad0f621db43c28813039e487430f81e9016e196c8ad842a822f332405884b90f2a11c4023879f022e0dfc5ec41178c82045c67b873b01720dfc5f4473b90722054058842d0e761eb406c9017020a306241cc0b1085a2fa46808105052120563c280b1085a20543dec5f90f7a4b7240ac37f18311ef6298901705221ec415292a28f3f1e7c017802b17b11e7e618802717e51e761138c668f2b33643afc66f1fc1011e5bf8c7116fe34c4058842d0a6a34943208cd916fe342c05884b9030613d437a84f303d207ac0f88c9517f24b2c29080470526426c65d45a198c2323c0f585a08e0f1c1c665472982fa061c0c181751a291c1e605837f1a811bfe60c869f18251b5e2a585688d8b152c29c8671240d1aa614282bc8ca30e8c69a4641876e336230ac4a31add1706098806e8b4f2b1456384bd15991686058842d20e231846928cc88727302c1c08d9080070e4c001896c8a4714cc6d343b789ea0eda0d2c0b1034a314422f8dba834b02c437386ef09721b1c27a84f309ee069422f844718ae1a7c29194751775148e62184a308130eb461c41a58dce1bbc25c86c71b8213cc27b869f189234742049475075a0692204c4f509e613dc5dd8bbd173e06941f783a51b210fc61b48ba8862f17dc2fc831718f50f3e2b9857518e6346462e43b78cf2127a1c8c22b036e1d9c3b28813101e18842828fe4862f33dc6314303933a266425e899a8523405c0178cfe84130c5c49841c18ce215b2058c1c1041213d4058843305222eb429f925318910a466e380b18412328c05882911a7a10f40718c4285230824651853f0522494c62142918412328c934924e84131b9c37784b905220824363429181620a441818a80852313cc1ab829109761304547429189e60d5c54484c71505082605884f3038208241c88291076e0f3c1ab84c90b562efa1e7c4f307de2a0a1dbc4bb0982130c54785ab1515)) (q (ReplayFast.packedGroup 6 0x363477b473b8a5e1e7434f8f4a8cff3a7474b8e991cca3a84251867e84d31ef4926845d088e00340438299149e14ec01b82690e761bcc37688b713a2174c307801304c51cee127804313a109a65278087249a06a406a845d0f7a0a641dc800d078614ec01b82211c32144c28d85850e7609a4132801301e60a5441192090dc604b239dc00d04460a64216883f0046011439d828f10891cee32d873b0a2121162b28837211920fe00989d09047208c41cc04500cd209e30188d127b5208e47382950a8e1592410c69f27d11ef696287bc902b3b6c79d48059cf23b841138f5e900707a403647bd875a1ef23f7c497092a1b8c37586f30dee17bc27947bd87821ef4527924d25ce0f0c3f748018a664b623f7c42d0fde111c78847ef8c22000a3ebc1b11a1a161c85a9237089a414494d856502f23fda3dec0371e2e301c78847718716019a233d02d10dd114e2b189e684f321f424741b78c9a4de20d4d24d036e0ee471e845f1e91000e7848eaf1e2a06a42a1800282c311340b040039e2e000c78941b793ce09e40db806d03f200dc7fb804300cd09e603689e70ac60fb400681fb249a14ec01b80672032114c3b882790b3e0cc438b81c31c823d6c23284670f733d6434f8f5c84f3279c2b18559001a149c13c8f110f3f0ff44c44771a49a14ec223849f26321b8c19888c488a700dc033806d13ce158c1f6800d03f6493429d92d5223a0cfc0d0833108a6111c24f88c52631114e0808e40836f0fb4006806d03f6493429d81b713ce15643b892d5223a0cfc80c816d0662149c720846508a641447ac8f5113ca0e8c3c4c4a31e811dc603681fb1e22279c2b1855903f214ec01b89e707da00340339019008a1dbc14a82790dc60cc4293476fa57a49c45b889888dff27ac4c483ff14762dbc51f41b780da07e40fd92e7249a11745ca8457088e391c7158e431c4a2e5471f8e351c760fb400681e90a76279c2b181b7257a4b5488e833f093e05bc1988203918a12520dbc5f70a660d3c2a181a90dfe47e414f81cf0ee21db43b788130f121d844018d691b3e06dc2b88e371c66088c10193671c61141e79b8eb90a86141a198c5c506611e562fc880c8eff088c8c48219078608da3afd3b313911d061db82668e7736646788c7510da30ea394c58307451c1e74f8e9d0d4a3a3237fcaff07e626e20fac1f50671070e0e183fd13d919fe295869f0cfd12d646384b48dfb0ca41e6818680073c2c0018f0e8a0f3d6c7a88f411d723d647ae81a900050d46821915118d9000e295857306a2128c2fb88050a0e1f143dc8002825304a4092802280d314ec37c8037285e0e941f580a500d11be62e4938e8deb26941f983fd15651bbe707837f1efd1b9e1fe82168d3b4c2c82694548ca302842024415918a1b521cec4150739190629b9416899b061c2f892de82fb13340be42518666094230ac04f0096060a302c54f29324c0a2ffc13f0305020604081828beb025c2de91c88be70c9ca5083f1076e2362078c5fd0bfe179c2f681868043008407845f1804224022d4c0212209168601088dc8b370084471446f804211ba2bcc02110ed15a6010947a8a4700849ae4521804215e2214c0210851057e010815e8a2300842cd44f7804251ca27ac021110113ce010945089d300849864079804201e2268c0210c09118e010946c881300847df43f1804216a21f7c021244d0f3e0108c24876f00848df4395804248121c9c0211135032e01080ca8723008444c438b804243da1b6c02120490dae010884486d30084853434d80423a4a18bc021112109ae010900484ab008480a41c78042071a0d3c021208906960108ff4831300847f7418780421bf20c1c021031105f6380937482eb008430292ee82c322e433d4071804204fc7f94047804224041bc402182ea05840388021008e337427a84f725ce0df40d28d5e82eb01c40ba8161004213dc973837d186d05d60388161004213d427984f706fa31346af83b70ebe342c6b585310882405c3cf87b119de204c6368d590bee36020b0c17502c213d4038804719ba061c61f875f005e366c298844102fa11146c585f7069a127a0beccfb02c105d618b8161830e3642099d15b0c6901c60238cdd078201c2058d02d204d01c66a0804719ba13d424d845b1862111469e80bb085a127c32d80211aa234c412a80b11a9a058427984f7076e04cc635836b06d20db40d38533005a2ce430f882110021c8c2b8807107161942099c0211aa234c413584f709ea2cdc1f7802100ae1b9c0ba83870f821fe43bf90571651045e28a850d0ad102c605884f5022e126c6a040b1808e3374099802197ca0e440be804719ba13d401481f10042060c1c9842d08ae111424f865b16fe02c4299925702c217dc1bf8d58872733ec0c14021808e337427a802103050e466408bdf008e33741c8845719f50e466358b7f06fe31c218bc047206233720d2c45b093505f60c183b702f9061e02383bb19b9060e18b8b7f034a0e4c6af417d830e060c0ba817d17da345427a849b008e337439484571a0e2dfc1bf8d0a869b196c6aa861e8663167c2f7431796fe1c1a135c4f509ee144459d42578cf251aa12ac34d069e34c20d2c047076a3372099c46324a1045e0238cdd08b2118c6a0410383ee3052080c007232502c660c8d4d06fe35aa023c0470786) (ReplayFast.packedGroup 6 0x9924f9c631112d098610a826105c10d561aa8b1293df21f4248490b912e242a4f6c059117619c485e49eb9c063aec0f68e789373520c2a4933906e921de43b8186934b22ec1a64971959a25c455e499b96f6098a00ec01d1cd126667638e8d03da38324cbc5cb20b1263616a82649303153c9f2497d9cd6329c78c497b9e5a329c73b497988c649aa4b9c2a901d125c617c8a5892df19bc66a826a92db085c57049698dda1b324b2c217158d233637588cc86d32f541b4495d974a25724b0d27926061d8a4aed303245e0dd2095c12b0961256e53082f714e12566231863292af03a415682a9144d0436077810c92ab172c85d49518652060a4a7ceb31bed25064a08dde929712ec5444941928237ba4a4cee91d02089c7b64947a2ba395a4a2c9451baa08a46ec4945844e08ac6f549438a12145431940bd804e02f24a0c2251c2124fe1c08e0492773bb41128f6c92733bcc74782271f19195e19585270cae0edc9c449378b0a061a49ad411147924ce7828e6904563c521a5caa515362a64554834b154124be7718f30925b127c78f492b902a3eec771837f27f124a638b86c8924f375c1c18e6c924b3c746fa83831e31248e7ad822b1ced24866eb8e6f06fe39b248ece73044a3b721becf491e5a0df479b491b805e389248cc52f2815039e07391b8922f0edc4564915a6f205fc7f549138cae0a4a088c00d02210086193802108c611c2453c033212e229a488c17f0b2e093a453c82b114d0a46220829090cf118c433490d83424b52244c489030d242e2c4852691db23b40fe49098eea0b02482c5370b692406863922e91ff4db450f48fd8a6214d49e98ea491f714e435784f291eb14e4231863491e301f41f548ed8a961022475c53728c250c435d86b109e523a619689cd0baa02cc28848e3848607f246fca91099612f454248dd8de61b9433d48dba5260c5a46cc54928fd235e194818710f7069c43d48cd8b122312460cf9b07023882458c6eb116116d629085b49163162432b447f893e11fc25048a780664c142d448a38b62168c32b48a1a036333244dc5f106f5226624f893c91270da420448618d662182448c6eb05aa0a4a445c04b03c91ef600887bc910311f49d546ff8a6a1bfa00fd03d003d21ee34785268f7b001c3de4877a2e619542934873946221ae1528b0a85974ccc16584bd171911fe23f847090732db441c8b9090d303a451b9213162103f630780cb082e03f2433c4d108e1219638a87ce90c7032c84e48618d7a061a42fc441087e3e4232bc6570ca6149a16bc2d72529160e2c1818690b742b49844857a67a092a243c487093d215635886bb030d213630586969097100c1bc4845917a1b3241cc2a51479208e99c849e90432be414e8a2081b7339406d4747883243aa1a0c341068605c48d9451780f6145c10c45538aa61d1a3fec7150d911ef600988c08f3f125c666479582f205c40ad414782a2051c0c1439380f60e4c866446b88d62d1a3c4c07b0b0e424c47583a28eff469c2024069802a1ff4034406b806601aa1c9c07b06da0524027839284c30984293477191720c5a3b7c71915bd1cee35a84628dff10f4692467f87fa2cb2229c0c50045106e34f86a51e490cfe021920e838f270c4c380d7132506a638a8037910e1b1a00ac06d067e0f0c0f48015149e06a492680372032019c021845307820ee41d6809102623d34739841b04564fcc3bf81c71e39106e2168f4d1ce63d2c79f852f005a4a2c53f869f08350cfe1e180150f7a0a64527833f0cfe1bfc134d11d04d24b5237fc0370a760a641dc8a1720320a5233fc3b9067e1cec1e180150f7a0a64527853b006e406414a86ff0cfd1cee00a83b9078608dc03d833f0f7a0a64527853b006e0a5401b806f0e7646f4846473b80f60a6437fc82b25aa423228cc0e926b2287a20dcf4f017611447a3433f87720cfc29d93ad078600543de8a4f006e159428c85130532208c4e886ff142e004c11b88d523f50cfe00a87bd053200dc19f90912032024219fc3270a76159420d83ef067e005401b93050ee1166609584b288371ef414c80150dc2415c134d019105504462ac8110802b01b401b853b078609a41f6924d08a6005422392e710721fbc24f4015878209a41f683c30f7a0a64527924d0a7600dc00a800d00da4064229829513ce15640478599108a443444b81c30836006c7ac467f93ce0a6488e85998f3e1dba00ac3c104d214ec01b8067002a0eb403689e70ab20d3c4f28f590f123d421a7c8c7095d09a61e182230f7a0a6452781a9249a10b4973853b006e0f041dc83ad010e023c1348295069e11442cc8e9b0cfe1d843e88f9d1e963d1c6de8f008cff00b40de852f1e99166692683c107720eb404780370a760a640438295069e180c41f8266869f03542368fa5044616641168f4d207a0d3a14ac00d11060a5441185438dc61bcc2f7434f9dce1cec72d8e951d42398c73f8543069e14ac34f87948b331b3c7d385991d1a3e044108f868b3304d43528a7084d30eb41dc83c10786088c0d4924d08ba111c33f822d04d21b3c8a8884b005a16647d68fa31f563e14299917e90971c1c74e8e971d32128c5ad4599805a14bc0de87670eca204c4078f4f0b323e846468f828b331a7c7fc85050b3119fe7a6867f0e773d3c016852f037a1d94407873b1df2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a465488f92982712ec2638b5a951f1b8c6094a83944a28dc1768a2685bf30cc9e482df05ba182499d44c1951e13045414c138dd61bcc43b4c0596c229ac1798b1c92a325441334bed88623e3a5deca6d16ca0bcc58f4ba78a0a16424f4cba713d2149a32ec70b25ca1c2c32e404787ae011a5b1cb6317712eee8fd8a0895b337d478c837f1e352a6e2f88183008e02840114a0d8aea00bc50648458e2e21124d8c4c92005020603f8080934f432c3b249a380164bc24c1c0792199251606284f4928310ec34f8a3885530aa44c14845801a211244dc8bd205d220644b85ee8cff19fc4df464b80be067487e93088c172b6410b8ae2864f3ddc7bc86a31ee90b6e16d8bbc85f7192c5dd40f3928a250200ec01d05f60cac48f864f11ce03cc19385e70aae05bc0bb933911364f92193c71b001a1bf427a42fb803a158c17d8327053632fa17dc01d0ac60bec14d8df318260b9c4d883ed03de52144d142fb8c1617942f5801d0ac61c6c82b81a10aba155c00693ed0cd20bec37e81ef0b4b2abc54e8aa90b4a295a305c01d0ac62df44d3871b20ae06846098c051102179c288860b03de28444d0805f1bc637c41378a9a9103158c5be871b0bde3fec9f292c327562204080849720c207bc55149a7934e007438d90570342304c602856316fa19a42ae8557001a17644d885e70a221bf418b88c70c160c641118bec982700742b1911d0536269c00e856316fa19a488e829b180a15742ab800d1e2a3c146f98f170d4226c42f38317181752045574c058ac619bc5be4bed9e2a3c1c6f98f171df600ac2fc80651e26139c1d384451e0e3c5c787843517d930067928f230d3e3c825f7c0f917dd262e2ba898a97ff125c43391da97f7380c79c837f1e5d2fe602f8a0697e701dc478401d83fa007251cca391075007600e8b7d093e4ce415149a78bd626c24d1c9a30f56269a5f7c0a527852fb67838df31e2a30047854937a4f624dc94a401d83fa00745088aa913424f0407449b19e0e37cc1c18f0c935b26b410b89b097d31a2c1884be581d22cb41558a3097bf037409f85f1004528e6810820a929313145e0493b927608a44a449e18c5218c4293498f923e0a6a46cc8d90a4e231451c498b8a5e2fbc0de42a985520a9c4f042a993160aa44c74bd98a76431a542c5cb15092f265548aaf14ae1e6c54e46ef8dde3dea311d1dd0c452f162e5889c978714ec92944678a5e119c0dc429b8536491a5dfd42b083d0fde1fb8b44974b004c5d24bbd8b0a1a5a2bcc1b10af12eee375864912152ede2a4889a8af315e431d45a5a2d616920c2cf11030a39025dac3e9014a176a5d8ce731bfa07c478649a987de149a425ccfd1095260e4c189a90556268a5d6c54b23952ea673c81f11c052e96008812f0c291b5e29d86d697474e247f44229845208ac7304b9f805600bc6e74b9ba2a24f225ccc5810b0a09aa49dc93b1d11188e98e84928c3b188c281861c97230e641e3429b9722289c14d8a2297230a9c1508b06970b176c0098dc88c7719b4333831708c618ea4fac4c513e92df65be8a11170a26825c7c9851c012e363878246970b017c7004b7f8a76505a5bed4811c012dee50a896b15292de638e929096e3227c1f14b6fa7c60ce45c78bc892970d5c263894a96db02e405d8f6882732d1c09c8b2685a70a1c169818295631a249e7486d90da2ac4653891a928f251c75e4b638d5e0fba5acc14f028a060a458c6f3116128d628490e4854703a415180e915360a9450840c9819228d25a8c68b07dd0d461a8847085470ab41514b39958e4d0450a4b37953e085c5544b299c7210bc71f4b039e5a390421e8f5895ff2af450a82a715292be68a8904292a30334064895104c92bdea3b8acc8b07261c5188401146515fe2bf858295c32684555840115512b3e37290e092af255c5088a9f055603a217dc31710aa016217ac2fb05ea2cca55ac71d1f11235638e864f11a9041e3a2810685470a8c5114ab1a0e22ac2365c7150d9529ee1088a7a9567273484986d0956321b4653835f1cfa4a947334aa59c7a10fc7a7460f8de61bb4307889e95433c9471b84411e312a462178fb095173d74796843b1eb12a262e9824e950b47cc1074a81a1060da253dc1db0a4d26362fc8e6691ab0ac49dc4393a51a0e4a15cc02905711bf638d86fc87e70bd492040bd887202f209bc3f3026d003e006800e8f3b14bc3ce489da47e235242ec85d1179206e220881a912b003444e478b801a22520f5c1eb197d182e305898c8b4b064c833439d8d220e7207ac0f50f1513a62d2859d001a149a1b4c1bf06d112de18384b6865b0cb427441cb85ea072a53cc96b155529de2168ada915706cc4554a4f889249fa4f0c2ad13c1248e4918f1e872b02a40c14151a4ca23e41ca8151078d098603d822d253e008c092c12504c129367c88f93087e3922485c00d1215026e1fe809a90db3ccc77f8e6d10da38e2524c2091f15291e5b08b2d05f229aa51fcb2d142728c41538aa8926b0a4c9938882922724d4509428f922606bc1474901920215aa48bc71b0366179448b4935926a0a9c1568b9094272ac455a82ab1425106624f84190ec522de99388b6947313442484839947220e251dcb2d14620a74585426180b209841714a35819a060a0f5cbd503d6317a510cb2d25562c72210c2630842) (ReplayFast.packedGroup 6 0x116435b848298fb11849664c7ba28e1d5263cc52f14fd26a631288d08d6f1adc3568463135124a6a0e892898ef431c63ac06d003931ce00688ba98e31a2c9974b7b8d8e1a1c34288d0966b27344edcac113862bb45a1805b968e016c58b47eb8fd60d7a163c9db166a0b1a0ccca15033231c45648b7b07f636ca5bdcc7115920fec32d8b7b25f228541528ab902e62adc98587f91fae26ac04a877c98e31c2c50a865b01de26ac50a83fd00be488c8c78b3905322dec97c8173121a2adc52c8095245131ae0748a1515922adc47089aa98cf063c8854c65854a2592631c03526691cee38b85390d5616742f2873b1351256629c8187117a2562630d1a72739317608a911e8aa707dc2a94c5ba2921d5262bc7ad06bd048e38291f10245036e2fc80b901b52e0e153821686730a9c19c4b5f80da3802470c0950b7e2382386c19500be1c341558b5f24692a2e0718e40931f19e49fb4969931e255a3c8cb8310b11dbe22082088d933c1c4618e688d8b1b944b4467786161dba254c7170d9e1b241dd941c84d7179c1358978894f01b45be444f8a6e1dc4a3040f1a58a3cb473b8cd50d8a1e4446193ed0eca10b49fa880f0a9203c47ae8a8b086a3d4462b84a70cee113c95092de894f335421680f11eba10d47a880c7094e3d6c90c84a91e8251dc96b4c578bda179c22740f18ce250fc078926a8d8b3cb473b8cd503d24fdc3628f5d18ae329c21a93ed27ea3d442a7844f0cee17b42b64c579e5a39dc5458ca6983f10bc0e24569830e0a242b4439384820e4a5a8c52716a24a52284c5ad0a11124e1b8849295af05e406948118d3e18744088ff092bb501c798495ba60625724a8c0c506511b7627286ce891312244ad4219843a08642c292e28d1f161410e451791060aea171c6dd25fd0326064895102421a3c28b82e28d3b1a74074496d92da2b5a609ca6b01ae28c220dc6a308363d8a5fdcf5f0d423d8216dc3b705b6061a5f4c66f287d1a4e0cf8692971336fc80d4517a3f6145c28d895091fb23f47484b7787664e447f54b738d8e2fa436748878cde15b2365c059110e1b2a539cb2f21722d724eec62d284125c67dd8bfb0d3e30aa17ac2f512e125965bb8a73098a2dca3abc96515790c4618d831109be1a2ca2d44898eae12224adc75712b606544ee40d382fe034c050499991ae2512164c2c9133105d60ba9363085528f6820828915a50b261648ed092b71d5c2448a3c815705a4055401fa3ba007a47bc1d1234d1d06593884916890bd617a895a87eb0fd45c4840111ed04760068023023a0242194c3290e812e767a28f6109463d5a59ac43b085e3d5a57ecabd20062b1a1fbcb3507ee270a549d1171116092a546c33b034502a603b80a895133ccc71c8eff27c239b2543c4eb09de13c45ce4a7d8b965022092c019024a0882141c0ed05050bb62448b2c84c7098c07442c79ea610d47b041ab953a2abc1768a9e82f70b1c60981ab16c1047608e80d280e305ec038494b801a2a2215cc533057109162c0824488a706cc22942cb8e0a0b2a07ec17f01f91f5e29c87d684c306c41304151a3fa05422f9c71d0be5233637988cc91f71ae447d40218e3e0082413c1b3104d01c60b6807091c30ffc47044c194fa252c26042c7858e2d12524cc1f149126ce409861c929325245468a93097a2a1a410c82115f926be4d789b298a3093c42b817921412b3e5678c30978f2b3452c84cb158d037e06f80dd004525264a484cb097e2f1a626c4cb168930fe5338a6b23a6280a50dd3311591286650c82171435247648e8f1c819b099c13280cd2129091612293708d3b2854563869d157927660e893388ca714543299388932b47cc0ec86f3116d1e8e3d180e8891306744df444f889e12223d1caeb0556287a131ca610556280a064c0c904c51d768a7899513b20bac4ce41078e220ce43ae87a302d2041a5cdcb9b2085034630680d1187d31266db8f46988739047ae843f1eb1077e37886d103bd2a965528f4a987f028444f8fea87033cf41c08e06987b3d4c72184391ec1083e0e9820e8a134b142844c3b8896382261cc14b02820e2a61bc28905aa061a618c0a107d130b69b783ff07f6272260bcf29118639ca194c32904c529265248e9a93bf008c0508c1687eb0fd44ef4c2b9e7a513c703449984924a3a1a8c351093130a621d820892bb49e44ae4509877a142433c93ec8a130ef429b85650a924f921bbc469182a10aa124c9cd0491028ea2580a3014e0dda124c249290614249914bdf82922f7a612c01b139d0fd61fa89dc98471aac35a84f2982b4ef42394bcd94ba280c90b8a6a929325245e64bd78b7e2bba5c3cb05144a485c58e4a0b84924c0a32fc70b0cbd1226268848893b73cac79984311e5d25dea1484332865050e0a1903e8f170a146a443958c2a0a2c1ca4249939a520c3c594350491254e1998fec87eb0fd420089da83bf4c0c0ef905900960faa1aac85106aa499a47bc3f9170d175e52a84cb14150da61b481868143028447b423d8dca08f2255c6e312ed05360ca895282732c9c09c819b1385050e0a6814303050026004927286d30da42eb448997ae12ac2448c148acf0fbc2b34c1f9f4a3ea421d8f8a9833220c14b4a818d12527a0f1ca8103c5305626890a295232a447d74beda026385a163c2c716952a46548843b17d9)) (q (ReplayFast.packedGroup 6 0x340c4008be30ec21d9c3b687d1102600fc65e927d19a617dc05d843913e2167c20790070e0211ec13f81ce807f317c6118c270ef220043b388130ed21cfc3b087d10f0a1db45ea8cd503d632fc6818be3007e14cc0168bd1017217e496e86e919a610e44f881ad08224974808859f200e1c0408c847b031a1d6c04c81cc8dd33354039832b888e49b20f5c32b151e338403982990dee1ba433d8b95184e196c5ea8c5f03d614cc40087610ece1e14409859f19a649f45e98cbc951f2a3c195c32b25592e8e321865e80e7308c03946538a962e8a0d7c1af112e172c329899697db11f46064bdf81420f925dfc8c513dd19962288664970b280c52b805d13252e0618582c091eb17b42f388f4902314ac408475b8eb620d49a3485f949a217c21e8fb496df19e41df4b638c824f923aec75d1c52009c6ed423f8b7e08fa54bc32b0cb20daa1a9c1f1200d06b61a981ac94f7308c6434a758a5a409a19cc1970671266e2618c5c908b000c422446f984611ba32ac3012101124e32a84928fdf00e404885ff8292308c2ff42cb97fe11ca0c0c3fd059503f60c080fc891f1fbc247439586560e524c1d04916dd18ee29c863a92e32e147f4426184c247ea0a8c08f02a125a601c8bde92771ae45b145f3836217ca3c4c78926c903460d980d0927315245df45798a7215e246fc1b114f5219e04580a08fe30014a2d478da3161fd43a791908f13000c2f7475f92e22d2a10dc21b043e24440404139a70e04e213fc78d04fd183e550897c8aa3231445c849e89231524001860e86f31244247855106f11d76014802d1ba11ca63ae83fd14e91c1e1fe92490ef90f161e287948d1f13843ca4555a34e15548aa460f99160efa259c51116f90db61d386d08697100c00a4003878a000a088cf290043082473940038ac60efc25081110b56000c2d785e50bd20f0c1a5802110ce0c6c17a8cc0869716bc07983be85d33cbc1048e78859325246328a068007044416485e90bca0efc2d7800307860ba2193d3b70ebd0ba603988668593158c25083be84a319bc47a41e388c24baa0eec17f0526222a079c0391fc6000e001846108b6112c0068c23007204fc0a98149236e02141c88bdf01be18540799423272212ac2d185ab0b6230c411289e7093e1fc438a83170d0a1a2c4a2867911a2077460c8de5069503ce6118149027e003404280df0c2a00e45ef845b02a646dc1c8845f01e6007433c81e2844b21f410140f398461a3c001845f08b60f1c6118149027e003404280df0c2a00e45ef8153236e0e44230844b01e608948aa8c31130623e4376836d239e03dc4cd860f0cf215845bc829b185a0c9a112c497085a00343c489e7044a2fb425986eb0dda306412882e9194624e416482090e0d089696387290a2103ce001845f08b60f1c6118149027e003404280df0c2a00e45ef8153236e0e44225849f17de21f43c489e706da22fc635893901e60dfc112460b91be4ffa126c41b152d032688b824d0ab2079a001c0030072006406480e0864f0c9c49d860a81930214001cc23001a433406f813f0292185401c8bdf23720ea4001846f08be032400e81e3987646f415d40c9801a433406f8c23027e052430a83a9000611bc24f8bef0809000e611846f08c2117c22d844b085a003401c86790cea19a41de81e3080a260c5c0801119fa46e45ef836d027e05245bc86d101ee013c06488ed12d2000a5c0c00d00722fec0608b8100452fee611803906da00645c0c08501c127d626589f493070034611817102fe01dc052898283c7308c1de800d0ac6155c2f3855d003a235c01b834f126e078c0b8817f00ee012c4c1c0df1305078e6118fed03c60044027836c835b06b495344a98b5612a220dcc0108362fea5b5cb81054a2daa651cb6115ea273c7ff8b6499433cb42178f5080e305e40384c9b82aa1b3a614d1b50d8a0c5a611cc29193633146118ca119c210d466a8cd302aa00e47ee4ca198be326c6628779041130a664d8cc518461de462f8ce11852336a3bcc1e900da1de264dcb9519a9308e95a8cd4957f11842504a8f8cde3352193c3271ede3dac34f8f6c922b2ccc1878a60920b00bc6ad46fb8a7a1cec611468f8a6e50c448a856485ef4ebc29c8601112d0bc637d86e50de6179448242259efa3bd41128e9485d32afc4d58ab915924ddc5614245848a2ccc56682e91645091634c8cad05e20bdc589407f80fe0914347834c9493028c8aa494d87c609141f249158cea19a4482419981d22b1c0cc8ac283bb021411781dd01bd236638e82b11299210684788408b3f17dc8ca43f787fa0fda246c61326f50fde385806122410efe1d984a719aa17ac2f485e50a6e0034088859f09a20efc54788d909190efe2f284a7076615642f58bbf07ee0efc1be43f7876617ac25385590bca2efca5285e919aa044423184d103d20f0c548846907ee292212ac5e90a6e003412a83ef11a615aa46cc549177e245446c4c978a9607ba64ac53f08ba15da4d9d01713661ec2649c5490d1b14e4957447b8bee02ec39e881327fa036430f8701020a11ea212c56d218e00721eac533005207c40dd41a58a92031c925847d084a1434346841f07aa0692647c0351fb9323687d8842991719e48684c878202010c003807102920e2a023c14f008e2d62210d0430ec61082640c5390cde) (ReplayFast.packedGroup 6 0x10bc2068337077636d2206c001085e10dc1bf8431081a20fc25644318ade0eec607440d8d2a0eec625440ba56201d2000c0010f5a1ed439287d10ed60dfc1b7949d08ed000627684ef0862103420580010a060d7a256cc7d00e910c63ed87d30ed61c9c1bf836f086211de209836f00ea11dc33792cb157e308223bc36f06fe2f8403a856f0a7219bc1de90c718222f740f4803127d510c63e9872706de0dfc3ed876b00ea104c218856f17c214e433783bd218e30440f4852d25b22f72218c7d30e4e0dbc03a84312596147a218c02f0fa61c9c1b7806b077a20ec64f4413981201ac64e43af886e52720f6c5390bda25bc1f7856a838b17ec05f841280eb01d41dc81c480eb07145ff8ce3075e10c403a842d03da35146a1843f185e31a423b8761206e4bd469044778f6e0ea41c68d3283db01d42168431075e07145ff8ce3087610d460087d91b86369464181ed0ec21edc1bf838d1ac60f446bc41eda06e4bd46954075875e14a4218802b03da07145ff83a900ea370c23b8d7880eb338c298835f0f621fb43d687b717fe13b42758525099e35f435180751a5a49bc65c41ed875e14a4218802b038a2ffc67185ff0fd60dfc3e887e9095a0ea43e1901709b636a43da851d0ed6327c64281ed10011fae29484310056338c2988c568fd32ffc6718d630a4a35922ffcbff19c6312c2928c4e8a530ebc0e28bff19c635142ff8d4288630ebc0e28bff19c614a46a28d43086217fe62a83a91a6510c62948bf1075e350c671843f086234fc61785ff1a7514a61d78ce30a5210ec21a8c010fb2303c6d285ffa3c6323c02280430bfd14a61d781c517fe14a46e18c83006211dc3f5452997fe338c294802f0a4a30445ff8ce3005e14940358c9f006646c46b2836f0e4a2ff2294cc0d17fe338c6428c1d17ba14a48f18bdb0fd2012462c872506de31ba606cbff19c600c42928c4f18222a1e53d91e28fd70ea46bc45258a6214923e1cce30a620d7c3d887ed038a11dc2948da51af2358c1e88db48a4b1fac29444db97fe338c6dc8c471aea00bc22084778f860e321d7c3bb038b338c0e283af08ee0d6426d863908824f9c34a44db8782071223bc43508ed0ebe0e283af08ef0f0431c43af838a338c5ff84770a56136c018835f0f5a1edc1c683b1075d07166718bff08ee14945438c0d0c7214a43f687b1038930362928a8717fe11dc67183ad18aa0eba543cce3087610fc31c8337172a1a521b7c4f109de0dba1e8c47d07a22a1a0e2c1c509b5300621d844118952ffe1de864497f70a6c659895697df515c9708a3a82b7048417f815a97c70a64a064bd58be242625e9c04918612f4629f8576976f28ac14e8b088df71b0402c86fa976b07f45be4bb3987a2ecc71f84311c8d0b6629782d8859b044c16642d98a563a2a040c08105b12ece61e8433087e3d5a5d7cdfd1e9e38f47398f470a6602f210dc6110d9d00fe01f821a91eb00fc47a407f807e01fa128c03f04a1032601f80c8974b00fc61446fb807e1bea0d2c03f03492e6601f8c38808f00fc0234081807e020235bc03f0d6d16a601f85a8971300fc640473b807e1cea12ac03f04a9256601f8958914f00fc453444f807e113a5a8c03f16a115a601f856885a700fc169426b807e09aa16dc03f05b5236e01f88da91db00fc4764b6f807e30da4ccc03f133105d601f81748acf00fc2b34969807e25a20a1c03f02850da601f8368928b00fc4a242cb807e0b2a4bcc03f12f124ee01f893a828f00fc0a34a9b807e2a6a31dc03f0c752d6601f8bb695a700fc5d24579807e15e2568c03f173116d601f85b490c700fc4314a8f807e2d622bfc03f0afd245e01f8916934b00fc4d24855807e215243bc03f10ed218601f886091f700fc47d48eb807e23aa449c03f11251dc601f87708c2b00fc30a44cd807e13322f8c03f0be1166e01f859a8a4700fc2914521807e1482214c03f0851057e01f815e8a2300fc28844f7807e13da27ac03f09e913ce01f84f280f300fc03c44d1807e1342231c03f08c5102601f840887df00fc1f743b7807e0eda065c03f01950e4601f8390871700fc1c5436b807e0daa1a6c03f06990c5e01f8316911f00fc4474189807e06220c3c03f030d060e01f818291c710048be45a1807e1c5c34483ee851f00fc006902f06d6278213dc06d03dd05de29c8577007e168429c81b10c6e19bc5cc866d11a2118c30188e323f64a7c13d822d15a605dc09081fd051e4a3c1ab84e71c3d16865be866f0981090e01f82430b4113068ad848286af130490a83571766132c5d74975a8520ba2114c43d0451016e576805b1385253684c892a913b03a44d58ac91572177c50a487b832a45b2066c0cd216d21061cb86d0896700fc25947798dd621ea3adcb6f218d0b8e89a83fb05c51d262b08160841f083c44e4701892e2e222f9c5cb069217cc4ba46f7855e4432374c00b04b624d22aad0b50aaa23e208cc35502320bd22cfc3a9121511ee01f85370cda199c2ad8521000a16d2208d15511f2253216ec23314124ae213fc5c922aa2ed2114c43b1c8d07ae51b82f9140502ae02f87490e6e02ac8f541cd8b9224e4a5241ad8bee10e405d8ad08233083416e8179108102661148f1480e71d9c409859e807f335401f8ce1192a01ca01fccd518be308c6138533005a07ac65f8bd50ef2))) (q (q (ReplayFast.packedGroup 6 0x36c90c826481b705040629077001a02041458699026242347898f171cd238d477d8533087e036a0a0c1410689052e2298934828308f41f98369073e093c0628081001a23ac1b8814b0282003437988dd010a0f4406f91e3093623b407d89d507c2060a1e8c14b02822e6495f88ec847b08f41b4800d077a0f441d983e287e7093c1e94369849e0da41e9d1fd23890da61e9824f233641dc1cf80c5010200341f9840d06d2318c0fe440d8b16279c48e8ac9156e2b1c3498abc87e70e7c20243698b461aec0a0814b0d620da4451889287a70e7c04081e9085a279c20283c302210e7e040800d0006226a127c4e5018a0204047824f0dca173c1e9839f252a33421cfc24f018a17542e590770b6e122420289e717de3c32127c08f09ca02041cf824f07e6217481743f3811e0e7c2d5824e87a71a2c908439f89ca0314040900f03a242fc255830710ad093e062808f20ee093c183839f211a352c1e9840513ce3c321e9d29513990f160ea8ccd10fa011a1cfc24f09ca0204006828b06e303fc42a428b8e2a2dea127c08f09ca0204367828b0a2a0754628824f1f8a0f12145c4e50d9e0314040907705161584365428ba11a0ef46168f0c84ab05c4996824e8397218444d40fd8942072a062c3f3060e1034821828b073e0564949825501fa031483b869902620dc42718413080a410c0ac8bb3014e0f5c1e9878b0942141a209d043176611ac1b74371a086003401d83ad07720dbc4f380a513be0f8c936846d06c20aec24f825f06e2352c293440d873e0fcc0ac8255018a02040f48131081a0ee46168e731e0238f455289192575103612a80c5010207a41cf83f302b230b4a09828b02fe42fc183830f05ce03f4006808b02220ea420284dd014e0f5c0509265166a1d1c9c3428b873e0fcc183830f01fa41dc54782bb01f60a2c620840ba4ca22640cc43f38dba0e7e27283c304aa031404081e928260ef4616811085673c047a78e3d10363ca212ac5ab0e2e0204006889b117a35ca09cc0850a2d03f604080fd20ee031414c800d000615842ad86790cd60c5c2db84e50786310c616813881fb020400685610ab619ac27288da81ef30b41dc836e818b0d1427280f7047a09542d885ab07860314040800d20ee03f415d8a8707a248644548c3b23ba037c1bb8689073d03f62ad86ca81ef09542d885a30b560f0c28480c5010241dc183814b02821ac40c180fd01ee17c41c582bb0cf24fd207ec00d11d6234415988b923be03f212ac0c5007205240af40c5878616ac006825502a60ecc06283bd272208bc48e83f313cd095628485ab09ca02040f4800d02a60ecc1de939104aa26bc1f9c3e307a3168c2d58549089d09567948f4f1e9610ec60b4081811e095404090770b562bfc616875686f726146f940818102054c12a808f01020dec03b85ab077a031480e838d985a2472062c03923ee4714062833323f90dee040808f00da2df401c814901e6057a12ac3450103020438b87150ad90206047837b071a020412a84e525261b1c1f986870cfa42fc1839077252a15b433d8c2d114e08dc9fd840511d252041e843f38d0e0c1c2f788a707724a5400e8605125509561bd86bb0d620fbc760837b0d62167412a408186f641dc1f98413071a41dc15b808f081a0a2c160871506f6003421788bb01021b5c2054413829e0dea206c37b029e41dc160867906f6103438a808f071a104c2178081127910be0ac86c6882741dc1f9837a881b41dc1bd83f3011e0e3483b82c10cf20dec183817f127a01ec967440b914e2a3c4b1892a87e71ac49f8834d05810f4654f8a9d155647fc54c43af91760fc21c6c08f20ee26ac1c68ac707fa03a457f8ac7283e2af21c6c08f1356139454a86990cb601b450a805d1b9a381c6eb8e03087e187492a883086ff10042ee437b86f6023c83b8abd13562b1c50a8713048d0dee36e837b20ee255c03680cf077a0f0c5b1437b8dba41dc2d583bd078a2ddc9c889e7123a3c3411782c10d160d321b7ce731c7a31247a7435992ee2ca4a1440db805a036a1a2c15319350cde1eb81828397293442f82291ca107161f981650395033e38d800d0ac6155c1df85e5078619e433486fd0a4208bc48b8c7503ba3fb432940758a72118c2934047828a011a000ccd70c8a0eec00080750a72152433785651772000c06785ed001a00042a480750a7213c427684eb07523ff41a78ba0800300046378001068a0cdc0008d5d00ea19bc29c81c513a6355a0e2c0011aba0d141dc8d2f00ea19bc29c8c1f0f5a1f441d781c5186a33b423091a286a7041405d8433200d033e1dd80750c02112423e8bed07a2108c00980cf225e250c1bd43378776358a028c039002603840288013007204fc0a48a9a800300041a98d3f066e0ea41ac800106de1eec3e28db9071a35d21b7c00106fe0dbc209433780020cda1acc001077a0cda000c07507960d641a9800100ea34ec1bf8c03077a4b2c6d48c9906de1eec3e2838d075235c21e5c44907950d6603a800106b211242054353800201d429f8577077211441ac400180020d4c1dc833686a7000401d8c0700e9000600080751a7e0d4c617846108190d4e21780011a7e02eca4e87d30e4e0dbc648863900ea14e433792cb077a51ac5f88d451a0a0414634852f06a510be216840d8002102c69f40018002) (ReplayFast.packedGroup 6 0x23c0d1908d0072075c07d901b00f2114a062c90d223a4b540b881010e5a49bc80d80c8818703cc4d18fbc80e3294452a85d7097a27a45254053825a04040298ccd025a158c2af946b03f2000c2ac807101860ea41d689f8818743341118039001a008c0f485d90186079c06280c902e24b548468f731c163a1c7758884818b090411680c50311030e01c800d0046030c06090cd03a2052c37188b11ffa08b429180c5a23a068a038c019025a4e0a029c0390ac6157ca3580030ab20034038816f02e2014c062807b00fa032446691dd201a406c4dc80d10b9217b44cc40c58072003401180c706f227bc06284031b05014e038816d025a00e42b1855f28d607e40018559001a00440298cfd082a1b5413c854318fe0eec1d484b5119a11541168215113644741aa86ee80e300e42b1855f28d615640388039001a18540c0807700f601e407d80c88303185443e84530046060c80d80c70812029c1bc412d829204fc30a800d010a037c09641418446050486e893c825b07e45e193ed292a4fd2092c84505ea1e547fb82188137003433785390c22015c1b292c525964ac421684590892118418381e9000604b4422911d024a00cc80c91ef0f2a52ac24489d1093e3fdc02493392632123c112839d0c7e0fb420182611266262441c865d10422c0404d81811665098650b86c8824b0c1c001812d006608cc2ac92b1089211649658365001a14e41b8941d078e161c3eb91a70b9209840928bd286e34ac422c812d060e211433788f4825b0c1c00185592562003429c80f7045a0dc438b8629117a167c09643718a7219bc95884490c6a17f489389d086d34c644e840f780664064982882b01ed0d161a28e891d06389c5068e60868b329c783430786ca4b1429c866f18ed0ab62b18636847b249c73942378bda25e211ac66f0f96352c90c8b88845f14c4a07421f80f647ba0e5c4010e16017415691f12319058e810879c818b23141cc83788127003444b4081846a024c2e9405b810201b45be805b010224ec83b805b01024c0403680c5011e058c4ab893306f50316040805b001a0314040806d16fa058e337805a818b1aac35a873b0acd02ae7128e45045638da040c0ab00b60204047800d20ee03142d5821e818b033c23d40ab818a016c04086c101560ef41c640c58b560202055c05b010214f435a808f001a08bc2be91f70c062d42040c0ab047a072c02d80810c5a18c427280c5001a41dc0b18237080a021404583a9068a0c1c50488990d721abc2c48876868b23dc8d386d1057642341e28932860f072c040808f00b602143168d4b0439058e047805b0c5218c4006907707da0fd40428345082225a42aa8feb07ce1e541838162868b18c4504893d04aa11745c88550846f023c02d82371e922cfc78e845d060e243a000c00121e90ace00090c082d700040b5426b80021caa132c001101504e60008806815702ac11e81cb00b6020431684e5018a41dc244808f0c220034132821707da44f44f38fb9011618fc12a8a09124624cc079845d057604e43ca88f702a10996389908d278e091c3838095012e1e8c47b8a288157016c040862d20ee072c2448be513061e9c3088b7513f602ac52842558d721abc0c3423d8396016c040862d0479072e006805b010218b406286290c6215642cd863f0e2e17bc1f6808f20ee072c97c8a19135a25b4976870d15a9072e062871700b615640068075117a139463880810c5a10b40f490770262072c15d8569152e127c0a08e411eb639dc78180b918f1072e0e5800d00b6020431680c50c5218c42ac859b0e2e17bc1f684e518e2211404781fd04aa23247888145029e3f0c243818284ab18fc83b848900b6184412a41cb801a016c040862d018a18a431885590b3618fc38b85ef07da10b483b848903d21844962834b039609565f2865d01d1072e73482091e0d0206062805b01021c5c2b189788103072c040823d811e41dc10fca1b0d39072e02d81cb001a1a1c4d441cb80b603144b74081810a031402d81cb14121ae435780808397072c062808f00b6003410f85130c7629ba0e5c4e5018a023c02d9077238a0c1c63884b700f61c54537821d04aa4454846893282b3054c504414182a6248a07cce45087a3d7a065c61503f90316272854500b614e437686e50de60314316828f09e5031627280c50a8a016c29c86ed0dca1bcc006808501962f441e3857f258e2d2429340cb84d61012062c05b0396143429f8141018a054c11e40c58282053c0a28159001a016c2e885cd13c222d42ea9077018a2a3c8f380cb10c6137407d80f90736093e15d88ec847b3f44006805b011e175486b91c50ba217344f085c902820b9c0ac835913b5072e006805b011e175486b91c50ba217344f085c9113e18047e8814105ce05640a989db0aee0d620a0c00d00b6023c2ea90d7116a41dc3628a0909724be457e40f78716274206dc0db123639b206dc031005a38e2062c3d907bd02064b7897880b7509c27280810b5602041e18141049e41dc04083d3282603148218fd109c62b045a1943700b503160a080810d3204c461683bd0565020612780c501020034367828b060e036c07b90432036102a07bd0bf01020504127800d25261b3c0e5830705ce1a640988fd11766276c07b847081b7003404092930d9e42fc0e583070516)) (q (ReplayFast.packedGroup 6 0xa45e18b3108ca3d742338f58807b00f402280530ab207a400681fb250e3ae47888f37203229ec01a8453016a3c0c3c38f50807b0114029855f000607a400685d91eb639dc0a08bf50ae215cc2ba88c51e823b7c041807103fa03c463f803d13dd01c601a8415177e012405a404580ee04b4038804500f2078c00e4077800601c40628543020201dc04881e906b2082407c4101825a158c00682f70892040207cc071018a011411e40c5825a024403b80710abe158c001855903d200342ec85ed0bce031403a80db0ae2054407c8e7b1c4a10f451c869911e903e62ec81e90006158c03b8091025a03142ac800d0bce17b403a857108c624c41048765085a03e440784830d32082a0a8c5711cf23d7c4988765101e25d41058699149d04b603b8071000607a40968151100a39e47af822b1e4249bca0982e882a3024403b80710ac607a40a882092826474416341759ec6089c77241518006024403880450bb2375c73d8e7d005625042b98e71075208f2096c5d900060114048812d02a2375c73d8e7d005621bc810822e82a304b403b8e78829700342688527118e16148278174825b02442b181e9224a230a048c00300e23cc403b8071008a157c2b180030ab207a42ec8f2f1cda37dc2978029025a052c44281b90aea1d9476c880f0a021a9478c822d0121052e0f4800300e201dc7978e6d008a37dc014812d0a5e157c2b18559044624bc1158f19037602469378e391cda14bc797800d0bb21d843b287850fa2203c0a585910d32293c80483591e563bfc7b38809098a02420a5ce390a0a15c429392950c0618041618eff1ece0962096ce6d0a5e1764799869f08ce24bc1158f1924de38e440087670eca204c4078ba71ff101de1dd8071008a01dc9f2411d871e127a03bc15109be1564001807102a201142af8563023a127c270807681a73cac1048e74812329fc4828e6c80ef11142e48ffb0e3e1ddc22d842d025a0f7403b808d26420bd44924077814e01dc0bc81e902223fec38f81a30b92507400689df01a60244111814b0a4e242c11682150e5225f20a5c25f049d04b61d88fea823b01c40a8842d03d20c9c08840d1801a0c4c3bc92d080e304740688071172a01142af80030aee10b422383ad007607a470185d91c8639e47a18f530a5e15cc05d888514fe088c2e08804823b115c0a841018abe158c00689590e2e49fa068c071172a158c001811d020204b406841018202395208ec0710ac6000c250845d08ae3eda080c457094103460388563000607a4250849f085a115c23a8fb30bee02ec20787db0ed62004751407183d2000c5ca814b0312157c2bb8447020201c430880d08203157c2bb844709720eb400183b9283a12bc00681890c22226c0a5810117f200342af8577088e00ec5ca83b9075a000c5d584b90312184444d811c80e304040a5805f03121a7c2af84b900060034308889b0ac6156424f80711486294c04b870b0e0d06260a8845d075a39f41dc844708ba052c5ca800303d2034400184b90ab2157c0068447069e117444d836302962e540f485d91e8a15cc4428223044e3b94037818b175604720a5cb95008a157c0a58577085a111c0c48e06816302c499441899bfe07a46e68dd7013300b404c41018202052e22e81508203000c02281011c0a052c02281010d3e381a0a5c003001a12e444d856302020d7450089fd0e16052c1f683870f821fe49848990829701140a581010972000c006889b1bfa37fc0e18ffd230a27dc2518125875a37ea080c14b09722e542af80030ab20034092815108ba226c0eb8ffd08ba12e400683b9075a0d3c0c581890d3e04044ce418b897204c40c541d78006003425c812502a2117444d836302962e542af85590e3e17b41d6834f02020c0c08e818b83021a7c0c4cf4f173a27920c0c1c306dd0476042808f008a158c00681cd1b060f9c43e877702f205c434780a1023a0c4c12d824e82a3158c250414b8ac604b2092c563024a04b622384a0824b2e5464a800303d203467228f55004e0342080c9f513ee12fc4fe40d189722ecc7228f631cf6026640087690e7e1d843e889f113ae131480840458202088c00180990a8607e40fd855f0ac6003480c803313a20a5402280490942127c6d683690896105c44b8837211a0342080c0030132150c0fc856303d2406441f80f7006627440488bc5008a010c02484a1093e36b4216877702a20b7408840e1806a478c5cc80e0815b3c1c7348f170ede38d204cc563093e17b42f3883f03f207ec99c8329203202b41a583ed00ae158c00181e9094210b413483bb08de4234080826105ce049404c41018912423408040ad8ac6127c4e880450006003404d83bb1136179c41f8033041e36742f6834b07da07e40fd855f0ac6156427b8527011e20fc99c89d114f6010c02290190446015c00685d9094211fc2168471073a061c46b8407025e16140c1818b068a146498f8095015a1cbc7eb87e30ff204b40a582c9133e25220a5c4f916d621ac2528bc0825b281c27c8a30820303a40808b2d066a2c2a080c70b0f562c1c8008a2681a338d47348f07264a3c5c04d8f1081933d34739822304564bcc78e40c58bce11842b1823680f3014c2b1807901e6128203cc053172a158c2af946b00f21284216822303d21b2203cc0530ac6157ca35849f018a) (ReplayFast.packedGroup 6 0x3ca421a802120b62e540884069804204b49f24021804209ac1b28069249a07a42168457088e02647a5426b804209ac71e403583d20822010c03500ce4a84216845f1e5201b40f48020852b044418e8bb085231524242428f84d64f9213dcf471e9e3ca4135827b1e5210dc088427b817637f4031829084f3152407c426b84d601b47948f47086e09c60f4811084d709ac04d844917d109ae4018e731e521dbc7a74269a02e3d3a05ec2691d6e3c0405c81e91bfa041473980030a9602f47948535200e3d24220868d1e9d02f61348eb70532152c00181e90a763d24a1c81010cd219d405e8f4e84d30a640df81fd1e0209bc05c81e91ce600b42ca8f4f04d20d947a4426984de3ca449887610eda1e140e78d9f1e6a3d1c18e8f4884c310b4a0990b1058d097e29b80f884bb0efc2f280a884b34d6c0718e34849f18dca3b8e46849b09c409c424389363c4211ec1d71be508de29c854b01f108964208404843314e41218627042b02047f6420f8a26142c07c4137946627645a78173165e04dc62280e8826f272c51989d9169e193c80785d5026e2cf2105c9c915de2d845ae8a31012a1f1c852887a83f726fc5978aeb1ffe2cb20fccab7158e26ac7ff8ac883df025c13541ed8a22079e1f780f883c31c5426a41dd83361e420ebd481290d06ee9478243093106e694c880081333d1c7a78e73013238f20d3ca8d030506264098c530c3503e62b580030ac900ee93683ad00760ee429d86f903123fac49c9111001a069a05ec65b24da10b41e183c1077219ec07c84470eba06e429581bb10521dac9f58ddb1d0a38a405e8e98837714ac30e861f0d3e17dc7d041b99c363f9c7d58f711c9a3e8c2998352835f1b3c12641a781ea02820c5cccd03f9062637c83e2802b00ec1dc8015067e019a0c0c67902a1056e001806d00062df20a8c3bf006e518a0a5c2f9109d04b62a481018d1a000c5dc40ef8342056a062c00303d9027e03a81ed0a961a2ca38404f87f64d2a025c04b03d201b44c781e904f5012e04f80c50096013c5478cfc818b07a4a37409f90fe1c74870867903d2027c67e946e813f07a403693f680f31214023407180060a644868957000601b414c8071003a152c006808f094e19a404f855d0532000c0368071003a01e406281ae80f3000c14c84a70cd2157438d806d00e200742a5800d0dfa01e403880c500060a6404784a70cd2003437e871b07e201b4038801d0a9607747f685852529027e0f08997175a027c25986fd23d10316001806d0532007425380c5199a00dc9f240c58e36000c06283b704ba17242a78420818b157438d854b0006003444b88ad07e2231c2c28a0b0e0101c6001829901de1c6c87c8071018a03e2038c00300da2df4038800300da0a640f783b901de19bc38d865b019e49b47fd84470dea2eba038c3b901de016c14c807081f32e54598867a80e3155c38d853b0006003409880cf24da0f0401d94630a863fec04780850662194c0388fe911061fbc89b844d03022a3c20d40ef800601b414c82a316fa14ec00190c7104503467cf8fa90872392a062c64f053502d6077934c815322ec2884091a7da19e400e4083a1e614e438b873b1101014e1b6840480a3022c0428052808b122c3009350806f02441dd83b9008a1c6c00680030bce02a40418037209e3fdc0bc81710b520074259866b079a24da01bc0cf0e3600342ae8557006e000c03684b30dd60f344638051126e05c4025888b069202d45be81dd0e0231b424d80f308e102d62ae855700061c6c33c8b6901a20914377408380060ee402280830cf201b49fa40b188d213441bb40838bce0ee4001855d0aae1c6c00684a70a2219a41e6808318e902a633784a681230ee4067871b001a023c04680870aae000c2ae85e7015219c403a85790cce07b434880910e36069c001897118e9024638d81a706d6155c0488a92815302a42f38003010e023404783a908060eec1dc804500da000c06780b1016a193c3358fe9003902d638d800d0aba155c01b8003030e1bf433d86d5235e08cc18a88d906763fa40a5846915221d7a058c003019e1c6c006855d0aae00dc05886fd0cf602d41198a9305620c5205ac00d019e155c2ae871b030e231c01b8211115a182423483571eb102c62ae800d11a6084417d40a9819e1c6c1dd800d0aba155c01b85e70006021c046808f077219e42888669079a231c03b801d010602440f28bad15a608b443f81a28123155c38d800d110632cc2f982db2789020e0f0807992e2195a03bc00300d901c602580a880a71ba401140518e3600342e58fed0dfa24da022c0530cf2014c02283b90806520c02840538806520c1dc8d9d0039011620183bb07721c6c006804480a319c4973801c808b155c2ae85e72132107c1a6866b26f2231c009842900a20b2a021c4e90d8d00f602183ea800700f402980450006157c2ac856303d23d6c73b852f1c8217642bb803b075a0ee41e0842d1e8250742a18f590ae60a3c0388f5d08a202c47ad8e770a5e3904111940500de04c48048b6d14fd01c629788010d3e269a029c0451c82000c7ad8f2d1cee014c29a80450bb207a499488c30eca10b4a01880f17d60ab2029c0451c82000c0f48223124603dc73b8f2d0dfe4fb41dd8f58807b00f4022805303fa000c0f485d91eb639dc0a08e0101e2)))) (q (q (q (ReplayFast.packedGroup 6 0xc40ab856d03d223ac90c9415258a23f4045892f02ea20144a389a3087609443d687b10eda204c20281212626099c143826d034e073c1eb8814824308244c68620811719e40188310808f19e404f80310d7a1acc8a184f2807f0eec33c809f006223ac0ab83b90ada07a4a0a92c5007e1c8418981b3057604840ab92f3029e011c169825b16de0f649d0808b0665011ea09826d24f20b545ac8209124100fe1dc81e30cf2027c01881570ada07a4475820f258a0a6419d833d055e4bcc0a28127063200fc0234127a8263f241d49151024d0516a0986ed07524c540a28fc9024f049c17441458dda1bcca098319252a05144978209099a24820f1c679006215b40dcc299159226ac07482c9157a0abc44e415791f60322018c09f0cf2000c018893b11e900c600183b9258a06e401889851bed00c696285d90bd6000c0dc809f0772055c01881e3130a381a0f1c1e3045e1ebc407886f130a38120f1c9851c05055e0ab89851bae37dc70393251b9906e61dc809f0cf2083c96281e304920b5c148809f077206e416892c503c6092493783bb282639e44f5820885a30eec79741b9813e19e410792c50772078c12482d70bd60a44a3882d1060e39b477f8f331e62253c2fc926f037238e2183c09f258a0ee40f182490cf2083c16b829118c217ac2ec80311f7630ac4a0850500c90a4633c800304820a42018c02b0062375a148c32d06760b02124c5eb049224aa0bac1751cf909469fd892f00560d7a0f1c1e30bd6027c96283b904a2011e49582910a92011a128c5eb19fa100c4a641e38cf2083c8fd409f8cf2083c96283070772000c2f5809f03c62eec47e85d9130a375c7028df71c0e37d465886a10eca203c2c98a750aea37ec47c8de683c7027c33c83070006456c2f583b90bce016410792c503c62e248fd8a09130a375c6fb8e03194a373204fc679060e000c2f685e700b2083c18d809f04a10c6e18380030bd60ee4962867908064e741dd81af062b3eec490822b15b106be20d86cf035e2b745718ae5136a025c0ce83f6860f0ef4183867906235054107877f23f50c1ea0a877f141207e2181c6cf08362b32083c2a7020d0bee003899484ff000c13f42f98e12414a0f0c62d03c1006600c86e885ef1c4419c42dd831e432216ac0db1511065e898831082470ff40914107832e041a165c44113650b261ff8c5a857314e435b42ada57200820efc1df234d0a8e38b89290bde18a44f9429b8d3e3d6214ac07b273d0a3e6508f58818b179c0624285a34e09ee20280ba84e3228448f426f8b0216141a6426b800606d41df4269892e1e8212bc6eb1122251414942398e3a1deca5083f105aa25120eecb2113922d740ee8aee840f385c81f8598839b1c5407f818683672dcc18d41ad8b9617249b1418989f628520a1c62d09be0a2a096ca350091049e3058949140e30942ef93c112c9036657b8ac08193486487940bd88323052031c063132102ee4f38020816f2dc41f286010c062b5a039c0731001026604d8886809314e407c403d809200f2034c8f108090136093888880433d240108b95025a02640108069088a492c28a848524c201340a140218042026403484451c7a02dc0648f0d017a109c23e80ba819303240348099088a49b2064ce3d1ce602dc0f48f2912621da43d98269016e000c034820700b208d2034c0b7004203247a78069000619bc29c943880d303247a7806901923d3c33980990a7e1992064c0990192111c93680c9819238f47a5843f04e202da064c0b70042000c0648f4f0cde14e40f1943881932e54794809908963d2c010843b01b219e424e847d27c902de05b842d24da026405b842d019204b601093e48193152423e926106ea004c84e850d0c12456c37c8510816f02dc71e8b950192036604c8021052a4f92064c021016e38f45ca80990cf24f948ad924a816f02640108dfd016e04147868679019211f424f40c9804202ee04c832b27c902de0968099004237f401380bb0e7a036405c8f010c1a06cc05b818901920264010844727c906262a4847d282e149c215841f07420732096c0211bfa009c05d873d1ce6036405c8f01013204b423e8427088e111479482951e9641a482d86fe825b008429d93e481932a8c81e905b050a2ec205dc09901763d3c224860100d214fc3378c070ada18cc00581010b42511a05dce730ece008404c880120b62ec433c8bd90a3a4f9204cc09901763d3c230845d1c7a04b414740bb813200846fe80bb1ce60f5478680c908be38f440081e920b619e45ec40c981763d1c2fb86110132032413d8e3c8193116c7a580211bfa39cc1ea8f0d1e5200a4498806520b604447a640bb9e8e17dc04c842d0ec21d9c3e880c908be115c71e8f4b017633a42078f3f08ea0eac0c48f4c81931da43d98099085a00846fe8f29005614c41af40999e8e4ac47a78e730a66026471e80c90ec21d9c3e888130359032604c8e3d1ce64ac47a780211bfa0f544008f0d03d2416c33c8bd904f502660108dfd1ce600a49588f4f1e8e2e54794843501323c0405f80c91d6e416c15c85950ec209bc3e88f0d24ba19e457d40c9a5623d1c7a78b951e5210d42fb854b0191044629b825681933ca47398239194e196c12f80c881333d1c9588f4f172a3ca421a8021013204440f48bb10cf21aa204ccf4f172a) (ReplayFast.packedGroup 6 0x94001806d191217143f883c10121021e00688bb12dd010e81681bc800b001402440258006056c1dc80250085020e1dc80030087010c04d893b01060072021c3b902f6000c254806d003a2e04018402582b60ee400680030bce05d402d85eb0e2e17642a58101010e01b41dd89a319fa212c7dd89210d9e010c3e785db016609844a9892b194e00944c58ed8810f056c2a5810112fe05ec00183b90bd6179c00687170776100c1d4808d010e12a46a790bf045a0c2c5d68883036a24d4472825706a105ee2f585e7001a1c5c00188bb075e02a40a889a500da25bc3638fe9076a00720bac5150a3614343b8915a82cf22d412a4161968a2d1c4e18b8d1455057e46e867b0fca073485f404b83421c743a18ab5069243e40258aaa82b306748d241538c860a9432f4117833a0ff4984811710b5053e36986db0bc1051e5b78950828b07548d341298252000c099cc2d0265012e02582b682670ef40104129878604a4320932b077a0df2094c5eb00da12449f241198d32093a081ca3105422c2a07ec53b04f1039e1fc90868193054c07340b7985a008201fc0030a7203f406486670cda16d4118800304f600fc00180fd019219b433385210a7216d441381030232156c02c866f02c20ef404783b3011a038c05b411987b6062a081c05911a218042ad866f091606dc80d8373037627440fe40fd80061bec2d986c100b211ea01fc0030ce21bec01f40f187d20ea41f540e59fae1fe435340c5a0be064425f81c880d7001c00881d9116d00b6119802c80ab000c981827e808f000c15e806b00aa027c072840312b6011a035c003057a0314107802d26c208cc1448083013e039411085ed0bce28f416d4055800614dc2f4890127aa0b02023c02d01ca0fb40018233013e083c94f9361053200340468883008e1bac146828905c205b40bc8129237601544018b36808f0034016936101ca0234441808f0776179c119809f041e4a7c2f68a3d008e0ee4041800322b643cc111829905b60a5c03580e901fa075c08c8167184a02f69e0807e808f03941dc80830006456c879809f0072100c1dd8047057a41ac071938312b602f2072c00300420c9ca4d8ffa813f03942f685eb013e06042e58083005a000c119820d028e0d1c8de8adf02da51ac07882bd051a061c7e683bb0772040c07ec42d01f9040e074854b000617b42f583ed1ffa0ea4046939d09622a148778623080e10747ac8c3f189a2d2a078c02d01ca17ac0c085ed0b96051c00191bd0772244411180391ffa4e7408180f0823337746538e148207127c7ee9397092903162d7802c813f020c29c8181000604ca041c02d13da000c8ad80830bce083c38b85ad046612a429c80c528d61a2c08c929e80eb01d411940838b5a0034041892880eb083c0f3946b0d16469c94f402d829e000c962809f028a26147028679041e040c03a85d90186375c6e6802d131647ec6f3409f8cf2049c04f92c502ab0f0c9f241038006053c33c8102829f4b141df814500062e3a081d1bd058101d60aa818100ea2734107810280eb053c1df81450b9606040ac854b0bda0034001947d077601d40d741598b960604001824b28fa040a0aac14f077e05140c0820f055a040c4e6414f813e03960a385cb00061c7c3ba80e515bd051e0c0811180060b02081c1810b96000c08185e90222046656f82c08207000c0a28103234e4e7403682ad00620ee49fa411182220efa081c2410726060403d93ef0a96165c0018145001a4a540a781030aa60f3c0a3829502321c7c3ba807507760c0a08cc14502aa04643074155830208da0a3c1471f8201d4181414f83b233f48de82be828b053c5048223028a47ec03b83b908064e7418a414f9412088c0a291fb0302000c4844145941209bc10741418d5e079a070c83f01c100f647c939b007900561d68014824f152412f4121a33a463208bc16921f9039629b875a819f21cc07440bb91fe2bb205ac401058a05a447740a193361b6405a408b8cde040451a85470a8a0952042cfd7015d01fe5188a03099628da01fc67101910026004803f077a0ee40a080f0808f0214004803f02a6016409f8149007201fc33580470daa21f419b8bd4808f01fc0238009010a054c02c808b12d200dc202808f07521b440fc408b80fe19c40048037007e055402383b9022e428c548897a80ff054c16091bd0ad9011e004803f077a0502004c04700b6000c010803902a605240aa8009236e0164042896913ce30c4047800308220bc45048a1a808f054c0048059011600e40a4813f02a601640aa8009236e011c15b80a1004201fc4f340a197be028403e8883030501fe042804700120b041358039029204fc0a9805902aa46dc01082b7011e220c0c18867117e01fc0ac92b8808f054c0048059008e022e0428968808f054c0a48155001246dc02c8039159e054c8de80ba801300243388047004211ac01f803924b605545e18a90801300e492d804700722b2c01f815300b2055409f8149019e002416082bb00b6022c25891e5183207441cb8394819f033c0a9803900b2055410386e121c1033e01f804702aa016c045c17b185a3e92023c003029200e40af80e5035a054c0458bcb0292054c023408b819e011e8dd82c0807f023c0798679094100c633c80310ada06e41dc803f008e016c34c8679013e)) (q (ReplayFast.packedGroup 6 0x145ae40a1965a02041738b3b014229cc3888a1c81431c5489c408781020c2c02d8a05060a04cc17380450d320334050945b097242e433f8b1309f2044c3fa874f0276137c04340a18d12028425f8115217219fc8b440cd85ce245418f89928143271c18f8b2a813b02740228133030e028404086b30a2102860998045252612e40028c2d002e020417380a10baa101401040a183ba07ea04ec05b026602041738ac713560ff404e917d1579027652c808105ce0114002830115922aec0c3870f022612e4172814326b5024e06b90d2810f045c8be92b28103011409987fd0d9e31cc61683bb0041011638a862d0c56057c04080070266021c36681830d1215240228a8124da0a3a043c66702ce06dc13d40818c4a18ac04386ad12de024c361815f0c4a18ac316805b0102038c71b8a7702be016c47f862d038e3ffc60940938c4a18ac0dd80930b6e12e404e8987146632d4518409d8c4a18ac0dd80930102016c04e8a6d14b629ac02d8fff13250276312862b0376024c040817b0b6e1bcc25c815f0c22035c0c680cd139627044db8325013a279c4e484f90e1e1fdc3f987cd0fc21f743f183670886101c26c89c7272602840758495138903360c6815f01ae189431581bb012605ec25c89e7019a2d7427c87f50ff21d3c7eb82dc820f181c55540cd8c5618940dd817b0126279c0c6815f00b618b404086c30972041c0a6801702b22cec5778ac705de2c7455680cd0e5d056606b870f02b105364f380d7037a2cec57793d714420334397887a819b418c3e487df0fc641e494b81ff06ce30cc16f80cd16aa1d8c0508b4c820f18ac312817b0126279c0af80d7010216dc36181c1155205340838b2c8383035c0dec70f0135053657793d7155205343a68b0b0e5e0ac4831909f108605bc0df88e683771ab44b741b9a0fe13f20dbc6250c56021e049808682bf18b40028160825329940948b16828f007c0af400d89be0032093c2f3024d04662168118807b051c4a24011802200f20aec01105f503fe07f815c836b04cc82541b380ee1dd20d8c29917f5069622581a48247017c09141af81462aca034c65100d100b6192827504ee00b20d6c401295e1df20d4c115097e45a20d3cb1f163a2ba47ff89bc82570e5c0954165a0e239b47998df70c4249541ea4159a03e05940ac413380ee04ca026caf90099065e1848a5683230e94368840483172d945b08a3710662c42041c5b910190036006808282cf00340b34143801a050a028c00d00a1061e006828a830700345d24181801a306207fc00d01fd037e00680de82570034095417f801a27820bec00d11a105ee006889e82f300341c84175801a0c5a097c00d111d008e00680228087089c021879c81eb078407a812e82d73c1c73681f11bed058e73e81f11c0d057e0038bb4810718b404141218d3e0b2a03ec05d0241004e24f84a100ee004c1e3877500fa057c23e800712c21cb4238415f8e3e127c32c857f00ee43bc7fd83a280271c7c24f80fb0cb2100c2f3820f22b600140c38013006226e480d889121de2132009c49f01f6196425082fd00261a5c14b948321dd004e9e584212086426423880131a11048698587f91fae04820adc0771ff5055e5db8b2682ab058c41d414181d20a7c582413580ee17ba094c19105d63f1a093c68102f9000604a826500021e0c139884280ef000c03683c3024e0fb403b93e4824f17ac0104077800601b403b81290786520c00e407780ee000c2e483bf025214dc2f481ed024e15ec48b82710de20f0c00e40738a6601ca059c473016611c2096c299042d04760718e35022f304c5a24101832e2772059c49718d902a651887ab144d02965ca8f5a808b1934022409b80be045a04cc52f0379024604a88ee811700e492d40838e2a057a03acb5d17ae082a02cc87f258a19e415a8b7c807f2984501829d14b900b60b58781047d00962ad866d003e001c0d88ad10e91007e0168671007e14e407c8a3500ea00b43388007008e070429c80f928d6152451a803f003e50f4216820f00b2151415c80250105007e249801f24f205bc83a82ba80eb51ac8d380f90a8a1524107812926c201d4119808d01e21b8438c822102f2029415d88ab05c1020e094892303d229644968f591cee04d44618e4116623cb201fc27b007e19c429c80f9287a28d4016805902520a8a01fc02d0ce2011c202402d8ce2055c338853900060b0419e814102590096338853901f2016c51a4007804a04042a383cb000e000c649866f0a724e041f6811d13cd009601283cb000e000c649866f001a08d429c9381041e325401f83c7080a0fac0bf8203093d00961d48020800f3254003866f0a720404107856d218e28d42a28547079e4a5494f808315e5001e00380990cde14e42b68425098224ec094802c800f0264337853908ba15b4212866f0116011a002c0910a960094003800d000a01242e28086804b003412e825e800f000c04880250e2e001c863853b013617ba003c0030122152c012800d0aba22ec0d480770966172ca04809b000e137c7ef409b800625544c04091804a00340018091013602a438b85ef0f1201b40aa409b8122000c2f285c702024a4c1e08c7501221bb438b86792286079a048c025000602448ad809b012614ec03693ec81370efc0128c888123003445d8557077e) (ReplayFast.packedGroup 6 0x2b2207fc00315b503f6001813680a7000c02940fb8006089207cc003177903d60018ae081d7000c28740d58006515a063c00314f1030600186de816f000c53640b380062c32052c003163d02860018af0813f000c59e40998006272a03bc003146501ce0018b5c80e3000c5b2406f80062e5a034c003179d010e001806e8057381c34f8e02804f01541858027008a00a60368957058208f2013c05504620054185830f045a1a64036802720664f2c06081b100560b046f98e691daa0b6401480428057015401384df2066031c0368231002a10b4111865b03ae375c7018e07194e2044092802a804f000c02a8231002a0c2c11686990446009c0f0806900df0ee405b40698cb610b426f80b310d9009e0368957058237cc71a8e691daa0b64013804280ab0204023c0030ad900f600184048077000c2c14039800609ea01bc003185900d61c180208057005429586111bee3cbc79580290d3e17dc0b286211e0e20a43b580090131005600a802b1c0a39ec7ad806d03d200d4216845f04123cc201ac02b1c0a318c00a4009801200e411192f300de2822015c01500560294798402b8006015c00a835d07063eec7ad8021000e06947b18f55086a39ec001802b000e3d8c298835f0f6a1dac1ea8f15265600c40f48223118500560018037002a3cc400f895d1cf63d6c01a932a802b3d6c01d80370cf203f479d8015127d00de01b8f5a80770ee40104037800600547028f151cf607c401b8e45000e14ec7b194390cb601cc1958f54806f3c5400a8e051e62001c4ae8e7b003b07c410440159eb6005400e87b50ed6391473d80071ec6200c400401d9e62391480b80071ec5004e00384a6800b0b9c06a4003800601b400283b90076100c009939d27e9004e002801d08060ea41dd80370076004c1dc8003057a4fd420f895b1736403201dc005002600dc2504013800a00dc00e8047000a007401d8031077200dc00183bb011e0b0400982bc8077007400f80050772179c01d809f077611cc60a803924de254a01dc01d003e00141dc85ed0bce00dc001803b0776100c239803d057a256c9fa403b800a00dc0344005803a001433c802102221c7c0ad8326800b00140d98003003a054416040058076000c00e930300aa008400f800500ee070c4fc88c107020f0414d4069808e007201dc021000600ec9fb86f48077000c050401d803a00dc38d8135003a00dc0348020803b000c01d801d0a96012407d807101d6001403b80f904462df40798cfd0bb6079407a80ff0bda0eec425847108fe24ac24f90ef09020b6c14940f9800600ec07c81d71bed03e6075842d01f2329c6eb40ff800600840d9891307fa0aa207dcdf301f3000c0eb40f5800629f201dc0eb00060ee41b0802101f200ec64b86f481d749b400e80eb08061284a4193f481d712849f640d581020bd2066c06d1be502e678380151be502c651380b1019a26fc51380b9165e00345998703048e2cb2066c0cd1649034638480d1103e20d433140d18e721d2c43d816923d5033605c8b2f01d226fc51388e10bbe2bac58388f70ad902e633f80cd01720082066ca27016326fc02f80b08173100c59240b1965a02c433f82ed09fe1fe47eb9087137d02c64df870b0e0a03a40068b32815300340744085808a1c5498b40698b920c9a006c00d00d200142c1829901020b9c054400d805e011438a867b0c92193c00281330fca1b1c3d0806900b6003407187cf0846160c121815701a20ed43ac4069805e0014042805f00b6011409980b9080a033406a84df25260204099805b02020c1426f80ff03461c5402287cf069a1a14343817d056e01a45f383b9016221e407d80f5247101a626f938708da1b5c5bf8363208601a40c040d5822e2a2a05cc27b00b602e4066c0450e2a1f9446e800d07e228ec08e40b98266016c02292c501724a4c26f811701c6374a05cc34d0d0a1a1c0be80a180764fb2042c02f00be2d7c02d93a502660ff402f8045030e12e404284f8810f0ff48b74041808a2192017c08105ce1c5402d8087005e03340208a6122fa29aa020c715019a04cc022822300b62dcc25c808105ce01040028a72808301044798735137d01064e48b2d0e220712017c0870446016c0998081008a00141808c2d005e061c25c804f00822bbc53589c9163a388c5ae404181020b9c02287150142064c02084f9137a26dc3f982010f26205c3e789c68143264c536809d9ffe296a027c0810602001413d81af028a1754326856102e9010639a9369163d00be0028c2d01020c04043805b02660b9c0228699009e29ac4e4890712062c745548b5d031e044c030918118ce02bc06a87330e5e1cc439b87bf0ee61e4c3a7881d070e0e1409e814f005e08a441d82cf059a05543d68205017207cc0208722809f016c04082e7008a1c5402789cb13261c3c3e7913f138d013e02d819d009e295c53680610141013e0ce808105ce011438a81a9009e1fe47eb80af00c21f3c553404f808a1c5402784f916ae12e4815408780b61c5404e8087158e26ac52c8985019a064c0028ac901434d2c042c0850ff1021e02d813301020b9c02287150616021c53589c9165a2aa403080a109721b1c3448b5509862d1424b8a31147e04345a640cd87da30b489583268143021c0408305163a0c2c59689c900b629ac17380a12266))) (q (q (ReplayFast.packedGroup 6 0x1fe440c80091356233c465837f288251642dd85b90c2e123201ac0010006064c17140338002064c00180370992523c3fb882f02621c3c019803525d20a640018037000244348618013146d00d60008193000600dc264948f0fee20bc00080030e1e00249a38a1480670004058829f1361000e01b8009021a000401c80b100060c2c01d8070800700e40588001013200240868133000603a43858033046601dc0ff930b0fe6010c0df8035016e503402d8299024601c201ac099033a00d40508b6702e6469c05280b3013e0c8408980ed03dd00d601a809880874c2c3f990630132485c05981730142025411d40338002000c0748099006601da001c03901620264004810d10a60074088807700ba01b46fa8003012a02845b38ab501f1000e000803901620024086801d00e201dc4298099033a0394001403b85fa0c2405288a5016d00e603b80011706044410b8713065e026414c80d501fa028401ac0950c9500ce088819d018e01f2018c09b1449007e02287ce801700043258a36800f4c2451b4001806a001c14c8033003e2cec0038073139228c4005800101d2033c0b988e115dd00060398007053244345b08703008629ac01d89c92442214c38e817105fa2c74340811300722c2c00080ed15de27340ff811f0f2e1e643a287e10ea600c45a2800f04d2017c5a680a31492191c23c8053026a4d54084403980e627240b994a111aa2bbc12981bf0b7e3234919400b9462001c14c8aa912d6306c5188007155225ac00e8b610206193c38e89c900ba010c535803b003e2cec14c8037163a301434081130072025457785d5139a0574a50806d047213d482182db1b9a002c09584d3022d00e601c874c80872f8c003403b93920654518403985661cba00fc3c90071001e003804300d9001e003803b008600d401b81331c0a008401c8047003e0124058801d056201d45b081df074e00aa024c07300862aa44e4803b0e22066c41681f501822bba021c03b00e600dc4e4804318f602c2021c00700e600dc4e482b5146203440744033806628c2003c0071be600ee4e4805f1461001e01d8007233203845188b790065001e02b80b906ba3c44036800703d202b201dc0e900e600dc4e480d1146100ce019803580122b1a019c9c9016201cc388803313fe2c2a019c0b1006600d40348aee806b2724039803701621c34074800d00be06543f38fd70f4a452c0478a46806727245548a1300ba0332018c2c30d3229ac602802d822609f2012c2e7010100761858080802710b4071865b0232071ca3b94591825004651280d714bd00062df8095064a00b400040098266007450480090066088c0338039002217543de400980120074504803b003e004c0a381770a960094024400984460074504807b00864e7c018800902aa11cc2388035043e33f421680150076498449080eb00ca273a01ac22300860074504821f00f64e7c03080150d42106c6fa8f19077600d2021c01d0062010c270841a808700c42708043003a00c40048a0900f6088c3ca804b21c203bc38e9295259e142ca35404b8096010c14c803b14822e4c03789e30e1e4efa025c043053200ec4e780710faa2d82021c01d0062005401d8933212203ac05884e10556106c0254009803a282403d822301e20024079813f01ba052406f84a702f2032a018c01d141201ec00a822300f200c4078800917ee24cc848841b009e010c163404f8076013c5c582ab009501e604580318086005401d8031022a163c5a54065803a00541158f19041207a402e806d1be9018600e80151e4a08ac73e4031803a02ac00a8aa1045643c200ec04302aa00c400e8223085a032400394128063088c00e842d0192041c1dd83b9160500760aa822325e6010c11180f7020e036c07f8031002a00ec111801d1cda389473c8dd71cd2248473e8065020a1a7c2fb804f00c2034c239854900f233f4930401d8062029c71c8dcd003a38d2053c01501fe00c405381e902d6011c32d80c3175204840b140a781fe00c400a803b041202b40538df6806303fc00a803b04464bcc02180f7020e0eec0188e411cee38043dc8f591e5a018437f40ff844603dc00381070772088c1dd92f3002a00ec00f80130a720614844804f004a24f2078c22321ba2822061cf17020e00542968b9f06be1ec41dd8813289a1872053c10501d5013e522858f022900ee053898700b6280c0c780770266088c0aa803b146206b49a58fff012e1fcc3fc87ff143e28a43c98fd710321ea42ea91a7015e498c0df81d70162013c0b9865501d22e1c177814f0bc5029e02d80a701c6030c72081c7022e2e3407f40c382a2029e0ab800702ae016c11180c300864dcc0aa813319fa4a4c930805b044600bc0998039260e083c0788bf3014e0874495415782aa04cc02d822313464e0c0ab8473052a24f20abc223127a087c00f818482ab0eec0834151805e128209bc13706b6296a0a6c67b0c4e18bc10c894a828b273401c413d872e00f2060c1bf024901a647b80388097012c031c05b139d012e02d8063027a01a402580c1048d04f65c6806380b62d82030c06100c5041e01b802081eb2a7c07a814b14ad000e00181068277000c0c541378006069a09ac00303210496001828480eb000c03a404b8006012a08ec00302c104560018b468223000c555410d8006) (ReplayFast.packedGroup 6 0x4cc90b801303420c24a068f8904660a6431e8241050202240978a2c802700dc32d800516ce2e1c5e6919110d207dc8864009a0de1fdc417870f268d001600489ab142a017c0048003000226ac50a801f01d2072c54a8013000a02c401b8091167205cc55b401f801200044d58003002600dc387801f14b200140588a15033a00b48b88852805b002400089ab0006004c01d401f800a02c400480011356000c009906f0ff23f5c01b81a10059004e00980050162068400080091356000c01b801f22ea1fe47eb802da44200c200fc009142a26ac001803701d2066400f829901a1007e0098005016200440048ac1111a169c26b86e121f1004e004800114b22f1c25f8ac5001204cc00280b10e32007c07480111582135430889ab00065164000400580220024560803702660cbc34e8005002604045e34013806e0004096800509720cbc0018009135600dc34e8a150026000409980330faa238c7ff933f048a2adc327806b00a100160008009142a0cbc00189ab006e1a740168ab710924cfc327829900d6459c002805b00a20912019c045030d004e000803700120cbc57f8216802300240098011000200cc00189ab007741bc3fc8fd7006e00c64c280ae8023002400989ab00222964019842d0006000401882e722ce02c4186874305fe2b3406c9101157500c6004803100262adc0088a59000200ec058874320ee05cc0748acd03122ae201dc0010066000c0048013135641bc3ff87a9065e459c3aa92f701d202041228a15267e193c004803100262adc14c806b0022014452c4013811e004a01cc1ab054e2a0a009c0330002000c01b80130162067ca4787ff0f5200c4008899314b6459c3aa82e7006a02040f5803f05ee01a452b403581d225cc14f8a5700d22972009c0010066000c008808f132641bc3fc8fd7006e004c5c280ae8027023c008803114b62d9c52f8009006a03a40098a710d02000450180330006264c83787f70f7e1d140ce803710a605cc1738a5d211603b42a6805f08820e1a01ac0010022023c50180330006264c83787f7105e00c452d80370396295c0b98a5d179a13ec1528ba3037e29c430881b50ced00ce00880010972131c25d8035007200cc0478a70807300d400084bb098e004400181330162023c4c98a7114d21f54344808504c500d600084c70022002452c805b159900ce876868900b629a2018c0010062131c00880031ffe018c4c9403180060044000802d25b6023c4c9402fa26a03a2016c001000600247ff89aa8027020400e830d14b1004600080110006004c41e89868027000426480110006064c83d40118002064c00180370992523c3ff87a9005a004482480b0802300b400880091356004c0748131085a0004001870f04b2285415a810f00ba2a52008c02f005a004c0748001000600dc264870f003a2d9c00882b1056a00c406b810f26d6042c60582f3160900c60008037146e22945124011826210b400980e9005e038c5b3801d005a00040c98003006e1324a4787f50e9e21fc71a82e70022461c018402f802603a40008193000600dc264948f0fea1d3c2168009156e26dc00e803315e900b614c8035005e00b4058801301d200040c98003006e1324a4787ff0f5204c401c9167235607ac05a829d00ae302c9be8b10807302c48d589ce805b0a64017801301d200040c98003006e1324a4787f50e9e04c4216803916ce21fc1738031005a26f40e3895e80632c8c0498a36805b00b40b9801301d20a6401c887f05ce2d9c0008193000600dc264948f0fe61e4c38780312506288c5128a290646044c34092310b7a0932018c03916ce0004001803702621c3c4e681ff0f360044018402d802603a414c803910fe0b9c5b3802f007600b4557403b80da0a640178001099204c4216803b09ce2ea2016c0010326000c01b84c9291e1fd43a78a11005a2a7201dc003006e0084000819303ae03ec1b38a0e80730a6401c82e7001226ac0009283142900e6009887f01d100be00980e90002064c00180370992523c3f987e3001204cc0408715005e011400f87a1007200741808ac51586211c55d4039802603a404082e70002064c00180370992523c3ff87a9228a02c201ac01301d200040c98003006e1324a4787ff0f52002455b8035003a020405882e7228900d64db8009156e004c07480010326000c01b84c9291e1fd43a7842d15ea5244058803380662a6401a805d143d00d60018001099226dc05a8a1e806704c442982fd0176257c57440138002064c00180370992523c00980b1006600d432d87f9103221643d14013806600e401a82990002000c098910d008e3ffc0098af4806700ec01c8035053200cc0008193000600dc264948f0fea209402480b1221a010a024c033000600e401d803500d226ec000865b0266238c86a814105ce2c3a023c003221a004c4e7404382e62d9c5888127160900ee01a865b007626844b589868077000400180370992011c01d80430c325162023c5bb196d00ee0008193000600dc264948f006a00e401d87f5104a04c409380f5153a2d9c83f8a98808700040c98003006e1324a478035007622cc457800928b213243099107010632da01dc0010cb61fe440c8003006e00244b5837f288251642dd85b90c2e184c30c887510e2203201cc0010326000c01b84c9291e)) (q (ReplayFast.packedGroup 6 0x4cc471945905ce1844a1040078006000400480b1001a52440038af5012a002a006c0170019003e00480b1000200140088003001e2d2ca4886be801f000c003801115da16fc000819d005e002405880050022000c0008081011e0b9c532801f22cd002600280130616003c004809500060004005c70f006e002a009c0050012000c0008133046607fc83c85410f0100260078007000a000c01b800102662bd400e830b01d2287c0e5930b15321fdc37b882f15ce00240a984b90435003e00080030026005c34180030026003c000819d0e1e514c52b4013800e0014009808f14b5004e00780010996001c54c80030002287c02e8fda801f001c00280010006003c0748ab510a60bf409b800f01d2001455a86990002000c387803700261fec837930900fd004e2df9156801f000c01b800100264c2c3fa874f001e0014861940d000e0674099800d09963ffc573919115d20bf4119834304261b8c95f8019011a008a009c007000600047ff8a1e801f001434c8003000204cc157800f1446005432180130fe641bc047807e8027000c0038a1f0b7e0c94000819d0e1e00dc09c869b0371003e002800f011e0032007c0030002132c4708009800e000c000800915cd00360038003013a0002003c0070026003414c80050616003c047800100061c3c012400d800e0014009830b001e12e4047800d006e000400d8a71097e2d6c0108173004e2c4407490c3146d0086003800500260c2c00d800f0002023c0018aaf004203a40e58a36804300dc0108aaf000229c425f8b5b001a12e438e806d00fe302c82b8df302de0a845888cb3027a013200dc007000a004c185800f026612e4047800d0002132c00d8197002a00a4074871d00da01fc5c290571be600ac0b882a10c5e189c52e821511be252a014c00f000a001c00180010996004c00d81970616023c0e5807e8037001400784b9000e023c00d80010996004c185800d006e05cc52e802701d2430c03f4027a44205b40b890510ac22252009c00f000e04cc002808f001a2d9c0018037000208cc0ff8013221a21fc1a0807f01d206fc0e59217179205cc58884cb1799003625c80050022000453284bf09962d0c0068b4a80270a640998005000e08cc0ff800f0972023c5b38003006e000400985b70d8a01fc02c80e903962f240b98003006e000498587f7105e0674330805f268a1a7c09d401385320014003800f011e0004001870f00260074012d3bf00fd004e0028133000e08cc108800f0972004c01686cf0cee0af40ed817e802703a414c8005001e023c05e8000801b1a248764007800a0034001813300024f742e18007001a016c00180b10022000438781330eaa04a403481430282470c01a400d8266000c0588005000e005400780010faa238c17386a500d208cc588820d053a2a0a003c0030162003c25c8001033a1c3c01480070262524425f800d00262d6c2fa8b4122a621444714007805200340588003001e00043878037004a00c425e8aaf004e1d543d387fb000d00c600780b100022a9c3738027854e28ba012c0b1004a004c0008a03054e1b9a012c005259202c401280390162000c4718000804b00dc10b8000803f004400180010266524425f8b4b00822d0a009c00101ea2aba007c133000a0004001800f0162459c173906f0ffe1ea4009801f161e02c400181ab05ee2a0a007c01f001e00dc01280270e3a193ca508349056223540108171029a1e7c01e814501f6175416d4027800a2d9c00f8013004e023c2d2402781d200145b3801f0002000c83787f50e9e06740e58a37144a46440478a02804b004408e401f8026001400880030002007c5518025003a03a40e58a2a804b00440018037000202c43a09167004a25ca00fc005004e004e034800f800a0044099800f1612004c588801f003a443415e802d861641d40b893cf28421a143188894803f003c000800320de1ffc3d480131622016c52e8005026602c48b391c305ce2c3c5824013801e004c52e8017811e0012009c0010006003c002949101622d9c1ad8b04801f00040018037001e02c48b3884905ce0a7414f80e901020b9c002813304660834541400f800a003c0098017003a0af488640178002000c83787f91fae067400b8b411816039a00bc003000a2d9c591800120de1fcc3f181df071245941cb8b5a80270014007875116ce0004001906f0fe61f8c3fc819d0026297c00b8a6303be0e241cb916514d1005e7eb8b8501cd004e007800516ce0004001906f0ff23f5c3f987e3006e004c54e8017162a025c3a68a24802f077c1c4839722c22c6a009d06f0fea1d3c0ce9190801f00145b38001000641bc3fa874f0fee1e3c0ce8011006e0304092801301d21c7400b8ab52442047415a8171001e09a400f864716a6299c3c68b18803f00145b38001033a000c83787f70f1e1fd43a780c1024a004c0748017156a004408e82b5244205c438e800f04d2007c5a98a6706b62c6200fc001000641bc3fb878f018200145b3819d0fea1d3c092801301d2005c55a885305ce007c07682830fc200dc08d802d16464da4538402d817e0004001906f0fea20943fb87bf00221c3c01b802d14be48f402f885b0b1a24141c3402d80020674001870f010d007e000800320de1fd43a7819d144a28dc8c88a028027074c00280370002) (ReplayFast.packedGroup 3 0x5065e002400380370002000c10b908d12e601a44d04003800e000400b899300060024074819312ce26da002c00901d2001c00b89930022270c002800100061c3c01b80b1001a273c55889c7253a1fe440c800b01620014003800d139e00444e18133005a00141858054801b00240748001000e005c4c98005000600dc8c588a50ff226f440c8b6700170be44db40098002001c00b8993000a000c01b8009139e22944de8987001602c45b3883d136d002e01b814b000100260038017132600444e18005006e0004099801d0102078405882e7138e03149444007800e00240548007001e002405880030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29430 : (runProg 6 (evenMask 217) (s29430,get4 s29430 0) p29430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h72 h76 h82 h88 h90 h100 h102 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29430 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R Z4903 u72 72),Z1025,Z1025⟩,⟨Z2050,Z6006,Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4100 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,Z5177,Z1366,Z1366⟩,⟨Z2219,(R (R Z6216 u44 44) u82 82),Z2219,Z2219⟩,⟨(R u63 Z3128 63),(R Z7227 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z568,(R (R Z4404 u26 26) u90 90),Z568,Z568⟩,⟨Z1530,Z5486,Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4726,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1825 36),(R Z5703 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),Z6626,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z7705,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z4964 u76 76),Z1075,Z1075⟩,⟨Z2125,Z6107,Z2125,Z2125⟩,⟨(R Z2990 u26 26),(R Z6876 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4172,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1402,(R (R Z5227 u26 26) u90 90),Z1402,Z1402⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6292,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3195,(R Z7277 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4448,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5530 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6495,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u112 112),(R (R Z7518 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R Z5828 u112 112),Z1911,Z1911⟩,⟨Z2783,(R Z6656 u44 44),Z2783,Z2783⟩,⟨Z3615,Z7819,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5011 u76 76),Z1167,Z1167⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R (R (R Z7090 u24 24) u44 44) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5333 u26 26) u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2354,(R (R Z6358 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3221,Z7336,Z3221,Z3221⟩⟩,⟨⟨Z703,Z4510,Z703,Z703⟩,⟨(R Z1653 u88 88),(R (R Z5565 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6552 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,(R (R (R Z7541 u24 24) u44 44) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z922,(R (R (R Z4818 u26 26) u72 72) u90 90),Z922,Z922⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z5864 u112 112),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u63 Z2824 63),(R Z6688 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3656⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4006 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1280,(R (R Z5104 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2178,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2178,Z2178⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7190 u82 82),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4314 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1496,(R Z5413 u112 112),Z1496,Z1496⟩,⟨(R u102 Z2392 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3248 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4656,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1755 102),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 Z2688 116),Z6586,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3488,(R (R Z7563 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z965,(R Z4857 u72 72),Z965,Z965⟩,⟨Z2022,Z5967,Z2022,Z2022⟩,⟨(R (R Z2884 u24 24) u52 52),Z6764,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z4917 u76 76) u112 112),Z1038,Z1038⟩,⟨Z2084,(R Z6011 u44 44),Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6822,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4112 u76 76),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨Z2229,(R Z6231 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z7236 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1540,(R (R Z5514 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u113 Z2525 113),Z6458,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4738 u72 72) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5729,Z1871,Z1871⟩,⟨Z2750,Z6631,Z2750,Z2750⟩,⟨Z3559,(R Z7736 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1085,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1085,Z1085⟩,⟨Z2134,Z6118,Z2134,Z2134⟩,⟨Z2997,(R Z7046 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R Z349 u72 72),Z4190,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1412,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1412,Z1412⟩,⟨Z2326,Z6312,Z2326,Z2326⟩,⟨Z3201,Z7296,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5536 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z6515 u44 44),Z2541,Z2541⟩,⟨Z3324,(R (R Z7524 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z5834 u112 112),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨Z2792,Z6667,Z2792,Z2792⟩,⟨Z3619,(R Z7826 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R (R Z5047 u76 76) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2165,(R Z6152 u44 44),Z2165,Z2165⟩,⟨(R u127 Z3045 127),(R Z7132 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R (R Z5337 u26 26) u90 90),Z1465,Z1465⟩,⟨Z2361,(R (R Z6364 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3225,Z7349,Z3225,Z3225⟩⟩,⟨⟨(R u70 Z708 70),Z4542,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1657 u88 88),(R (R Z5570 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6566,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3437,(R (R (R Z7547 u24 24) u44 44) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z934,(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),Z934,Z934⟩,⟨Z1977,(R Z5869 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6711,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4038 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1286 u90 90),(R (R Z5110 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2183,(R Z6195 u82 82),Z2183,Z2183⟩,⟨(R u116 Z3105 116),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4370 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1502,(R (R Z5419 u26 26) u90 90),Z1502,Z1502⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨(R u127 Z3252 127),Z7423,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4672,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1770 36),Z5591,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6599,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3495,(R Z7618 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z970,(R Z4880 u72 72),Z970,Z970⟩,⟨Z2028,Z5980,Z2028,Z2028⟩,⟨(R u116 Z2896 116),Z6780,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1053,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1053,Z1053⟩,⟨Z2108,Z6023,Z2108,Z2108⟩,⟨Z2965,Z6837,Z2965,Z2965⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z4126,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1389,Z5191,Z1389,Z1389⟩,⟨Z2238,Z6255,Z2238,Z2238⟩,⟨(R u127 Z3164 127),(R Z7255 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R (R Z4416 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1547 u90 90),(R (R Z5520 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2529 113),Z6468,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7507 u24 24) u44 44) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4750 u72 72) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R Z5748 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6636 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R Z7759 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1122 70),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2142,Z6132,Z2142,Z2142⟩,⟨Z3008,(R (R Z7068 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R (R Z4198 u26 26) u90 90),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1427,(R Z5264 u112 112),Z1427,Z1427⟩,⟨Z2343,(R Z6330 u44 44),Z2343,Z2343⟩,⟨Z3212,(R (R Z7309 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z671,Z4484,Z671,Z671⟩,⟨(R Z1627 u24 24),(R (R Z5540 u26 26) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),Z6536,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R (R Z7529 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4795 u72 72) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5844,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u102 Z2796 102),Z6672,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3637,(R Z7836 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3982 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5052 u76 76) u112 112),Z1181,Z1181⟩,⟨Z2170,Z6164,Z2170,Z2170⟩,⟨(R u127 Z3056 127),(R Z7163 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4260 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,Z5345,Z1478,Z1478⟩,⟨(R Z2373 u38 38),(R (R Z6376 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3229,Z7381,Z3229,Z3229⟩⟩,⟨⟨(R u70 Z712 70),Z4630,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5575 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6574,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,(R (R (R Z7552 u24 24) u44 44) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z948,(R Z4827 u72 72),Z948,Z948⟩,⟨Z2004,(R (R Z5899 u24 24) u88 88),Z2004,Z2004⟩,⟨(R u127 Z2849 127),Z6741,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩⟩,⟨⟨⟨Z194,(R (R (R Z4065 u26 26) u76 76) u90 90),Z194,Z194⟩,⟨Z1345,(R (R Z5114 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2187,(R Z6200 u82 82),Z2187,Z2187⟩,⟨(R u116 Z3112 116),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4378 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,(R (R Z5428 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6422,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z7442,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5628 u112 112),Z1808,Z1808⟩,⟨Z2700,Z6607,Z2700,Z2700⟩,⟨Z3503,Z7671,Z3503,Z3503⟩⟩,⟨⟨Z984,(R (R Z4885 u72 72) u112 112),Z984,Z984⟩,⟨(R u36 Z2036 36),Z5991,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2912,(R (R Z6793 u24 24) u88 88),Z2912,Z2912⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z4941 u76 76),Z1070,Z1070⟩,⟨Z2113,Z6028,Z2113,Z2113⟩,⟨Z2979,(R Z6864 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z314 15),Z4142,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1394,(R (R Z5208 u26 26) u90 90),Z1394,Z1394⟩,⟨(R (R Z2289 u100 100) u112 112),Z6271,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3177,(R Z7272 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z633 15),Z4426,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1551 u90 90),(R (R Z5526 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2533 113),Z6486,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4763 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),Z5818,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2778 u38 38),Z6650,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,(R Z7787 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3868,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1142,(R (R Z4987 u76 76) u112 112),Z1142,Z1142⟩,⟨Z2146,Z6140,Z2146,Z2146⟩,⟨(R Z3015 u90 90),(R (R Z7085 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4204,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1442 u90 90),(R (R Z5327 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2348,Z6343,Z2348,Z2348⟩,⟨Z3216,(R (R (R Z7315 u24 24) u44 44) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z693 u6 6),Z4494,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1631 u24 24),(R (R Z5561 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6544,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3399,(R (R Z7535 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z887,(R (R Z4809 u72 72) u112 112),Z887,Z887⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z5853 u112 112),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u63 Z2808 63),(R Z6683 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3644⟩⟩,⟨⟨⟨Z146,(R (R (R Z3996 u26 26) u72 72) u90 90),Z146,Z146⟩,⟨(R Z1260 u26 26),(R (R Z5074 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2174,(R Z6171 u82 82),Z2174,Z2174⟩,⟨(R u127 Z3063 127),(R Z7177 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4294,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1482,Z5372,Z1482,Z1482⟩,⟨(R u102 Z2382 102),(R (R (R Z6384 u24 24) u44 44) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3237 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4638,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5579 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2680 116),Z6580,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3462,(R (R (R Z7557 u24 24) u44 44) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z960,(R Z4848 u72 72),Z960,Z960⟩,⟨Z2013,Z5960,Z2013,Z2013⟩,⟨Z2859,(R Z6753 u82 82),Z2859,Z2859⟩,Z3704⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4076 u76 76),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1355,Z5167,Z1355,Z1355⟩,⟨(R Z2212 u44 44),(R Z6208 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u116 Z3117 116),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4396 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5441,Z1516,Z1516⟩,⟨(R Z2476 u44 44),(R Z6431 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3260 127),Z7470,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4710 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5650,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),Z6615,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,Z7687,Z3525,Z3525⟩⟩,⟨⟨(R u116 Z1006 116),(R (R Z4898 u72 72) u112 112),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2040,Z5996,Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1027,Z1027⟩,⟨(R u102 Z2059 102),Z6007,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2947 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4104 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1367,(R Z5183 u112 112),Z1367,Z1367⟩,⟨Z2223,(R Z6219 u82 82),Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z7228 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z577,(R (R (R Z4405 u26 26) u90 90) u112 112),Z577,Z577⟩,⟨Z1534,(R Z5499 u112 112),Z1534,Z1534⟩,⟨(R u49 Z2511 49),Z6454,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4734 u72 72) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1831 36),(R Z5704 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2743 113),Z6627,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,Z7714,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1076,Z1076⟩,⟨Z2130,Z6108,Z2130,Z2130⟩,⟨(R Z2991 u26 26),Z6880,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4174 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,(R (R Z5228 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2300,(R (R Z6294 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3196,(R Z7288 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4450,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5531 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6496,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R Z7520 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4773 u72 72),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R u102 Z2787 102),Z6658,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3616,Z7821,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z5035 u76 76),Z1168,Z1168⟩,⟨(R Z2159 u44 44),Z6148,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4232,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R (R Z5334 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2355,(R (R Z6359 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3222,Z7343,Z3222,Z3222⟩⟩,⟨⟨Z704,Z4522,Z704,Z704⟩,⟨(R Z1654 u88 88),(R (R Z5567 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),Z6555,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R (R Z7542 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z924,(R (R (R Z4819 u26 26) u72 72) u90 90),Z924,Z924⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5865 u112 112),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u63 Z2826 63),Z6695,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4018 u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1282 u90 90),(R (R Z5107 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2179,(R Z6184 u82 82),Z2179,Z2179⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7194 u82 82),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4316 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1497,(R Z5414 u112 112),Z1497,Z1497⟩,⟨Z2393,(R (R Z6399 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u127 Z3249 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4658 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1756 102),(R (R Z5584 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 Z2691 116),Z6587,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3489,(R (R Z7566 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z966,(R Z4858 u72 72),Z966,Z966⟩,⟨Z2024,(R (R Z5974 u24 24) u88 88),Z2024,Z2024⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z6765 u24 24) u88 88),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,(R Z4919 u76 76),Z1048,Z1048⟩,⟨Z2104,(R Z6012 u44 44),Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z6824 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4118 u76 76),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1375,(R Z5187 u112 112),Z1375,Z1375⟩,⟨Z2230,(R Z6232 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z7237 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4410 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1541,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1541,Z1541⟩,⟨(R u113 Z2526 113),Z6460,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,(R (R Z4740 u72 72) u76 76),Z758,Z758⟩,⟨Z1891,Z5737,Z1891,Z1891⟩,⟨Z2753,Z6632,Z2753,Z2753⟩,⟨Z3561,(R Z7749 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1094,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1094,Z1094⟩,⟨Z2135,Z6120,Z2135,Z2135⟩,⟨Z3002,(R (R Z7054 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4192,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1413,(R (R Z5232 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2327,Z6318,Z2327,Z2327⟩,⟨Z3208,Z7305,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5537 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6519,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R Z7525 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1956 102),Z5835,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2793 102),Z6668,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3620,Z7828,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3918 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5049 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2166,Z6155,Z2166,Z2166⟩,⟨(R u127 Z3049 127),(R Z7153 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4257 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1466,(R (R Z5338 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2364,(R (R Z6368 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3226,Z7351,Z3226,Z3226⟩⟩,⟨⟨Z709,Z4550,Z709,Z709⟩,⟨Z1659,(R (R Z5571 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6567,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3439,(R (R Z7548 u24 24) u88 88),Z3439,Z3439⟩⟩,⟨⟨Z935,(R (R (R Z4823 u26 26) u72 72) u90 90),Z935,Z935⟩,⟨Z1998,(R Z5870 u112 112),Z1998,Z1998⟩,⟨(R u127 Z2841 127),Z6712,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3683⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4046 u72 72),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1287,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1287,Z1287⟩,⟨Z2184,(R Z6196 u82 82),Z2184,Z2184⟩,⟨(R u116 Z3106 116),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z512,(R (R Z4372 u26 26) u90 90),Z512,Z512⟩,⟨Z1503,(R (R Z5420 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6412,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z7426,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4676,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1773 36),(R Z5594 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6600,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3496,Z7639,Z3496,Z3496⟩⟩,⟨⟨Z972,(R Z4881 u72 72),Z972,Z972⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨(R u116 Z2897 116),Z6782,(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,(R (R Z4933 u76 76) u112 112),Z1057,Z1057⟩,⟨Z2109,Z6024,Z2109,Z2109⟩,⟨Z2968,(R Z6843 u44 44),Z2968,Z2968⟩⟩,⟨⟨Z300,(R (R Z4134 u26 26) u90 90),Z300,Z300⟩,⟨Z1390,Z5192,Z1390,Z1390⟩,⟨Z2240,Z6256,Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z7256 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4418 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1548 u90 90),(R (R Z5521 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2530 113),Z6472,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R Z5749 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2775,Z6639,Z2775,Z2775⟩,⟨Z3589,(R Z7762 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4976 u26 26) u76 76) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2143,Z6134,Z2143,Z2143⟩,⟨Z3012,(R (R Z7082 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4199 u26 26) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1429,(R Z5288 u112 112),Z1429,Z1429⟩,⟨Z2344,(R Z6331 u44 44),Z2344,Z2344⟩,⟨Z3213,(R (R Z7310 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z678,Z4486,Z678,Z678⟩,⟨(R Z1628 u24 24),(R (R Z5541 u26 26) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),Z6539,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R (R Z7530 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5846,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u102 Z2799 102),(R Z6674 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3639,Z7838,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R (R Z5053 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2171,Z6166,Z2171,Z2171⟩,⟨(R u127 Z3057 127),(R Z7166 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4262,Z455,Z455⟩,⟨Z1479,Z5350,Z1479,Z1479⟩,⟨(R u102 Z2379 102),(R (R Z6378 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3232 63),Z7393,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4632,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5576 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6575,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R (R Z7553 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z949,(R Z4836 u72 72),Z949,Z949⟩,⟨Z2007,(R Z5935 u44 44),Z2007,Z2007⟩,⟨(R u127 Z2850 127),(R Z6743 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1349,(R Z5123 u112 112),Z1349,Z1349⟩,⟨Z2188,(R Z6204 u82 82),Z2188,Z2188⟩,⟨Z3113,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4380 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R (R Z5429 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6426,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7446,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4694 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R Z5643 u112 112),Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z6610 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3510,(R Z7680 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),(R Z4888 u72 72),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u36 Z2037 36),Z5992,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2914 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1071,(R (R Z4948 u76 76) u112 112),Z1071,Z1071⟩,⟨Z2115,(R Z6102 u82 82),Z2115,Z2115⟩,⟨Z2986,Z6867,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z318 15),Z4146,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1399,(R (R Z5222 u26 26) u90 90),Z1399,Z1399⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6272,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3185,(R (R Z7273 u44 44) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z634 15),Z4438,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1552 u90 90),(R (R Z5527 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2534 113),Z6488,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4764 u72 72) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),Z5822,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2779 u38 38),Z6652,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3596,(R Z7789 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3874,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1150 u24 24),(R Z4988 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2153,Z6142,Z2153,Z2153⟩,⟨(R Z3016 u90 90),(R (R Z7086 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4206,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2349,Z6346,Z2349,Z2349⟩,⟨Z3218,(R (R Z7316 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z694,(R Z4498 u112 112),Z694,Z694⟩,⟨Z1644,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1644,Z1644⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6547,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3412,(R (R Z7537 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z5856,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u63 Z2811 63),(R Z6684 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3645⟩⟩,⟨⟨⟨Z152,(R Z3998 u72 72),Z152,Z152⟩,⟨Z1273,(R (R Z5088 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2175,(R Z6172 u82 82),Z2175,Z2175⟩,⟨Z3071,(R Z7181 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),(R Z4298 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1491,Z5394,Z1491,Z1491⟩,⟨(R u102 Z2383 102),(R (R Z6386 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3238 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,Z4640,Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5580 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2682 116),(R Z6582 u44 44),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3463,(R (R (R Z7559 u24 24) u44 44) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z961,(R Z4851 u72 72),Z961,Z961⟩,⟨Z2015,(R Z5962 u82 82),Z2015,Z2015⟩,⟨(R Z2880 u52 52),(R Z6757 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3706⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4078 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1356,(R Z5168 u112 112),Z1356,Z1356⟩,⟨(R Z2214 u44 44),(R Z6212 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3120,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4398 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,Z5447,Z1520,Z1520⟩,⟨(R Z2477 u44 44),Z6434,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4712 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5659 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6622,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7692 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R u116 Z1016 116),(R (R Z4899 u72 72) u112 112),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u36 Z2047 36),Z6000,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2932 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R Z4910 u76 76),Z1031,Z1031⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6008,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u113 Z2952 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4108 u76 76) u112 112),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1369,Z5184,Z1369,Z1369⟩,⟨Z2224,(R Z6227 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R Z7231 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,(R (R (R Z4406 u26 26) u90 90) u112 112),Z579,Z579⟩,⟨Z1535,(R (R Z5509 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u49 Z2518 49),Z6455,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4735 u72 72) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5727,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2744 113),Z6628,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,Z7716,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z1081,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1081,Z1081⟩,⟨Z2131,Z6110,Z2131,Z2131⟩,⟨Z2992,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),(R Z4176 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1404,(R (R Z5229 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨Z3197,(R Z7292 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R Z4454 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5534 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z6510,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,(R (R Z7521 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z811,(R Z4776 u72 72),Z811,Z811⟩,⟨(R u102 Z1951 102),(R Z5832 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2790,Z6659,Z2790,Z2790⟩,⟨Z3617,(R Z7823 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R Z5041 u76 76),Z1171,Z1171⟩,⟨Z2163,(R Z6150 u44 44),Z2163,Z2163⟩,⟨(R u63 Z3035 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4234,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R Z5335 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2358,(R (R Z6362 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3223,Z7345,Z3223,Z3223⟩⟩,⟨⟨(R u70 Z705 70),Z4534,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1655,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6563,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3434,(R (R Z7545 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z925,(R (R (R Z4820 u26 26) u72 72) u90 90),Z925,Z925⟩,⟨(R u102 (R u70 Z1970 70) 102),Z5867,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u127 Z2834 127),Z6698,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4028 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1283 u90 90),(R (R Z5108 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2180,(R Z6188 u82 82),Z2180,Z2180⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7195 u82 82),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4320,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1499,Z5417,Z1499,Z1499⟩,⟨(R u102 Z2394 102),Z6402,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3250 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4660 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),(R (R Z5585 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6595,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩,⟨⟨Z967,(R Z4878 u72 72),Z967,Z967⟩,⟨Z2025,(R (R Z5976 u24 24) u88 88),Z2025,Z2025⟩,⟨(R u116 Z2886 116),Z6772,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,(R Z4920 u76 76),Z1051,Z1051⟩,⟨Z2105,Z6014,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6832,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R Z4120 u76 76),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1376,(R Z5188 u112 112),Z1376,Z1376⟩,⟨Z2236,(R (R Z6238 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R Z7241 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4412 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1542,(R (R Z5518 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2527 113),Z6462,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),Z5745,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,(R Z6634 u44 44),Z2764,Z2764⟩,⟨Z3572,Z7752,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1110 70),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2136,Z6124,Z2136,Z2136⟩,⟨Z3003,Z7058,Z3003,Z3003⟩⟩,⟨⟨(R Z375 u6 6),Z4196,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1414,(R (R Z5233 u26 26) u90 90),Z1414,Z1414⟩,⟨Z2328,Z6326,Z2328,Z2328⟩,⟨Z3209,(R (R Z7307 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z4470,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6527,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R (R Z7526 u24 24) u44 44) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4788 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5839 u112 112),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2794,Z6670,Z2794,Z2794⟩,⟨Z3632,Z7832,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3919 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z5050 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2168,Z6162,Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z7156,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4258 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R (R Z5339 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2367,(R (R Z6374 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3227,Z7360,Z3227,Z3227⟩⟩,⟨⟨Z710,Z4624,Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6568,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R (R Z7550 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z940,(R (R (R Z4824 u26 26) u72 72) u90 90),Z940,Z940⟩,⟨Z2001,(R Z5871 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R (R Z6734 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3684⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4050 u76 76),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1341,(R (R Z5112 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2185,(R Z6198 u82 82),Z2185,Z2185⟩,⟨(R u116 Z3108 116),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4374 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R (R Z5424 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6415,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7432,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4678 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1774 36),(R Z5604 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6603,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3498,Z7641,Z3498,Z3498⟩⟩,⟨⟨Z973,(R Z4882 u72 72),Z973,Z973⟩,⟨Z2030,Z5984,Z2030,Z2030⟩,⟨(R u116 Z2902 116),Z6786,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1058,Z1058⟩,⟨Z2110,Z6026,Z2110,Z2110⟩,⟨Z2976,Z6844,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4136 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,(R (R Z5194 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7258 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4420 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1549 u90 90),(R (R Z5524 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6474 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4756 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R Z2776 u38 38),Z6647,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,Z7768,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1129,Z1129⟩,⟨Z2144,Z6135,Z2144,Z2144⟩,⟨(R Z3013 u90 90),(R (R Z7083 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R (R Z4200 u26 26) u90 90),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1438,(R Z5308 u112 112),Z1438,Z1438⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨Z3214,(R (R Z7311 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z690,Z4488,Z690,Z690⟩,⟨Z1629,(R (R Z5559 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u49 Z2551 49),Z6540,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R (R Z7532 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z877,(R Z4798 u72 72),Z877,Z877⟩,⟨(R u102 Z1961 102),(R Z5847 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2801,(R Z6675 u44 44),Z2801,Z2801⟩,⟨Z3641,(R Z7845 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R Z3986 u72 72),Z139,Z139⟩,⟨Z1248,(R Z5056 u76 76),Z1248,Z1248⟩,⟨Z2172,Z6167,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z7168,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨Z1480,(R Z5369 u112 112),Z1480,Z1480⟩,⟨Z2380,(R (R (R Z6382 u24 24) u44 44) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3233 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4634 u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6578,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R (R Z7555 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z950,(R Z4838 u72 72),Z950,Z950⟩,⟨Z2009,Z5958,Z2009,Z2009⟩,⟨(R u127 Z2852 127),(R Z6749 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1350,(R Z5134 u112 112),Z1350,Z1350⟩,⟨Z2189,(R Z6206 u82 82),Z2189,Z2189⟩,⟨(R u116 Z3114 116),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4390 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1514,(R (R Z5430 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7454,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4696 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z5648 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6611 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z7683,Z3517,Z3517⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R (R Z4894 u72 72) u112 112),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2038,Z5994,Z2038,Z2038⟩,⟨(R u49 Z2917 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R Z4950 u76 76),Z1072,Z1072⟩,⟨Z2116,(R Z6103 u82 82),Z2116,Z2116⟩,⟨(R Z2988 u26 26),Z6870,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1400,(R (R Z5223 u26 26) u90 90),Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6275 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3189,(R Z7274 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z645 79),Z4440,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2535 113),Z6490,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R (R Z7515 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4767 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),(R Z5824 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,(R Z6654 u44 44),Z2781,Z2781⟩,⟨Z3613,(R Z7798 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R (R Z5008 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z6143,Z2154,Z2154⟩,⟨(R Z3017 u90 90),(R (R Z7088 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4208,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5329 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2351,(R (R Z6350 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3219,(R (R Z7318 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R Z695 u6 6),(R Z4500 u112 112),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1645,(R (R Z5563 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2572 113),Z6548,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R (R Z7538 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z5859 u112 112),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u63 Z2814 63),(R Z6686 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3652⟩⟩,⟨⟨⟨Z158,(R Z4000 u72 72),Z158,Z158⟩,⟨Z1274,(R (R Z5102 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2176,(R Z6176 u82 82),Z2176,Z2176⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7186 u82 82),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z492,Z4302,Z492,Z492⟩,⟨Z1494,Z5396,Z1494,Z1494⟩,⟨Z2384,(R (R Z6388 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R (R Z7404 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4646,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1712,Z1712⟩,⟨(R u116 Z2684 116),(R Z6583 u44 44),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3465,(R (R (R Z7560 u24 24) u44 44) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z962,(R (R Z4855 u72 72) u112 112),Z962,Z962⟩,⟨Z2016,(R Z5963 u82 82),Z2016,Z2016⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6760 u82 82),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4092 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1357,Z5173,Z1357,Z1357⟩,⟨Z2217,(R (R Z6214 u44 44) u82 82),Z2217,Z2217⟩,⟨Z3124,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4400 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1528,Z5462,Z1528,Z1528⟩,⟨Z2478,Z6442,Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4718 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1819 36),Z5682,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3538,Z7698,Z3538,Z3538⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z4900 u72 72) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z2048 36),Z6002,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2940 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z4916 u76 76),Z1032,Z1032⟩,⟨Z2083,(R Z6010 u44 44),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z4110 u76 76),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1370,Z5185,Z1370,Z1370⟩,⟨Z2225,(R Z6228 u82 82),Z2225,Z2225⟩,⟨(R u127 Z3152 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z586,(R (R (R Z4407 u26 26) u90 90) u112 112),Z586,Z586⟩,⟨Z1536,(R (R Z5510 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6456,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5728 u112 112),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u113 Z2745 113),Z6630,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3555,Z7717,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1083,Z1083⟩,⟨Z2133,(R (R Z6114 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2994,(R Z7041 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z346 79),Z4186,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1411,(R (R Z5230 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨Z3200,(R (R Z7293 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4456 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5535 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z6512,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z7522 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4780 u72 72) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1952 102),(R Z5833 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u102 Z2791 102),Z6666,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3618,(R Z7825 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R Z5046 u76 76),Z1174,Z1174⟩,⟨Z2164,(R Z6151 u44 44),Z2164,Z2164⟩,⟨(R u63 Z3037 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4250,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1464,Z1464⟩,⟨Z2360,(R (R Z6363 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3224,Z7346,Z3224,Z3224⟩⟩,⟨⟨(R u70 Z706 70),(R Z4538 u112 112),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1656 u88 88),(R (R Z5569 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6564,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3436,(R (R Z7546 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨Z926,(R (R (R Z4821 u26 26) u72 72) u90 90),Z926,Z926⟩,⟨(R u102 Z1971 102),Z5868,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2837 127),Z6710,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3668⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4034 u72 72) u112 112),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1285 u90 90),(R (R Z5109 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,(R Z6194 u82 82),Z2182,Z2182⟩,⟨(R u116 Z3099 116),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z510 u90 90),Z4324,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1500,(R (R Z5418 u26 26) u90 90),Z1500,Z1500⟩,⟨(R Z2397 u112 112),Z6404,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3251 127),Z7416,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4664,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R (R Z5586 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z6598,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3493,Z7591,Z3493,Z3493⟩⟩,⟨⟨Z969,(R (R Z4879 u72 72) u112 112),Z969,Z969⟩,⟨Z2027,Z5978,Z2027,Z2027⟩,⟨(R u116 Z2891 116),(R (R Z6779 u24 24) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1052,(R Z4921 u76 76),Z1052,Z1052⟩,⟨Z2107,Z6015,Z2107,Z2107⟩,⟨Z2961,(R Z6834 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4122,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1388,(R Z5189 u112 112),Z1388,Z1388⟩,⟨Z2237,(R (R Z6240 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z7250 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4414 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1546,(R (R Z5519 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2528 113),Z6464,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4749 u72 72) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z5747 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,(R Z6635 u44 44),Z2768,Z2768⟩,⟨Z3575,(R Z7754 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1112 70),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2141,Z6131,Z2141,Z2141⟩,⟨Z3005,Z7059,Z3005,Z3005⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R (R Z4197 u26 26) u90 90),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1425,(R (R Z5234 u26 26) u90 90),Z1425,Z1425⟩,⟨Z2342,Z6328,Z2342,Z2342⟩,⟨Z3210,(R (R Z7308 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨Z1606,(R (R Z5539 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z6535,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R (R Z7527 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4791 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1958 102),(R Z5843 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2795 102),Z6671,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3635,(R Z7833 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3974 u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R (R Z5051 u76 76) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2169,Z6163,Z2169,Z2169⟩,⟨(R u127 Z3051 127),(R Z7158 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4259 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z5341,Z1471,Z1471⟩,⟨(R Z2369 u38 38),(R (R Z6375 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3228,Z7375,Z3228,Z3228⟩⟩,⟨⟨(R u70 Z711 70),Z4628,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5574 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6571,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R (R Z7551 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z941,(R (R (R Z4825 u26 26) u72 72) u90 90),Z941,Z941⟩,⟨Z2002,Z5872,Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6736,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3686⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4058 u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1343,(R (R Z5113 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2186,(R Z6199 u82 82),Z2186,Z2186⟩,⟨(R u116 Z3111 116),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4376 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1508,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6416,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),Z7440,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4680 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z5605,Z1791,Z1791⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6604,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3500,Z7642,Z3500,Z3500⟩⟩,⟨⟨Z978,(R Z4884 u72 72),Z978,Z978⟩,⟨(R u36 Z2035 36),Z5990,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2909 u88 88),Z6791,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1064,(R Z4939 u76 76),Z1064,Z1064⟩,⟨Z2112,Z6027,Z2112,Z2112⟩,⟨Z2977,(R Z6851 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),Z4138,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,Z5207,Z1393,Z1393⟩,⟨Z2271,Z6267,Z2271,Z2271⟩,⟨Z3175,(R Z7265 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z631 15),Z4422,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1550,(R (R Z5525 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u113 Z2532 113),(R Z6476 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4757 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),Z5751,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2777 u38 38),Z6648,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,(R Z7777 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1141,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1141,Z1141⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R Z3014 u90 90),(R (R Z7084 u24 24) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z406,Z4202,Z406,Z406⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5313 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2347,Z6342,Z2347,Z2347⟩,⟨Z3215,(R (R Z7313 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z692 u6 6),Z4490,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1630 u24 24),(R (R Z5560 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6543,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3397,(R (R (R Z7534 u24 24) u44 44) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z886 u26 26),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1962 102),(R Z5849 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2806,(R Z6682 u44 44),Z2806,Z2806⟩,⟨Z3642,Z7851,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3994 u26 26) u72 72) u90 90),Z141,Z141⟩,⟨(R Z1259 u26 26),(R (R Z5059 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2173,Z6168,Z2173,Z2173⟩,⟨(R u127 Z3062 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4270,Z472,Z472⟩,⟨Z1481,Z5371,Z1481,Z1481⟩,⟨Z2381,(R (R (R Z6383 u24 24) u44 44) u88 88),Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,(R Z4636 u112 112),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5578 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2678 116),Z6579,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3460,(R (R Z7556 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z951,(R (R Z4845 u72 72) u112 112),Z951,Z951⟩,⟨Z2010,Z5959,Z2010,Z2010⟩,⟨Z2855,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2855,Z2855⟩,Z3703⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1351,(R Z5144 u112 112),Z1351,Z1351⟩,⟨(R Z2211 u44 44),(R Z6207 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u116 Z3115 116),(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4392 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,Z5436,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6430 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7461,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z5649 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6612 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7684,Z3524,Z3524⟩⟩,⟨⟨(R u116 Z1005 116),(R Z4897 u72 72),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2039,Z5995,Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1074,Z1074⟩,⟨Z2121,(R Z6104 u82 82),Z2121,Z2121⟩,⟨(R Z2989 u26 26),(R Z6874 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4170,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1401,(R (R Z5224 u26 26) u90 90),Z1401,Z1401⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6287,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3194,(R Z7276 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4444,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5529 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6492,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7517 u24 24) u44 44) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4768 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1906 102),Z5827,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),(R Z6655 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3614,(R Z7818 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R Z5009 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z6144,Z2155,Z2155⟩,⟨Z3018,(R (R Z7089 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4210,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1445 u76 76),(R (R Z5332 u26 26) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2352,(R (R Z6354 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3220,(R (R Z7319 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u70 Z702 70),Z4502,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1648,(R (R Z5564 u26 26) u90 90),Z1648,Z1648⟩,⟨(R u113 Z2575 113),(R Z6551 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R (R Z7539 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z917,(R (R (R Z4815 u26 26) u72 72) u90 90),Z917,Z917⟩,⟨(R u102 Z1967 102),(R Z5863 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2815 63),(R Z6687 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3654⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4002 u72 72),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1277,(R (R Z5103 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2177,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2177,Z2177⟩,⟨(R Z3094 u44 44),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z503,Z4310,Z503,Z503⟩,⟨Z1495,(R Z5412 u112 112),Z1495,Z1495⟩,⟨(R u102 Z2391 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3247 63),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4652,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2686 116),(R Z6584 u44 44),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3467,(R (R Z7562 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z964,(R Z4856 u72 72),Z964,Z964⟩,⟨Z2019,(R Z5964 u82 82),Z2019,Z2019⟩,⟨(R Z2883 u24 24),(R Z6762 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4098 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R Z5174 u112 112),Z1364,Z1364⟩,⟨Z2218,(R (R Z6215 u44 44) u82 82),Z2218,Z2218⟩,⟨(R u63 Z3127 63),(R Z7220 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,(R (R Z4402 u26 26) u90 90),Z567,Z567⟩,⟨Z1529,(R Z5484 u112 112),Z1529,Z1529⟩,⟨(R Z2479 u44 44),Z6446,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3264,(R (R Z7491 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R Z4720 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1822 36),(R Z5702 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2738 113),Z6624,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,(R Z7700 u44 44),Z3540,Z3540⟩⟩,⟨⟨Z1023,(R Z4901 u72 72),Z1023,Z1023⟩,⟨(R u36 Z2049 36),Z6003,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2943 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29430 ok29430)
