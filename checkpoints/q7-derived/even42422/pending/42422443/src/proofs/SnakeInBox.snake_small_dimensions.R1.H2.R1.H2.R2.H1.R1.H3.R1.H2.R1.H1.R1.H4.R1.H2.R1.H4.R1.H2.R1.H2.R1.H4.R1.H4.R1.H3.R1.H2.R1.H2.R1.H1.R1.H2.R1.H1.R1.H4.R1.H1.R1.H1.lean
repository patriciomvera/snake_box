import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s29866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408145) (lf 8117396131735627300876) (lf 90117)) (node (lf 319523) (lf 1135039058432458864) (lf 7748515317645549535288) (lf 319523)) (node (lf 1153027620231151800) (lf 9298140890235679752232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942183) (lf 107758515421232) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 3522881) (lf 7305793440084505690132) (lf 1155085)) (node (lf 12550791339) (lf 7896071233846752313360) (lf 1098992666073202768) (lf 12550791339)) (node (lf 14698504331) (lf 119853210615860) (lf 14698504331) (lf 14698504331)) (node (lf 16040943787) (lf 1044943978019749958) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3309943) (lf 891820483057057828) (lf 10403094675)) (node (lf 33538661834789) (lf 6442876952) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056162730178) (lf 131949449314400) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 891794094777597960) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521677) (lf 819744752848519196) (lf 936852081955274800) (lf 51129505521677)) (node (lf 105565532897448) (lf 954848888547082268) (lf 105565532897448) (lf 105565532897448)) (node (lf 794709) (lf 860285395295158292) (lf 794709) (lf 794709)) (node (lf 141304224719069) (lf 936852081955274760) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 828743699055018004) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 702640710196887568) (lf 9003002001051137835064) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 819750797746552878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 882803389875388466) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940485) (lf 3359055) (lf 1044916484659019796) (lf 9731940485)) (node (lf 25841409253391) (lf 963849493148254224) (lf 25841409253391) (lf 25841409253391)) (node (lf 120959836651660) (lf 927843784262795322) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449927727) (lf 945870283775557712) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237074) (lf 3441023) (lf 120953527566372) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337380) (lf 1080969471201902616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820741) (lf 108864469516296) (lf 6241820741) (lf 6241820741)) (node (lf 134706416615636) (lf 120952453365768) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 103914386137229) (lf 105564055535668) (lf 1044946171204288560) (lf 103914386137229)) (node (lf 103916399583387) (lf 8855301932278463594524) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1044940126843371540) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 1044943972181000200) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3195179) (lf 882786895388868628) (lf 1105927)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 7674737355146901635140) (lf 22542605918217)) (node (lf 581701) (lf 963865984212058158) (lf 581701) (lf 581701)) (node (lf 7986798663) (lf 909830485197799484) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 3342685) (lf 103358119936036) (lf 11745222795)) (node (lf 35737416622097) (lf 981870486713761816) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125297806) (lf 1080969471202164800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186161) (lf 115455969452114) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12282159251) (lf 864780748316999696) (lf 7674728331454972461094) (lf 12282159251)) (node (lf 100617327796375) (lf 117655797940248) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 134148203995144) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131113) (lf 103358119936008) (lf 8121131113) (lf 8121131113))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 7305739413381651562546) (lf 1319067)) (node (lf 68723839311901) (lf 1134992876326813724) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057749) (lf 111063492804644) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 6789068428839538032652) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1138699) (lf 3506487) (lf 8560090972305744085012) (lf 1138699)) (node (lf 57727649128457) (lf 837748699420852240) (lf 1098986069003436100) (lf 57727649128457)) (node (lf 663561) (lf 954865381221548084) (lf 663561) (lf 663561)) (node (lf 108807751488355205487820840) (lf 945863686705791044) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 82209907429036952849072136) (lf 3244397) (lf 97863783039012) (lf 82209907429036952849072136)) (node (lf 92484965266054652776169490) (lf 819750793317302296) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16174948497) (lf 981901273442500692) (lf 16174948497) (lf 16174948497)) (node (lf 7852679251) (lf 76969035268104) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959660571) (lf 105557411520536) (lf 909824986230177840) (lf 3959660571)) (node (lf 66524279136297) (lf 756690505747988508) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 909804096918732812) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 1044932977064558600) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830105) (lf 116559172075604) (lf 8560199075189475590194) (lf 2214830105)) (node (lf 532543) (lf 819747499211669544) (lf 532543) (lf 532543)) (node (lf 16980353181) (lf 1044957720237375526) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 801717702841729036) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 7674728317161321299980) (lf 155655)) (node (lf 1400995) (lf 79168327057424) (lf 9002893914660080746552) (lf 1400995)) (node (lf 581699) (lf 1080956277599633448) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 114355585286192) (lf 1925349) (lf 1925349))) (node (node (lf 1206973497100812292) (lf 3260741) (lf 8560172037099036901396) (lf 1206973497100812292)) (node (lf 15772115115) (lf 9298023783451228373008) (lf 1099005860212736104) (lf 15772115115)) (node (lf 14832771275) (lf 138546787385396) (lf 14832771275) (lf 14832771275)) (node (lf 1126030764498567338) (lf 936859785985917002) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14161207443) (lf 3539321) (lf 107759387836452) (lf 14161207443)) (node (lf 64324987412517) (lf 864791188308672536) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056095482002) (lf 107764958093380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 990873288056143880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51131384569869) (lf 963859940924637212) (lf 1098981670956531760) (lf 51131384569869)) (node (lf 1531963) (lf 1134992876326256668) (lf 1531963) (lf 1531963)) (node (lf 696345) (lf 846758100181942292) (lf 696345) (lf 696345)) (node (lf 1153060609606975708) (lf 103361341259784) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 936830091722522644) (lf 2483101701)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 8117450201319434911804) (lf 127005338443943)) (node (lf 5302181895) (lf 9297996778346138517550) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 936846585403932722) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246853) (lf 3539279) (lf 801731996492808228) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 1080943082923098128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 1080966172667281466) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 1044949475577888848) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670547) (lf 92369916026920) (lf 134148204101668) (lf 117108525670547)) (node (lf 31339772796967) (lf 113256140750872) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704818709) (lf 111057050353672) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 91262686642184) (lf 8121147447) (lf 8121147447))) (node (node (lf 6936696433977169445004) (lf 131952334995508) (lf 1044949469739221040) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 8043735265026314502172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 81371108990996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 1098989367538040840) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 945837291111579668) (lf 4764917767)) (node (lf 57727649128487) (lf 9297915697060171284496) (lf 891820485607211076) (lf 57727649128487)) (node (lf 7047094343) (lf 1080959575597514798) (lf 7047094343) (lf 7047094343)) (node (lf 16577798375) (lf 990895278490615868) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892968591) (lf 3440993) (lf 115454224236580) (lf 13892968591)) (node (lf 62126769446953) (lf 1134992876326060056) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510223439) (lf 9298239982621621616704) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991998988336) (lf 120959097733212) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 9003056034351061729318) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 131948912312344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 76972189581324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943288) (lf 114354578391048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826977) (lf 963875884313002048) (lf 7231970451485188653106) (lf 1826977)) (node (lf 12953559227) (lf 783718700582027304) (lf 12953559227) (lf 12953559227)) (node (lf 12839492374438441861204) (lf 115461539381284) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034785) (lf 76969035464716) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 5033271307) (lf 3359035) (lf 7231952420594004721684) (lf 5033271307)) (node (lf 12349415590) (lf 79171280076816) (lf 1044943972449714246) (lf 12349415590)) (node (lf 1663051) (lf 1135009369000722484) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 1044942878508122180) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 936836693155233932) (lf 3285391) (lf 891813885987192868) (lf 936836693155233932)) (node (lf 102816619585683) (lf 954858784151683096) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026216531) (lf 1135023662652194900) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 882782497342062600) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537361555) (lf 117658683621400) (lf 97863783039024) (lf 10537361555)) (node (lf 66524816023605) (lf 783712100559470620) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553951382) (lf 990868890211549196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732019293) (lf 882806686598234120) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2214797329) (lf 1080981569252753494) (lf 8560280139982768406578) (lf 2214797329)) (node (lf 1581247) (lf 7822284270745919422504) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 882810541734133802) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 990868890009862156) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 8560226075896518934540) (lf 1138821)) (node (lf 10773348921001831055364) (lf 954842291477086224) (lf 909828287046959160) (lf 10773348921001831055364)) (node (lf 1630403) (lf 864786790262145070) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 127558314950704) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3227975) (lf 9002902902068126203924) (lf 86321394720907)) (node (lf 12684976269) (lf 8855364976076177129488) (lf 12684976269) (lf 12684976269)) (node (lf 14832722061) (lf 981884780768084022) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314408036) (lf 990902975072010314) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1220629) (lf 3391869) (lf 1098987168514752548) (lf 1220629)) (node (lf 64325524332597) (lf 102261024309272) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852433491) (lf 81370235961352) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582389300) (lf 91262015537160) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85837127663780156267462668) (lf 89620667629596) (lf 945863679390810160) (lf 85837127663780156267462668)) (node (lf 67623924883483) (lf 837755299040804892) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120967193) (lf 891794096455729172) (lf 8120967193) (lf 8120967193)) (node (lf 1153060609204125884) (lf 936856480001851400) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 1098959680723779604) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 702640714760290320) (lf 7674737350748855124028) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 8855301942174068244526) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 105015306715186) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 3293523) (lf 936839987327189028) (lf 3154255887)) (node (lf 855780147877691534) (lf 9298239956233342550032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858300559) (lf 927847082797678656) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 114356457824336) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558702747794) (lf 10939531331) (lf 936839987327270950) (lf 116558702747794)) (node (lf 93694038668630720082395158) (lf 981901273039798296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327672045589) (lf 120959097602056) (lf 64327672045589) (lf 64327672045589)) (node (lf 113038991888536552793096246) (lf 936839987327189000) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 270363) (lf 100066497658934) (lf 1044956066809086000) (lf 270363)) (node (lf 35738222026805) (lf 981870487116922908) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 105014769303588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 1098993765584617480) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 1098959680723877908) (lf 11208417415)) (node (lf 31339370061861) (lf 7084333429808762830864) (lf 8560226106682844512324) (lf 31339370061861)) (node (lf 7047012361) (lf 9298239972726016966702) (lf 7047012361) (lf 7047012361)) (node (lf 16040911015) (lf 1098983325056270396) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 3539297) (lf 134148203610148) (lf 26939175854089)) (node (lf 11216124835161333678120) (lf 837761893560287256) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53331750412305) (lf 963883576398102606) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731804368) (lf 127550597431391) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 31337759285257) (lf 89619862323216) (lf 9002812842170206535722) (lf 31337759285257)) (node (lf 35737953558581) (lf 1135039055815114776) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 860288693293219852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255135803) (lf 134148203610120) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826971) (lf 105564055994432) (lf 7305793456577180106802) (lf 1826971)) (node (lf 16980091067) (lf 819747494782468136) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 127558314950692) (lf 14832853205) (lf 14832853205)) (node (lf 8657838145) (lf 891789696731217932) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597722763) (lf 3522875) (lf 828743702544842772) (lf 9597722763)) (node (lf 127555698237606) (lf 7822239221555506102288) (lf 9003056054142271029322) (lf 127555698237606)) (node (lf 12175256455500754599946) (lf 105559559241780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033566376) (lf 107759388057668) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 114359947894924) (lf 3482023) (lf 1044936275599491108) (lf 114359947894924)) (node (lf 1089973376620322978) (lf 95665565057048) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438002440724053245970) (lf 1080981565830070358) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 81366276538376) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698111123) (lf 131952334995480) (lf 891813885987192880) (lf 14698111123)) (node (lf 35737953443865) (lf 7895990175650529263644) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120885333) (lf 105012756578316) (lf 8120885333) (lf 8120885333)) (node (lf 68726792364093) (lf 945857082320945160) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830161) (lf 1080983768276009050) (lf 1098976173398786098) (lf 6509830161)) (node (lf 1581121) (lf 9298023796645367906344) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 990896932791222314) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 7231925394598193938444) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 747678904554389524) (lf 1204359)) (node (lf 30239724216359) (lf 79172890460176) (lf 8117513249515194957880) (lf 30239724216359)) (node (lf 6778691653) (lf 1080959575597154350) (lf 6778691653) (lf 6778691653)) (node (lf 1990819) (lf 134148203995184) (lf 1990819) (lf 1990819))) (node (node (lf 10537246859) (lf 3244363) (lf 936830093601931284) (lf 10537246859)) (node (lf 12617859212) (lf 954842293893496848) (lf 12617859212) (lf 12617859212)) (node (lf 14832672909) (lf 1080963974181027894) (lf 14832672909) (lf 14832672909)) (node (lf 1639378441600868452) (lf 111063493083210) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 46732801155093) (lf 3539325) (lf 1044949469739221028) (lf 46732801155093)) (node (lf 33538661720085) (lf 954868679756480536) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995624981) (lf 12818186248) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 103358119837704) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121506572230805) (lf 1080956280485314600) (lf 1098986069003108400) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 7600923335263932383260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 945860935041040404) (lf 67626206978123) (lf 67626206978123)) (node (lf 974943) (lf 107759387836424) (lf 974943) (lf 974943)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 9002776801278559600660) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 6715371526736136437776) (lf 936852083834486844) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 927837188803641390) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 134155989721284) (lf 1098983324787834936) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 9731956875) (lf 3178845) (lf 828755793682972708) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 85765396856856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 963875879816708160) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 990907373118521426) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 756694357259911184) (lf 9002812839971183280166) (lf 1237015)) (node (lf 101717107957911) (lf 1135023662652096536) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330785941) (lf 127558314950664) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 828755793682972680) (lf 16577781943) (lf 16577781943))) (node (node (lf 778267) (lf 927843788759089210) (lf 1099005860212703280) (lf 778267)) (node (lf 68723570860085) (lf 85769960816668) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555816989) (lf 105015977410596) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 134148204101640) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1677860873) (lf 3424565) (lf 7305712375291212873748) (lf 1677860873)) (node (lf 57728185999397) (lf 8855220860888101011472) (lf 8560280149878373056580) (lf 57728185999397)) (node (lf 860229) (lf 100062001020980) (lf 860229) (lf 860229)) (node (lf 1908841) (lf 909834889686761540) (lf 1908841) (lf 1908841))) (node (node (lf 26940249612297) (lf 3309923) (lf 891810587452260388) (lf 26940249612297)) (node (lf 32439284441139) (lf 1080956277062172696) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 1080977167783559246) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 134153237332076) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3825410057) (lf 107214061027352) (lf 9002893906963499352106) (lf 3825410057)) (node (lf 35737953558569) (lf 6862945485923151052828) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986667591) (lf 882782499154460684) (lf 7986667591) (lf 7986667591)) (node (lf 16980598971) (lf 891810587452260360) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564815) (lf 113262784675918) (lf 882803390747803698) (lf 1564815)) (node (lf 139101174472861) (lf 92365419610152) (lf 139101174472861) (lf 139101174472861)) (node (lf 14832853149) (lf 134148203995172) (lf 14832853149) (lf 14832853149)) (node (lf 141304157569216) (lf 990868890009763852) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 11476787339) (lf 3408193) (lf 7674692292762348781588) (lf 11476787339)) (node (lf 58827831894059) (lf 7822257235954015617040) (lf 990906274479308880) (lf 58827831894059)) (node (lf 14698537163) (lf 113256140750900) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 936857586962661446) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 3277173) (lf 891816085010481188) (lf 3422724115)) (node (lf 33538930286643) (lf 105557411659800) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605092925651) (lf 1080983764853325914) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 801722100888010760) (lf 16846315731) (lf 16846315731))) (node (node (lf 8043618171440365453450) (lf 138546786885656) (lf 1044936275599491120) (lf 8043618171440365453450)) (node (lf 94298575369917379513745432) (lf 9297942725255005323292) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510272537) (lf 105013292859412) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792886373586534460) (lf 1098979471933243400) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12953329809) (lf 10939727968) (lf 8560136028093227171896) (lf 12953329809)) (node (lf 96718788228421268019740704) (lf 9298113868637915480104) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 843877) (lf 105015306240048) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 6936804511016068513804) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 828739304498331660) (lf 155653)) (node (lf 352291) (lf 702640708586242064) (lf 8117450199120411656248) (lf 352291)) (node (lf 1153027620231151776) (lf 1080956277062631464) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942187) (lf 108864469516336) (lf 942187) (lf 942187))) (node (node (lf 15944059559947) (lf 3547567) (lf 7674728321559367811092) (lf 15944059559947)) (node (lf 11745452171) (lf 864770299735310352) (lf 9003056058540317540434) (lf 11745452171)) (node (lf 129207314800843) (lf 1135026961187029044) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 1044957722384859206) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 3375481) (lf 936856480001851428) (lf 12013707411)) (node (lf 33538661834773) (lf 131948911951896) (lf 33538661834773) (lf 33538661834773)) (node (lf 8043744303020015894674) (lf 1135039055815114848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329415221) (lf 909808493555515400) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 33537050976269) (lf 837759151358033948) (lf 990895278289027120) (lf 33537050976269)) (node (lf 12886417590) (lf 981870486713958428) (lf 12886417590) (lf 12886417590)) (node (lf 8120967253) (lf 801722103908155412) (lf 8120967253) (lf 8120967253)) (node (lf 141304224719037) (lf 945859281344233480) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3440927) (lf 846758097832935444) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 6715317483540607893520) (lf 1044936275868319800) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 7084387489496965791790) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 891817741525762098) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537279629) (lf 3408207) (lf 9003056024455457079316) (lf 10537279629)) (node (lf 61026049810471) (lf 981863890047156240) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960239304844) (lf 954865382027067450) (lf 120960239304844) (lf 120960239304844)) (node (lf 7449731119) (lf 945870277333106768) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 1098999263142838308) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 105561169854488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852499029) (lf 108858027065352) (lf 7852499029) (lf 7852499029)) (node (lf 1135041812513980628) (lf 127550328438792) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506572181645) (lf 113260637044788) (lf 111057922768944) (lf 121506572181645)) (node (lf 138001394393259) (lf 864776898415689756) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1044916484390510612) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 108858899480584) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 891794094777827348) (lf 2617319431)) (node (lf 57727112241189) (lf 756683908678221840) (lf 7748524331441874059332) (lf 57727112241189)) (node (lf 7047012421) (lf 8855401021365870575662) (lf 7047012421) (lf 7047012421)) (node (lf 7986798631) (lf 936852082962071612) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892706443) (lf 3318163) (lf 107756703318052) (lf 13892706443)) (node (lf 62126769446959) (lf 85768349646872) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 105561170116672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722499121) (lf 1098993770618060882) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642899) (lf 927831143100301328) (lf 9002893904764476096550) (lf 14429642899)) (node (lf 135801968418983) (lf 119853210615832) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 860268902083624972) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131065) (lf 107756703318024) (lf 8121131065) (lf 8121131065))) (node (node (lf 1319063) (lf 102265521111098) (lf 7674674294856513683506) (lf 1319063)) (node (lf 68723570810909) (lf 783718697629237288) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 111057050353700) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 7231790286609372577804) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006739467) (lf 3522871) (lf 801722104780570644) (lf 1006739467)) (node (lf 57728185999369) (lf 864770297587728400) (lf 8560226107782356140102) (lf 57728185999369)) (node (lf 7047094281) (lf 981886979388424244) (lf 7047094281) (lf 7047094281)) (node (lf 132506789404841) (lf 945863680263340100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114908697059469) (lf 3260781) (lf 1098976173398310948) (lf 114908697059469)) (node (lf 92487031301390908245950482) (lf 837765192095219736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131955422773392) (lf 9298140914424935563348) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679219) (lf 801717702841434120) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107144219) (lf 105564055535640) (lf 936846584397054000) (lf 6107144219)) (node (lf 66524279136281) (lf 8855193845887406506012) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 936825694683004940) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 97863783038984) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 1080980469741125716) (lf 9002920932959310135346) (lf 2214830097)) (node (lf 516155) (lf 7084387486198430908456) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 105014769352746) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3252619) (lf 828739301008605196) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 8560172032700990390284) (lf 155659)) (node (lf 1466531) (lf 819734300642705424) (lf 8560181064089500958776) (lf 1466531)) (node (lf 614467) (lf 9298239969427482083368) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 115461539381296) (lf 1990885) (lf 1990885))) (node (node (lf 1206980094371930122) (lf 3293509) (lf 882786898073387028) (lf 1206980094371930122)) (node (lf 15771984011) (lf 7822347307946563190800) (lf 15771984011) (lf 15771984011)) (node (lf 14027415693) (lf 1135039055815114804) (lf 14027415693) (lf 14027415693)) (node (lf 68727060930667) (lf 936859779543466058) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013756563) (lf 3187075) (lf 1098986069003108388) (lf 12013756563)) (node (lf 64324987412501) (lf 100062001020952) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 105012755791880) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 1044916484389896200) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 85835946946058649289785356) (lf 981874339434151964) (lf 891820483057057840) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 7084369465202851627036) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120868889) (lf 882810540257738772) (lf 8120868889) (lf 8120868889)) (node (lf 1153060609606975676) (lf 1098981670956531720) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 990873288056274964) (lf 4630585349)) (node (lf 100616656707719) (lf 8043483056850111528976) (lf 8560172059089269456956) (lf 100616656707719)) (node (lf 6912925767) (lf 7822284274044454305838) (lf 6912925767) (lf 6912925767)) (node (lf 7315693605) (lf 990889780932476978) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155205) (lf 3162451) (lf 828753594659684388) (lf 1155205)) (node (lf 96218744414351) (lf 79172891050000) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 102262635233338) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 1044949469739343952) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 10939293748) (lf 828753594659766310) (lf 117108525670533)) (node (lf 30239992635415) (lf 1080977167783411736) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433429) (lf 114362027737096) (lf 7852433429) (lf 7852433429)) (node (lf 7986896951) (lf 828753594659684360) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117288054694580748428) (lf 138549404860468) (lf 114356457701424) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 954848889352650780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 1098959680724000788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 1044949469739221000) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 990873288056373268) (lf 4765048839)) (node (lf 31338833174537) (lf 783705503489703952) (lf 9002902928456405270596) (lf 31338833174537)) (node (lf 5436399625) (lf 95665565466670) (lf 5436399625) (lf 5436399625)) (node (lf 15638257863) (lf 1044957721713770556) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 120952453464100) (lf 7600842263877932630150)) (node (lf 62125695639569) (lf 783718697226534936) (lf 62125695639569) (lf 62125695639569)) (node (lf 7583965263) (lf 1135012667536113728) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 120953527591004) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870385950048390) (lf 89619862126608) (lf 936842186350526506) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 8053850136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 860280996711710732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 120952453464072) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 981890282822516800) (lf 8560136024794692288562) (lf 1269911)) (node (lf 106115557187741) (lf 8855220874082240544808) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839366271999406669852) (lf 120959097602084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034753) (lf 801717702841630732) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2885804043) (lf 3391803) (lf 7453313349478921994260) (lf 2885804043)) (node (lf 127555698237606) (lf 1080943082922737680) (lf 9003056051943247773766) (lf 127555698237606)) (node (lf 58829979639883) (lf 954868679756480564) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 1044942872669577284) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114358941237388) (lf 3375473) (lf 909828284765110308) (lf 114358941237388)) (node (lf 133603213631667) (lf 963865983540641816) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618214931) (lf 9298239993616737894484) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1044912086343319560) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550643867) (lf 117660831105048) (lf 1098976173398310960) (lf 12550643867)) (node (lf 31339638497305) (lf 6715398554930970476572) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553853078) (lf 1044940126306500620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 891813885987192840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346521) (lf 117658683899990) (lf 9003001997752602951730) (lf 4362346521)) (node (lf 1564859) (lf 864783493874843688) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 882798991828877354) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 76973062094860) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1044912086612508684) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 963849490866044944) (lf 8560226100085774745656) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 954858784151732270) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 12818677808) (lf 1892515) (lf 1892515))) (node (node (lf 9731940491) (lf 3342663) (lf 8560199058696801173524) (lf 9731940491)) (node (lf 12617859212) (lf 927820696129224720) (lf 12617859212) (lf 12617859212)) (node (lf 14832771269) (lf 1080963973644025910) (lf 14832771269) (lf 14832771269)) (node (lf 1639371844329750628) (lf 1044946177043005514) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 29139004465171) (lf 3416479) (lf 990902974870536228) (lf 29139004465171)) (node (lf 31339638464533) (lf 1080966172666970136) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933397) (lf 12818087944) (lf 5704933397) (lf 5704933397)) (node (lf 112434528969722038816768052) (lf 3221520392) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127663781805736230924) (lf 1134996726765027356) (lf 990899676335603760) (lf 85837127663781805736230924)) (node (lf 94902964506261946789871642) (lf 8855274910680699322396) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 991257) (lf 909832138022010900) (lf 991257) (lf 991257)) (node (lf 1056863) (lf 945863679390810120) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 6567788569145960087572) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 9297861653864642740240) (lf 8560181066288524214332) (lf 8486322024707362447522)) (node (lf 118211393151111) (lf 864786794020339758) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443580645) (lf 882810542673657912) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301739535) (lf 3359067) (lf 990883183660941348) (lf 5301739535)) (node (lf 1071961176664260774) (lf 1134986279257047056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967751) (lf 927847084408291392) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 1098992671106433104) (lf 16040911023) (lf 16040911023))) (node (node (lf 116558232961156) (lf 138549404860483) (lf 990883183661023270) (lf 116558232961156)) (node (lf 93696104730989123407855654) (lf 116554675683352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 120952655151112) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 990883183660941320) (lf 16577880279) (lf 16577880279))) (node (node (lf 270359) (lf 1080963977066709046) (lf 120953527566384) (lf 270359)) (node (lf 35738222026781) (lf 981870488727535644) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 12818186276) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 120953527566344) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 6789203541226405904404) (lf 13355901063)) (node (lf 26940786647049) (lf 7822203192758487072784) (lf 936856481880997956) (lf 26940786647049)) (node (lf 663621) (lf 1135002771931463726) (lf 663621) (lf 663621)) (node (lf 16577781959) (lf 891820491177246788) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175837705) (lf 3162467) (lf 828760191729549348) (lf 26939175837705)) (node (lf 11216124826914795094032) (lf 864783491727163416) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 127558314983528) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677893641) (lf 1134996725959720976) (lf 7231952432688632627242) (lf 1677893641)) (node (lf 31339772813353) (lf 138546787581976) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653250196) (lf 860290892316508172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599027) (lf 828760191729549320) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237135) (lf 1135012670153392192) (lf 7674728338052042227762) (lf 1237135)) (node (lf 139100906021021) (lf 837761893560385576) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766869) (lf 12818677796) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050865) (lf 909804095509135372) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10403029131) (lf 3277117) (lf 9002839851673342902292) (lf 10403029131)) (node (lf 15570763945) (lf 819734303461523472) (lf 8560235120479169036368) (lf 15570763945)) (node (lf 12175328513094792527882) (lf 1080969471201902644) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 1098986074036666436) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3506545) (lf 101162317971492) (lf 1204243)) (node (lf 1089971177395601554) (lf 1135002771930857496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438020455122562727954) (lf 117655798022230) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 747678904554258440) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 10939727896) (lf 909828284765110320) (lf 12550627467)) (node (lf 66524816023593) (lf 783712103512260636) (lf 66524816023593) (lf 66524816023593)) (node (lf 5839167513) (lf 76973062479884) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658419772) (lf 990893079265738760) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092321) (lf 1135026963804553306) (lf 7231970454783723536440) (lf 6510092321)) (node (lf 96716463925156082222497824) (lf 927833888658145320) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1827023) (lf 990885382885965866) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 8560090967907697573900) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 765693303332306964) (lf 1335431)) (node (lf 56628540203047) (lf 1134986279256260624) (lf 9002956965054864048184) (lf 56628540203047)) (node (lf 11953940565910645915652) (lf 1135002771930906670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 860288695843356722) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155211) (lf 3260747) (lf 9002947938064399990804) (lf 1155211)) (node (lf 1540236) (lf 9298113855443775946768) (lf 1540236) (lf 1540236)) (node (lf 120960239354052) (lf 864793389479493690) (lf 120960239354052) (lf 120960239354052)) (node (lf 1957999) (lf 111057922941002) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 3359103) (lf 114356457701412) (lf 29139004465157)) (node (lf 64325524299813) (lf 963875879145439256) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 105015708942344) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 107756703219720) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88521223348365) (lf 95668451147822) (lf 936857579513495600) (lf 88521223348365)) (node (lf 103916399648939) (lf 7822284264148849655836) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 945837291984273428) (lf 51133398212635) (lf 51133398212635)) (node (lf 909407) (lf 1098986069003108360) (lf 909407) (lf 909407)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 801722100888240148) (lf 13221601413)) (node (lf 1384489) (lf 6862945479326081286160) (lf 9002947960054632546364) (lf 1384489)) (node (lf 1035945575395639430) (lf 954858784957300782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 882810542942093372) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3244381) (lf 1098971775351734308) (lf 9731956871)) (node (lf 35737416622121) (lf 819740897712504856) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405532684431) (lf 8855401031261475225664) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 1044950575089516626) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691192343) (lf 89619861766160) (lf 8560118003799113007142) (lf 3691192343)) (node (lf 135802102669491) (lf 981902372551442456) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 12818677768) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 882798990016725000) (lf 16577650871) (lf 16577650871))) (node (node (lf 778263) (lf 954865386523361338) (lf 134148204101680) (lf 778263)) (node (lf 68723570860061) (lf 1134992876326617116) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 107764957872164) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 666609713080860684) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2751602697) (lf 3359031) (lf 7453286327881157722132) (lf 2751602697)) (node (lf 57727112224777) (lf 783705508053106704) (lf 990899677409542212) (lf 57727112224777)) (node (lf 565257) (lf 100063611633716) (lf 565257) (lf 565257)) (node (lf 8121098345) (lf 909834883244310596) (lf 8121098345) (lf 8121098345))) (node (node (lf 44533509398537) (lf 3342691) (lf 936846584397053988) (lf 44533509398537)) (node (lf 32439150206995) (lf 92367030124568) (lf 32439150206995) (lf 32439150206995)) (node (lf 62128917192721) (lf 113257751511118) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663492304) (lf 134148204101727) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 84626873552489231146975240) (lf 10939170840) (lf 8560226092389193351210) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 7084306414808068325404) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839052823) (lf 891817738975625228) (lf 5839052823) (lf 5839052823)) (node (lf 16846315739) (lf 909824986230177800) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826959) (lf 1080977171206242382) (lf 9002893911361545863218) (lf 1826959)) (node (lf 16980091037) (lf 1080956277062271016) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 860288695038050342) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 1044912086343516172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624270987) (lf 3440961) (lf 8560136008302017871892) (lf 13624270987)) (node (lf 10994736881380318601250) (lf 837748701971038224) (lf 9003002014245277368400) (lf 10994736881380318601250)) (node (lf 15772278987) (lf 116554675683380) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 936857580520210502) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 3309941) (lf 936852081955274788) (lf 5570207763)) (node (lf 31339638579237) (lf 116553870114840) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211795902611) (lf 119854821277786) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 828743699054886920) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286173) (lf 138549404860440) (lf 101162317971504) (lf 1286173)) (node (lf 94300641436780481642561560) (lf 819740897712701468) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 991319) (lf 81370236092436) (lf 991319) (lf 991319)) (node (lf 139105067245789) (lf 882808885621522440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 105563922071696) (lf 13087211616) (lf 9002857885863061717048) (lf 105563922071696)) (node (lf 106115557171361) (lf 963862685677174824) (lf 106115557171361) (lf 106115557171361)) (node (lf 876645) (lf 105015708942384) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 7231952416195958210572) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3490065) (lf 9002839847275296391180) (lf 286725)) (node (lf 417827) (lf 756683904919994384) (lf 8560172056890246201400) (lf 417827)) (node (lf 1153027620231119008) (lf 92367030583336) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 111063492804656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 3178821) (lf 7748515297854340235284) (lf 15944059559941)) (node (lf 15772016811) (lf 8855301925681393827856) (lf 1044956067077619804) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 131948912312372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 108864469827654) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 3424633) (lf 990899676335603748) (lf 14161191059)) (node (lf 64325524299827) (lf 8053489688) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929188018558074372242) (lf 138546787582048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 936830091722391560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51129237020685) (lf 864780749122306076) (lf 1044938474622779440) (lf 51129237020685)) (node (lf 12416630952) (lf 85768349843484) (lf 12416630952) (lf 12416630952)) (node (lf 6510256153) (lf 860288693830090772) (lf 6510256153) (lf 6510256153)) (node (lf 141304224522429) (lf 990895278289027080) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 872488965) (lf 3473695) (lf 882786895388770324) (lf 872488965)) (node (lf 100617059377319) (lf 6862891436130552741904) (lf 7305793462074738245692) (lf 100617059377319)) (node (lf 5839118407) (lf 837765194645454894) (lf 5839118407) (lf 5839118407)) (node (lf 7047258149) (lf 909832140035276850) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537279629) (lf 3457359) (lf 1098959680724369428) (lf 10537279629)) (node (lf 91277957943850287122169870) (lf 981863891657768976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 981886979791339578) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 990906280049344592) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 127550597431332) (lf 83418980840616371454885892)) (node (lf 93091568025198314593222676) (lf 1135012667535654936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241820693) (lf 122608834625544) (lf 6241820693) (lf 6241820693)) (node (lf 138554908639444) (lf 7248052232) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 121508719730837) (lf 119857706909748) (lf 1098989367538040880) (lf 121508719730837)) (node (lf 138001260109995) (lf 9298023790048298139676) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139035) (lf 1044957719029415956) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 1098987168514752520) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 909808493555744788) (lf 4764803079)) (node (lf 31339370061863) (lf 8855193839290336739344) (lf 8117459212916736180292) (lf 31339370061863)) (node (lf 4765294601) (lf 963865985822670894) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 945860937725395004) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3375457) (lf 111055640854564) (lf 11745222791)) (node (lf 62125695688721) (lf 1080949679992307736) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092016033906830) (lf 1135012667535917120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 1044956072647655516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 954852740864573456) (lf 8560226090190170095654) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 119854821228568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 666609717040283660) (lf 134705007206549) (lf 134705007206549)) (node (lf 8658034793) (lf 108856349163528) (lf 8658034793) (lf 8658034793))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 8117396152626348228658) (lf 1319055)) (node (lf 11658900736126696767540) (lf 7084333443002902364200) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725987057693) (lf 114362027737124) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 8559955859918876213260) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1812045835) (lf 3211577) (lf 9002812830075578630164) (lf 1812045835)) (node (lf 89464347826477860678582280) (lf 927820693310439440) (lf 936857581392625734) (lf 89464347826477860678582280)) (node (lf 860169) (lf 102261024309300) (lf 860169) (lf 860169)) (node (lf 132506789388457) (lf 990899682979577924) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114909770817677) (lf 3309933) (lf 846777889042399268) (lf 114909770817677)) (node (lf 92487031319405306755432466) (lf 864786790262095896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 1080980466318442580) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 828739301008310280) (lf 7986896979) (lf 7986896979))) (node (node (lf 3959644179) (lf 105557613084696) (lf 990889780730806320) (lf 3959644179)) (node (lf 35737953542185) (lf 756690507358601244) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951430) (lf 945832893937762316) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 1098976173398310920) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346525) (lf 117658683703382) (lf 8560226096787239862322) (lf 4362346525)) (node (lf 516151) (lf 837761896110571560) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 860285396771553322) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 846753699786522636) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 882782500026875916) (lf 77978150488493595035746308)) (node (lf 10773132748219717271556) (lf 837748699420622864) (lf 891813888537444408) (lf 10773132748219717271556)) (node (lf 680003) (lf 1134999473396580392) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 120959097602096) (lf 1876131) (lf 1876131))) (node (node (lf 1206980094170578948) (lf 3342661) (lf 9002893894868871446548) (lf 1206980094170578948)) (node (lf 129205167055019) (lf 7896134284241535614992) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832722117) (lf 864791192066850870) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930661) (lf 945866978798223434) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 3219847) (lf 936857579513495588) (lf 14161240211)) (node (lf 33538930286629) (lf 1080963973643681816) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820755) (lf 76972189384712) (lf 6241820755) (lf 6241820755)) (node (lf 68727329169461) (lf 81371108376584) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 89620667432988) (lf 909834881834975280) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 819740900531290140) (lf 32439015923739) (lf 32439015923739)) (node (lf 991329) (lf 882786897200971796) (lf 991329) (lf 991329)) (node (lf 1153060609606779068) (lf 891820483057057800) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1044916484390027284) (lf 1409392645)) (node (lf 100617059360903) (lf 702640713149677584) (lf 882808888305942588) (lf 100617059360903)) (node (lf 47834057990151) (lf 7896071250339426730030) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 1044940128856637490) (lf 7852564549) (lf 7852564549))) (node (node (lf 1286285) (lf 3227987) (lf 846767993437601828) (lf 1286285)) (node (lf 131403384971431) (lf 1134986279256850448) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300615) (lf 1135009369001033786) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943823) (lf 1044957723055947856) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771907383428) (lf 105564055560256) (lf 846767993437683750) (lf 85771907383428)) (node (lf 65424633258023) (lf 113257751363608) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 114355585286152) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798647) (lf 846767993437601800) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414157133615939732) (lf 864791194952532022) (lf 990907372917112880) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 8855392004271011168284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1098983322371915796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 114356457701384) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 1044916484390125588) (lf 11208351879)) (node (lf 57728185999399) (lf 6715398548333900709904) (lf 7748569367438147846212) (lf 57728185999399)) (node (lf 860231) (lf 1135002771931267118) (lf 860231) (lf 860231)) (node (lf 15638257831) (lf 105015977803836) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3490145) (lf 127550328537124) (lf 1187857)) (node (lf 62126769446929) (lf 92362466721816) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465169) (lf 954876377143345230) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074449) (lf 1098999268176199772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910037) (lf 107212048171024) (lf 1044928579018031146) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 138546787385368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 105012756086796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 127550328537096) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 105564055797824) (lf 846774593728774194) (lf 1269903)) (node (lf 139101174472891) (lf 783718702192640040) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441861148) (lf 120952655151140) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657969249) (lf 828739301008506892) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2885902347) (lf 3440955) (lf 7674674278363839266836) (lf 2885902347)) (node (lf 15570641062) (lf 1134986279256490000) (lf 8560226109981379395658) (lf 15570641062)) (node (lf 50033081278475) (lf 963875879145439284) (lf 50033081278475) (lf 50033081278475)) (node (lf 128108541542568) (lf 1044957722250641476) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 936836693155233932) (lf 3408241) (lf 936849882931986468) (lf 936836693155233932)) (node (lf 133603213598867) (lf 95663954444312) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020456222141603906) (lf 981902372954128470) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 76973061799944) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698127515) (lf 10939531288) (lf 846777889042399280) (lf 14698127515)) (node (lf 66524279119913) (lf 6862972507520915324956) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 1044912086343999500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 909828284765110280) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830169) (lf 119857706958938) (lf 1044932977333436466) (lf 6509830169)) (node (lf 1564855) (lf 8855301938875533361192) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 891817740988891178) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1098955282677366796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 9003056020057410568204) (lf 1335429)) (node (lf 10773348927598900822020) (lf 79171279847440) (lf 936849884811231288) (lf 10773348927598900822020)) (node (lf 1728707) (lf 963865983540690990) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7248535600) (lf 1990891) (lf 1990891))) (node (node (lf 9731940491) (lf 3424585) (lf 9002920916466635718676) (lf 9731940491)) (node (lf 1540266) (lf 954842292282884112) (lf 1540266) (lf 1540266)) (node (lf 14027366541) (lf 100063611977782) (lf 14027366541) (lf 14027366541)) (node (lf 1639378441600868458) (lf 1044946171204460618) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 29139004497941) (lf 3473789) (lf 1044946171204288548) (lf 29139004497941)) (node (lf 64325255864357) (lf 102262634922008) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995625029) (lf 6375637000) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676543674628493180980) (lf 97859890610184) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86322065875085) (lf 783718705078321192) (lf 1044942872669356080) (lf 86322065875085)) (node (lf 94905178124558541550665770) (lf 837755300651417628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 909808494965243924) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 990899676335603720) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 9002758786880050085908) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 6420223621556246741008) (lf 8560199080687033729084) (lf 8486285992611741450374)) (node (lf 1035945575865442498) (lf 9298023799943902789678) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 891817741928415288) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239499) (lf 3391835) (lf 1044926379994693668) (lf 3154239499)) (node (lf 1071961176664260750) (lf 756690501989793816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912858267791) (lf 954868680561950784) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 1098992666073096272) (lf 16040714415) (lf 16040714415))) (node (node (lf 954848892909928580) (lf 89619861536784) (lf 1044926379994775590) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1080980466318344216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 127556167467016) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 1044926379994693640) (lf 16577880247) (lf 16577880247))) (node (node (lf 778273) (lf 100066497855542) (lf 1098999263142838320) (lf 778273)) (node (lf 68723839311931) (lf 9298140883638609985564) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 105015306240036) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 127550597431304) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 6936777493816350752788) (lf 13356032135)) (node (lf 57727649128485) (lf 7895990169053459496976) (lf 9002947964452679057476) (lf 57727649128485)) (node (lf 7047094341) (lf 864791188308672564) (lf 7047094341) (lf 7047094341)) (node (lf 16577781927) (lf 891820484734795844) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3228003) (lf 846774590507466788) (lf 44531361882121)) (node (lf 11216124835161333628944) (lf 981877083783626776) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 7584096337) (lf 981897974907617358) (lf 7584096337) (lf 7584096337)) (node (lf 132507124957392) (lf 1099005865245966440) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3825410069) (lf 89620666875928) (lf 8560118005998136262698) (lf 3825410069)) (node (lf 31339772813337) (lf 6420223628153316507676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 882782497342480396) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 846774590507466760) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564823) (lf 981897979403911246) (lf 8117450195821876772914) (lf 1564823)) (node (lf 12953559197) (lf 864783491727261736) (lf 12953559197) (lf 12953559197)) (node (lf 121510733455517) (lf 7248535588) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050817) (lf 936825693676011532) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11476770955) (lf 3350935) (lf 7231970434992514236436) (lf 11476770955)) (node (lf 1400875) (lf 819734305072136208) (lf 945870278205522000) (lf 1400875)) (node (lf 12175328519691862294538) (lf 105561169854516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449976939) (lf 1098986069003329604) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3539313) (lf 1098979471933243428) (lf 1543675923)) (node (lf 1089973376418857106) (lf 100059182432280) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438020456222074355730) (lf 1135024762163822678) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 765693303332175880) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698111115) (lf 8053612568) (lf 936849882931986480) (lf 14698111115)) (node (lf 66524816023577) (lf 8855220867485170778140) (lf 66524816023577) (lf 66524816023577)) (node (lf 794711) (lf 1098983321835044876) (lf 794711) (lf 794711)) (node (lf 114852675792889672658288700) (lf 1044936275599491080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813393) (lf 131952334995552) (lf 7674692312553558081592) (lf 10805813393)) (node (lf 96718788228421268288241696) (lf 954855486422417448) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321745) (lf 1044940128319766570) (lf 6510321745) (lf 6510321745)) (node (lf 3293449) (lf 801717706734059532) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 81367081975828) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 6198808649475800924176) (lf 8560280143281303289912) (lf 88858040197222780681601030)) (node (lf 15369674949) (lf 7084369475098456277038) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 860290894866645042) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3293515) (lf 9002956945263654748180) (lf 86321394720901)) (node (lf 1433647) (lf 963849491537641488) (lf 1433647) (lf 1433647)) (node (lf 114362766885004) (lf 8855301948771138011194) (lf 114362766885004) (lf 114362766885004)) (node (lf 7584211023) (lf 1098989372571549770) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 3383707) (lf 1098992666072973348) (lf 46732801187861)) (node (lf 64325524299797) (lf 981890277923356696) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 107764957872136) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 108856349065224) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 103914654638229) (lf 107214061436974) (lf 1044943972181000240) (lf 103914654638229)) (node (lf 103916399648923) (lf 7896071240443822080028) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 990896931314827284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 936857579513495560) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221666949) (lf 3424553) (lf 828743699055116308) (lf 13221666949)) (node (lf 26940786663461) (lf 7084306408210998558736) (lf 8560280145480326545468) (lf 26940786663461)) (node (lf 8486466157489704943750) (lf 8855392014166615818286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 882808887433527356) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745239183) (lf 3277149) (lf 97859890708516) (lf 11745239183)) (node (lf 26941189333009) (lf 864776894657298456) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092566125297862) (lf 963875881427320896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 1044950569250971730) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838675991) (lf 819744752043212816) (lf 8560136018197622521894) (lf 5838675991)) (node (lf 101717107859607) (lf 117654187327512) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 7248535560) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 97859890708488) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 778255) (lf 981886984287633466) (lf 6936804531906789441586) (lf 778255)) (node (lf 35738221977629) (lf 1080949680529866780) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 107758515421220) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 666609713886167052) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668233) (lf 3408183) (lf 7674647256766074994708) (lf 2751668233)) (node (lf 31339370061833) (lf 9297942718657935556624) (lf 9003002007648207601732) (lf 31339370061833)) (node (lf 7046995977) (lf 1135007169977434164) (lf 7046995977) (lf 7046995977)) (node (lf 7584161833) (lf 936856487451033668) (lf 7584161833) (lf 7584161833))) (node (node (lf 82209907356971112272592904) (lf 3211625) (lf 990889780730806308) (lf 82209907356971112272592904)) (node (lf 63225878454323) (lf 1134999473395925016) (lf 63225878454323) (lf 63225878454323)) (node (lf 16174948559) (lf 1135020364117311566) (lf 16174948559) (lf 16174948559)) (node (lf 1990771) (lf 666609712007053320) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 100066497314840) (lf 828760191729549360) (lf 1269787)) (node (lf 66524816023607) (lf 7822176177757792567324) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426781003799) (lf 891789698409218060) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315707) (lf 936846584397053960) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627507527822) (lf 1135020364117164067) (lf 8560181060790966075442) (lf 8191210140627507527822)) (node (lf 1135012671898730652) (lf 7084369471799921393704) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 14832803997) (lf 882796792805621798) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 76973061996556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476885643) (lf 3473729) (lf 846758101054357524) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 837748703581650960) (lf 1044949470007853136) (lf 10994736874783047434250)) (node (lf 13893197963) (lf 1080980466318344244) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 990900782491205702) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3342709) (lf 1044938474622779428) (lf 5570453523)) (node (lf 31339638579221) (lf 117653515960344) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361361107) (lf 1135026961187078234) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 846758097832804360) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237069837) (lf 138546787147800) (lf 1098979471933243440) (lf 51129237069837)) (node (lf 106115288719529) (lf 837755296490618908) (lf 106115288719529) (lf 106115288719529)) (node (lf 712729) (lf 860280997248581652) (lf 712729) (lf 712729)) (node (lf 139105067245757) (lf 891816085010481160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1335331) (lf 138549404860512) (lf 7305793459875714990136) (lf 1335331)) (node (lf 141300197728441) (lf 963862687287787560) (lf 141300197728441) (lf 141300197728441)) (node (lf 942181) (lf 105015977410608) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 7305739392490930634764) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 9002857861673805905932) (lf 90119)) (node (lf 1368227) (lf 783705503086870544) (lf 882806689282687032) (lf 1368227)) (node (lf 565315) (lf 1134999473396383784) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 111057050353712) (lf 1892581) (lf 1892581))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 8117450179329202356244) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 864770301345923088) (lf 9003056064037875679324) (lf 12550758539)) (node (lf 14027415749) (lf 8053850164) (lf 14027415749) (lf 14027415749)) (node (lf 15772246187) (lf 1098987173548294214) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3449251) (lf 1044942872669356068) (lf 12013723795)) (node (lf 29140480991253) (lf 138546787024920) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206032956583854226) (lf 1135039055815180400) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 945837291111350280) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51131384569877) (lf 927831143905607708) (lf 103361341259824) (lf 51131384569877)) (node (lf 12886417576) (lf 1080949679992504348) (lf 12886417576) (lf 12886417576)) (node (lf 991317) (lf 860290892853379092) (lf 991317) (lf 991317)) (node (lf 139104664395965) (lf 1044938474622779400) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 891794094777729044) (lf 1409359877)) (node (lf 96218610196615) (lf 7084252365015470014480) (lf 7674728343549600366652) (lf 96218610196615)) (node (lf 6912860231) (lf 837765196256067630) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 936853737799548978) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187981) (lf 3490127) (lf 91262686642212) (lf 1187981)) (node (lf 91277957943850287122137102) (lf 9298140877041540218896) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 9298140900131284402234) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 990906273606893648) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840616371656237060) (lf 3539327) (lf 1099005860212703268) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 963883575726948376) (lf 1499191) (lf 1499191)) (node (lf 7852433477) (lf 111063492804616) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 134148203511816) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730829) (lf 10939531316) (lf 990906273405468720) (lf 121508719730829)) (node (lf 9224227824150620029098) (lf 927827291588378652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 105013293449236) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 111057922768904) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617434119) (lf 3359023) (lf 936830091722620948) (lf 2617434119)) (node (lf 26940786663433) (lf 756683910288834576) (lf 8560181070686570725444) (lf 26940786663433)) (node (lf 663623) (lf 981880382721572910) (lf 663623) (lf 663623)) (node (lf 16040927463) (lf 990896933999181884) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706439) (lf 3408225) (lf 114354578391076) (lf 13892706439)) (node (lf 35737416572945) (lf 85769960259608) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 1080969471739166784) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184976) (lf 1044957723861254236) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642887) (lf 963859940119330832) (lf 1044926380263669798) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 1135026961187029016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 105012755988492) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121032761) (lf 111055640854536) (lf 8121032761) (lf 8121032761))) (node (node (lf 1564833) (lf 927847087293972544) (lf 9002839868166017318962) (lf 1564833)) (node (lf 11658900734477227950108) (lf 7822203205952626606120) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725718556701) (lf 114355585286180) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 9002677717688710758412) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2885787659) (lf 3277113) (lf 6936804515414115024916) (lf 2885787659)) (node (lf 128105521160359) (lf 954842291477315600) (lf 9002947965552190685254) (lf 128105521160359)) (node (lf 12101532530699875680264) (lf 1080966172666970164) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 131957033582820) (lf 990899676537126980) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 87970662170764) (lf 3342701) (lf 882806686598234148) (lf 87970662170764)) (node (lf 92487031319406406267060242) (lf 927837185984806936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 50033618231379) (lf 116556286394452) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 846753699786227720) (lf 7986896947) (lf 7986896947))) (node (node (lf 6107389979) (lf 107215269134360) (lf 1044932977064558640) (lf 6107389979)) (node (lf 35737953542169) (lf 9297915703657241051164) (lf 35737953542169) (lf 35737953542169)) (node (lf 999917328870719638) (lf 990896930777956364) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 846777889042399240) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 117660831187030) (lf 9002947954557074407474) (lf 6509830173)) (node (lf 516143) (lf 837761897721184296) (lf 516143) (lf 516143)) (node (lf 794719) (lf 860290894329774122) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 882782497342357516) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 9002893890470824935436) (lf 1106053)) (node (lf 10773348927599102173218) (lf 864770297587499024) (lf 9002902921859335503928) (lf 10773348927599102173218)) (node (lf 1614019) (lf 837765192095268910) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 127556167467056) (lf 1925351) (lf 1925351))) (node (node (lf 1206980094371930116) (lf 3162439) (lf 8560181044298291658772) (lf 1206980094371930116)) (node (lf 8633913991695749628042) (lf 927820694518611984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13624713357) (lf 927841585239539766) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 990902981514461258) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161436819) (lf 3375485) (lf 1044943972181000228) (lf 14161436819)) (node (lf 33538930286613) (lf 100063611633688) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933445) (lf 105013292728328) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187077582389332) (lf 1098959680723648520) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127663781805736280076) (lf 1080953531236483100) (lf 936856480001851440) (lf 85837127663781805736280076)) (node (lf 67623924949035) (lf 7084387479601361141788) (lf 67623924949035) (lf 67623924949035)) (node (lf 794649) (lf 891817739512496148) (lf 794649) (lf 794649)) (node (lf 1139548161054572732) (lf 909834881834975240) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 81371108507668) (lf 2483134469)) (node (lf 127005875364007) (lf 8855139796094808195088) (lf 9002893916859104002108) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 864786792409727022) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 1044957721042681906) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3277139) (lf 882796790993436708) (lf 1171471)) (node (lf 131403384938639) (lf 1080943083460100112) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 1080966173204283450) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943791) (lf 114362027966544) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 113260637044803) (lf 882796790993518630) (lf 954848892909928580)) (node (lf 65424633159703) (lf 1135020364117164056) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 115461539381256) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 882796790993436680) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939724) (lf 927841589735833654) (lf 115455969345584) (lf 8117414157133615939724)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 1098959680724262932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 1098992666072973320) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 81371108605972) (lf 13355835527)) (node (lf 57727112241161) (lf 6862972500923845558288) (lf 8117504248913009967172) (lf 57727112241161)) (node (lf 581641) (lf 1080959576134516782) (lf 581641) (lf 581641)) (node (lf 16040911047) (lf 103361341546556) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 3514795) (lf 7248150564) (lf 26939175854093)) (node (lf 11215908654132681310224) (lf 819747494782369816) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 62128917192783) (lf 8855392031758801862734) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 127556167499880) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910025) (lf 1080953530431176720) (lf 7674647268860702900266) (lf 1677910025)) (node (lf 1515577) (lf 131949449314328) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 860285394758287372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615675) (lf 7248150536) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564827) (lf 1080969474624847936) (lf 9002857882564526833714) (lf 1564827)) (node (lf 12685107357) (lf 9297942731852075089960) (lf 12685107357) (lf 12685107357)) (node (lf 12839492374438441811996) (lf 127550328922148) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8657969217) (lf 882782497342259212) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 5033517067) (lf 3506491) (lf 8117396136133673811988) (lf 5033517067)) (node (lf 127555698237606) (lf 7084369458605781860368) (lf 1044946171472969802) (lf 127555698237606)) (node (lf 12175328519692063694914) (lf 981890277923356724) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131957033582760) (lf 107764958199876) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 114359947894926) (lf 3457393) (lf 990893079265738788) (lf 114359947894926)) (node (lf 837769598262853778) (lf 1080959575597105176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102157552558725185994768402) (lf 981902374564741206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 1098955282677071880) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627475) (lf 13087014936) (lf 882806686598234160) (lf 12550627475)) (node (lf 66524279119897) (lf 7084333436405832597532) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510272597) (lf 1044957718492545036) (lf 6510272597) (lf 6510272597)) (node (lf 68727329235005) (lf 936849882931986440) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346513) (lf 119859854442586) (lf 9003056040948131495986) (lf 4362346513)) (node (lf 1564847) (lf 864783495485456424) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 936842187357421610) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 6789203536828359393292) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1098955282677858316) (lf 1138823)) (node (lf 1368103) (lf 1080943082922508304) (lf 9002947957855609290808) (lf 1368103)) (node (lf 1613893) (lf 95663954493486) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 134153237332016) (lf 1925283) (lf 1925283))) (node (node (lf 10537246859) (lf 3162443) (lf 8560226080294565445652) (lf 10537246859)) (node (lf 1392780) (lf 8855391997673941401616) (lf 1392780) (lf 1392780)) (node (lf 14832771213) (lf 1135007169977778230) (lf 14832771213) (lf 14832771213)) (node (lf 1639378441399517284) (lf 1044957722653294666) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 46731190542357) (lf 3506557) (lf 990906273405468708) (lf 46731190542357)) (node (lf 64325255864341) (lf 927847081589604376) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045651) (lf 122606686879752) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 101158828146696) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386186389) (lf 864783498371137576) (lf 107759387836464) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 9297996768450533867548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 936830092729516052) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 1044942872669356040) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 6567806583544469602324) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 756683905725431824) (lf 8560226102284798001212) (lf 8486322021408760414342)) (node (lf 963883583311200390) (lf 927837187193028654) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547845) (lf 1044957721445335096) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301985295) (lf 3490139) (lf 1098969576328445988) (lf 5301985295)) (node (lf 1071961176664227982) (lf 783712100156669976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717255) (lf 8855392024062220468288) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 990907379560972370) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116558702747780) (lf 734172510832263184) (lf 1098969576328527910) (lf 116558702747780)) (node (lf 101717107957927) (lf 116556286296088) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206611) (lf 127550328922120) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 1098969576328445960) (lf 16577781975) (lf 16577781975))) (node (node (lf 221207) (lf 864793393975787578) (lf 127550597431344) (lf 221207)) (node (lf 33539064504349) (lf 1080949679992864796) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057755) (lf 105015708942372) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 1099005860212703240) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 7231925398996240449556) (lf 22541666230281)) (node (lf 31338833158153) (lf 783705506442493968) (lf 9002956971651933814852) (lf 31338833158153)) (node (lf 5436383241) (lf 954863182198259764) (lf 5436383241) (lf 5436383241)) (node (lf 15503777959) (lf 909834881834975295) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 3260771) (lf 882803388063301668) (lf 44533509398541)) (node (lf 1466419) (lf 92365419511832) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 9298140911126400680014) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541456) (lf 1099005867393450088) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 2214797321) (lf 95668450738200) (lf 7453367404769078444074) (lf 2214797321)) (node (lf 66524279136309) (lf 756690502795198492) (lf 66524279136309) (lf 66524279136309)) (node (lf 5839151175) (lf 882810539720867852) (lf 5839151175) (lf 5839151175)) (node (lf 16980599003) (lf 882803388063301640) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826967) (lf 113260637192270) (lf 8560172053591711318066) (lf 1826967)) (node (lf 16980123837) (lf 963862685005807656) (lf 16980123837) (lf 16980123837)) (node (lf 16980353243) (lf 134153237332004) (lf 16980353243) (lf 16980353243)) (node (lf 17248952513) (lf 945832893064970252) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13624254603) (lf 3375425) (lf 7453331363877431509012) (lf 13624254603)) (node (lf 32438747488267) (lf 7084387473004291375120) (lf 8560280156475442823248) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 1135012667535654964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255283307) (lf 909835989198389318) (lf 8255283307) (lf 8255283307))) (node (node (lf 1812111379) (lf 3178869) (lf 882808885621522468) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 102258474123288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953392339) (lf 1080981566367072342) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 81367081844744) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698373275) (lf 13087211544) (lf 990893079265738800) (lf 14698373275)) (node (lf 66524279021593) (lf 783712105122873372) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967255) (lf 1098955282677751820) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672121417788) (lf 101162317971464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12953329821) (lf 131954482479200) (lf 8117414170323392626744) (lf 12953329821)) (node (lf 96718788228421268288176160) (lf 954855488033030184) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106390194929471084095471648) (lf 1044957720505810986) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 9002812825677532119052) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 801722100888141844) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 6420169578360718196752) (lf 990893080339775544) (lf 88859811120685952419553314)) (node (lf 14295801989) (lf 819750796135940142) (lf 14295801989) (lf 14295801989)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940485) (lf 3342667) (lf 9003001981259928535060) (lf 9731940485)) (node (lf 26941189349415) (lf 8855401004873196158992) (lf 26941189349415) (lf 26941189349415)) (node (lf 120960239353996) (lf 9298023806540972556346) (lf 120960239353996) (lf 120960239353996)) (node (lf 7584210991) (lf 1098989367538212938) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 1044956066809085988) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 105559559241752) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 107758515421192) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754132) (lf 114354578292744) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 121506840682645) (lf 95668451344430) (lf 108858899480624) (lf 121506840682645)) (node (lf 138001394393267) (lf 864776896805077020) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 990873288258060308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 990900775847247880) (lf 2105595) (lf 2105595)))) (node (node (node (lf 107762072780933) (lf 3162411) (lf 846758097833033748) (lf 107762072780933)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 1044938474891575356) (lf 31338833174565)) (node (lf 5436399685) (lf 954858786567913518) (lf 5436399685) (lf 5436399685)) (node (lf 7449927719) (lf 909832140706365500) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892722831) (lf 3293533) (lf 101158828245028) (lf 13892722831)) (node (lf 62125695688745) (lf 963856087935844376) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 981890278326222912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 1044957723190165586) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838921751) (lf 837759150552727568) (lf 9002857875967457067046) (lf 5838921751)) (node (lf 135802102669479) (lf 1080981565829988376) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 134153237331976) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147497) (lf 101158828245000) (lf 8121147497) (lf 8121147497))) (node (node (lf 86441664369572614215221262) (lf 102265520914490) (lf 7231952437086679138354) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 9298239962830412316700) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 108864469516324) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 6567707499954620760076) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 8117369114535909539860) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 819734300642934800) (lf 9003056050843736145988) (lf 57728186064937)) (node (lf 860241) (lf 864793387331960884) (lf 860241) (lf 860241)) (node (lf 8121032745) (lf 936856481008582724) (lf 8121032745) (lf 8121032745))) (node (node (lf 82209907429036952849072140) (lf 3178861) (lf 1044932977064558628) (lf 82209907429036952849072140)) (node (lf 63225878470707) (lf 95661001654296) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448465) (lf 963886874932985940) (lf 14027448465) (lf 14027448465)) (node (lf 7986913395) (lf 76968229961736) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946378259) (lf 102265520603160) (lf 882803388063301680) (lf 1946378259)) (node (lf 31339772715033) (lf 8043537106642709839900) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 909832137485139980) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 945853783786012680) (lf 16846250203) (lf 16846250203))) (node (node (lf 1318945) (lf 1135020366734786638) (lf 9002902918560800620594) (lf 1318945)) (node (lf 1564735) (lf 819747497601056808) (lf 1564735) (lf 1564735)) (node (lf 139103053717661) (lf 936839988334166054) (lf 139103053717661) (lf 139103053717661)) (node (lf 3219847) (lf 1098955282677268492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624500363) (lf 3506497) (lf 9002857866071852417044) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 7822284257551779889168) (lf 9003056057440805912656) (lf 10994736881380117200906)) (node (lf 15772377291) (lf 117654187327540) (lf 15772377291) (lf 15772377291)) (node (lf 16040943819) (lf 990900776048754758) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3252619) (lf 1098981670956531748) (lf 10134659219)) (node (lf 64325255864371) (lf 119852807651352) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361377491) (lf 1135026961187274842) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 882786895388639240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537319477269) (lf 89620667072540) (lf 882808885621522480) (lf 33537319477269)) (node (lf 105565532897448) (lf 864776894657495068) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120885273) (lf 105013292957716) (lf 8120885273) (lf 8120885273)) (node (lf 139105067049149) (lf 909830483788398600) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 303139) (lf 131952335061104) (lf 7674728341350577111096) (lf 303139)) (node (lf 869299194305118368) (lf 981877084186689576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876647) (lf 107764957872176) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 7674674273965792755724) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p29866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1002957c6a9255d16c62f785b08b5b17bc2d645ab8bde16aa2d7c5ef0b5d4e562089394a70310549c0535583ee4d5296ec5f125b94c561059314a5cb0fb49724699840e1a629d3c91312221dd29d2c63327394e8e319871c9023241c40842b5846208dc32882b4a743041409a4821904206fa9cfc6110e3920f6483883c90bf241c42f539d8d561b4a0d4c16b03514e6e0fb8402a733203447d53978f760abc0ee539580aa195c21e5393818a03040104fe9a096460c0c18fe8a10b1444295852721094e461f780bd25994e3e0b0818ca71b079c468818d103b220c40e43a78eb20e9a9c5c64d0cd915c62c585830ae22cf25eec6a70d4a186a482c90712092c265848bdd15a60d745674bdd86ea0d8c5ee4b0986ee0d841b98b08a71319343345257a11a144c92b435f8f421ea43c4435986be0d629c3c7d30f154e1659183b316294a3e20986870c350ea61f583a8991b19ec033860504fa236c422c87510890d7e1af837106b62f821afcbef06be32321accb0f15b60d6459144e78ade4a3c2738cf2a707041428353818bde17c4280537f8caa19443dd42e3840a0b8a9bec2c51865141620a81050a094dee3ac83a8a6331f4c98c5379882a14123fac8c30fe94a863da87b325414dde208864b08714b0e103864d0465211e36592c3108d4dd605882a68447190c373832d0c0a088c3f688da87570fac1d553738f7e1c1c3ba42b787de0ada1ffc3e903ee0ffa9b8c2b326df1acc357861aa6db080c033827e98eb31d479f80d51fc531d606b80db1dc9316e81e81531e7d3156953936d18ea31541ba8c5a98eb0d6c1b18c74a6db4a9c5828af506ba2be29b5c7c10ee94da61f586ef0de60eb29b3c03126c14d96101806f04fd4d8e38f86f10a954d86314841a9117230c445530fa5b6048a406c8c31019203e203818525c24c3c4468875101d4d7e30786110ec94d76304860b0ec94ac632b92b0a6b704740c653598faa1e329abc69f07ce0b1405882a4a6ab0f649a9c7d508054d463e283f4a69f179c3e684db0bed4d360fc8402a697189c014930aa2af189c8ab53499f221b0c7a15347882217cc2f8843ca68b05640a9906890a301bc13e40f192162142075c0f1038a03aa9a1c1532081294615f82c914a14d069a0862f0c5649829a0d1090c4e442a857c253048e42ba897d0c3048244ba99fd33f24a618b4940533f8c4e18a492a533d821e142219ac3e506694cee19b92b0a67324744235337918e4cd64898814a6671d543a9861aa663431c89882411e914cbe33f86b6846b081c11a52b1840e4ac2202c3e908094cb60fc80f0a657058c2cf44c18be6032426053298eb613f42d65327817a03aa990c5e703e64c842fb932590fe233646788cca6470f5c3c5532183e60fe298fc039258e008298ec75102ce0e5a98dc3eb0ec24c6635287baa62f17bc1f587630f754c5637e810f05e54c4e05e931183f2039a987c30b0a6603e409247ef905a24343f7530d8d561b5a985c1ff26130c6c10a53078072068409653058fa61e22981c21126031a5497fd2e7105d4bf612d8210a5f71dac34b48e1804a035404447e38fc6238434952f984aa084297bc6bf0d254bd63b585310e294bce0ff802f04294bc635e92ef8cf21a4a976c67b0d254bae34b92e9910e4b9e47f88e08fcf1f9c47c8714a5cb1cec0a48348912f225c4858884a5c7225c485882aa5c318b401a853308354b7e317831f04294b7639d81490ad14b6e418880b91d2202a96cc08d25af225c48587f6a5ab061404752d389ba4b4635486d6a59f07140e182b70f620d2a966c6ab056d04de3ab85ac826304dc00981308d331934133833d00a208da34ac6990bf61a5236dd2c702591b5636a87a30db54b2e33c8696a59305643a18a18a58f040407f81dc89831ad426052c587de0ad23c8c5f30d6a13123c7c78f0f3e1e42951c20b254520ee2f984c08fdb1fb441d52c3923a23aa447c90b112d1f763ee888e907f242c41f52bf8cf64afa960c005000219ec13e51578eda1a5a46ec67b0cf2455a457c7e7115d1f7e3ef88dc90a7226447f88ac907320e44868852a57f237c34b52bd8d2e4aee44b890b11bd2276319863522150ac61f782b08fd71fac44e4841907224344204837921620da210c40f08414ae6465880391e2200a95bc143028e008295ac14502820082201c3e908054ace05882c101c14ac602a8236a55f17bc26e847909814ab61e581f708054aae434891d121d0fde1f083f68e4b040c179471f8e4a182c38f52a9a5520da41a8836517c14aa69548c8d06a62fba954c35706da2f72953c585254e0dbc1ab8b08a54f16146468355164516161b4835106ce2c3a2b7c5850b0615bc5a052a58d8a1b0c91152a382061bcc17952a18332067c0ee529d8a5a145490d529b866e0e0a108c1ff04214a5e103861105d608e217cc2f9252e4a7487f82fb239d0be694d831105f20c348715299a5320c4418690d0a53f1e9c3cf816b07514a7617f831521a94a5e94b929ba5360c1418d90d2a53743d418091c6a53342fc18d917ca52f43948de830923f54a5694a86c30d7a461294ad1870d8a48fa949c04d00a20772948c2c3059a296a947d28f0b0615c4676528f99f615bc677528d807204d276ed28d1dba00940148fba9dbb4a34778802f1db94a36013802d00663b7a945c1f307e9) (ReplayFast.packedGroup 6 0x50fe23286caa8030f24a00539781924e5aa1ec7fd1119057e089815ea877194c21d5439a66a063aa1bc54708414ece0f993b2a86b040c09954338c1218543905427850e509aa18c8b5118d50be07e92f4a85b063ca15c81b10fd50a605980dea80b1f4c9865401a80a0a0420181c1038a5002a13c2e9004150963eb934ca7ff05841dd93fea847029c14d542183f24d4aa0fc44d0d9520964018824a83b22d445152d58cba016c96a541b8f421ea43c654198d2e505e3fe88e6a82b1ccc3dd54138d4612a2a08c6f70f75503e3eb8402854b1a8c152540d82c20ecc0c7540b87821f141fb46a183c6501c1dd86a0a813199436954078b8a1f0c2fb540585021e7c3d183ab039a2462a01c2810529500648c87ab07554ffe3a78398a7fb16c498a83a8a7f718dc21053f987ee1ddc47c8878815302a409581aaa7ef11a425453f5906a22329f9d3390ffd4fc61428688a7df4ad41a553ed816e12aa9f5c7630b61057e0af818ca7d3027c0498020a7cf4f9c15946a18e9e05841f185c50f86079c2f388c5118e21a499a88f907320e5c0c6818f0eee1dd489780670cf61b8c07c869311be20fc07888d304fa0b8c39686a111ad4f9e1128c54a7cb136c16693b2a7631a749d853e3816612ac22886caa7c30b0405893bf87ee4efc06f42ed8eba05bc17683aca7bf02f448cc2812589207640e8918a7bb059c3a88398a7b70a3c14b5321a64217da9ecc64d04694f5e0b685aea7ab13dc2d453d38d3a12a29e8c1630b7e1d342cf53cf8c564bcc9e6d2ff0d2d4ede0f393b6a79723cc36553c982ee1d8c2d753c7822e06329e2c7b10ad54f0e05380eca7831f3c1fb53bf900a21fa9dec0bd25894eee3e883f6a7731c643c453b7a69e4cdc0c753b5817a4ea29d9c7d107ee4c9699285f6a76302cc25453af91de1b2a47ac88111e94eb62fb88cd11e54eae05e828127531aac96253978d6a4b129bac6a3054d4dc631a864b0cd94b5607092d50d954d864018818990f2c142c78c86a6a322bc444532b8e9a1672990c777263323e446352fb849e4332422c84510514be60948020a5eb003441352df837e236a96ac80711e94b3e35582b2a56721c4468528b821e1bf417a5257801e006409a512f8eea189c3bb50af87de4e5a646c20319190ad610382b489cf15c427342238402088a584c3ef26e129468429256924f42bc8974925805a4b52491c62725e9248631392fa923f0f84990491d8eaa4c62489c3e726e90d66584835892230b2c528490d87c24d42485c40726c1203e01a880e90a319f442849078fae1b5a47fc5e9265523c60e392ce919f00cc96f48c38c4a4be2170c20505c108360ff820c87f30f841fc42a587ce0a9213dc20304f509fe101827e84fb080c13e4477881611da45bc1ef256517de2f385f6843f080410f42218402088210ec20104390a9e1f382a688e7102c239433387ca0cca198c3e506610e561f1839485530f9c154421383fe084a107c1ff041d08560ff821485cf081417342e5840a0b92441c3e125150fd61f083f487e70f841f9441b880e106a278c40d09e110be204842e89db103427644f5881a13d2277c40d09dd167e2f4859e895317b425448239106208a440c883110121c6441887090c7220c431484b9106212a403c883100d06fe46781be9037233c40d48a7919e229a43ac8cf116d20164678804906b21d441a47fd90ea1ff2006c8c3001922fe46188be8ff7230c3fd48b1918622c2477c8f111dd229647888a490b3241c42c4895920e225247cc913122122d648988b490d7244c43548579226215a46bc91d11ad1fa648e87e89167247445948a1923a2282434c91d10d1216e48e885a91d323a447c48bd91d222f2439c8e910e5219e4748866917723fc45d489991fe2262427c8ff109d1fe647f87f890cb2434432484d921a2132469c90b11a51f6e48587da9157242c455479d92461e7248dc9270f39240648f879c91b724943ce48d992421e7246bc91b0f391cc648087308c0b235c30248d591aa1812469c8d30c0920a646d8604904f236430241bf904e06fa412c825037d208e41481be903f208c0df47e9903e06fa006c7e900191f963f2800c8fc31f8400647db8fb6003240ac1e70bce17dc4638913102a05840c689110e9e1dd4462891d10d20c2c1cb530983fe189c984439387c60e4a1cbc3e3072d0e661f183988b3b17a42ce44a78bda129a255c5ed095511c6205847088eb102c23a446f881611ba279c40d09e50e9e1f583a6826f17bc09b528f84124a3a9bdc3eb26f54e0e20a9382a677195c99d534f83e24d3a9b2c67d26c94cf637e933ca5c3101c97052f38c564bca98ec3e326394ca62f79328a59b0fbc96642b387de0aca15cc3ef057113162f984c48b5317bc2d4448588261212392c20b0e4912fe2f984be897b17cc25e44c38be6130a1a3c3ed068d0d2e1f6834a869b0fb41a64501882a14021d6c3eb075908de10382368467081c1194239840e08e2177c20b05dd0bce10582f28a1310542844503882a140a118c207046110ee208843a8adb17c42b6456b8be215aa2b4c5f10ad10d161f6834486930fb41a452ad87d64ab217bc20b05ed0bc610582f085eb082c17a428f84120a3a21ec411087910e62088438886b104421a4437882210da283c4150a0d15962f885648acf17c42b3440187d2)) (q (ReplayFast.packedGroup 6 0x52c674395710c5e0fb46ed83ef258608ec01482112ae200a46ad8e870c5e376c1f683ef0c9a08e400c800f1066222ca589569083552c641792e710661fec014862f1bb654bc7298dff08963974a588d5701a6558404454b18916125c7378e591cca1dac9654d5b9d0e356c964c7b507da376c1f792c304ce0754a97856b1a361d0c08694b09ab755d41f68ddb07de4b0c1338e87038e54bc0ec849501ce113c71a8e032592356aabacddb2a5e55ce22784611cf155c66ed952f1b7e113c689556b8ee254aa743c3ed1bb60fbc32682392ad654bcab88d3f089e3a1aab8c019001e151c099556baad6376c1f683ef0c9a08e400c800f258608ec1338dbb1a3a38cc6ff8e7300524a8c70f82fb041a20cc3fd8d1d025a05ecab880ad1aad55c60699561011555ae22d956aaadf111422b8e78aad755ac6ed556d806e00ac689556baa5e110469055698a1604caab3c2fb2aa23602ab2d52f1b7e11146894db585fa55446da556381f203ec6da951d1b91558603380691bd2550472c555f9b66034c6a3536580be1114422ce0301a6356a33ec67d108a4d92aaec44308ba3482aadc6b90d25556672984511a39207e42f881e9c1f094c7075557859a0b1461555558c2208caaa9c6150e394de6082853f26f154e61f583ed07de08c411980192a7155461f583ed07de553e17882ef0c22553600c8238aa970fac1f68e732a2a387aaa4c28f0529551e03a828eaa8b019c04455438c1e08e2aa0c3eb07de54fe343807f051d248ea758922aa7b19ec469553b8052009c6bc55398c220bdaa9bc59119d954d62bc8cfaaa6715fc2c88a9caa632a8450c857915554b2606992c88fdf1fbc108435d94160d74507552f87da0fbca96c65700aa08e2a95c62b042a4bfc9655529905620cc417888f0ff64b9c239808909a61a4aa90c0692a41549e037867d08e95496034808caa47222c20d552190661fec0464711906223a4388551f8de21c6aa8ec3eb07da546e08786fd05ed4e6609193990e25546627080ecaa2f31cc1608c18a5ef187c97b55158de60bc2a89c3b318d15446a0b808caa1f019c046550d8a8a068c098550b8ece1c8aa84c7f9105d50de01e9436aa0f18d421055058c661c82a81c1a3251954065bf8b7d076a2e22a7fc3ed0fbf0fa41c14661905a1f7c41792e70c4a1afc34985ff0cc153f6019812325b6084aa7dc64b087553e63a18c86a9ef1bac07e84f0a9eb14fca79c105026553c61f683e918a953be5808aff0b6e2c1aa1bc637286d376e1f683e9070631546ed54ed842a1c4ca75c8e9106153a63b3817b07b9539e01e8420a9cb1bc49c154e387da0fa41bf54e1877e2432a6fc3e30e9e235a9dfc7cf03de0b349df54dd8412081c15954118df65042a6dc74f0eed53668369217063e43b2a27c0212726513aa6bc0330419535638b871926dd534e96282b7050a08a430d54d18d3e136416286caa99f072c2d85413816e504aa66c7a10f621b4a98cc5b70e9a1f0c0f3940707864c62a65c0a503ea06baa64c1770ec616b2a63c0b901760082a62c1610e9e0e5aa61c739069953063e185b70bed52fe1ea8402a85307c42689428a97b17140c754bb90be21b2a5cd1b71f6a094c8924bf98b8a2fe2a5bc257219952d6a5a94b721e2094c8bc54b784c2096c85f54b59e7e3dd412a8f1682130424010481991de206298fc07504124c7aa59c5bf0b7a33a2338c1e70ce152c6a548b4aa95f14dc2d854ada9522d2ca55c57b167952a62be859319e5529e2c68581166d52962c7858d158d04362c7810ca94705242b64ac98b6e2b22990c74d264104362c6857516810426086810903b9528627b8564a5f316fc23a41ad8cca1b52054c5dd015206bc0d6809925f1527e0f583bf0f8a0d9c1fa549d82da526e23f85aea9332a1c2688cb2a92f2d4c2db8b4482d3177405481690041519609f9464a92b06749635493a8ea0be2a48c86b10f14eee0f993ba9527135c2648a92a91f17843c6548d87b6522e056829aa6f705ac9bd54558de61c82338c1610ea216e41cc9455031d19be33786070ce14ae695c80dea91304fc39781bf10c20cd2a43c0c5045a0ada412c82501bd056e27b8568819f05841f181e3290e062c06780d3103e20440ad5487902e204c40887e901a2056aa3cd47902e20bbaa33c6b528cd521615881d3069951e698a947905e1520e0c681b702b5520608a81e1031951fe1628b76a8fb51540c6547b86123d42a3cc6fb0b5951de45288ca82d305a409481aaa8e304fca38547582060bbaa39c1490ad54c6698c8774a8e317ac1f1872f05b20cd4431891a987302cc0588c38a6431f0c990546f856e089c1168384a8db4e4c15b4481890213dc3d485aca8d7163c5785469882a104c2d5546781920adaa32c72f0669120627b85ab0ad2120495b4cf78af233daa31c48102ea16baa30c0190259517e23c879f0f4651762d7945b839a20eaa2cc37d080a511e3d087a3288d515e40e818ea8ab206c4375453846a0d2aa28c81d0ee920562e28814a89f0a0c962544d873251342cf413987c621a43f4839702720b5c1a4544d90ea21baa25c1cd0b5d51260408296a88b089415982b10f625112a20c5d10f461e7c0648479056e13142d48229044e5102a23c225056e51160e9834a907b13dc96e4265907a0992a21c65700aa10eaa20c4f70875) (ReplayFast.packedGroup 6 0x38fc6cc885085471f8c10083eb07da0fbc62b8c6118260b7c69f42a18a5e1244723421b8fc6084c11e8dfc82ff0a6c6c784f11702362c2788e1f06021f8c1f583ef02fe37a41c588e1181d05fe07c80330602550469a8e591cde19cc3048615081618ac10a882b106a03c410d876702fd086e3f1820107de1c8c73986e30eda20a4171821b183505fe01983011a1218ac10a882b106220bc41f80f110e64b9c0bf8de91a6234d20bfc0f90fc60f7c1c5867b04f609fc17283c5078e0b8434882a3054201b437386e90f9e05fc19592de9b7318c401b8db19a5608525c0c3eb1b622e046c0830118c20e2c6dc4b8187d60fa418c8c6118d60ecc0568b809b6336c42948d809b7f19ec34b4db1860236c42948db98c6200dc6be8d351b4e19cc3048615042a20bc97391570d2e542c6d64db186021f8c1f583ef0716303c14f8d7f07160fac57b8117015a2df26d0c8811211329e6538cad0b722e5a6c7d4f129fe36da405c1251016222420d4d799af214cc6eb4d318ce61a5a2efc21f0c020b8a278c4f11a62351ca8e8dbb07d60fb41f783e905de51d4178801d1af21854379828f1bae36c42ef8da107ba069c6c78dcb0ed6374a6d0cdd71b7635e43b38d8f9ba619ec6c788e50d2d177e1f5861507de0a3c6d88dd71b9236ec6bc851d0fc636e418e85df053e36ca2efc3eb07de0fa46098c0f182215441da83b31836177c5b44d99853e37f26afc837044134c62788d310c5a36ea698c4f107d60fb4a8a8dd689e30b5c27886310c5e552a278c4f11a9634c269dc23d1a9934c66cc951d1a6214742998d5b1d8534c601b8dbf1a76368469d80371a620fac1f683131abd34ee69d87e29b8b106c97486929b7f0fb41f483811b6b00dc11d8d6a9b3354746cc8d5b1b5a146c6bf80370fc608f46b54da1863e084c4198d8f91164b826b5cd2b0421357ea8a8e389ab70fac1f6951489e3352ca8e82d70fc639846c580331abe356c27882130e2708f46ff44f18dc2147c07d882b106620c4455880d11d213c4091857f0e25357e18f954a9ab70b5caa54d4b87d60fb4a3a4d3f843609e44694d3b847a08fc6fd4d3587d60fbcaa34d31842634aea9188329a4337a4470c29f1bfd211633d89208fc7376caa887e28fe701a42cb84748fc721143f98ddb2a5e388c3f184431c3d1f8e69088451bf234c447095710fe6189424382111c62389441786bf0cf21f8a690c8e1108a55c401b802f1c3e12546a748e1908a376ca9788e12aa2388a685c20f12274bfc34948e18fe611246ed88452aa2389a422d5710fe618940ff8913108a342c01d8495091e126469084090c7a34c4108882b105e4b9c47084491d123a9433c92cb11a61dac3758eb31d4218dc29d842091c31fcc69088451a1612544704d21908a342c2478495122655c43f986251bb654bc7428e791cee1af433c869311ce20d4108825b1a41342e48995710fe618946ed952f1a1634c41088d2b105e380c97392f70cf619e46f695411ced34c63f9957104aa096c68c4d2b889a1fca685cd711bb654bc7428845122655c43f986251c26095410888330ff6112475784871d3201a404480d31a7521163f98ddb2a5e342c42295589a171fcc6ed952f2aba3472489d571005200bc01b87f31bb654bc6858d2b1a4123862248eae908f055409147f38fe634d469f87f3108e376ca978e811a6a125447048478fe6211c76748e188963aa2423c7f31ad655c469a80290c5634c44238e9300d2244c4158833105e223c3fd92e708ea023447086970b7e3aa476284931a7f211473449138fe634c4ab8862b1bb654bc7408045005210240ff81d507da1ed41f7821125e608ec11995390c2218ec7168309060e3b546d0856b26f23aec375942e908f1fcc69895711ad618ac69a80292a8237d44238e0f0421211e033882b106620bc41f87fb25ce09f404488e10d261a5c34f80d30f82211c4894d318cf619e46fa95411d2534ae6ed952f2ab2114422484951a5534be6a595411abd349e42187fb2a1d343e16282cd15c921163f98ddb2a5e11742228e808fe7376ca9783ed07de4b0c3268267047608e400780411a4e21146df8d131b6e35e4a9d81512ac636d468787f31016048c69795651b7534be28595069a1f017c222844b2abe36ec24a8dc4908b349c6ed83ed07de4b0c11d82671a1e34fc1068ddb1a4e0fb41f792c304ce34fc6978d310c5618c4687864d0472010411d952f1066211469d4d3187da0fbc96182671a62346a69fd5511a7e36141838e1a9a7f0c4cab34d2f87da376c1f792c31a4e343c11d8d2f0425343e019953b1a1d34be6ad8d271bb60fb41f7864d0472003c96182672a5e20cc4068d8f1a42343c0198d3f0c66343c68d84411a3a1084285853b1a5e055471a4d8f9066222c3fa8d271bb60fb41f7864d04720104961823b2a5e54ec6988e5308361114ab78d8f02a214bc9b284971cf9394e6ed8d27106634c41f683ef258654ec3268239008208eca978845908a113c72948458fea55cc0ac844f092a211402f4e3581f6048a698c3ed1a61356e96494f107da376c698c3ef2586099ca97844f1c69349e1f68ddb07de4b0c11d82672a5e1ee40ec81c71d0e55c43178d5b296234746908d1b2ada0c541098833105e222c973841b087e14b46958d31092e122469d80e7098a349c27186792ab5))) (q (q (ReplayFast.packedGroup 6 0x13a62cb84e91d7d17be2f784c9154513a60e884eb0857054c6d2440f9a7235bc0e881db0be207242f9840f1d5a03a406a8a8d0af22a3a207c40f1d0625e47368ed70f5a1e942f885ef0be610dc21a80190c22124c2848ed31d8e1e2475f876b0b2e335a207c9791cda2cec2058d6f081e3b5c3d687a50be217bc2f984931da63b1c3c486270cf211cc3b58cd319ae1fac4ee84e90856209a59dcd3908963ab259cced7167214ac6d24b399dae13ac2888ebe966307442f885ef166254d46774b318be217bc2bf9536965f225c4854abfa5b211d231dc6790b2e11ba2abc0130c161082281d4e71b4913ae29e8502885b01fc343848486531e1c2f141d78de60bd20e8c1d103ae354c0e8832883af07442168da50652140c75f41d183a22afc2f885f312fa103c2a185410a6a12642468da51dae075c75f8d6f1da63a5c274840d09d6155c01680690cf2189c7419395086a10dc6f0863b0082080497a44e98be217bc27486e31d7e4cf4717497d9cda25e622d8d388f67124c73644e791d21c3a194cabf0be217bc2738328885b3b5c55f852b06532cdc2bb8b3283af17bc5a18d99157d07460e887b3169a15d455f41d19d8e17bc3d98ac1039207440eb80ad0355075e7698ec70bde1ecc560897907aa25f43e281d7085a35f41d78701069e04440d08d6f165e16dc2e08883166221ec29f854710b23afc7368323043618a40188328965f3b1c4bc85ef0f662b040d0842d157e2d0c2dd8b330a7e151c75f84a10aae36c24bec5ef163e16dc58e49799d8e392c3b88ed2885b3b1c76b842d0ed63b4a216cd8b1b4a3b1c2f787b3158236740d08d6f1afa3b5c0bd8abf0be62d1c4bc897d165e2d342da8b3902523744184802f1c5e36d475f84eb0b2e3a5c6d682f50c2218542428061002e01fc9a38df71d06543c2168b3a9b5b3b1c3d985ef15820f3c6cecec70f6635f476b8e4b063637426c5cec70f663b5c6be831f1ba135f62f794ee8f6737446ce8da5157e1ecc1838e2f1b6a3afc6c58ec71b3a36943d983071c5e36d475f85ef1b5a3a5c2cb8d7d168936d62f885ef1aa136c67418dad8be217bc2f98435086e183c00b84849b3b075c6ce8dad1ba204c43d687a50f120f5c28585471da60e1c736862b1b6935ae01b8d6a9b5b0f6c6cec7ad0f4a1e326ccc5771689075e0eb87ad0f4a1e240eb8ed71d8e17bc58294971b3216dc3838afe9b3338dc3d281c9160e0da42028b24960b2d3458087071695075e0eb87b295832b045828b430b8a2d1a582c5b90b7e2d323d9cabf160215dc58241d79c6e075c6e8830d06260bec7258da51c5e1bcc08183cf05e9075e55f8dd11c6e075c2f887b30be60c4c17d8da51c5e04c4951853f06964e5475f8d8b8aae3a0a152c0b70549361e07d86e125e9354e6a98ebe9b0b1fe43f84b27964e0fe26c0c90b287a20e259dc7f90fc12c9e9d7887c957f1edc3d286d31c222afc6b78d811a712afe2f985f1164e2cf459f84cf1d5a17bc59d8497015a3b1c2dc8abe9b0302040ed85f10392039c0698a129afb17c42bd858d0b262cf26b3c57f18fd140e2f885ef0a05354e37893808a0704142814d51882a4cf25d7c31f04252ea65d785b71751350e3e2874d27f134fe33c8ac98c523712135c20704d52b065608ac9158534ee19b929705e534d6a9995309a63012c1104d2b92023486435839698c33184184830b1de1318677c831f1e29303e30184f2970301a433c95288cd7227c447883511be0844349823b0d7219aa470c39b066e0bba439c611046d21462528472907301a4044447380d219e423948298cf64db2389c337046d1ba63ac878a8dcf0cdc17945fd8e76528a1e3c0690cf24af423942e1805e00a477442a18c6200dc6a782e106020bec6a98d510542359c29083c71ad5177e318803704210f1e1f683e904760dfa194d35108350b8e11e821085430fac1f481a505410b866dc82df8b0e321a151c5a127050836419888b034f00dc318841a82ff164c5dc41259b1e04940bf84f10a16069c31880370836223441a82df05c236020d3c631006e142c6d8412582fe363c2788d571c3e1f8c6c58125065253fc71941258fc61c4c07c8307006617f473981a71c76083407c850b105620cc078880d05c6049437581871cc214dc73241a780660c1c07c87e3078e177a0bfcd8f02fe0a8c0d345fd8c5e1b8c10982e301e220aa2efc5df1056084c2fe85f905c620e410f45df906e03c42ef43c7852234820d3cd5709e2387c6c5830707de069c60982911bd223843f141a79b1614ac2928e73034e3992151c17f1b1e13c41518d430a5213c46a783070c6200dc3f18d2b1a76084a1e2c7e910ed0a8e1518521054614a46ce81a70a4e36b2151c291054635f414883c51bc90b7e18382de878b18c401b83071b610a8e31880370546360469582e0843703f410d42e18c6200dc1f683e9042a084417d823b07023612151c631006e101c16f8307042a0a8c41542df8c6200dc1f683e90836223441a821504220c4c11d83811c35069e1f583e9034e0a863c383dc84371bac279417f9b1e13c40bf8e1d1c76361c6a980370c620c1c10d8833111639344858e4d006e18c470e8d87060e086c41792e70a3a14cc7228e510de20a846f395411a6a38fc304950b25950a866c380370c623874183821b105620fc3f182010542) (ReplayFast.packedGroup 6 0x4f8e9f1826ca81b18cc31a8f9aa81711047ce54078c8a10ba9fcc14906954f9601b82129abf357c41552659f5a49f42289264a583237c473883f106a4b041084d318c8a34c29f1c2250705498e2279262a06740cc1849034a497042c925484d909a20b410853e1805e4ee4aa253c3805e022c9dcd50904214e5678683071ec54e068f68307214149269248fa308823e62924c45b089e4922630cc611e1e0c1c7b252e3a72a3c2a482d2e308e906463bc81910362064a3bcc7070f82205c40d8905122e4dcc3bc879527014ebe0198210a72b0c1c7b0481183c6171446793371192231c0698811266a520a191c2d706453fd61848ff4a6f30c7c9bc53378b8a233c99b8192a7031afc3a453798a6636e29b3c7c30ae14a9621c80c505613a1696c80551d09297e9528a5f14120d5c5054a5f86c60dbc52f52a594ea321c1aa8a18a42b4a9490a86bf24254d960288236848b09741228f10a2230434a548b48a1b34444813830b21b14d1e945834ca67b2cd42c78ce4a643175c3c452fda5fa11842298f1aa5fb440c22d8f1ea5e3300c2c78ad8a5b705dc1d652d980aa08d2124cf1104923c8a964c593142d215e42b885c913b18cc44e84571e4d4af66308f26a5734ae45a4858316694ae62c8858b19c94a5e642859116051e9638387a4a4970e7417a50a98b1e529a84cc5d109ee1522848c74f28e136b684c90908adf15bc0868dad19cd426636286c32141424684c86bf212d416634c81dc9daf113478e40ef892a03ba76ad11d05fe436a75dd0e71d763c5a769c30b21512106974890a844321041104ec79d8e3c8a75fced30d863afa769d1250d8a446a767cecf1e36110478e4ecf889e116c8804ec7889e443a762c4b300aa10e275fc6bf2231023e0478f269d7711148744eb3804e3c6a757c1a102613ab60e980e69d5307e42024ea58ff620e2047c4452221022e0478001011536060188d809d43115c91b4e9983ea02940734e97817a0ac2749ce931d2e0da41b38b4e9d2f321c1ba8b029d27331c639836f16413a2615686b6840b01a41024e87838207340734e858d6a37b2741c4b31bd90236005808c93bb07d40734713866e27743894d7d8c16181c19b871300320bda3f7c0290fdd13a626c8d7c840b08142744d0b8c56342a33ec40b0cf93a06a6e944e9cfb4dbca694e798bd6522273bc0c528dd0a8627882a08f5b189c3d6466184aa1982739c5b7264139b60f394bc902b07bc9f04571877220522b7c5710add34e60f88d3899d716e46754e69805e08425a3c033168d3986018841a9ca718a49654e518c3e4bc2726c5b92965392e2ed93b89c8f07c49f24e458fae10126f2c1451bc9140e014850285c300dc1704e3f8776531271cc5d9293938de0f2940a919f079ca034407880e4d9a0ffc1ff119d220e3e888829c6b14fca724e33a2b60a7c8a24e31a96a094412f8f229c5f019c33d827c9c5b4b1c09a4e278e7651ca712c6470c921eea708c1f7297d17562ea8e109c471ca419a4e1d80ea01c49624e1b8bee51dc2554e1189ee383e0b685ac9c070c4c18b8f2695231d6c5484dfd80a610da6fbc1cb038606aa548c16d09fe17642d64a8f95222a3c26684d919b12a3e5488a8f09962aa26fac67f09092a4626b84d509922a426f6c64f0871379e02781dc9bcb08ac1a54de184ba098ca5b4ddb83ea02ec0ee4dd79bae0c1c18f91e69baf426c184905c9ba3374418483072121374682c831f23bd37266e491ef063e41826e4c309060e428a6e2d24b061247423f7c2410fde017a150c2a11aad34663f18241047a34626dad41105e925ae2f980bf03b925a64b4896b0c3536c60f281ef03d6280a6d6d4a92955369645d88ac93d727ac2bc89f89b3b07cc0f58b4a97372e6c6ce8c6b022a2c626cec11d022e2be25cdcabd16fe04645cd4d99989602c4555457387620ecc5c2456f8ade2d2c2b7857319e5362e16c83229afb1a74059887f10fa201445388ef27c603826b7c3d72841359e356861a9aa71eac41d4d39858a02c426d92b9269d247e3e8891e9a4b02cc269869d0955345e3d187ab0f1133be26f80bf03f24f0a675c16319af079c0c74cd383ca5032667c6f30dcd303e379871c97532ea45d54b478626084a59dcccf19ca134454b4b398b2e303c3f94b31889a25e257ec10302692a3696d8122908f03ec289884693bb0064179497da9d6084a4bcc46512f1048e019812292f317c42f98d25272a345a10fc29d043d230e0d0928c904f209c6b38b00904f15dc2c88afc8fd70cdc17847e5834a04c23d9c2030c3e54f23d6c76b0e1d1e963848cea8bdf007409a459b864621644364599820604b22bec02f1185140e31292fc89d7189410844e98816086c07e84ea8857166c2cc92de8437165c10d440f8de6074608182f481d325f421580e903a2151c2078da4885703a44bc8e6d0c6e140c0e8840f82a634e2074c0e912f239b476b87ad0f4a17c42158499092a103a215c57d03a1103e7638ead1da61e242fa876b19e903a62078e9712f239b42438d391ade07440ed85f103923ab407480d51a69103e69c89791cda103c21584e91d8d13ae45787e489d3074459881530b2e36942758ebe885725e43d9440f881e34e46b789791cda2ce40e881db03923ab407480d50bde13a476387eb0a8610aa3f5c7b70f4a2a5426786d1152d)) (q (ReplayFast.packedGroup 6 0x54c4afd857714252a7e6218a9f14a932ee9be95f69887310c16282c11975042632395c90f6257e4b00837d02121994354810d2ae655c4ae383c907ae580c2c6896d0b0e2f7427c8b32ac072b1c5a58c87162a2d4c5499366abff580c50c537da6fa0b34aff4c43985a0b3462155f7abee2aa254fca8105862a7ab00d5c92c02580cb03c58d2c0b2c7c1608aecac07163450a5601a5922862af2cc4b0582330a964cb2305822bc2948cb0d25224b242c6937d99820b0462452c9859a0b142c68c2ea5234b242c695f6961b2c349488cc70582313a948d29126f92c36af28aae95c32c341628ae0abfb2d3c57882c51431343eafe8d0f141e0b0c50355ff858a30baafecb21142e0b0457755fb95da2d241628a14abf3191c3d8810d2ae2042433286a92ae6164c67384f919ee2f72afbca5705862a0aaf2d291150d571e3d18295080601d4ae344bb8b26163c62582c51555042608684bb06fa026c05581092b8f1ec40e081c307f615a414a93152bc91ede14a840300ea0704af244bb821a57240fd809b015604263d895710c8e1ee43db95c70cce183495b95670ad210cc25d8108abeb15e46224c418b2215fc62055f3820a1522532c4c914c957c626689d6ab0b1eac3d19584a50b1ee43db829704e609b41c1833d250a0772af7cd011a0e17145de55ed95562acc2e28a30988f2a8c67c82c5188d556e3d587b12ab54a161d09284abd719e468555d985b255f2ae6c7bf198955b6017956cab730d3c7548c54899713542658b28a85f1ee43db8107285d56d63e783f4a50b01f4af052398d864a1267bc9f90b1e25ca678c7cb07e92cfe2c8857f19e12bae5758cf72b6a2cfca564cf795d656e467b95d895d748e4ada94ad0aee2c6c1618aeaab6b16442bf95b4a47356e4aec85792b99438691c86bf246d40be817830b21c157a6af486c50d7e3eb2af4cfab0d863ed2af3c6f305e556fe05f84be993b56fc6398c9d076e2e82831c30920c557963d58291075257820f6c1f303ce07b455e55e3abc611642328f7aabc748ac22d8f86abc31a0414755df9c4e0432aeec6332af1576e32784349d5b070c75655d9abb22d3aae2c6072b89576659182c315e1575e57c8abd07862c92ae4c0a72b91575602a8decab93562c07582970d02137cae454ad96922c7c1618aec821b0434a565567aae2559a5cbc3b1077a0efc5cb55d3852e0a6c1e7828eaba32c7c0f08b9eab9f082414b55c98d6e571cae455cd988a0b0c65e55b5ab6a3102a15c0a701d5064e1de959b2856064aae5c29907520a3aac5c0a72b155726328826cab8f1ee43d587b70f463894abc95c58c121adaae1c7191a2d50b60f283bd285a566a5cac3bd07622e52ae0cb690782306aadfd5bf170e0ecc63355bf877a0ec45c955bbab760b0cadec3bd077e2de2addc3bd077e2efaad8c7b90f561edc3d195b0ab73340466182c3189556de64282c3182d56d667882c3197101ce039807103b928fe52184c9147d0e76085839d05dd56ce0278438918704144614bfd980a15d45fe55b1a6fe08e2ad7c6470ca209c24b4c57712d156b62c68b4cab572b0c08e8b00ab53152c2a986f10e39339e2c9858f19cd569e1b78bd4ab4b07341d652db8412082c4e592db136d568e2e885a8a5574aaca6d55a189f22f72ac9c74d0b7e058cac9559f8ba25322673c58919cd5216104820704165212858cf3104a642c2762c64f1d89567600d8438ab3707941de83f4ab33081c134559789fe1bfaa72c13b1b160b64a728854ab2b184430a86b6ab27063440ec81d26e556461e0874f02c24ffc3b9818b0c564f82718c7171c61563e0a4834d28b215a2ac6c479265d562e27080eaab130edc067558789f215a2aa0c5c72a81523e3d587a3291d4d6e0b083b726b5561638b8788ab0700e40965581840e082c1a3557f8c8e19a2abece3f07760584a3e557b9bda17f2abcc6470ccd359e3588d66aaef0d9c6435575844a09b2ab9c5690aca051c21c5571882a10442b254598416105437e861a91e30df4a2c822511e1436686c92bcaadf443c2229106aadb18ac10855698412081c74b5567a56e15aaab2c6f10e41558e3c3871e9c63176c68b425d9c620974a5a556186ca5382aafc0cb03b952ce2b594b30ac955762c98d04aab716c40e5856caab3046408b8b68aa971d340b195418eea54f640e818caa771c3464355398b263012a9bc4690b6154d642f8334aa67095411e8f34aa5f3b14136552984c2091c12990b4aa47163c555550b983e0b646125337822a4cdaa84c58d15e153be2c98c4aa9cb216ca7254eb8b22321aa72c86906620a7c1ca54d382920d32a5fc25320594cde1e19336967f15dc59f538d8b1a2bb25d6d38d175a2e1a9c6c115022e31f25d6c1191759436e9c685f6a1b3098412990d89b93372486cd0d9297e449a6ebcdd7223a40a418590daa57b318495e54c58b223212a5fc30b063e437aa5ecf2306123d82a5bc1f512d552ce0a18506a87b50f458f54b18b1e51caa54d4a904c2095478f54ab8276388aa54d11904a63eaa992c7d1264a220aa53c591192543666e4902c9ba3374486c54a384da0894a4ec38304e5440622e8451220152260a38238a90716345805477969216345a754738b1a2c8aa38c037083551be2c785931a01513e2c98c868143028495a543d8b26330aa17c10b03b9) (ReplayFast.packedGroup 6 0x57242cd86a9064a04242c995e483271a6c25584a9084611a4aad4109ab92166c35483250d3604240c98af328e65844160899f156e2b9c43f84d1119a233a0c9c69b2b92166c35483250b2204260f68c87259212ec0848c39022a0f0c3e185c5032632cca4c8e1b1022108c62a85791c4e32f20c9c5c50f860f0c08a83670326035c40843258476548c40e8a83155628546cc8aad14d228b46d889d119e21c1c2bf81150b1621ec43f887710f22a74ac98a9510b2206c43488f915460c9427b95912b3e29ea40ed52303da57fc40e8591150d20764e887d107ea21fc466859114622acc54988ce8f9354fc14b477987b6523a2cdd5c90f46166c7088b0d19761e8c70887788b3757243d587a30f62215cb00837d080210141d783c907ae077c0e081c306920b5c9458c430b3657f4b0a95fb0f92207457180d7158a2c4c2b88b508b37166c46c8c1b058a16445db48d9a8fe2ef22cdc8d90b36531408a85911952340cabe95930b6616b4623459b858a30a41b781150b22313461287070b3638fa46ccc872a62045446c8caf278a341a46cc2c50f9a136c613857118a521762e393c690af572434d92b9075e58041e483d7266e326442b961515c20f94394835710ba2b145898b5105b21d3c3df937c90bb1f1c57195fa90af215ca5382c50b22307a42bc69b07ca0d8c3948857252e4ff45df8b930f7e0b643a794ab10ba217c43588d903720e5a9fed3610b2232a29b0c11502760d8c9b04857858a215c60dc59116e5215e1628c1b1852164408a870706c63094a858d8b10ae52aa614c5912c31306e09d8363183630a408a936185b20584ac494ab0f2e3486690885c993357f49b0961319314d860f48c8726c20b145de8caf1a0e045416c93c5abde55f29b0c13b06aa309c5bb8c5305b2045471f958910da1e64a9a53378d36297c99b9361142e282c5018a09141a286c3e383e50e520b643a7937d9c7e21b4435885f120206ec71153618b264cdeafe8c8714ea28c453e8ab303c2045416c95ed2af94aae95593fea573037414d4ba5876e0ee45d24af395e60b045924d998f96573265bc0b3016230da61dd5e515550646ab3810c81bb064406e86d50156026c35387b1021a54bc13682072acd2e8e1e19592832704540c94b3f84e60cf4136499dab2a57143904191815a0642323c3192135064632395c90f562e8c0c88d992bf626742c58323257227de1628c3a933b57ec3d5858b06462a524a6d557129a32da0c8d5c90c8e57ec0c880ab013607a4ae4864717461ec4b0c899d058a27d44fb8bb71a064ae459f811507864adcac9815b19f126762c5899b188226745b98c4d18764adc08a83c302b6564c6234c3daae20b04628494d858230f20c8d5c90c8e2e8c04087b12bf62aa44a5894d145a2ab453481e1022a0f0cac9836f0afe311c0c88a9d0b8e2a5404d80ab09ee4adc2b44d99ab92191c65d4a97952e29fa0c8c3c30321332e9098741242d2a5e54b82c314a52e8ea988aaa92cf4df454446478b1a191a40bc3d726b11de62c88d0e8c8f037404095c90f56163c50c95fd15e24b243548647165a205c3bc8b52902f1e8c7088ac7190e1eac3e183c30ae2233c58a88c5118e0f2445093350802100ca098ceb06fa070423493fd16891de61eb86d5092e4d62323c4c70da912ee5d182c116ed0c8e1eb85db26b1042662982c11995037604095c90f4604244b38e11080210141d783c903be070c25d83230d52191c06e87790af62cf49e295d504d11de6ae480810f46259c708810908020ebc1e4840503be12ec19186a90c8e164c06ecc871b322d2c5dc8cab19b604540b08059099a062c9b080dc8c8f163419186a90f4604244b3840107ae0f2470895c90b1e580a191c4bb0f4604244b38405038607040ef840107ae0f241d78e110c8e0204ae487b1266e57eca98961906de1de46248ca9176e340c0b081150e0e1d3c0c594e5102e324c42c832306911de61b787ab058a2dcc6128c4d022a0584ac9818b188e1de42d9958d0b5d586660b82c519094cde25d87a30212259c20083d707920ebc7088081266e58642c7881d8f922b8c5628b1316a205842e2874f103a39b2571c2c509b62adc571857115e558662c8961595be0b145815613858a308299bd5c90b1e57f225dc7a30212259c20281df08020f5c70880812b9212ec35493372c26164c50a5613ab9202043d189671c22042420083d7080a077c25d86a92c2a4cde50c8c87155628c45598a93266d12eeae484ba98874b7462144bbac265854afd84bb1551585e0819582ac2b1644aff5613abfa12ec5574a1f8586287ab08c37505820da456f560f820658360569582ac17043c2835523aa46582c543836f141d582e1b383691431548e6438a6306ea28224b3d5c92c02259caff85932a455806ae49290ab430b145b7557199920b1461a54078096501a4b3c6a90cca191c3d8960119ce04342c995712ae6259cad0435dac160d741ba836314dd582e5438a1906b629d2a91d523143158263e18e1aabf31c1c3848a9a93a327441df83c11441274651983bd14d9267e16081ef19e22adc1e08af292cf2744160899e92b3259c1608958abef253c1618940ab8f571c5255517aa2e0b341628c10ab8f29ac1618a62aa63312c1628d00a6471eac3d19322821302b4084537d94ba0b0c5584c439a6a)))) (q (q (q (ReplayFast.packedGroup 6 0x484e094812b272546b61a882d9110652441ca519d816e4dd28cad42505224ed28c8c83925ae11ca7ddcfbb06163f2a8c7c695282e022a8c0c56100a610ea5f6c03b2a0d2f2e00c8438946b28d45e58a4505822fb254bd1b50a4246624a6c94d152d218e431917988ca11647a151718ca61eea89ece250ccd09ae333826a978b42a433747c98f92128251ed5172b8d28d651e82cd058628d251ecbc5058a28f289dd443056e1ad4aed513597de291c1668c088573081c15c50f183de21c285ac1ef07ed13a60f787cf09d20fda390c6110e4142a6134909d8c9a199a848c64b0ccd3ca6309959c90231844ad9459b8a5e46420d9d193235a147482541b1836606c4408433590f621dc42f88690b360cd2552c7571e522a92842c7ab0f3e1b4a803c7ab0f3e2cc43694fff8bb61e3a7e8c1491c4e4b7470d93469e6b4a548c04f298eae16345514f118f561e7c36b4ea1870e0d1a598c6630cca4cca093cb3101d10486093800302413a26129956c96c719e497b4b5596aa2d8c1618b5a999306140c4903e93d710444f54cb78f9a1f0c6644bfd980e16fc5b04bfb97fa2fea340c681196d30f60d18c3c9d0b1cccac34e7986c652aa71cc6a327d938c639d93f89c37195c96c4db18ebe38e21e9c3d326f519ae315866a885717a42154481a8d212026ccc4d925a934ae01a8d3e9a43194474249eb8c9e186a4b4c96913d625ca4b4c96912da15fc4f249698b2225a2679c4990535294652890850a52143c84e4cf1839616b2443c8bb110d339e8bc8f3f2256093c59e4cbd817a039a5fecbfd05760b2462449019202330a61cc7cd275a1b22124c24918712fee5fd8bea99732b6456982c3159532de3288e8899673d3c12d90ce90e34f0447a88708097012c97a4249aa5254cc1244caf92e227a42bc89f498a7095c79442638c4a4a22126c26304b23c8c788824d1e2d09666298259047e3cd2629cc531ee9098e65782630496095c85a4caf995a42ac12790f0995b096c120913a9933194411a4c958bea1722629c2431e55311e37086e31ebd310e3718714987b00e429c93a0987330f47a68c391e2530f661e92fb214d30f612d8241226930ee7a682591e2530e612d82431e5130a63708714984b30947c38f1904863cb2612cc2521fa093c8564c258482096c89e4c1f983e11842298f42983f3d2422d918e98370afc5724bfd99820afc6174bfb98060b0c5e447ef80861fba5dfcbfd0af616345fd4b93a3fe3dbc22e9212967b2cf42c6858f15b52cf6a9c8ad696333a849154b13896e4cba582c50f0a4e3ec2579cfcf088a3f42573c6fd2c152b8e0198efe80cf19ec033941901112b863149340952745bc8b884451e7d21ae435919d08824652435c44d08b2462a431cf4d08b6465221fc86310d6465421f919c90c7463c8cd8443235107b643181ed2ba127463d8864f2ae6576a4cfd0a919ce2ccc2c38b4a92b31f3c1fc4901997215fc58f48d98ad60432438c7cf0d9121ae22484552315028667390a9163d025604a80a090c707b40f581e515850eae087854e82d70a040b583cf0755218614083d105290a4e040829290b31d340b185bf0b391ddea9e877690af233c95993fe903b3de406990049023348471143e387c61ca41ab82d91236218c43885d39c46166e0db83968b1730f41669570880b174c3c443c590de035c40d8cd681bb03743d18e11080a0f14b0392c8880b5724aff83c5ab921e8c06e8e11078904261e7829a81bb037408484050ae30f5c14d440590220374084859b2b9e1a9c35295c903f6162c9648959080a15c430d881d163e160c7188b18903b0b049c6457181ba15c414d4811ab9257fc2c5d5c9078b164c1e245718b36037433282972bc201e4942440582120f4495c43c58b1e30ea0c9cfff01a63dba09cc13b078904262cd86a901ba57243d587a3021215c40c98b4b160228545618b29169a2c145768cb703c60f0c2f683e702720f24200840303820ea4202834f0b15101626380d7035a303c803413996022d3456183c30f561e8c34d87b1162205843a7881116160df420281390382070c487834926e64a2c2d985ad158120463a787bf0e520b64480886b1c7d162e1f385ed16020f0c3df87ab0f461a6c200840306fa07040e18b0b0e52162c59e8811262a0ea458881610e9e0b6469548118f6215a22c5cb0b16021eac34d858b07524244588458b96161eac34d82d7262a519473c886102c6229c5a195370951064e2cd81090ae2204440e80dd0d5232dc2c981e90d522ee466d858b099a064a2c5cc87022a1eac3d187b1069e0d542008405192a0f240e081c319560d2416b928b2afa16cc2df85ad19f5064e3548cdb0bda1e8c64383c3022a07a43d8858b06fa100420283c9038632ac1a481610e9e562416b928b072e04f4abe886f19e616fc453819319f5162e3548cdb0bda321c08a8c95027656242c58caa903b1aa46828bbb191233741b785ed103a322408a836f0f561e8c3d88c970276562465683c9080607040e183a9262a15fc2b48cf4903b33742f68bbb0f46322408a87b106fa379420084050792070c65683492b124a2c09e957b19e920462b895c90b262aaa2b8c1090b1e12ec2c687c30b361aa406e95c9190e2a4c5638571162a162e1e4829a897716345a94325a51617f2084c59b0d52572419281092c0a) (ReplayFast.packedGroup 6 0x543a025c201009509f6317897d1851088637084f2837706ec2fd85f9044209f20ddc211036220ac2ff883f04f906c66af821082cb0d5c16c87290e9e1efc38385d310aa240c4878d8b06421d243ba87730a4a187c0d8886d1c7e0e5c0b2865f00660844419880d0b26047a0d8c7070e9e1efc16c83570ba6243c3b9872912061d2432c83350362243442f8e791c4606ec1f1869b0d76163458f8b490bcb1f5c36941b186ae0b640d845d390b621a42e9451f9c3603249a344ff87de1acc3dd44839dc63bbc1848ede88df192c21a41758de214ec38d417182ea05c2208d3fd28fe131c27f8421007603ac208866b28fe13fc210800f087218449bb8ded08de131c54784830da113fe2f384110bda51fc4ec89d70bd633442f48cd508de150427b841f08fe120439b81cb02b513f61ea940e8863392471e852f1b111056a2b8774882351fc263841108621054237945f0f02174439144838fa61c6a218c5e70bd210c424195231685120e21884110bd2179c27e84ff19fa1f543e98cbf090633e227fc4310bca242444085e9036a179c28f84ff197d147e20885e90bce1f5c67c84d90d5913f621885e5082217a40da85e70a3e13f467c46ad99de2a8a28fc7d30fae33f428f8cbe8bcb11bc38087990f26117c3a4451f9212220427fd4e1190113f62f485e70bd633b4218846f098e1ae426c865b154602fc7688cdf0c66199a241c46f0e021e640da87930d7a1b0c6d044318bd2179c67d4415aaae11bc37884110f461e7c2638479097a55bc41d441188de131c27e84110de21bb420a95571aa615a220ac46f08221bc427e85e5098e31fc25b955a8827045463d4411a8fe131c27e843108221ab4a2885e50bce54e42414411882a104c20895368907359c27f851f0eb6186c241883b03b2533c3dd44318d5a13f4a28846f0bd217942f384c713de33844f685370a82556c218953128fe359c30d89e10f521ed4968913c93c315a40e981d510761a0c3dd46adaaae13f4a28846f0bce131c23c945b2896105437884f708622784356945d0ebe51f424d46ad88de1ab44f5947d13cd03e6a6b803301f24c3a377c6ef0de2383aab8c1770ec60ea26d0c3f91b421d22a67c7a90abe55baa28c50b133d21762e3945110b951f631b8421002a186a67ac6330e35337e3588431098531fe94b86f10dda07542b449e78c6654c227fc6110c2610c428f417182e20082237c46f0cd511fe3ad84ff0c3611fc2d4466b888e118469145b18b122ca227fc4ff18fd11be2f385ed08de17ac66889e70b6219ac63fc7332ae5279e22f864b28f919ae2f385ed08de27644eb85eb19a2555ca3f875b0c3616c466d866b0fb711fcad1466b8bce17b42c38ccc8b6310e4007955728fe13dc21093fc8a3f359c25e84c30906074c997861a88df147caab84fd09fe13dc20a947f098e11bc2d8842108f200546b384bc8b63111c2298e5488df555c23c84fd0862147caab84ff09ee105422f947f27fa108400a80230c3619cc23085ed0bd234a469b8d151a7a19ac23744fda7fa111c2308d232aae11e422f947f098e16c421d800f009e108427e883a8b63192c69b451faaae11e42f585e7299e555ca3f87db098e33d428f85b1039a20ec27e8cdf0e1a31fa28fc4c72aae516c2f585e7299e27944f3845f28fe1f6c3d5875b097a192c28f85d119bd354e0e581d31aa616c2a67d557098e556cab887b10f5612dca678568aae3131caab957b03a655c2abdc4c72ab6555c2b487a92ade55c623c883aaadf073425c85b0aab7159c2b281d30f62130aaabc5e90bce54f667d8593168554ee2f485e71d7954c622f84531cd53af65a1858919c1147e2858ebd0a36147ca984cf5898e516c2f585e70bae33d2a25c4bd097e1eaca25545b8b5216ac3d5945a97032e0497953eb82ee4faaa9cc5d113c113f62f585e713ca17b466885e919da279c3d58d6709fa568aa9bd55b09791d6e3ad875f0c3554d6354883aaa6718bc28b876f063630a2a98ce6b29ce368aa97c5e90bd6179c67655298bda17ac2f3847919a1548e1b78c80aa2f005400f812e8bdf00442f7550b8c921ccc30d54ed8fa61b5aa72c03d0a7a1082a62d3c7030a226c45e85caa95700ec210547fa8fe4ff2a53c89f106a52662be8e14a8ff18d422f947d88c234da9bed3ed26fa5092a39c4b92b6551a61e3870d25e551960d09616a78f17b42f493c6a70714e49c142a38a720a8aa12c5e90bce4fe2a0cc5e90bd61b842764da58bd217ac37085172832369427654198bd2179c3b585170b914ff622984611a3d4d462f485eb0a361b849a8890aa7f31dac2e45351a6a213b29f6c5ed0bd219e423753c780d211c29e2c1850b954eb62f485eb01f613ba9c6c47126fb223c45c47db88c2350213fc83f00da09fc0b287daa6f71f5420053758cf211d2171c63105c54c960f99324a68f01549ba5293a52608e297dd2fb063e0c2482b5101a68e4404ab753758cae10e29a3cf231e36110c78e533780ba016c504532f8e6e15aa6e8d2bd089e374297dd0250616435a97ac60f0c1219b296cd41105e13d162208f44a5ab18bca7652c99eb211047ab52b982c251f49ff5059a0b24b32060c017018208dc96647058e0a54ea37cc6f90dea1eea426d3770c9656cc02a92cc85a3213416852b38c9a08da94bc6ef0dda1eea942c2672715)) (q (ReplayFast.packedGroup 6 0x2c543a793ff02c24ae44378869103621d443b890f19a655848978775005a14ac4ec859d168a063626492af165903b65a980a916460f045a5816b017a4b1413a80ed05022c52076d3ff02c2215c43784c7103603b40408e6c815302a450c818d16a62d2c0b580bd258a09d464381f927be2c541dc81b7158e171446793ff02c2131c43780ed1036020466b41b787aa1bb20c6c0a9143202f466488c510d205ac0548a19017a4b1413a8b5327fe500458a40a996a62d2c3e181f128022c543a780a9118a231c434933511f206dc56385c50776058471f818d0eea0c2c64341b7a8022c543a7816b09fa0f541ff8b4f069e321c16583b915b623c458782d9036d02a65a5816b05ee2b1c27e8b4f190e0b2c0548adb11e22c3a17bcb530b8a233c9a784c7120e2d3a054cb531696500458a833102d625dc4b983b905b20bdc56384fd03ee0ffc5a78e77269e1704a4b8b3702da02a2198c3af07aa321c56382d905ef17144678161078a38fa0dbc8c9118a217c4348397072a06dc13a8331042e0aca16bd41105ed0a4ea04861a82d705ac5a541af801a1cc20b5c6ab169e1ad459687ab0d361f3426782d70baa2d4c149816b0b661714a4b8ac702da4f5ca658469143202cc25488a91142201c47594290d9202043b881af094e07dc59142938baa2d4c16b86ab169e1ad459684cf0f460ebc2538b230792384458a872d158d05ae3558b4f0d6a2cb426787cd0f461cac2fb88cb11a2200c440816b05262c8a0b5c5d516a60b5c3558b4f0f564f0471b83b5158e05ac58a42938baa2d4c16b86ab169e1ad459684cf0f4638449a68ac714321de414994288e57079c0f98ac727362c8a2eac5d5158e523c2ea8ac705ae0ebc1ec84a7164517560f382d70d562d3c35a8b2d099e1f3462985f711a222042ea8b2327820ef464345d58d562d3c35a8b2d099e079c3e68c530bee231c99a897712e6500458a932329aa2cdc9ad8c8685af17545a98c5305ad17563558b4f0d6a2cb426785d5158e1cac50c82cd164650043cc472b8baa2b1c3558b4f0d6a2cb4267872b15b62e043cccb150e5b4d9c643472b8d562d3c35a8b2d099e175456387791d2e233c4688881118e23e499a88c503ce1f342f6869b053a25d41128b0f0e562c54a0089eb16451cae43485c50e9e05849ff83bb29be536c8978e6d0e561cb4646477984ea0a0442b8b148bab1aac5a786b5165a133c3e687ab0f4638440b58b23162a367416485d5076a1d3c2fb8adb264a231446388d1069e21a447c888126d6321c4f582ff288a09d41ca42d796960b5c3bc8ac685af1ad459686ab169e133c3e681e70bee2314468886911020b5c50c82cd05962c8c56d940111e20f5c58a8b0f190e0b641db879885af1aac5a787b11ade2c8c64382c9077a56d49538adb069e0894a22834704ea0a0416b8b1502c20e4a2eac6ab169e0b3450c80bd05922b6c5a587ab19be3a5c11385d518a62d4a2eac5b312ee25cc3b385c50b82525c5638b3728c605b405681f502d1129e5a586b5165a1aac5a784cf0f561a6c3e885e71b3a0f849dd93b310e221fc43b85b3114e31fc5a994970b8a1da42e08ac711ae2cdc9eb85d508d22d042ac84a699bf09d45a586b5165a1aac5a784cf059a28641408c7f162a2d4c42b8cc99d322b1a63fcb4b18a71eac3d185b312ee25cc68b878d29aa0f6c59b85c3158d0fd65a58217044a0fd4587487b8b662d2c4bb89730d561f4c80386d30f1a1e24331866507b6267c56387170b72186ca4d8b448b0b321c2c28a1928ce2cb426886ab05660a1413a82b7018a01e40ed81c5039a0ec41f8897712e60d3c1c1932510f61e545a9487b92ee25cc42b85c1158e2cdc05681688f2b1aac1f787d3200e1b4c3dd86630cca1cd430d4585a7224ed405e8b4b042e089413a8b0f07ea2c8c0fc919501cd0fd616c83b11b3a1f442c291ad07ea1e5443d885f06652e06a008b2305920b1c5a793ab143127be62a932489fb07dc27e49eb87e2321c62a94e093cf052439d92e5069a2786112838693b31b8407d939892fb4b1c099490d8c5e4c2a484c5250a464142481c7e31a26091c6d9459f8bee50c42cf485b8d52215626e86d888031f5c20047bf8eb24d623ccc161269e4edc462808110d20a6413a83928ee70f5c9bd474986164342394c0a7052d1c6e3eb8ea88ddb028c14d416587720592368c23f04823cfa360cc53225518fe315863e85430a846a346bb8c2618343334691a5f6476c183908c8cd71b0c977463f805e2e022fcc60f0c1219a22e9c6130c1a19a21efc60f0c12199a15cc209057109ee7138e1b1c6101b65ee86d280d737fc3f18d1d048e010c35d84f11c3e355c737866b1bd219ec2e98d0907d60f7c1f783e91b76049414a862b258200a40d085f9042206c41ee806d00d620ac321863f0ece20fc41b869104f60874360838f06560b6448d8b691822079441146bb8cd65122356c0d3011119ae6ff866b1aae1ab40698d1c8d5b1ab46ff87e3047a36ea359c62b122655b2356c66b1aae0fbc1f5953f1cb239bc6dd956d005e1a5e75288328cd737fc3f18dbb047a0a4471d808109e2387c1808e6f0c56083c41792e707de0faca9f8e590cf2342c34b86c30ee2397424b8e648bf70074008812c8bf337a43f185d3047a06ea2e9c7e3053e37a219accc91f7a061c7f24321a82e) (ReplayFast.packedGroup 6 0xb2c6cc47d587764e3a076c7d501d9207e40f85270a1e486a4fdc4251c7125de14d829707920a3a365c7cf05861b2a4b7c96f0b1e164c4fd496f92de16344bb4d6b8c624f9227ac5eb0bd213d26a9c6311ad52e5e6a98b969c3f00bc33c86b3059a20e2707c0290c56244c1084d898a8a12821cac3cb1b110e4e1ca83929bff448c86e82ff21dd37a68b291b50612432a47fd3d3283a23fa6ddc11d0e1a55026d0c78d0f561b4a6cec6a90979362ea1493f305491e4606487909b134a7c9cd4d5f83ae4a2c08581369aaf1f5c1c34d53878206325cbc18d172e544a5fbc4dd268d16062c08c050b0e2fd22c0c58d0b022fda693d217223a0c3491d4d1da2164824189908c9a13342418d83929a1334248188305203d3426181831d21c533b65ec8cdf8b1e2b3266bd4671bda0ada669c5932905332626f934698f7163463d4cc79a7e3702654d53f0941327e5e482c117d506a61e781a8971f2e3c6014c8d83ce16e486d4c7f967a30c415d8c5398a61634a354c53a9de2bb2618d4b1287930ae2c78bfa87471a141d1828e8b3b4bec2ce4b95972a2f524cac999132a0b0c4cb4b9597b60b0c5e144818ba212025c7ca43058a2f225c0c99712720b044ca4b4180e6557a59bcbd5146e0b045e14b2d95960b14502472b8e56100a542c73b2b1d25e65428c7312f229aa542ca8514c60b2c5ea4a8585920b3451b4a7f975a2b1408e8b0294b31824aa94a2f945e0b045ba4a538de2141a1ffc3d507fd27be1e4840e93d711ec41d49d982ca32a24bcc2c717b525d689a897505960b245434975955e0b1c66349118786327a483d29521c123c627d854e90f72f341628a4690bf1cec1c246e98faa1ba240fd2010a2248223ccd08d0a46421a3cad2e70d291de6844852b24bd1d4e3a982bd057629fa3a9cc2b058e294a398c5450fc91cb606b95448ddb40b418190de8987185426146d992221bb436c472b838a0ada376c2bd05762a1236cca59058e30c22f7c7d30db1025e04b85ee829b1aac06e4123853601d414a40f5829a03d40914671a5164b922f9c0bd056d175639d94d28b4345ac18390508b3b1a4488545858b422b9a270cd271051130e1428b08894f12b49a343f58c22182c33343c5846e4b0c02692c4877312b421c43b58c6e1c8a1cac30906360c7c82a439387260c1c18c91ce872741fc18090648667089415b43318276207c73c432582c20eec0c742f78d5210cc2614293864a4b92114d3630e3906b62a0956283570a7c717418daa022e5c5d28b8e82d71e1c25040ed87ae100a074c87f114e134c34e80b327ee02cc269887f100a037c040849e815303b45a780a902d603a40c681ab14320b341658b2315b64d54a0088f10ee60f5c5638b15161e321c1788403076e0b648e681c50d7e0adc13391ca835703a40768b4f015205ac05e82b70356508459182c915b608949ef8b0f162a0a6c643838318aa0bc40518b9505b246f20d5c0a91ade05ac05e82b7015203b45a782f715b6089458783af258a09d459187cf27be0f6c58a8c8718aa2b1c16c959b02c252441c9418d81da2d3c054816b031903a60768b4f015205ac074818d8faa2c8c16682c914322b6c05e93df056e063496240e981521d4c0768b4f02d60fbc0748a19059a2c8c1eb840303561e2a074c16b017a0adc10b83ef01521d4c1468b410c161844076866705261e2c0d685f301d22cb42128978835b02a40768b4f05ee2b6c3a9816b017a0adc962827507de1eec11481ad164508a61d7816b017a4b1413a82b701524d5475483cd158e321c58a816104510bde16483d716450a4e0939296851b17c4a0a4229869e085c393833f161e0b641c994bb0665072624b829a81db02a407683d704520724a0740ed81da2b6c054940516460b1c2708a188453321c0768adb17022c5405487d302d60fbc9aa83d70ee62d2c563940f070a0edc0e282b7258a0cfc13a87bb0eae2d1414d80810ce1076e308860b0cd906ae0e4929681db2d2c05487d3273a05ac07682b7258a24641338275162a1dcc64383f5164503b605481c501da2c8c1eb940e81db02a43e981db039a25dc4b9900707e203b411483af03561e342f08ac684535014263887b264906ae1d79403270903b607682850f2a3152076c34f288a3152054c16b16a62d2c0548b2301da28641638adb03562b1c2e283c10452032459684d10ef24f9c992422982d64b1426b8778835702a459180ed14320b1c56d816b0356071411441ab81522c8c0768a19058e2b6c1668b4f1b3a2d4c5a587c3051a074c0648b2d09a202b40d585f711a22204149822513d506ae0e6897712e616cc2e081ab24262cda149cc87077e05ac4bb8973056609d41428281162a1d3c2c291ad161e0d2ca2387350e720a4a146c16b04530adc9628919031b09d40c640ed81522c8c0b580bd056e4b1413a80ed169e0b2456d81ada7be063658a83f5190d03b60768ac7017a07d4052951881db06345a784e101d906365a980a916460f045a585c502d602f496282750f864f7c3bc8b150d864aaa076c0ed03862d4c0548b2307822d2c0b580bd258a09d415b897712e60bdc11480eb01020cc40c68b450ce22c540d6828d0c360434742899e86632c8c1e0816b017a0adc11285c513dd0bde5a980a916460f045a585c502d602f496282751b3a1f0c56d93df0ef2))) (q (q (ReplayFast.packedGroup 6 0x3fa406f42db92623f944fe813f934e3fa416d40b383d202bc105820701660b04495813f139a3f944fc896d13fa269c0b2857f136217544f2492b8416081c4c28fe5132625fc4c8895502ca15fc4c085d5131104fe059813f1fca1a849b3858f12f51a860fe89ab12561a8209fc0b3015e0b0409f49a59fca24ec9b389528f8b3bbc1d780af0416081c4e689d713621f142ea90b5131f279443f88a713f50c961ea8eee816702cc4a5416d9dde0c944c7816d07aa0f920b6ceef02da0f544e7416d93ea276c1ed8a011dde0ebc05793bb276621fc2d985c10b6e229c4f189f1282605b423485ab09ee32ba1edc3db1ddd0c96057894f13ea276c77783af134a0c945008fe5139e4eec43f8805114e22dc2278e38864b3bbc1d785c52766273c1e48324934b3bbc1f283d707922804192c9a926ce270216dc16103c617b405780b11dde0ebc1f381fd01be20943ff8801267221a44509335054a467471f9413064a062c13b804705b616fc08d87e18fc22264a93487990f22e0415d894090f302bc14e82bd17011b7e05786a30bda25fc0f189ab1dde0ebc1f383dd13420e240bb82c10f8a38dc4d2887f10ee21e43a685bf1a8621d4453933911ae23e43ba862727a238e415286410dbe080a6f3c0531bcd049e10b937f0c9a049a86ad0ff0616435286dc0c70041167e0b181e70b3d1a5e06980290d2e3a22832c5651c4e1ccc17950558c26183433648b19162239281bc61b123a199a819c03d020a14f4099501b8c9e45c24b7c96f28d9130e4b784c288ff25bc23f475b92de1d6a803c96f2a1501b64b7806c82e325bc0b84fbb92de484a598c96f16613b4e4b793ee812b25bc04a4eb592de509a6b3c96f1acd3ac64b794d49d0325bc7404eab92de531a73ec96f1cf905a64b781689d4f25bc98f4ea392de4dba745c96f27d12f764b78bdc961325bc5844e7b92de4cca73cc96f2569397e4b792b6804325bc010461b92de186a721c6c31a7d209e4138c869c533eec7ef4e118ed61a52704c2ad052d37be30189208e931d2485e4ddf840e09226e3ceef074e0f6c4c146e38dc639e268cc20b040e0c7c7694d098416081c8199018972f0f3c09644e9859a13a2365c69f0d9526561f88b9687c30f844ca46d1875e342230bc23d0da110163ab840485c700dc17142598c2e0962481cd1912050bde06382f6921b00bc4864d978fae4c3265bc7d1196d358e2088d969a5b10447044ce78822397a656c4111a592e962088eaa93db104475349e98822377a4d9c4111c5126be2088dee933710446e3498b8822358a4b4c4111d61256e2088e8a92af1044751488388223ad23e5c4111cf51f1e4b7829d015e4e4a397c27119cd1a761db93608d3716fcaa5467d8c564b02101c2030cf9185e12b8cac89570ec45d244a98d82429c85f824b1e2510ae314868e87cb02bc1f282c1058a273a1f2d5f7015d0f8e00f801502590f8605782bb057e273a1e9c7cb13f10cc64db816113090cb6196833113150e5e2df948087231d2c3a6874f25b50e3e9dd90b51295088e1cb822307310e362088e42871700c4a8743318b6e2632196c5c50b7e27b2195c5d3049109e64538e38844709e411142b984823d02057c957040e082474b80ae83df082c10385d50c32183430b861312d107a605695ce815f255c15c80af200e138a057c95703d202bcab4899b06621344803894e815f07a44ab80af2ad202ce49a859112a102be4ab81e9015e02cc09fc58f12c502cea6e8209040e0ac40e287a3080602cc074d4eb12b502ce3d186190416007c30680151c220f5c096871d1bad02be0f481f1019a179c4ab82b9040e082419680b3059a04fc72393bb01d2537415887b10d3602bca4281ef135d04fe4ab81e9065a02cc166820b0412458c1c5914a816708241989007065602cc0f882070412537415887b10d361eac0e681d3290a26cc09f835b12e104fe3e883e111064c9443f85b3114e12ac254842308d215ac2d789e913e21cbc09f842a865b255c0f4832d0416081c10494dd259e0ac43d595a513810cc615c820704124b3c4ed432d83e20ae410582cd065a4ecc9dd80e9137205dc4ea85b90b6e261c1e989de81d316cc16680e8865b0824195c3af052907a64ab82b913ae401c4fa869d0bda082c10382092ad25374158894b13361ec43d187ab015e07340e29485075a26c44df83e503de273420183af12da27e44d381e90f8e0f8c16c914f07220cc20f7c3e50416081c10482cd0f9e07bc8b1914b22620e341c7832b065a4b7a803c20704124b3a4cdc9570572401c4cd894aa00f255c15c84db09a6275a723ce472766266e26789428573032435a82b8874f082c10483d1074d255e4cd858f12ad3fa604095ce9fcb0f5c777c20905293a962e9824c8ec744fc87f82411f1505de0bb87629cef24248254e6f9cee39bc229940a988f311c7b286eb1f6139e618492d49cef39bc7c684471f2139be227846108b649022dec5bd0b8e170c67e4335866a3fa251ac3bb18ed1d8e10582090ec60eb20f2c1e503c6250236cc6d914692c9e3e78b269cdb39b47bd8451245539b622284431f0d39968fe920508a23da272ecf6b08863dd2432c44508ba482a360c6d10d8120b6432882c9cb31d641e893869c7707d40518cbc9c47406c81b830920710dae1b58377190d0cce05e83329b33) (ReplayFast.packedGroup 6 0x26b4160838301bd063e7e6900506123fba0c5c31f20a505de3ab93208237058c1cb401b840e006c08d832b1271046e08d801b12a205dc02583830416081c2ea89470afe24d2025ceef06fa24f402583d712a5012e042820b003e00540b28707127e43441ca804a82ef046c00d89511dde0f941be893d07ae0f240b6c95302ca24fa08dc01b0c1a184c13582071d4a24e200dc01b023625ca06fc0df06d20dbc4b1401b803607bc4ae85911361046e0b6808500b2046a0b6c0af058a27fc4b8859113e9006e77780af02da006c16289ff07ae0f2450081651381006e00d835706aa25ca00dc327010a037c00d838482db0c9c04283e5254e0e0c06f415f9f923f841848fec827f0e0495480de8237082c02340df841602de8be90bf06124572042c00d010a1864306871d1dde1e0c9694085810a006c08d80df133202dc49c40df8036037a08dcfe50c32183438e40b7816e265a042c4c7001a021408d894f09ae27d208dc4d909aa252a06fc5d31bbd021635486190c1a53b438e40479e2651ec79e400d808e003426b800d2be2011a024c5d50879011e00689430992252a006ceef075e02bc024800d01be0b1408d80470109046e0f880b1058a1f3434f88a91142201c475943f01c1021606f8049010a04fc692800d015e0b143e6869f023623cca0f413f827e3bba08dc0af1dde046c09fc9df07ae271a08dc1f101620b14402811b01c1037e0428eef12a6037c1eb8940822713dc2b340df810a254c4a1800d015e012434f8eef075e0b0c72393bb03e621c443f887710fa229c99c88ef28260a94365861f07b624dc2dc80b3aa4e223c95f4085809200343e685e7015e1a7c77783af07ce02144a180b30586391c9dd81f310e217042db876910fe21dc4a2894911ae229c3938e3908461564a508946816725041928937016624ec9b3893e810b0034024808503e21f3405780df01620b1434f86c911e6201407088a718721714089811b889e349206fc0df015e17147f48d3881bf02bc162869f01621f34089811b279602bc16280b10d3e07c408d8849054e4d5c345868d0f9a179c103865902be22a440380e101be093c021813f04da24a20afc44d1a4904fe4378eef075e02bc1f381fd004a093c270950f0e9e1fdc46d827f0445046e34581f1119a201445394c101c2037c01293b100d22afa089ceef130e0f544e34085815e0124162800d1dde0ebc023d3bb10fe21f440288ef116e1194365400d815e012477783af129602c40068047139900360068eef07aa263200dc60d040e184c333826c801b252c777808507ae02bc02482c5001a05ec105801b040e184c05b89b7138e26841f1811320760b644d685d5087a27242129042822704544b140b7815e02c477783af008d0216024800d13ae27f405782c5137e24c409f4083a0a240ec184901c809704b42d040479fd24efa006c0491dde0ebc006804707920e9c4e984e913bd011e77783d112a50036006893b001a1d9c0bd8eef07921b7c4d1400d80921f040bb8389015e1a7c35c8eef075e0f9c1e483e503ca00344a18949128217b405b81630e9a16fc6a183f711fe1a3443f887710ea229c99c88d7265638e41528641009500360bb8eef075e00342df89cb09d22752006c0af01621f040bb83890d3e3bbc1d7800d125a271c4e583910bda058c47f846d008e3494041948112c5020e3e080af0d3e3bbc1d783e71026206c99c88b311ae245c9ab932b0c8244bc025c6e50405011e0b180af01623bbc1d783e703fa228c45488a5266a22d447c884b10461e740af818f26564dcc15380470c860cbc04286e50aba06ba006c0af01621f0434f8eef075e07f487893bf216a1a2c041808510fe21dc40d8805114e4ce40af88b726ae0a9c021936d108600342048d25125d012677780af02da07a40248113009626fc4c683c9074e078c4e689fd134e0b041f987c480973bbc08d818b00960f244e1859112bd012e0f885e7015e02c477783af07ce24b44e389b70d4605dc1d389cb13a61b7c0b185b9119e1f0c1c8804b1ce5062e77783af015e0b043e893b3277620542d985c50b72170c43f8081114e062c4dc89c5137a26eca0987d30eae101423484a10a7616a20c5c177074e27ca08dceef075e02bc4c18dc702ee0f244c98985065a0b049d9404bac124c64462859f191a19e446b870b0095044e02481e9126e252c059893e80971c0c68c846d0236044c320804a816705dc4a485b902c63bbc1d783c9074e25044a9893b0fa24c9498c8317191901260f48eef075e02bc1f380b3009224dc4a1894b03ce05844d285ed016e25049dd93b310fe16cc2e285b90b86229c0df895312922514a098e390ab61d5c23493d5128d012605981e91dde0ebc05783e703fa02c416d85e703e20cc47f295cf0102037c3ff880110064ce4450933511960e3c0b086a1119e33ac3f4818b13be24cc08d8113282638e4152804904ee1f821c7c3f112550cc616d81f10bce02bc05880b3071207a477783af07ce07f41c78331130a24b44e389a12b9e020406f88251b161ffc40082772672228499a919d2826062c67580470236044c3f0438f815e3bbc1d787d11fd2205216dc0b303d23bbc1d789d7131a0b6c4e689a712aa0f4c1c74955840e082c05781e307e626c42ea898e87e702bc0588eef075e0d441f9887f100a)) (q (ReplayFast.packedGroup 6 0x10842a1849e946745fc22d8f4094574d1c21a8dfd298528a60868a11abbe4d1c2ea4a01959a2b4c1b48ada93ff46147a0845d22fd27f6860918504b63d024fdd03f063e46224fcd32f047127d60b28b0a93e700d480e493998f6321a43cc93910f20c5484d49f188b6113c6e249e58b3a116c95e49e38e6a0d224efc1d30d320ada4edd2bd08b611842ce84951bad26a64d48c8493b31cd41a649d5834e3c5a0fbc1f71c89274e2af83e2939f1a2430d49cd938209a24e5c4fb0acd272612982472165271e5768c4118951d86aac8ab7023a2b7a3aec62d0c622b8489446138c661df430943ad875a1d743b049c58c6616a438e49c392a2427a4e0c64d0b3d26fe2d485f10a9d05a605c81688e6f192c99743f787d60f8c1fb8736937b1a2480349bb93763e642298fac9377116c230925293733da44dbc4531edd26b63d489ac936b481c7bb8445241926c62ba8b1a935b1a2439a49aba8de51da4d4cb49022a2eda4d3c7d30da5252600b8948934b16ac3b249a3822a2e8a4d0d2e52885266623e883a932f071c0ec80e693272eb453f8b348ce319c496e499186fa09ca4c7cd0113b2324a4c6c1270b3d2626aa682f292ab1dfc4aa498781ca038c0ee49858f520e7c1a44983809a08da185d0f521a60c2c8104981863e48824bfc127046d25f619f83e2810b4c5404247378eba186a146c28d0e6e186a4bdcb0106c631624b9cc5d06c62c1a4b6d1d9060e422a4b1ca9b14ce2a64538816514f11d863b0861a899f2a2c2678a9492bf1d6cacb495d885a175c25149558f0a0f8a4a9c5db09412546294852b0a4a4972350c6a10871253e4a790891e161114847494f929e11742218f00929f3bfc22890808e6b1ce439a861a85b734d416d494b883e00824a4c01d0295251e0698e28928b010c102494396621e324a0cee51ff611147fe456380a6158a49fc079019524f672f8dfc927724ec7c3893d1f0124ee49d9233089648da49dc93b127b11242318f7c926b39b449a9224927711449184905920a3c9249cc879205124dea3384e2926b48cc22e8f7c926747ec18f90669263040c3e147c58f8a48ea497d23f1f12125422e922c925b0cdca96492b9e32117487e4929862e43fa48ec1270471241622d910891ff040c01048f38ed61dc48c4474988a6431a20ac1630e9a10522d0c5a10e91236e46d88f31412047450148f3822e046451048db9422299c08a8a2890eb49e435f91a683af075c178814110e9235e73d878891ab0c4c18b90d091a71d6c34148cd8c2a0bc2465ca8d29ad22de18988b599a6321a38dc71b0cdd22a604d849f00fe0a5a452c7a10f621b5a451c17903b921f6586857b153d21e61898317223921d61a586490ccd21c63b8876f250121be15e82c71821215652b82bb15050e8614b83a10535168618f85a0908718bc0198bae904b10b494794c9265254fc33381cd2599208eab692ff1c21206e315862f2149205601793b91005201e72f8566900700bc41c48018cf21aca3ffc67912091fa635286d68fc30b2415f8c348fb7299453447c5863e41e23e1c4e905e51a0e34184848f77446c88b877121f51e763ad85ae8c0b0af41638c2c88174a2c9e48d508443189c33c840b0b2e1b8446a8605113222bc110476986320c6c828417387c61e241f583dc82df05cc0b780208e9f28fc26684d717e51ab601286ac8ac7158ca1d4393872643548114727a00e559a38ad28f09391c2e27b87da8e070e6c94546f980a201340ee46e5821e1bf4373455d8aba06540ee46df8a8a540a36dce5f025637da364c07d03b9134e07284d28d4718ac107427784ee379a350c27720351a3613b90368d1709dc96c464584ee2d02321c27712f90b5e13b82d689ff09dc27f464184ee36d2309c2772279183613b905880e709dc03945f184ee1be22d4c277252d167e13b92928abb09dc716455b84ee376a2acc2771c4913a613b941089c309dca4a44d384ee3a9a268c277215d109613b891c87ef09dc98d43f384ee1b6a1f2c277258d0f8e13b87ba83bb09dc0ee43db869e378412e8c3a87b30aec15e8a8087a709dc0ca86da879709dc6f38438874f1b0c13f43978016000c04443958d7a4bb21c8c3c126490e3e97f92ee865b184419643318c8a234a197c16319190cb6305866886570f541c343258a861f9216dca15142615dc50c42d9801e5182153c88f11562ce200dc01b0b8a16dc5c1427f84a6383a13bc5f1021909ae2db8b5e841b18bc184820c84434dd40058220849f18bc1848c4284470c6c1078831105e23a497387150c06455a106d47127ea35aa101c0a709c507f65198a2b0b6e28b20f8c0a7262107be1068d6a835f06bc66641e9803632220f2cea312dd06fe817831f20c506be26884d319c904fe16082c7179103a670d8e2681bf176c2b74085a0ca050c2b3404b8c66303a00dcb850b7e3202006c00d01d2269a006c00d00361aa4025808520aa2152042c04b0036021410582070f421f5c06f8ea1027d037e057829d10f1012e0f780df2b320e0c0df81af009605b62c6896c80970164acc8085015e082c00f8209002a012c0b6812d126e0454711829f1a1105b677783cb07b205b20d7c0850416007c00a81ae837f0054042820b003e25cc0df895081bf0214105801f002a24f406f895d037f01640d7d2bd064a04b206fc0af136a) (q (ReplayFast.packedGroup 6 0x1a143b24e37ab1619ba21ad347086938b622d916e9bcf12544314dbb9bce470a6c4c4651f1933ae2a38d8897af2f5c643857717b12afe94c8ceb1b76462230bd2b3048912a63398d0a848b12a455f86170489064e63a819322e938a629c84a09c4b156430d4dfd8e6a0d2a21ace31086a37f4329834a878b19341e24d518a9e154c2e88d5092ff4b149cb81d3009a56cc4bf4e23947e12721a3c735068d38460ac81551ded37de31a938897c34f2457346698c6619a256dd3650ad525660f58958959f0c6c8fa435797c22b6c1ab8ace97c30dbc5f04de7a42e0c2487649319e2e3de4184831f1ea624c477d4de18b7e2a8a6efc65528852c3e1ed8b3c8cab4b7495885650ace19549b2495188b611047b5427b88ca3dda119c27b0462386c1198147265d0d4e0868b3d116a25441b5835306da2c3caef92e525ba38c49a38703272d376e7b9876b1eed371e17f90bc99db4cdc6764933926643926ddc315218133ae94c916c92a3043459e88b504f617061b5836d19d516d62de85c10b691e664a887989b6b479418391189b173f141838ff28c8f0c6c32347c58f8a43ea6a1cff10612403a69cd2610612476269ad0171fea3f72692d2550612474a68dd25d06124752368c6d106360c048ed46d1a2160c1486b43938da20e4a68ccc4321f925764ae849c9a133bbc0d095169a031d6c2d64cb98d7a46ca5e8c6bd209d26b63d889ac86c7181c9cf4361990e0d846438bd106c62b3260cc2f52b2a19025cacc1920392e4665c8b9515de0aec5904107820e2e4260dc3ed06b237ea5cac2c9183528065008ad695a32c1c55c885715ed28065688ab486ef28045ca436186ee0d8267bd5df07092b465668ad126ce2b725e1c29717860a6a53cd0410a2a4122085d5e70de6042c0838a7905e1235646a90bf207a0c7c8be4ceb86a62c3a5f0c36b06aa2f82451c3e907f60f244514a0194020b2415f8c10965b0c248f24ad9965a2b62646c29705360f44a9f4b2b879254fa265c4cb165613245a44c81991a00d40188fbc98e7183c4bb48d591aa407418a905098330c7486841a983ea06a2500cc73057630622d0c5a121990dce1b98a01190232be1ba95769903569c5f74bdb879e2d725e1c28107b927ee4fd90c096eb43148b0830923490eae08183aa92ff2364aef87a10f5225fa5aacb5517b628dc1628bc296ab2d5415e82cb18312d5653582bf14952bd65ef82f486c30d8457a45a1a09a0c7c8dc40838b42020a2d3cb7519020b245aa45a58b4e169263dc28518f516962d284a08e2b183c304871499371dc40c4918e96eb2dd45d046ff8f621eac37f8d6698a31a1c2504c4f8fb24c5a606cbf105862f3a5f3c62527850f8661683e0952f2a5c2938523232524264848e770a5646d243dcc0910f52ac655882bf05962972558cab1057a31425b2cb65180a303442b8be69813302415f82cb14b5302662782bd155d21ee43d8c0899273a8c15b4c8d9fce00b48204c89a90e3a025bacb5505762dd2640cb55057e2dba63dc22f0c35317e39a8bac98bb1ec41a64c4398860c6418090609887472c183907a98774134866830722cd30e688a91e1060e424a269c0e309a50e5630f8394927b3ca449e4b098c5636fa4b7d4dd12dd130e30484c28ebf30b473e46fb985a2c221cfc6fb073d1c2e3af870a985b55a40064127842e049a42ec1e110b92fe60b6819097e70f0c6dd460d87de18325f4c73b1fa10eee1dd92b8978f082c75a49c386320c6c83949518a42270a3ccc9510f31290682090c3060e457a4e7d58b001a273a4e1c52713851d4e3a98a408e2b185438a4bb5a332430c18f9040948329045f4487990f25362520ca4105822f1a5d7c49d090a268e2e884a2878307844d143bf975e2ed41df83c11709278e1a495811cf10d164f1820706892f9614b828f17bf0a5c1cd829a976b31c41e18b9e975f2eec66283bd19112eb6ac08ed2969b113c8fe416d99ee164c0b649f596022d2c58889f516992e8e1e8828e97270a2c14b4b91821607725c0c839282e4bba5afcab516ae0d9c5ad4b5d81720a3a2b9cb5d0ae631c41db8c9a8ae715cc1de8c6496bb2e7c2b98b9096832f7c6038bd9180a05945f24b3997762e340b28b90946b3d4422d9198922328d462f44ab8956244259ad52d04d92c8e72f8568939f2f744e7407d80fa0a3a4e4c9c91e9644cc12090ca96370e8c14b4b0b96620f8a146c28d07c5168608885a095c350bc1774abf8c2e42fc78b8247215524d63e9878c8573430415c912c8d8344044a783191269185e360861704a60944795439f873e0bc204ec6f904690246048809d004127264e48f33047a3c8254fd29922da235481f4a9b8b525412546c7ab0f1926f63d489bc8497113c918423f8fc62a34125823f1a252a363f18d1b048236da541d5c315052a2e10b8233024f1f8c0934a83ab0a2f722d5cdfd1c36530c21a40e981d217520b8c1710b552a065fc8b5c85430a840924949929207720b4c55b02d1170e2e185c116cd0f6e1ed94b486e70dac1b9836506da2c8a1b9c373190d272e0a189ca86e70ddc1b98af894ff430c8cc830922bd29e61f581dc94e3249c7a145b58b6a2ed2533cb9314ce118c22b920494cf3da422a8f7488934994224926908c63e8a224c44908963ed2532ca65221a113c78f4a6588c2111c78e4a3f807a) (ReplayFast.packedGroup 6 0x179c2f585ed19a1170e2e18b61180d292e15e8c3292934da41ee43d987b2295203ec28f00fa01e44a4486f90de2cda49fca3714c60aec52546e984aa098477844c3855624fa1e9c30d1d49073e0e783d284471db41114475a92624a20d4cc2d1925028e05181a884430f343744005985a130a000c029004a00ac7e78edd1fb63f5470885471fbe14f47eb86e10a16000c2438fd30a863f642cb84f3115e00040028fdd044217fc44d847491ff082c47f4971801a562c4b848258c6620920ebc6f303ad26f63d889bc8c271e0c30944158b7e1052110c5170441157601c855c87a707041e942238c4e088a2dacba90b6a2eea267c31523e506be59d81af099d26c64d88bb9178216dc5d949c39252166417c44db92521c9417c4187927206240c38fc0835f136c0d7412b8b72320a094c12b025200824d8c9b10b8a16e467f4939a0ce47dc0c28ff892674a7490444d18e7a134216fc2df127108b6a43822d0f622eb21bac375190d24a64999055138624a481149c386220c3c81849339266270c87a831d20411f163d087c4959f2b3c6938311062a43ea3a3c747199541661ed938904892b3e6938acf21d91d1e3a1874724fd4156189830d062a41fa829cf791ed2146c7b845a38a72168a1bac36f06ea2b7a205c40b0a99410e22f84611f0d2f865f0928a90770c7c78946fd8dfa043c41d42cd859a56824c6d27b0e8249da1cec39f073a2632063c4c11c36031a41dcf8d1ace20ea81bcef7209a1144821502f87064b740864d05844e3412816c2271d0140a69a384c116b13a5e184916695a3164456849379d2e24da692d075063e48ba535cd252205135626a8a6b09ae321226ac4d909aa29a280dc3eb05dd26660108f8d1331405e1e482f0a01f422418391d68e231c441074f45a68e09b2615c26d070d304e6158b9098170b0c6094bcf84da0e0c94d84df14512c0e37d952c947728ec22d8f4495632c0c50482c515bd28ee7a1844f231528e62218f5892cf2ac45e78c0b058a29222d5c5d50b55204651c8a3b02ca2922284c5491fe214222c5c58b12cd1bee9cb8810818b44ec06280c9086d0bb637d82ed0561402e9f18386902320449a386072549401e4f38382a00b3e6c1848f569fdb4d0c7a14fe5a1a244dc1208f5081b7036c06b8ee886c3066c1b04c419fca3fb455549c7938e54244e38c412be93ff6123823d1e3d3fc6af9855295c3092419b8ff080930b640e88048855f553c34582af15c13fd67cd80d3201d3fc686c80829fdb28c4559936714f93f967f2859114f53fa65558a7b14d1170e2e18a808f8f2ae42c88b8485631f1c1584d05855a3a024d8c9b11a092bde57b859118c92cd61be8b348a0314045284a7b955a29cc0b28a7a9fcb282c50c8a0d02ca286a624c2cb057a31222d1c5f10b45166e0d985190b353f4601580351de1391e0958e468333066492b4f37866e553a5acd44325ba54b21d8c3b116b1326619f8382818f12fc25e80c719312f260698fde80af2bb402b8bc890234e5c9a386fb10220ac24cad4a9218e46a412d8f488957067c2558459122311947c844ab833e494422d8faa8487090c18d8fb704824522121c31b04b6090c79b418d922206344ca84aa92232654488818c948b135c26a8a449f8b1bf42a442198432295a563cb530b8a2b1a7d1c5c515651ade35b83e29f1b030c86d4bf58aca15ba0cfc46108a6117c7cb4199833e06640ee49d386320c6c84646b7824e1ada2d1d3830b46274c5fa4f4ba20645041208f909e67149c2878ec29cf343dc8e48309245d36c673c834c97eb17c42824bd59f0a48a422e923c95032a045fa428d8f420a325ddcbbb0b762ec2146c7a90f620a32182cf27060a3c525e9d02d063a449a3e2c7a90f621ed414646478f8a191c88e831d20510dbe6088c3306de2b925abcbd316ae0ecc5ea4da18fa636825b0c5c716c12a466d88a910c353cae06991909dd71f44197427784ee07741e580c30041210642086948d9301e436446a38d2a4bfc3514e658206190272ece5d1dd611647744e5d88b6119480548659cca219472e4f298a5a1dac2154943ab1600344a14e779cee1b5a769cb3126093ad65ee86d68ecb47cc7b3845d23f10e961d287649d4f46248c3876b230510ae215890a9d4b0c6c9044ea191ba0e9a73bd2d11be9330e0188ac88b8339dc66185c1163d330e1b78367198539de6438c7106ea2c022e0c36916950d86094819504ee00821abc3570b820d82215d2e9085526c62df8cfa920300ac01b8f1691a71a1c03f88d3051909ae2e2826a86a709a41a9437b9202163c4d8435386a60dec73b4e7d8e2e1c6430d4e779cee48142328f689cef116422d8f7495972b2c50249138c56244c10a4e739ef20c7c77d4cf58b5233d25f7c63527152d3686b82ff221525fe4bf831505fe3c524bfcf6505f63c9a4a8d1bf21ce0c2490444b18512186a065c4b1019524c64a88b4d1ed10dee1bd835386e60d4c200437b83b62b4c10b938b0c9a1f8c3198635133e2cf408688b504661954355897f09f60a0417a92e525622b6c3d0893106f6094c75d4ad3848a2cf2565cad305822b2a1abc35706c12f365f782c1179939b6055803e9c8f04a47404adb9c4e2b6a71fc01d1d0138b6355896e9c2318d4a73482d8516201a1bdce2d1e7d084e1bd882d0425316e7088c5a8ecb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7be0ea806b047e07bc2938e1683df363c11f8e17010207542788df903aa01ac184890303dd083604081d509e201ac11f89031b1e145470b8df91c1a14b41064515847e145476681d5120601ac01c8ff10a16146c75b451583aa01ac4818d8f047e1f8c1718833111600e47f885150a1614b4a798ec283ab267c0ea87b50a7a0dd211fc0a720fe538c11f8c1b0a8e160260dc7e3042e0fbc1f483530db2306a83fc3ed07d20e0c83dc7e3042e09a275bd4f31d6d41ceaa1828e82cf059ca2650679b620d3404f8eaca0cb3214ac58a68901700d440543b58a820ed259dd2ef00d25442080c1011675418e0fa8386a0c33de41848f52a0ab07d41394b9782062e5ca3a501b81020a6a146c28d0ac93fde33182729ecb0f6c32682449c4b125414b4d858afa1d063a086608b7719bc9c5835288973d9480d844b22d50e3e315838f05c5112e8f890e3089644e46c291db047a354c2dd84890a4247aa2ddd0e3089644e46c291db05c620bc973882b111e08f46a991e31ca6389424b91eb0ee216ec8e7952705224542712d0e323c63fdc34b8f649b0b112c89c90e3047a125424384931fee47c48f191eb16c755b4315867900d239a44158ed7111e4be2225cf65089647bc6c291e323e2438c22591ef22d6140c41792e716c5112e8b5844b1fee38947b2444b9eca415422591df20c2099c70d851f1a420a4496250618896477c02a864d087641549728bce8897111422591db092a479a82ad1f1239e45ac871862b20aa476c24a849923ce3d948f586c30052094c3b89302a0ab116c7b24d8588ba118c6c24e259c4a47c280dc46123cd389606990e304a600a434b8e8923c620cc41787f50ff6213c044800700be05648e382671c4a0a7416986b91bee116c8ed4e259c36477c222844b1b0b476c24391e6972b125436a49fb9b0a017a3c0c7811f6e11647cd478188b6119492f476993f61da45ca43758ad20432149ce311c360a4a1b7c75527e10da61ba836f06d20d9c578477b8f021dec2d48e2499733c449c34501a96614024e9c9d31971221e443841a9cd300bca908e688cfb19f4584500daa1e505c6df47138fae4e72303c60b0c0e1c4a78ed315299251e2621d4671099306678e9330901f45dc81e8fe322de4574407917c86e30b241b883f881c7038c0e789869637403422d8eec8093415480d83e900723a1c0fc8ead12d6039c98980130022562c6b7829b052e25dc58d8a59070a0ff41e495e10c1e18542fc868107c63064024873b188541561f481f4a03700e479748f585861b2c47a93ba8e2318bc3884ffd8a6607ba7fcc29702460a1c1ee4ff180d6354c6c74fdda2de354c85f4fdbabbe31527ecd0ef1aa6480a7ebc64911b12a368b790bf22ee45f42968d5295031e8c54645c38b862a023c5c7d30f1e1e2c24b8f1095371b3454d4fa5ab16291cac58a430b2228121dcc64b0771145628a81a68d170f8c19d868a96bb116c5ae4ec79aa63e52725d1671e7a096c85e4bbb89ba28a25aec4411f411eae3d5844d08ca3e924eecbbb1d8d1a0619f868092fb519c35a897c923b562c5df89c7057e44423d5d26b089e3eda2d5ce1b0b550f7e0988ff12b0507d6a15891d03ea2d72072c039014a03920fad58b07be0fd426f8267014e508c14b81f513ba17ec3d58bdb92ee0e0a4eecbdb13b91eaeac583df0bf62f9451441f5814e02f49898e3b0be60a040d481310f461eac72583dc82d33ab474381f502d22772072c0e301ca0fca797c3d505352d765ae94229a4b176c4cf4b5d923a562c05382971a4a07c498983c907be2d72692d58b2856137c48e80a707be0e0c6928f2f07a240bc9458a289e5f0f745ef8a289a4b277471d80b91e5d247648e942a9973349487b46c58d8a32e2589c6070c162622327c64f16252f3e1488b02923b2f3c1be81f904da029c743931301ce0a6c37c8b1b07fa24727eacac10b2626c27e9d29b04d93e8e24b878e91e71b1491c476f8ede23cc8dd4f35a3661db48da43a589d20e941f14d279a4e4102059c59701651cf6313861f23711a0e0bb86830f111bd62af86530dea1cf2797c0a327b53c767fe90b09daf18ac9e6956c920f241c79a4ea588b61164791443d8baa530c21e4b1b81722c6a603c5111f2527c676789f1180d32268c992590d7e496a63ec2ad19111b9e19b95550dcd302e6358c0b18f927364e68272837f06fc8f89129060e42923aec75d268139e6103805500411c8630387208d031a041f14d27a09a117477b4305860a0c0418d8f649a3312aca7d8e6e992f28eca7d886299233ebc78f83091eb9301e76790050882301a621cc93104d1bb662186ed1a312e3678d8465220d1c3e64b8b8d0b7e3242310c6210e1d332e7b18f2506123ee2603cc071e39324e6498cd1089e332a67fd289061247b2668d4bd1f6d332e887926b06124772649c44d08ca2eec603cf5906123e925e0d11f250e0c248f448cd97be23345f24bbb88ca3b5a387c7410e1d2ee67db8f0b063e3c8a077c0ef01cd2ece7d18aaa927f0a2414a43f787ee3992437c86f127d29ce98b833b2ae108665398219148529c653889271e3608f47974ba9803a13ec59140859c4e02125b0c22528cd20ee77b883b1ea11b463688e788f87406c3e14b3b832e04b206acf4301aa3f9a27fc73909fd0b0616089c6966f482418491be94ab) (ReplayFast.packedGroup 6 0x4c142128e7c8b6b16d472685bd19c6171467041ab8a5e06aa384c11d0e1204e236fcd5305f60c4c82b44d9862a04e2264ca451486136460143eb8fc230321f4c225000a30b435583eb07d2199439a4409844a51141418bac87df0fa41ee43eda05a25ba1c8c5c507210faea6683e980d61f4c58586d2874f1f4c331958b001a2fb424a87e91cf9012e03586632b16003402586f31cf61f4c5ee877b0d150e3e0358559024e09c21c5d4bf1e150e06ae08c1085db132482642198a4e14a409c41ef82061b7a0ecc1d9089e11047bd41d9a44a116c7be41d5a0fa075483a90230536125483c81d920ee19e477e83a7207d07660ea9075091e0a6a0eac45b1df9071e1a986d8835714b409c417f875e508a0b9c28105d90496017862b201903bea52817f158501ae3f1821703de049448183ef07d201ac56587e307da163c64f821880d701ac0ec81c701dd0496a7894ff1bf501ae092845900d505ae1db8a76824b05ac09281d50535049680d812482d705cc0d581250102265c1f783e902d641fc36c41ef87da1f7c134416b82d60fb41f483810fc6085c1a9416b8d720fbc1f5812501020a5ca9f806b006208ec0b5838b0a161c7c0f7438b9aa6331c6e941ef8fc635e4544838f1b2614cc74e416b8d720fbc1f5812501020a5ca9f806b00621d9c0b581ef1ba637046bc8d3e83df1f8c1719301151106ae0b98d7f035601ac1f583e92a3a356c70581ef1c2e03ec31692e1111223a41c5880b29d230a21c5c31f1b6506ae0358df91b660c1c2048db882e705cc709806b02e636cc318890303aa35340188211105e4b9c08883eb07de0fa40d58de32a7e381473494e91ca506ae3188031042220cc4458407105e4b9c3fd882b107e4f843ea838a82e707540b985b307d60fbc3e44173920607543d786b903560a5c13a81731ae2351caf58d2e835706ac6a581d50f4d1ebe0d581d5132e352c1f783e9147a1e9e0b98d4f1a8e0c246ba417380d606ac48181d507d60fbc1f4875d02e606941ee82970ece54fc1508dd31b82394c03488e50ff61ab468942a19aa6142c3f241738f5e0fac3dc87a70f6a0fbc1f481731b9605ec73482972a7e3a3a0d5c1d500d61f8c1f583ef0e620a8440c8dcb05c620ac41f8ec9035632a46f8481980d6240c1f683e91032354c1c183ed07d236dc83d83589033148403542a18542075409247d583c64bb47178829071636fc2e387c10faa2064a684a899db24de46d344bf9f1a12fa523c7c5164527de29d9564928706147d9482387ae0e1a046c08d023d200636786cd13891a3e016868e8f7f128c25084dd08591a3e01380351dd117262c88c488a0f30d45f882bd15111026294806a8663102419840c7818e2a3a264c4c908b24102264d01d0992096c77b44c98f7e412c31b8139209e40742649045090e123c8238fbd0d7a208a264c7bf20961074827863702721dac80e860b0c3a19e45b18fbd092a411c35e868f11be2394471888f117e23a428390490a2e165c31d84c90b91141e09c8507021e40ec484824e8a0f412c2838595121232523dfd04f203a12342498499208a411c4008fbc8007000c10a47518626095ca7e455d83aa15720b3c75102cd03960ea80e486e307ac1b8477780262ea230cc6190eed134e0ea84d2879b0f343df44c3809a130a469c20911a5228e1ea88a283af18cc0eb47db847641623e6cb3504e50d8601c8360855f554415746fd84161bf23bbc6110fb50cbe1048c7a82c717143e681630e9a0cbc36187768ef719941f583d11cb2250c49f877a92734214ac5800d0fa61e2438b806c90232044523481b807a14f49d047ff83ea0dfa3cad0a904e5061e0c389392002060c83745bf817a06a2231c1f907d209249898e8701390e5e05e875e85cb15a42b3865308710b562fd88fe8483117c7ba4181863e497a0bec29b17460a5a09cc139211a116c7874139a06205f424390950926427c85284951f8e04e440d818082fb3c3c230909a827305f47878635027208ec1209389206905f60be8f0e830301a4ab687ff0cf239a42df8ed682fb4144851817d1f8e118c24a909a82fb428c85286bf0c3e034c0128b81212a121c4fb41399e1e41445d08fc7214a04e4846817d213e40c434b8457212a122484d417d8d7242948288ba11f8e3c3c09c908d206218a406982531d124f0c6a9882f0b8e1e5209ccf0f20a22e847e380d3004a429435c8daf1b5640c4129881b1d1220ac419882f01e21fd43fd884f25ce0b54169829d1836427c13f93e127860e5c04486950c0619cc81c817d0302001c0308063051e017c1c48bdf08960b941738139293d306e82890a517423f1c78790310d2e123484a4ba1a0623c3c8288253103600a4108882f25ce429435c8ba125de42525d0cba1091e42325d0cf0f20a2094c40d8029042220bc97390a50d72115c977909b091642524fcc29d16b1200635e880093ef118c84d495f85f6112a3edc73312bd13363ed84cd09ae31e2499c03912650ad69d482b51fee08e2499c01d0edf026409646af8b8a3782344d52d13f11606753876f1e69145628a89332441145628a92190a36480a28ad29d0a2e4802278cba90f521ec434487c486df27dc67241cf839a073a11fc6af06dd08365d082cd144d07be70b851b1c1507560f781d51b1e1f8c11e820d00d608fc61e8f331aa5)) (q (ReplayFast.packedGroup 6 0x18b62f68473111e237c44f88350ffa1e6c0da81bd0f2618acab688031b324bba310d3c725ae5492238d437049d0e36127838d1a8a11c4a1b8d5889eb1bac07e84f4871b18841c6850b049e14ec6b293ad115a22643168d6127da35ca316c48713150e361c686219ab211c622d8d0c871b262c12786371a1a113c6ae8421001e11946b6864b26ee1374333424f8c5a11c412786211ae60e344418493090e35a49be8d608c5b11c41278621071a220c24985231ad118862388495071911c61c6824f110611c4310862d0a16206c6ac8e711cce14c46c68dbd110e20ac9a58eaf1c79221e447848b10534fb472d462d8c5a206e22d86208c5b11c41c6824f11063564738881b1ccd1886238838d049e220c3108d591ce2399c316881ba6fa1a4e2458e5a8c5b18842388bad1ccd188644185270d2611c41c686211d96373401b851b0c59188668a8883006e188469e4693910611c41278d690a5a1a4c01b8d488c5b122c74846218c5a1882349c8830c5a093c6b98d690c43221ca12451b965e4fb2238c38d049e125c2448d731ab235849f6888f110a2e8c2938882871b093c441898b071a11c428d89570c42339c2998c3d1ac51886127898b09320e3228dc51b0c4111c61c6824f131611c4310c49919cd11c61c6888312d2189c127898b133600dc20d8885111e4fb4248895a871b220c4b489ed175a0e346739425117a2224544438d849e262c4f68bad12d2220c247937d12b5093e441824f12d218844f6899b08e2255c2919425118222f445f883511c623ec4868845148a0e344d7870313651886127888312d2266c3108ce70a4e00c4313841b111a20d40408ba112b611c44ab81ff25e6358c184853915951886246895b133617b4239889f106a1ff42388957005e07fca92881b1ac511c62388ce70c42256c6d2848d13d918862f68473113622bca0c8bf1133511c60189350849f220c2388627181a093c01893510836225c44488bd284a188474684891d711886606824f110611c431084890c4e225c22d8d288c4300c4313841b111222f4a12888d106a221441f8dcd25e624341848e491c564a2c3818389105237ca127cc0d08e2220c349824f090e124c3108111153518864418471181a1a4c1278493090e3a44a1288bf11f622f4471876b1176365429e8e111d2a37bc3104a9b9b863a446ca9425153607fa45dc24f0d263034238888318363a34a0c88ad117650942498e909837121c1274ba98bda179c52a84f71999093e3498e5b181a11c44418dbd049e398c6d28ba8849f1224733876b284a230445e88bf106a238c47d890d108a093c71e8deb0e063882349cc0d110611c4313879b0bda06d40de87930cf211cc44f888f0ffa20d446f8c1b1b7a200cab68d990d25306e24985ed08e6226c45e9425115e506475c8dcd0bda11cc44f88350ffa00bc0ff95251b3e206e0bd881a981b11c444185ed175a30342938e67090e37345f88e90981b11c44418527092630342448e5a981b17b46de8bf188e6227c41a862728d12fae2f685eb280d2eb6291888288e3220c2f685e9175a39c45f5850b1baa124c76585311b52121c7088e9b1da201a4a53847096bb01a42f685e9271a2d725f5cbad1ce2121c74d8bf10c6a3b446ea949917d620aa5f8c069175a39c444185ed0bd211c444d88af117a506476094e51b522d742498eca97d7223c9e34bad88b634f25d4c4891ccd2e8e0d38d489743262c673862d0a4e225a5aec5e90bce4f1259ac5e90bce34a4a628d32966732b4585c069278e4b5c3564897a78e225c7304ae984aa354a565c58513652a6e41a88c09513069c4cd413f827e2fac15e8c2e91073b6c6ec8d411106116c73a4a6384a60842441ca631aee12544414a639a82220c2438e9f0d2e3862522c76b0a46093a3d7ccbd0f5d023e047910a944f289c22c8b5c944f289c227844d1f2d289e6c4924682d7289c0b58a62939b053436b49c582863a2a209cb3308262eaa4e0c1f504d125264a4829a937f2ba42c98c3e932f562c0fa866e928b429c8648fc9218a42f44a28f12840b468c7f591af040a45a207cc30701f1261e31a89f70ae240ba4bec62b279a08424b7d2e71ca10c2e23290a083170c2c0c5813912d70c1c225418b8612062a4aac8df11ce20fc41a8e2f22aa3ce428190b892873c344a18eec873f0cdc1cf47ff8d5211e426e945c80d701ac3ff480180d62002481c06b296d0ad603582b491a701ac82a481980d6418a364c06b0d91038e03580e2851b01ac14641f580d607d21cec06b07391a2e035868a901701ac4be468180d61a020b4c06b02d11f960358a9a874b01ac1d247e380d6273204ec06b01390fde03583f680fb01ac03e436180d60d820ccc06b03311ade03586b68b4701ac2d147e180d639923efc06b19e909de03582768fab01ac469410780d6041a3e4c06b12a9184e03586128f7301ac4df47b580d627123d7c06b13811e9e03589868d4301ac35046f980d61be21e5c06b07951a36035868c8c8b01ac322464380d6190a16bc06b05ad1906035864080e701ac03945f180d617c22d4c06b0b51167e035859e8ef701ac4b5455b80d6156a2acc06b0ab113a603584e889c301ac270442580d610921f9c06b07e50f9603583e487c701ac1f141dd80d6077239ac46524c5056e0ad84f719e116f6035958b001a) (ReplayFast.packedGroup 6 0x384a5584950a76255a004c44101c20024286851302ea002c27a812f092a125c73340098012002e4568899088203842f686ef092a12644b489ed091e18ec4ad40098882038412785ed0bd217ac9d684ef09da002c00486030c0210bc448889908ee05d4a1b869319cd05d607081379b1a12546b1412f81c2093c4d981ef13d90386240812f071a093c2f685e90bce18b40708bb1026e10642858175036a0ca42f187670372060c6ca83c71b5106e62f68e4f078e39020dac175025e105c250417581c217a42f381370c5a2ec40ba8117168505d609b80e10bd2179c09785030912120420b862d1762209421885ed19aa12b426e850b049e36446cf84430b6a184c6d141378bd2179c070862d176217b466a84810a0604bc1c6879b036a06f43c984df09ba2a8c67c8d991aa604dc0ba81851af504de09780e10bd2179c28185ed19aa137c55181b5037a1e6c3c984dd19f236646a98481026e35ea0bac5030bd2179c2f680e119aa12b40978489088239fa09bc5e90bce18b40708bb1071a060c0c28ce1025e105c12787010f2e1e4c0ba8953026e33f49d388ec826f17a42f380e10bda3354281838d025e00c4208879b036a06f43c984df09ba2a8c67c8d990d8e354c28d8dc281c3140c097838d049e1c0420887970bda06e40da81bd0f26179c09b85b3091217442eb85cb27d614742a58ccd19d2171c65184df09ba060c54a8ce50eea245c4878915100a21a4477839904ea4e5c4df836f29a21174070451d8b9604dc2e88503091218b41c6812f0062179c5d5870b0c42147474645cb826e174428184890c5a04bc2f385cb0fda2eaa2e5c24f026e175c2e88503091216cc1c6812f00621c04208879b0f2e06d40de87930bce152c5d48ce909be137454a8ce51b32354c2e381830eea24544778dc30a36225c31186c68b8f12041c6812f0062365428d8da88a9704dc281848909020e342e58529025d04de09b86b90c5a1204281812f071a17b42f485eb0bce13745d388030a96171c2038cc3110a180c45584ed1b36061475c45c78a9617b42f3862d026e140c26e8ba71006209435c8481025e093c3808797037206d43c985cd19ba55042e3851d1d711736a6485ed0bce093c3b3869518f2357c46f811d1b0622ac27a8d9a8a9704bc09b85ed0a0613742f3862d174e2954240824f175213dc2a58cdd0fa631e43f2811d1b461174688454b8bda179c3168ba70f2e06e40da87930fb904de44185030bda179c26f8b290a9633742e68e87026d152e2f685e70c5a2e9c4128481025e105c12787010f2e06e43c9885d1752152c66648838a06138c097841708f21282412c481071a060c0c48d9e900712041c68da9030a3b2a316c50302f604bc2f485e70c5a12242ec85dd19c21fb6294870b89020e3409780310c423652316c62d025e105c2f485e7094211e4a9e462d8c5a17a42f385ed19aa29542408503025e105c244870b09ee152a385c5e70bda12043168503091204bc666870b0a42367a385c5e70bda3334594811918f118b62f485e70bda335409784170fd912063168481025e105c38581310fdb176425047dd97e631e2385c48119d6093a316c481049e33aca9d45b190a613d2240c5e70c5a17b42408ccd0bda179c2d8462d849e18b423c8e348c5b140c256862d100612042f485e70aca159c3d481cb0b5a3af2240c62d0a06093c2f485e70a7e200c24084ad0aca159c3d481cb0b5a54f2240c62d049e14fc40192dd0bda17a42f38c8f19aa275ca64870b19421f7414687c5113e140c127853f0fda200c2f685e713ae33642f48cd525ba323c09784a713a2138c4128cb11d5207e4201804902021202412c5ed0bce2ca41ad8825058617cc61b482588221e6c0da8459164d1fb63f68803aa5254ba3f6d58b001a093c29f862d0a0617b42f485e709ba335438587ed0c6611fc325828c8fdb179c2f6850309ba093c29f862d0bd23354a648ca10e164b74647958b001a1f743e2908502b51f7612785ed0bce1c6463c8cdb02ca3372316c4890a0517362c48ba88a0704bc22d8cac82eb1164097c38d025e05d42e684870fba093ca1b85030b9736546d4862d1af5140e24987ed166a172c2818dcd16ba370a2e5cecb16ba3a6a281c5e90bce18b42818e911066061445f85ca8fdb14947488dcd0c5a3b2a3eece951da218b46e745cd995a11945d24175849e04bc3ee8637286e0e34243848d1ac634b44f68969030a17340ba86670cde192c326823b0f9627a45f588930fda1ff469882c5011517362438969091a27b435c8175849e18dc2f485e702ea172c2e6850b0a321d9ca8f895682eb093c31b88b9117a22ac471889b0d2a255c3b381748fbb04bc1c687dd1c0e3a6c12794371b2a256c2498e91030a34a4069808b0ff620cc7448dc28fbb200c1278493286e1f7469e8b0b1c29200e5998d2c8fbb18b46bd8dcd0a4a2d72097c8871cd6200c1c688251106347c6de8ddd1c02091c0698e711d1218ac415883327c21f743fd812f1bd5209640184a119ce129c72a86ef889e347a097c68700fe380412786331cce339c6ee8beb1caa0ee432584ad001e006468f928f090a034c37886ef124a20940978d8c913f1e7c0ad489b8a324eb2443c4651a3d220e2508803900639c240dc6330d9e15643364803871a206c4018dbc9037122467348039cb6))) (q (q (ReplayFast.packedGroup 6 0x4ddc01084dd00721272000c99f0862198c21584370ad21e8496984390032010400780712b662294263958b001a1ec496e823b0cb2142c7428725025a52341b092a10f6a22d40af8b75008e37a40008204886f072c0e181d301320f2a218d58b001a10dc2188e5f007a28ea218c4372b1610c421586650cc6003421f9573051a0a2c4de4205928a2d8c102443f933e004407f94e50a721dbc25044378ace1994a728a3a886310ac26e8d9c885710ac247848b183d10ae03886650cc610ac621824f933e0a5c14d928f0d0e54fc5958e85150a0e840e1824e88571994331958b001a0a5c9478687051a13e44cf44198b5206f2097c12f08b6113c840419587c608d40ca41ab8356354a1fbc8310c061f9a1f7c02915c50a9e15387f72a490b5e0fe82b58d5e2a9c2dc8aac83ef2f2486841d991aa45bc85f917d1ffa40f20cacbdf05ad03e618984d8812306549a380710cca4a14331823b0d72492476789310c5602440978033275e05541898833101a076442385251aa603e47c992c9095251620eccf9508823e7a097ceff08823c02048c62b08b605642279081248a149404880f9248647440979458832b125c9a381d903ee1224038803f0d9e131c0a68665250a198cac5800d133e043414b850b0f72254c2ee861b0516065429b880683ef4d1caef41d989421b3c0a686650cc60a5c3ea810c832b09d4339823b2b161ae4142828b051223340ca8a5f03664af436f89468367321c57b897b0f8e215c4b9419b81a62bca0cac941136a1acc75d407796962d4c56385b715222d12038c99f00e21994942829b052e01dc0fb8e45079204340e181c50bf60b640398e850ebe41ca03bd58b001a01dc0ca893129ca00f4086882d05190656ac5800d28864d1c02a86a900e654b4723828505021f141f740779fb6510c62a8073a5ba1c0c9724071821a00e433292850cc6562c006807103860714039819500ea01dc15a89bd1c4e4b7497284350dfa1aa436783f6832b00e4ac5800d004204141728b230366026626e953480e701c40e080990072199494286632b16003400b80550e4e559c40388a529ca125c245879d137a38d414882891da610040c681d880e300e433292850cc6073c01c958b001a1be40ca807100ea01cc0a482b4832b1be472f88ff0042077497281050b3e032417240998336065437c958b001a0264208c129133d033e0f78a410856033a166c2cd143d0ec65e682c714950b261298247203105ae1d783bd0762327416582c902d50ef6a0186d887632d5c1d88b5b076e2f8a1d8c3bd0761103e94d8c2a87d3029c0eb829a85d34ba4584423f803a0ba4147423586760d0c13441d783ae0f44a8a420b8e32267a0ebc10d25ba0f4494541b38f8a11ec172414187a20fa40d9848b092a0a441eb86f305ea0064178928b0f061df40eb81410d163a0c2fe820b0db25774435420b8de6082c5ee87190add075e3c1877d0de6082c37d823f09fe1e4430d93a509c5050637982f505e2050400c812706a6075c1a58e310db21ce421d886a824f049c11a43e9a91a1bcc17a83d705e2050400c924b0f06104496983e9081d104637982f1082209b419b827288231bcc0d9848b05220bc41058633135a0dbc6b384e28367523437982f507ae0a4417881410032492c10581b30c6e123c4d6836f1ace1064207c1fb0c8906ce37982f507ae0a4400e87871abe0bc4945840f0f061df424d8e7708220dbc34583430e720acc13486d9036619a412683731fb9104637982f505220f5c3c3849b1abe007410582f1028200643d8867f1bea12dc6b386b11cfa4e5c319841101ba10fa217d58b001a2f7220cc29d015e3a8a208c3870e42514a067d169219e0c1c82740098012033a1e3c00910410e36004891a86df1e0c3be83e2865309cc64c826c849f0e0c3f141ef83de27cc86141ef806e00cc82041bd91aa22d20dad2e50219032e155907280f701ec37c826c80f7528c59f81dd00f6032a0d9c59b14f206ca0d1d22121de0c248e24175896a077209bc2e5086d038619b8a8a812f18cc2d4861a81230c4c0a880fb0a3253f2005c9a11605002600481b50015002600480e1012e34dc325824f0c6602440058529037a19b2070c459001500260048d23012f116c005c00901c2025c0058d1f001636f42328e6b0122054c325824f0c66339c0dc866d0d721b3c3668e71047625c42d4861b025f19cc707400b8122038424a80e1093227b42f6848f001625a44ad863b10a6226a048c0e1012204dc048817501c2066c097824e82eb02440708933049e05d4097d43719ce038401c824f29ea16647318e210b6204ba0bac17501c200e412785ed0bce06840d18eef06c253d432184711cc6339c73384b50a1a33320bac00901c2025e72a84950f9502460ba81ef01c2093c29f81050122025c0cd928c81230384127853f0de21414048800d020a38d401c800900e23e340108ba9009e14843e584971cfd025e070824f0a7e025c0e5855c812f0384127853f0de21414048800d0072077404b8e5e8123041401c93a11a1206540cd80911d56051c0ee41ef88b634420dcc633212105d60da845b02ea06e465641bd8476354a0dcc03701c2122c694851b1a7906d622d8d1482eb0384287852112ae125c75c400980121104377412f81c2122c4148e7080130024005c24f0c6e) (ReplayFast.packedGroup 6 0x19c432083ab0add030626e884d0002267c08695df0bba1cdc06080012b1600344cf810d0cda1b6c31a81130f7d0c8619092ec871718ac73442a7805a061415342f790960e32145d0711df640f4810838b1f820bdc83686970516121c835438b87160a2c77d438b85ee125483642f788c23bea164c8d70fa6199a145c45b20d10a26000881a84ef1c3409c402b806200ac01b8ede849f093c07c8e72849f3c5c7018ef0847b0b24778823d1de508a6374838a84433aa42714205892a0a6a0f7c63506a50656a1c83c682d3000436a413f827e2154521415f826200fa0aec10311c1056e06987ee828f523409a411f8a8e00f43798afd0bc20ed2001c31b0c5e1b84a99859711ee23f44558835000613ca067c00104d902969d186330fa63ad2048c0a72b163ab44cb866f04d21ec476288d880ef382406e4075814a05a2038cead028e2712025cea51719009e0138001009601c435385e500ea577ca4e40758002195c1364071804e0004a6686d504da2fdc08695df29122362025c02700021c4ca514027967a009c12483db070a577c69085e5070d009e59e8027048a267c0868387070a217c3eb95df25ba20f42ea864b26e24a2c3368a71255a18cc229822118323f5436689c9074a125c14b4027821a4e2c3198635116a012c70d8d21004d012e04289f0804f22d4086899f0caa13dc27d938b0c6a18cc958851f00aa157c2b086fb12323a04141928b0692279c4f288a300720a6a000c02700e2012c03a810d133e000403b89cb1c5a0d840964077804e012c03a810d00e219943318c4306c2093c71184dd05b210e2000c10d00ea012c01380710cca198c007801100260004621824f02bd000601388b500e2012c134800100ea053408695df010a0e0c3eb86d70ae220044f84075804e00e4ac5800d021a02b404d8e5f00ea137403b82d905c901de01380ad020a560a03ac0ad133e0434ac5800d114a1ddcac1404b804e198c708853d007a04340258495114a033a025c0270cca3844086803d0a7a01c4331958b001a07bc14d84dd2ae609a43e2902f0202047c1fd83cb100d009e013899f00ea107c02589cd0fae229478886650cc6562c006810d0eee033c29a84f909ee22a430d8bf91cbe07bc24780ad139e07ec144817904ed01d6013804b133e053403a849d1346562c452800d021a0a5c3bb842d05ee00fc1024075804e012c4e687d70fa61ef4452899f0cca198cac5800d0d7208ec040810d18621ddc056809b0156008407781fb16462fe472f82f709f213dc9a382771faa186c4dd835325fa0574339834f285a342a025c075004e137404883530cca198cac5800d004e0534367899f00ea1ee430d86730a161ae411d804b0912125c76e810d052e1a1411483e30a9e23c42af81951d9e354c34889132491012e03a899f0aa61994ac5800d09ba012c51495a907062cc41914075804e124c4cf80750a9a04340a686cf0cca198cac5800d0be2186c24a82970d0a0f8c2af84fb032a374445a4075804e121c4cf841f092a1374367814d0cca198cac5800d012e14ec0869573137a0a2c4039347045209a2013c99f021a01d433286632b160034013815b0d9e1b3426e829705361f54114810d116a020c03b870325b908a604b8a59130e254a0adc10d114a07bc24e803f019e13e40ad41ef821a229420f80cf0a6a13e424f815ba51e0a5a067d58b001a033a013c10d0a1601d433286632b16003435c823b03de22940138fdd22f6056c20f86730cf20a5c30d917309f201fc5914027914a0434285958b001a08ec0138d530452465c82791ab083e055420c87432376150429d88a9164510665a584d7143108a611d80750a16009c6a986650cc622dc086958b001a1ae48208fbd083e1acc3398679052e186c822807f1cbe3a12013c0270e92430a0f7c23b0d7201d433286632b16003436786cd0832186c339815b03de433c45b904e83df08ec35c80750cca198cac5800d0d9e1b3420c861b0ce6056c0f78fbd116e3f220f7c6730a161ae411d86b3004e430c0f78ac882b73f8c8bd86b3217d033eab98b2308fa056a03ac99f0cc6199403a80cf183d056eab9856903a654d2067c50b02b6198c33280752b16003435c86cf0d9a125c3dc85530c3619cc34295a90ece1e340a080cf1169056e331866500ea562c006815b0d9e1b344cf87b9092e122c08689bd0d1a56a20adc99f0cc6199403a8f112b16003408682290922056a114c8a51e22154c2de822880eb562c00694ab091e125424c8f11021a01d40adc9cf0c2a13e47428437051901d678894ab021a22940ad958b001a1ddc01d80751cbe2fe40108e85009e186c3f487d7015a0a4449f842b83f60e9e0bc81dc86c30a6c14b83cf034a32a2102d58b001a13744cc411f81362e4a03bc08517961f0a013c001203a433c33286632b160034789802702a6267c0868205023e434403b90cb0a6a123424988a50aca10dc2b44077821a01dc3b595ac823f155428585410a76432c86480fb06c22b040bd811f101222aca7b8c0f21790d86ac5800d0eb61ffc23f4205933e000480e958b001a52342ed80ef1da6432c1d381851f91030e5ef83dc80030004086409983ae303a000c42b0862000400b937701860262000c43108561994ac5800d00020414a72815f001e267c29c84a106c204b20afd58b001a)) (q (ReplayFast.packedGroup 6 0x6c095416783fa31a40b38c8283fb0eec6338c6502c6318a094c12917122df45c1801b02cd04a60d18ac103fa01644bf849a802b00e40078015070a04a414d8297079209d43b983ff06ae13fc2638c75265a204451b44ff968228042c88b64899704ec00444bf89c62eba00ac37f09fe005425f86d8802b00f400a84ca8253185c12e401580720a5c140829b001e4ac4a338503002a1e0c3be86a0802b0054008800f07ba04a438f4503802600e414b828105de0d6401e84ff0a0612fc4bc4503893e120227fc03d06fe0d4c95884cb86b224c225fcc1306fe0d6401e84bf256224c225fc0bd007a003c66b89308857137c216441194723d82202c0150022003c20843a7894e289a0a4c149291a04c20a4d48d001e09cc134864d047200f401c801300223154274814910c20a5c15584bb074e101421543a7a91a07eca2083a68977138c4ae44638f5226143f08348880731bc63b885916fd0ed61a18dba875356fc00684be805700ac1708f1b004a3f3a188c8f30769068e18881a2812f0d4c32680971dca3ddc1d482911ece3c5c2748f69006e1ae47bc876d26024c221d4cf39012e3b947b4862906a6193435c92ed11ca222c27489d51ed23de4829852d0a663dcc61e828a812f5124040829b06a602041d4809701822caa1d4c3530102127426e93471261025e79f81070c9a0004ac5807f0d0e025c9618be510de0d143198480812f1a1c03f958b001a1aac14083dd29da1f4c26e8489012e1a0a15cc36309d1091e3b181d5063e3c648568247057107c63d187b6836f07d42018997075206dc26584bb1ade029c0f8829b262602e4231829712ee1c1c32d8b2b14b249c48dc9289224e3edc34b901488c73014625865d00ba0afc7a64403a89e132a1d4c4cb097635bcaae41b7897635bcac58d030976562c64281b70976562c1d483c3176d0ea625d81f92b16118c1e48403053626a43cf809f03aa073e0e785990751118e25d958b08c60df44c74463932e12ecac580a703e24c4c05c8c0312ee183c23144cb814e0a6c1fe8cef0976562c4cb84cb06fa07c498980b909fe2b5a265c0a705360f246b789f4897722d42c78d6f0a06144cac58cef09964d9c25d4513814e0a6c1e4858f0b1a2c52281c0a705360f5407744ff852e09241d1868089f70c1c77b44f587ea4e8a279ca8f098513be26386d5151d13b625e84bf02061bfa274c6330369136637981d70e45130e7a484c308ca46a226bc54329cd130e60f8f490c6a113c23f919a896f18cc5e244a98c6e27da23fc64b036909361268b3c84af094412b8f40818f0924063899488fb1c7c382813886230d3c1a18dfe861f0c44187813888e30644204c64d0396102400c92b30476514414580f308e20c7c4658db902a63da2238cd53241108de00080c127b1041e08388b4832318cc32681b482931a6402880ff0296064432682370292510c4984191a7b218d401e80c12afe3a020a5c14b07da1a640c88f7908b648220a5c3ed00a21a640a5814929f624c20a5c05101fe052c2aa869907da041c11d8701000219342389181103e11f433383f50c3a11fc22d8d531e2d11fe380881f21ce083c41588ab0e4a53dc8df447da402116c7b844718d3224c2204cf1708b6439a1f6c64d039718d40da410788e2014434c81d30386072c32683ed0682041c98a82f305de1f8c0a586f705024e5cab943ed88fe11c434c864d031603fc24083ed089e43a48c0934716b21ad425443ed8d3211c4240864d0812062c1f6844f241d0fb607f9181268e2d6435a845b07da00f459b44098d3211c4240818b0612113c8e0845b166e18d4a72803d08fa158c2048b5888fb1a64238847d0902070c0e587e31c12062c07f84a987da00f424fc45b12a1126e240881d01a63fbc1848fcc8903418478b447d8d3211fc0c580ff08f911fe23881918c9a18cc0c8447d83164c1c17c447ba91a1c7a23bc633271511c602893d90d3203043374443832e06740ee4441806e3f4201ac03500663aca21fc60f0c1206d221bd35f0ab110c62ac81b488332d3c02c8aae8797248c4214137896a04da1e2c12704910ed636291b087570c6418d8138871b00cc18c956a868f0cdc5e74343862a257a0e6c5a3103d06d633681918002199a0b9d58b065a4e242df4113a88609a2046c7fb101a061404640c58eae1efa060c00101821f5c36787a10d56562c0629371022605cc20f899e82e705cc00b8e3e82e70034ab382db06e6064a089c0c1000203149b887a10d56562c0068e1d00760642062c00106a605cc06087a10c9a044c95880c5050219c20b9c00101821e841a9864d0df6044e56d810c8183000408986ab01824b3c0da83c481830004ac580c10192130c56940c180024c34966864d02e6044c96981cd14524d9411b80c105b10736ac58291007202b420081fb07e505ce089800102e60d4c32681cd036a260a0e6c1730d5624640008353021a19c49588357126105ce089930d00021aacac5800d26e218d424a8bef040a4bd40ed866d052e0adc12283470c92156414081cd038a074c2438e450ad60d640b9836f0fbe124c29d89a482e7062c5eb411380021aac27481130f86004c00c92b303de05cc178411380021aacac5800d25ea044c15b835303a618d46fe411380021aac9c58bef06820d0c31983e302260a044c282948227) (ReplayFast.packedGroup 6 0x1e403f84c486773e04232923685ab092459e42cd8822111422e91dc848f135416a423d858a0d82106c48f092a12f20e7c20d059a28ba0a4c005286902960008385039e029400081db2746052419d873b0726209a0a4d58b0536052405684970d9a0a541d0843f2a8e1b3c53981cf092a029400081db27460e941c9879919da0dd40f4858f0679073e14d8149092a029400081db2746125c05683de82930a5414d83a1087e551c7888149015a00440e74149814a00040ed93a30742562c1da864b1c3606d40a483a70ed20e1c3eb92d10e9e08f4123831d063222721d3ce1b0292562c1d384cc8293191c0a48c1919bd0ed60008cf6874f355c96842eb8c2a0bac14743a1874e0a5414086cf0d560e843959285000235f49698a2907090dd67908db91f29029600081db014a1b3421f87d305360a543c5863305124a143ac83752a8d0296ac5800d014a32e21d3cd97074300041c343758e560e1a1b8c77d0861098e315826284df562c5c885a7022a0dda126c44305b102fe2ed865306be13a405f84df268e09bc12640bf86be05b43298e7d0f620dc405f89ea86e30dc40cd9215268e1cba1b8c10d0f421cecadc419bab1626aa0c7c7c5148e007c27c819a831736ec1da8ed482f3062c0bc8315031d0d863b089be815f0a740578eb106dd0d0e659826104aa3c9219fc1f516790cf65808ab90b8a2c1a198cec71e410bfe1fd83f285fb1eac5328449044624ea16aca3d098502de58280b6856b0a540d0829684f3184c27a411b8786046a116c00f045908061008330846f06dc38d41fd8052298a0fbc03707dd07ae3e78370803f007c3bb41e78c1618620f2c01309e10776285850083672b841ed416383ce058a06dc343166d035606d80d4833f18141ec419b985a0792071c03901c5063e17f8317203d05e609c844b05fa062a0bac18f06860eec7ef416785b2004416a415f84ae3c620aec69f03d62564593887f089a09e20a5ca830bdd052626186d5029200045ec41498d72419415e82c7182e365c638412b92de20ba074c529051502de6038f9a802303a401c829b0026004405b843f025608ec337838503b62bd41c383fd12ee2eec986412b967a02dc21f80e90072001401e80130022003c133800107ea2bd460f8c97147617549bb84b519ae2f6a094c4e309e503a6094807304d200e4009801117be0bbc57a822501d104a6039827304d2193400284e9003622d2039c073016f001401e8862809300e4009801115ea2f7c5f2832d16c251d200dc0b70686371c868401589460ee425040058252562c02480050036005401e80390536052c19e833702ba0d84095800100ee269c0fd83dd0292289c1d081751421057600d814b002a01244f0414b8252033c024812b870e006a094c049003600f401c8297080a04a45e1812b28ce052c33781f50975052e805801a8257012400d812913c20052094c01b007a00e402480150026004400781290256052c9ec8e1b144d052e00d8015002200e4024803d080a004c094812b000a099c0988149144e4b742538e288293510c513412b8baa206443e412995ea03a630a8be48093006c00a803d007200441be804901d219bc2b8812912ee21ec5aa896714b21c1c3c04129803600e401e80e905360fec1fe801500920014009801109c6202c0649467067a04a40ee40e9803600541be8005007a00e4009801105360a5c1e480e90d9a4bd44bb812b1886577a095c3c901d2277c1fd87d7067e0aac1f1860d0253169445140e98fae1b4c38995e0800b00e4075801b002a00f4008800f05360a5c2518715034a03a41fe897702624c340028539067a0cfc1ba40e9852e0a6c0948bdf050203a42558d1904ce1752074c0e91a3104a638a84a307ba0a3c4ae877f0f0a202a039c03d001e19bc11b8352803700e414b829b002a01cc0864015807200f400d83831e5e04c414b8015025609b414d815d025204440a5829b07060a5c1e483d71e5e09d41d7834f033e142c11d81491882397402580d31aa640120a5c039007a0054095826d05361cc425083a70945052664387c715ee2b444fa8fe909963162095c039007a006c00a80010252099c095801107063cbc0028130825710fc00d803900222f6a002c00528ce12fa094c1f50029006e00a803d0072003c13482730c9a08e400d80eb26263154664893080470d0c0fb401b802a09cc000800f04d2193411c823b007a00e400980110222101427483f505360a5c39283af04ea0a0415581490256138c01184a108d211e40bc8167029607740af81df0a1604a47ec801b09360ad20b3c01504e604ac01c803d0046128400783b9098e052452f800f002a09cc134864d047200e414b82810002101413a83f50e4a13a401e81b30686066c4bf4023802a09cc000812b0912138c25284c7001e09a4326823900720a5c1408405053605241ee83f104ea0fd4392803d09d21d7414e823b004604c42858167120a07f40d98a5f03ef25fc06981f707770bfc7e541fda1d63f347958f1682cf08446a9882f109e0b3c7fa88b5062a2542095c00f002a09cc134864d047200e414b8281080a0a6c0a483dd07e200f4274875d053a08ec011812b25fa26ec36182d08257005413982690c9a00041fa872509d204aa0a4c01504e6000401c8571029104ae01e92fd076a22d200dc16703d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba0bbc17b071503b60bb80ed286e062e1f6874681db05dc8198325007a50dc1f6898d19a6043481792dd07f603b41ea8b971faa079c0cc4177a86e00f41f68177133e14f408692dd172e062a0bbc3ed167a50dc103803d067e1b548198c87098605dc4c8810d07aa066439985fb16450666392837508ca4464596927e82ef402c586414984e62cf2037c15900b205dc037914508ca3cc2037c06f02ee119426186d504da57a4978406f82ee49f4a1b927f223201bc14890112ada20c4474814923ca291419292768293446493f927d09864044017956d106223a481992730a221b840cc882f25ce20ac41b810302922f7c2a182ef131a0c9c5b1892124da17fc10f953e83331b8c3d691e524ee150c0a4406f898605dc88c829722b638cc7d58043005206ec037848f24d905de59e8269167a40cc1c981f5001a18d421f828d0219056e227926682b301644ca83ed1831044e17584b105e9016626180591f22440c1298b3c81e7004447f4059863a03cc8ff826700b239bc32594672b660adc37d82810872014c8a08f9100860a7411d84c301564cfc88181fd105620dc10e8327005206c42ff882f25ce20c4474925524a62744a8d91d3148a493c0ac815b022505660a990830a720662089d0090522455c91340f39cde0d3c089805902b24e5c1418e6f063a3e44261834f04d2440c16f81fd105622ac325855509d249540e38e7901e6040c08291d3249a1444a7b40f3869e09a402c8159272e0a0c73781c71cf203cc18e91030c9613a492a83150476420c0bb82ad1195071e26180051cd90566737834f268e09a202cc33522060c7402c8315061a0bec92a922723a618cc04c405980b2130ca15831d1cde0cd41a78159000228f20acce1b038d016619a834f220639bca1584c306aa0d4488184c3066a09441aa82df041e20c4433815907e20d3c7378f9104d20164a96832706f10566881833506aa0d3c1ff877307e2130c128831d0cb239bc211942b14da288453488cf05be232444a8467005205642c6821286ab0c54189830d05f64954841922713de474a1a8ce1b06a62d5219ac31d23fe0cd47c8800101564954881942b09860d44841831f02a62ac21a8c31d066a00048ff80ab2856130c1a8837d07ea22d43928a6a86a3000494843359cde386c7a58b3c863b244492842df8c56494a159ca9f05650b265cf811518e10ace2c08335171109deac594ac8233046413b418b8e8e062c64342ad843249542959082854f0ddcac5886e8547583414d4289a81a36e479342799f5e088c7d64247848e04e418d8ef0848f0c6418e8f26842b02649bd8c0e83df07bc5bf8ab906b62dea0f7c1ef157a0d4455d41ef86ce0d545c541dd8156077208bd5ab022e04645c241dd811e054c14540ab8c6606d40ee864b0c920a6c09180ab17f1025604a8eac83bb09e43198001070e0ff41b882b8839b00441f94035806a40920beceff060e3d5a0bbcf9102a2420a0a2d41b0849023e0a2808f1ede111c1c98f6a828b26e4047c08f126203ee319847e811f124c2438f73011e3db2050c5211ee6125c4db408fa86e12541458ee51eee1494016818500d2549404787f71ee2223c29d93752a0e16540098a52811f03ec15340498c9a06d4015817707ae099c1c3402b82ee18d41038767011e051411d8049053a089411380a105221bec055809b00421024082802b136a3aec24b867d0a2a354c8a940a182ee0514024823b011e18d414b82ad01422a4c54681d91fba1e140e640a18092051414b82ad0c6a05f43058177044a0bc4113808f07ae00ac26383af12624d1c00a85b30f92176c26f86f505be028440f849b264a2a52026c04d0499023e01581dd011e0894024408f811e19ba0eec17707ae31520bec3d102ef1e3c0e4802a8093037c02482670cdd01263b982070c9a00ac02480df02ee05f4a2192e50ce20f447d18bde82fb389c5758a3a82ef54b462a8930809318d424982c8805719340e580df028a099c7378049044a4d1c260909d0c1622d437d88610ee61d9c26d82f10522006c0bc818b264e00ac25181750546035c1ae89bb103e25443618840809339bca21814504ce037ca96804907a219c2024c267288654b49728055268e1dcc103829b052a10fcaa3823f178e3a2c0248929048d051633780df81be000404794051c364e2c31a8e6e81bf023c00080df0d4e13a465c882301be00040ed81ef085d037e04794ec818b4bfc10a408f8002076c0628495011e037c94286332b1600343e9849709ba02ac04d817706be4d1cab385090add037e04780df05121df405240df818a3e8c00086cd018a0a441598e59011e0e145f483d7092a562c0ed948d0fa6125c26e817706be1424237813103ba1d4c51d408f818a12541a980c5092a030436687d300021ae43b3864d1c364f6496184e91d9e24c451d9249028a094424b93050f161a8c231808e818b10fc00080c50182037c9ec801702f9037e1da8353018b0f641da87d3052e037c062878881bf029400083850d9a1f2439d80de87b30a243be80a5000218cc2dd83b587b20e4c1da43d980022fbc56943bba22640ac69591208677410c19d43a78caa2efa1d2ca1d1486171452443a18ece11f21c9c63508fd023e1a7824f01f2023c18b9027088a40921bacf1f1f5e0c7c64887251e090cf605c95d280f3) (ReplayFast.packedGroup 6 0x9bc2858fdc80d7024c05c86110e3a1ca4215807f01721844057809300ea562c035839703ea0a3cad78c4e80d702e4012806b0c9a195c513406b80ea02e4394807f085602ec0358611015e029cae781dc817718440498075004a562c0618f1d06b203742df8f6525e22a341538bfb0176068a06ec02500ea0d64049864d0ca203749ef83dd031a1d9206ec35904620b640bc8f65054e0762061c0af014e3ab404980752b160d141a58167045e0a3c1cd82b3054e169c1378187061e075205fc0ab144d02e605780a72b9e3a1c04980750c3602e43788d010856252205cc0af014e573c30d8e87012601d401280b9265210ac14c83dd075a51640b385508173029c049807502620a6c0618bc3103202e205ec4af0d6d02e60538ead004a05e41a4879900ea0094ac58c0b18d62bec62b835b101d02be053802518a20a5a04fc339021502761648b1e8127027407380ab0126009443140958172247c5cd409381ce02741f4807507060e1c0498c2d0666089404a8c5c8127039c057943300ea02741c3838301560374194836f0536024c04f80e707d20dbc777809520ce1e9c115816f2a9102be03a809d070e039c38b8719072e0374057836f284502be03a809d01ce0e0c05583e9004a1cec51384df1455027604e80ef00ea0dcc07380252b16267c692941b0c2602fc432409d813a30b405e80ef00ea0dcc0738025133e1c5c38c80af1d6206a414a817302b24ac4432409d81ce03941b7899f291a0574077807506e6523405385db0139057616c829509a60a6a072c0ef291a039c0ae81610e3203920b0c07506e6562c13783e1051614fc2fd800516462472072d58b01de55fc03a837301ca039c0ae80252b16080c4a9864f10d50576ac584df1339045e038856a81df03bcacc80e72b1609cc0dc88d900e20432077c7a10f520e3c07384e904e5039e26f80e7004a029c4a9899e81cf039c2168757014e12240868e870b5a13dc4cf40e781de4ef407340ef8912345a073d58b04063232072c025012212cc43240b9822e104a039c589196900fe0128073007d01d60fc80a71d5a3a1c3bd8075036e02e41389347004a289a05ccb3d00ea06dc1ed4075ab1619bc4cf816103ea057431982691d521e840fc802509be4d1c03a84970a723ab4743856b0f5e35441a4407582ba18cc012807501ca154a03ac1f502ba09a426f959900ea18cc3048ea90f4207e40128ead1d0e039c25086f90f5e02e4242834921323544077859882c3057431980250a9207d40ae826909be4d1cacc80750c663aa43d081f9004a125c7568e870f5e15b437c8349192e153c002859882bb562c0db879481df001464b403f813e00fa05dc3eb0b8a169a022d58b158a2d441c88b20808716545fe826b0b722d9a012c025036e2062012c49509be562c01281f90442039c3d0810d133e05b405c80bb003e252a012ce25186203bc0ae816103361f440f980450086125424384c7019a163457882c307f23f8c8b98f3f10fe009422788a71c7246420b0c99f092a3ab410484df083e10741428283021a1f140c793470ad505762c780ef808a05ec0778c3109be131c0cd859319b6312c161815c81df066c6188495017a039c0ef8e871d3205ec0228493090e164c14080ef10d221dc2b995b481df0a0413a8cab01de0ecc0b093dd073233ec3a585ae82f709d40228493092a121c26f958b163e2ca45a4817b197a0a0471d8e8703be2c4456183b302c256d443b886907324f743a585af168505eeac58b49163e131c13b8aed054a212499c88a711d638e422686ca813b061c0774045808a09cc022958b0c6a1e52022c35709be1254ac5804503f208849898e871d5a039c3d080b906960fb41398c730139011624a958b008a18d435d843f07da3ab46fe404584e60dca021c4df00860d3c0228c55086a577a022c04500860d3c24a84df2b1607e411093131d5a039c3d080bb021a15ac21a834f0d1209c41ab4045892a3ab40e583931fad010e0f3804500861194892404383ce1194022817b0086125424380cd2512404c0e3926e83cf05ec0218495090e03347dc8eed1e4a3e9c0e3c62f102905ee0bd8045808a06dc24a81c70c6a562c2e985f9065a37dc03581dd9d5a0a5c2df89d9010f08fc57a4045838e562c13d866f2445010e02181c7010e488c02290f2810f50dcac58091046e37dc0ee85f3172245ea022c49520063ddc01280cd286e0a2c249921f030a121c9088069010e1fec419857d22f5010e0e384952b1619bc0f381c72b1619bc0bd958b0cde1254a1b8edd090e137c021958b0cde50dc2498495019a01120f3d01308ca3bb2022cfb51e4a250c5f34043861602ac021806908ca49ba021c0ab019a054c02187f10ff20222021c05f008601142329147268e49a20e3c1f51eee071c227920c838f137c9a389c0837738ec5e141b18a861e3a0ccc09301724c447fc418ba43a45dc35f921e82f70d0ca5c415b8cba2cf20a1c01902860b920acc32f0be503b6037805902b22cf40ad80ed04d9056ea1b899f0a16150c29e817b0726062c532815b04f1062e43887bb24f6088c93c415b94ca00a40ad831b044609f493a417b9f020cec1c9824a81db03b40bd853d074d03b6076817b04ce50dc29e850b0536123c81482fc82f70a6c056813081db50dc567818b190d01be02c815901da)) (q (ReplayFast.packedGroup 6 0x39e0128a2281cb009451840e3804a28b206ec02514e903360128a0e818b009454340c3804a2ab2060c94f060e033204ec0c51611010e0218c0104d62ffa048d4af0b5d0006060809d082e0004af14037806e1dac2968090813b08147bd40019e32030404e86b900023e240ed829b092a3dec01b849709163e147bf86791a7e3ca428595051f1502760608f190cde08ec04e8f7b01ba3d9c7a082671e5a0b8c419888b01563e2c31880370185037678c80c10cde08ec04e8f7b0c6200dc1a784b71f160c546b588331116030e293841a81833c640608f7b08a63e02060c29b1f123e047a086c30c56030c7c08499091e3e147bf92ef11ca239c45f883501ba3e2c0558f6704ae03045a381d481bb07fc0ea90330a463e0c2fa859727f1033e36a92f08187410c7c0409d892a124c2438ee71f1202747c240c19e32057c7c080c11f0a030c70885470a7a3e2c7c187430ed61b8438840c3807a18d417d83151eaa3e2c37981030a8e051c39140c1807a150c0618499091a030477381771efd030e24c848d1dce18fc7bf40c185f62bf47aa400d801a15c2036d0850789003e1b28b3c801b003424b80df0da90036006930501be4212006c0c1001a24d40a287592a8e0a52006c7d30efa00343198430801b1df4ac5814100da030406187d3001a0d4c0938a8b001e005ca6689e2801b562c006803b092a052c9fd406d841602ac3e9885b0182030cac5800d019e050449c806d070a533437885ab17e9033e0558da081831f4c9ce80ab0181030e00080c3134d033616691d723a211447ab40c380021f4c42d814d02d212544359347019d02f618c83031e2902ee2468f6c817346dc8dc876b236102be28581a6814f3c64227846521f20e4c04940a388ca024a04ecb631efd024e04e829b092a48ac049809da47e02747c390fd230a241c13f829b0cf2123c91a409d96323e1a04ac5850939024e8c290fd247e18a424b923d012620cc4458521034d024e0fe8f8681230ba448540758d720eec88240738c6e0262038c7351f3a11347d5406b8c5e098a022cdb5212d002608a83b70011010610c8f9b0a563bfa01fc2190ef1009605380eb021a01d401f87b101261e8402087b5103201acacc8045004a1cec03887330ace267c45a82690a9e152426d952d01c606945e1406b9c6e01064698075007e01045874045814e024c03a81bb007e0094022810d0abe289a022c075007e1964263958b008a31542e083691d261cec14d83af11ea0dea022c075103200fc01289310abe0432020c329070d00fe0538e871d5a01042ad8903004a00fc0488ded144d00fe0358041007e1764049807307c60114051843726ba06d2039c0932b1601d43ec406b812601d4ac587d9014e01041f18109008200fc05385d91d0e3ab42ad8903012600949af8439144d0116020803f014e069414d4041807e122404a807300ea024c0358045015e0104ac5809d2b6e01cc04980412b1601d404a806b008a02bc04e827717f60d9c0fa828a812b01cc03a809300d60114057804109be00fc2d984c72b16025404e80b9268e56ec992834f04d20dca05cc025025d0276012809c812b01d40f684c7007e16cc049958b196e17dc468888100e601040538ead02fe4c9404a834f00ea562c55c8b8703de07ac161834b16be08945b4409580e600fc2d984c702fe4c940228eeb012a32bc57f4073807e02e4039409d85024f7c37d8091129d01ce01f8041004a01ac02280730ba2027403a81ed0126562c65f83bf198231c45cf8cc502361f04409869b11661c0442c84e50a9d01ce01f8041008a027403a8073007e02e602080450b1e0272057c3dd031a075204ec0750126562caeb8b25157a2c8458f8163163a02562e8899e808b010402280a7012601d45e1826e808b562c0578095017226a42c7809300ea131cac58e930089025603a8095014e009434781ed007e16cc04984c72b16027465b85f7118a231c45088b311f202ec05e95d7157a01d44b28093164a258457c958b196e16cc26384df0ba22c5c58e94131c721d3442c931908da11ac2148427225e361a05ec07503da131c01f85b30126562c04e8cb70bee23144598095014e3ab426f85d1017a045420184e50aea15a463640bd80ea07b4263803f0b66024cac58cb70bee231445080a72b9e2e642ba8e39173a108c08b40bb98222b9408a8b6e817301d404980af00820b0c05c80a700d600fc2d984c709be508c1ee80bd0176305c56f8155264902f60128f45144d02ee049958b09ea07d414b839b02f102e6ade8380812b025402040af814e024c03a8bc2812b029c04980752b162e6c4c982c317860d82020c02500d60104057904080830254053806b004a137c64080cd017246347a18a3b10c64ddc02a8041124e3f9c4fd883881730334294845b01710256053802500d600fc2d98075098e03347f68c5b069e02bc04a850b02a602e67708f4f1b023d1a057c45b1ded01ae0988011025a007c086403f814e009425080af014e00fc74c8e3b067900fe035803f014e024c03a80252b1618e414d829701220f74627842a807f01ac05780a7012601d4ac5863305360a5c5e1819907ba0e8c215803f04da1f6405e9316807f029c0358297085601d4049829b07ba53243198387012601d45e180252b160f6c01f837325e253d40c5828b0b86) (ReplayFast.packedGroup 6 0x223c08d81b8812f105c78b828b1ed204cc04b810682673c5c7b4828b02663dcc2978db91aa6093c09bc08f07b504ce78b8f69025a4de47bc412d811e3dd47b4849708aa3dba093c9011c863cfa074c52d01d1046e25284ad08e63db2089cf691e2e041e01880e9848a354a04bc11101d23da2018cee51e2e046c7b480311e7e002414d82970556025c7ba83db09d620ac4478112812f3c5c7b4808f020e3de49bc828b0886025c337411b9ed208ecab68d531056223c089808f0a4e3de2089c86514ce129c9a388511ed904260c98c9a808724ac02140eb88c21cd2071c50b074100ae319802a81bb074c06e408f8156023a046c02d0119038614189fc81bf0c7c1e540dd809e04da066c97f0901000e28b8002818f05443a840c58c564bcc1fb93ce814f09b410740a596b2159a048c1eb04421c1c0ed407581f2347418b902480db00440994057838e06e407684171cdd010e05390f6804b048c07940179b5a09fc826400d925211d4002822d11fd002600480c5004a015c0a6838518fe179435386a5002e003414a81230c7208fc089400d829a002463f805709fa005c0b3806d281e070400686d5210a009438f829b0a16122c24b809100860cc403a8bd504ee354c18c9086802f015c0a680c518fe17943528009281e070c0e087d7070a5334842834d002e049a036c14d018a015c63f85e50d4a0024a0781c10fae0e14842824900da0cdc00b40578cde031400480a4804b03140048025014a19ba012c00905362e54004829b092a002414d80ad00120a6c24780c7041e002467980cd00ae52a406e92f1043a0b14012818726b216e40f740dd82da49da066c0c50012304c052800905362e5460940c580ae031415e8b3c818b2cf406e813f01ba015c15d80cd0b22031206ec0dd0012100433740dd8012037c06e8b3d040a100406240dd84ba3e9406e821c81bf015c1f882bb1f4a304a02bc05702d2015c2c6814480af2cf402b824901be0024052824480af037c59e800900ae03841d880e300b60004153836d1e2e023c18d8f7881c7002406f80a500ad0386052840080af037c59e8009210a015c3eb940f0802179403681c101c21a9400bc01703e2572a02bc0570b1a0ec202bc0df001204fc00684fd00ae31345b980010786305a06fcb3d01be31240b440df81c62cf416580df15dd038e1018591028d037e2c8820281bb164410f4009967a00241058c870d72037415e818b0b22419206ec00901ba321c56f857f01d6305206ec2a700132cf40a6800909fa52341e780dd05760af412b817b018a059408480df0219037600483cf291a053427e8b3d01ba053400484fd167a0f3c09f948d02de068c0a2857702ca067c0b980df86560a4a06ec387058e0ec412b8c23051a059460e857f0526067a004c14d167a037415e8009001a0ec409f8583137e176c13580de80132cf406e82bd058e00245b78b7916ee0f2455b8b6d02ca15fc5b58be916e1002659e80dd057a0b1c0718c3307922bc4613836b001204ec09e8c2117d23112071c0dd01c62cf415e89c701d70f245f4838501d5038e59e838701c603ae119824481c715ec0cf40dd81ba0a940a240dd829a2cf415d80dd01c60334006816281c7053459e82bb01ba164c07140df81be269a071c0c5001a042a06ecb3d0576038c07580c50792045c06e815d0af2058206ec11703c204540bf8767045e57645f480dc8233045c3b381310e3e04640ac40eb967a0aec075811b0b2215fc0af411b8af604b2075cb3d01d60a341e4817702ca2fa408d40eb8b2203ac1e4813e81d71d9c2c88be90455038e07280eb0b22038a0a6cb3d03c6080c15282bf035216440a642a5828e16440b441e384060b2c15e85c915dd052e0f081e30295043e372810f05610a6622c8f74850b0a0c142428f85de0bc400c8872851b033415e8ae4850b4bc404986bf120e24bc14d42838002098404940c382c6042c2c880c284ff2f4426141f785561d7a01ac44103ee00d213ecd3b1e6d05b636a887525e1044e0b68112804b00941d2427b804a13ba094c025025109e60b684ec84ef009467640c7804a031a138c025083109be01282d684d705b4541416b804a05aa131c025077904fe012813e80f7009403d4257804a141a125c16d148d073e01281ce83cb05b40f2423782da36c2118c16d051908be0128bb282e305b40b8419f804a067a115c02514f5088e01284d4844300942c5421f804a2b6210ec025171d083e01284c8841700945aa41af804a06ba104c16d18bd081e0b68b22840b00946044203804a21ea0ffc02505b507ee012896283f3009446d41f5804a25d20f9c16d1f7507be0128aa483db00944a641eb804a28f20f3c0251a1d077e0128cba83bb0094afc41db804a2c320ecc02514bd071e0128a8e837705b472f41b9804a138a0dbc02503f506a60128a1683470094527419b804a29820ccc02514d9063e0128a6883170094504402182da00820c3c025143905fe0128a7c82f7009453b4177804a28320b9c025149905be0128a5c82d3009452b4163804a286a0b0c0251555057e0128a9c82bb00945504159804a2a620a6c0251551052e0128a04828f00945034145804a296a0a0c025144104be0128a14825b0094509411b804a282a08bc0251431042e0128ab28213009453740ef804a2892075c0251405))) (q (q (ReplayFast.packedGroup 6 0x161c1444081a22a0c248f04039825a04e40718081014e00e20a0c23d03f104fe0ad8132804f009c1424057804e015a048c027012104f601384b68277009c49b4137804e4cf2099c02725e104b601389928257009c1384129804e2f12093c02704c5049601381ae823f009c1fa411b804e088a089c0270c2503fe01381f481af009c0f640bf804e079a05dc02703bd02e601381da8153009cabc40a7804e1e92052c027038d02760138b4e8103009c645407b804e2ef201cc0271a0d00ae05285470156218c053809d2c1a03fc03d80390b320b64052853f0156020432b802b087608ec32a408184da0024a33843d070900ae01580a50a7e02e403d82d9013a00e42a380ab0956122c0b880a70bf6142c32b843b25ba081ca9683830f52500440b808101520cc422d8c88815326c42c8826f0e1e07a459c869d194e0f046524081804e51ba015c0a50a7e02e403d82d9013a00e42a380ab0956122c0b880a70bf61c04015826d0cae10ec96e82072a5a0e0c3d480a92802205c2c689f48057009c040802b15ba2ad40a58acd15aa4bc43e083c3082902e6a86809c814f01ec05581310a8e289a052c07b0261027603d81310156151c2a2853f013a218c25584a101ba129c256826d13a20adc004409d8a8e02fa03dc0ad053606740cb8f2f08f615142a380ab07060cac251807b0941008605d809b013a123c24a803b014a0414a72853d0752008430584330a09029624a848f0136130c01d810d004e13040dd80a50492029a04ec027092a027401d848f093210842a680b90dfa020c06b40b9804e12540e384c2813b009c24c8909092a130c247808f0e7a1074176933d02260c4486691a101721684019838d013a024c148914c82271af4047411187b60522084ca7f08b6011a083cbb508b620ea074cbdf019d02ce7f28a71083602cc444860309cd033e19b828e8057009c06783d7070e2cf43ed83db0056091206bc2230985033ea4680cf1ffe1c64013866f01ae03a41078de7098503a601383870fb5035e013816b0509033e2ed8a811ffe1c5c38c82950ee64d4c19183cd070a07143aa9547065e0ada062c027037102ee0138128816718a4975890a8143009c0e781ed03b61c240f54097804e19ba04ac3010895023e7a7845b232e119422791b70726467a045c199031e050442b819a80ff0c14000400d801a0be2033c237070500de1bd82c103fd00c63b5831f012900be18f828a80073ddc78b8037026e01fc1278f7900ce3b9401780031ede00c47b48493090e376ca958f6c80ff3de40338ee50c56000c7b780311ed201fc2a1853d1ee6376c7b884871eda19e43f992bb259501fe0188f69006e38441ed406780063dbc01884951ed100de0018f6f00623da401b84951dc900de0018f6f00623da40338f6d16c600da033c0031ede00c42438f68806f124c7b94003898e3ddc001808a805b187c095821080073c5c0188f69005a023c7bc8ddb0c6a00dc0018f731eee019c7728097007a148c06280cd02060e6c0e894750c2a028403f953f18fa0822050c08f00ce3b9404b80311ed218d42638a3e812f00b47bc8ddb1ee63ddc145824f012b14c40624067806e0a440014037805a3dcc0188f691eee3ce478b862b006e3b94033828b091e3db4120808f1ef240cc6ed80b31ee1019e7bb84c7012a3c5c01981111eee18ac79c802d1ef2093c6ed809c806f3ddc78b862b1e7200b47b9802f006e0a2c0c281250642376c35e8f79011e3dd201bcf17005e00c47b48f770c563ce433d8003075e00b47b980370cb2023c7bc85f51bb6148c4228067279e3b5c46f88e501ae0c2441f88bf20660e4c9b693f91ee23dac98e86e10402099443640379e2e00bc0188f691eee3ce433d8f750d7a0e5448986b311be255411d8259107e0a748198e1b26da3dc47b58389081a18f43d986dd05ba07447a94003812e3de40188f691eee00dc7b6802d1ee6000478b838d0516000c8198f70812f131c7bb8095811e022e7ba86bd00d309cc1ed80ce806f00040168f7300623da47bb84c7091e3b9401b8f750d7a042201bc02d1ee63b940c48f770ee2131c0478f790a4617d42e788c10ffa064c045402d80623da47bb80370932023c7728f750c3e1af4034828b005a02540008183167602ea04ac0311ed202ec0188f69006e150431b84d91ea601a414584991dca3ddc78b83070c7d01a60188f6900d20c94000406980623da401b848d1eda047c7a984991dca3ddc78b83010c7d00de0188f69093200dc0188f69007a150c0349435019901a678b8ee500623da47bb863f017500de01b828b00623da47bb8f790c4e131c772802d091a3db479f81930d862e0201bc03109323da2018cf77082e00dc0348f731e2e00c40748106806f3c5c01b80010142354c6dc831b026e3de201bcf1700d23dcc1488f39006e3de4047829880d3025c20b8069012a04b478b89011ef2069c4468835261200046dc9465019902560348417022501a60998127023602547b7812702763b9404b8539080e22144468489111e20d47b6806926ea16545738f17019a4bca04ac417024e04ec04b8539098e04f404a8f17019a36e2093c4911eda125c7b78127027b025c61e811a8277105c380812d0062041a099c50f1ee1046e20b80310a4e041e20b8ee51e2e0d4c7bc8245011e55b44158a6710ca) (ReplayFast.packedGroup 6 0xc600692e2804f16a438e4001801a000418c83011df100860068f01060e3d62007c00d06360252006c031001a004c5878031001e0034009803f00b2009c01040598012500406782d4807f01e4018c00f001a004c139826d132222d40188067007e583c02c40678536003c006801304e62644136803f87fa0fec1e482ae801f00fc006801300da003a013c00d013e01cc009806705a9003e0068087007622d401f80130042003c02c8127015a50d403e818d004d003e45a803f1862003400980870042003c044849500d1022600980210522002401d810f015a12640b3854d133d01b6036809e810f00340098111007e01e6006801301d20b52036c0bf06fd019e6678019001a0cdca8a8013280624b4ad88495041a09ec0384059801a004c1d580a2807f00340098fd304e500c631b837d28aa303ca8a8541079900be177855705e1009605880b50111003601788b5001a009401580ab006208ec12480e126760c64114903680632cf40068025015600c4017957528065452012c02f004a040c151402580b222d2006c8b5006200bc0128123052a0a0404f800d157d00960178111116a00c41348227044a009495195e7015211c2012c02501bd00c601f8009116a00c40178067015628cc18d8a3480cf22d401f8031005e01e4081802b0dce01b40334079807e002445a802f13fe0c64693406d84862cf2033cc25167900fe01f8103005e0a8a01fc8b5006200bc01f80ab00b30eac4e9845b000100fe45a8031005e09b449686c0806300c4017948a806300bc45a80310012027c55f4031916a00bc1398031007e037c55f8005138500fe3198214806300bc13982690c9a22d401886f3131208d46f280250152021c01f4031805e08ec45a80df00622afc08185df000a20cc09a888b015d00c61e984cf245d00be017805928ea0f3c0184059805e040c033833900b200c422181f300d90166017806700561d7419b80590012023c01881a1034a2cf41708a9713923f943b580790165019e02c802f02ce00bc0089435034a0ad404f80e680b300bc01881a500b200ac08181451f8a01b202cc02f0062067411a82691bca0d0407986c9056900c60b3802f805e019c055803100b2026205fc33705a900c6017806701561bcc13686e5199e0cdc3f5839b01322c4c9cb840f028600c201fc03f017e4104189916e80cf00bc033809f967a091423b83da80cf019c017408788b6000a033c1d70de64e8c13940598c0e0b52018c3fb013e0ff40eb83630de6492c136837d073e13441ce402f916a00bc08382191aa62ba411d8253012e2ee2017c02f116a019c0188087012e099c45a8bb50522010424b85530f3204ec09b80d718a60f241eb837d058a07ea020c46100b100fe9a2800302aa3bfa017c0d5005e00c401f8497116a03e414581ab130100fe01788b5049e115c43c402f805e22d2018c031007e025c11d82970e0629446a9403f806222d40838781063e08a46a9804108ba00fa018c031116a021c04b80c906fa047c80b40c9916a2ed404b8267052e1c0c2a78a5101ae519c09280c500b1021e0338465010d031e05380fe80cf3bfc18f8f9a80a3094c1288002805f03e40178d1c806300c406a875d006a0844419888b0432069a018c0d5075e06f43ae8035042220cc4068031268a032406980d91fea034458d8fc31aaa3fec295831f00a2031c09080f501ee0652018c75d006a084441987fb0006093c7748f991dfe3e6c01880670e8612240aa82131c3e3e3a06ac23b012e0f6a033cf431f323ba4417884f10661fec02c849d26921cb406a8f3b05a62f7c03340319dd23e6477f8f9b00623e52077ce97237103b618f896a81cf1c0c2a440e582260ae2054c30d01d901e60048b3d00b601e2045d40118a5021606180e501ce0594077407d8a8e06c203cc097014e3d32033c29d2a7d004e0098057815604f2026d2bd08c2375a009c43f023e0e4c03380570c6a01e445a8dd105ea0bc494580130842153424c85db0bba2f0c02640798726015c45a8dd100ae02145ef8bed0932123c205406780ae04a405580970726072c08f837d0c9222d46e882f107920a6c091803b17f1015e1f68129023e051431a94e5072610fc11881cb0c9202a426b803d028e0a6c14b80670202015c11b88a900f2031202bc38307f6015c045807c828f0834052406785360a5c1e4828700cd05160e8960f17bd04a631a8128825f12d4062406b80d60842096d5b3097212d424e40a38146000202ec3ab17a5016e02d805d0191047604980e1027d046e1838f5c81c7047407140db92a2036c5a64117a57a11946e440ed86260752052c417092a029407640df925222d2064c12f0b1a045a01cc50b0071029e32f813e813f074c04f408b80221ad4064946707ca1be4740408783024222034d21500d101463b5803301be180c4be40238c9a13a41f6843f023e099c0118225009a4b94a2189f0809b021c14b4023823e008c5ef82f08047099c08f864d09d2136c0bc8175004608e4028804c8047193427483ed023e089413380230006022c24f82f30e4a11c2045c2670046000c0698c870b26062a011c64d09d2047c133808b044a076406980230e4a093a045c2250116321c32684e9009225ca045c22504ce1d9c0538c55052e0ffca0082750236022a053c0d3190e193427481b529f2)) (q (ReplayFast.packedGroup 6 0x123c814400f800a01341a3800e805f12ac00fc01b092a012a00dc273116a01e414d8297009609b4000807700aa510c00d81170c6e12a44fc806d0b520ff4033401b852e0cdc5ef801b05e200bc37b801e80f300fc232803280e3004c022403b8006116c01d4039807201c4162807880e700241be83c907ae01cc38f82c5007101e609c81dd0232042a039c08503f6038c0614039807204da035c1b30709006e177806b003500860108c5280e30a740a0400180022772037c29d0141002614e800880db07dc629406b853a09f2034c29d0121019e8038c5280cb2f0c62940638df6314a030cd0518a5012e000804a80bf0a745f2405d99ae314a02dd46718a5016614e80ba80a30a7405c404780024bf2022c0011d9d010e0008ebe80830adc629403f8002433201ec001216d00ee00090e6806f0aac62940358002430a019c0011e2500c60008ef0805b0004791402980023c9a013c0012175006e1408c52802f0004885400f8002010c123846500b90036000812b1de2027408a807a80030004007800d00a22cf2006c017001e009c45a800d003603ec51d402790c6005e00780130221003e0078001001a005c01588b5004e094c12a809719a1009e00b802b001a22d4007804704b600d4009845b14fd005e00788b5002e02ac013825304aa00c2013c017015600340168e4b04b613ea00bc00d0106094c630400f80022cf2003c05b167900160758071088e117c7d04001800209cc0098269032222d400680cd08b6036a000c8b5001a00040028007002602ac0124007801a1bb4049802b001d001645a823b004e005c0158005006600a422d8006806722d400690051aa6142c46180b68053116c0028017052200ac0138001116a08ec0068a7f006e099c014849709223a840374029801a29fc01482911a36010424588dd027625f4629876b22860a7c8ac4005804e005c01588b5000a001c006845b1995001e0068d38800b005c11d88b5004e00ac0198005001a001c8028d530a1653cc05b4007847622d40138017005600cc3ae803b116a0a842d982e1042220cc3fd87f5075e00f406986970d5a11849e1800700ca018c037805f290212240a78157266a395c1e3403b804e08ec45a8017005600cc25184a1000200ec002875d05c2084441987fb001a116c01e86ad089e371432583b9095a51cc1268061127900f60068d4280770034668845b006f00348eb830924bd00ce0068108802f009c45a823b001a005c01980ab01da167495e81390356115c184905f092e4172019c8b500020034018845b201d005e45a8001005a08ec0068017015603b42ce81bf257a04e40d584570612417c82e8fbf0d2e122482d4017916a0004016800d04da00c48078033002e115c34b804500d2129c61c402d801a020c0558c3a804f000445a800d082e004c013802b19a200b424a846100dd00b60098027007a09b401b899107f600b201bc8b50002004c013802b006e003467f40378026009c0159033007a09b40108325116a0004009823b001a3344014806b105622ac5e088b5002600d401d830925061434a7b8555006d00ee45a8035001a33442258ff301221a5c6468080806b003407740278026000445a800d187600c4019862b004e07f44178495091e4b9c022866b1871009e45a8001002600cc0068c3b004e005a019c00d2701009e0098031001a1a5c61c848708c2011200bc00d1b15000600b88b5001a0004015846500fd005e00b8659004e00cc0158035015a4c1c09881050a92125c255403587e2189432c88b504760034170886309d6289c41787cd109e0a7416882cf0d7e34d40698cca806708ec01380350cb2005c1f88625116a00348bc8a270f9a0a7416886bf12da116c02c4027802e19644c8826d004e00ac01e9033006602b49838291092a123c098841d014a0794a21827880670fec01e802d82021be479783c9052e07342fd80ca804f005c1fe88b500e612a431b81ad004e00ec1eb809b14b2092c0864027802e18dc254865904da22d411d8edd09d620ac41988ab005a01dc2b88026805b00340868555005a01e479e402d860e4124825850d29ed0096368845b00fd005e00b8659116a0094015800f0145009600b8001916a11940004017916a003400b80250056119422c9004804b005c45a846508b201b200bc417002e009424a845f00dd009600b9033007a00ac32c826d0c4a22d40068025061211947a88483188e3ee47d8857d0d7e03f4415882f052e008407892e725de3ea4a9f838905ce0c9ca968c92804b22d400b802b08ca00342258047090636147b14021852e0aac68284e1036e0f9200bc8b500e6008424c848f0522125425486250cb222d40128307002e119402c80671dea3c2478192ed0a1a22c410d4025916a08ec006846500b23be47ad803f006600b2010c659052e4f8c11d8edd09d620bc973882b01e209d445a8073095219641368625004a0c1c23280591dee019c35f92ef0dd603f4781953f07120b9c193952d089a0082012cc5307ce08ec76e84eb105e4b9c41987fb0cb209b410b88b5001a119402c8f3d1dc64bdc01286610cea19dc15487450e7e0bda03ccfe1207645940a98525011901ce312800d01da06fc95e808302721d040fe406d801a05f2034c00d0181019e0068f07060e3d7a02cc00d272900fe006811b1e09) (q (ReplayFast.packedGroup 4 0x1404b800b009600048198ddf049204cc09f803f0012010c06e802e801722d40058005012e01ac59e400b800a025c58740058022015c00880130016011c00281c90f1d001600580110092004c0028047018a016c08f88b507ae051408480510b1a0162008c01500020044136400b8016001400b8013023e22d415c81450049005e0058015853600141368001009640cc24784952051002e00580710001002e00a800f000a22d4008802304ce0684148816700150046002801104e6012c81989f900c600dc030829109c20bfc01040158032003c002801104d209b40098047002e0054056829100c6006c034812f05fd006e01e829f004d00560098015009e014c1264017800a0064007826904da004c023864b0022069424b812d05fe0194034801708b600a200cc00500560394139400f803600d40098078800b003c0028013008d003e0028057001e0014009801904ce22d400e89db008a122c00f84970aa61e3c5f080dd015a00e4017c05b13a2010200fc0ad092e007c2a9807300dd007e02d80c4803b00d400dc45b006500660028013116a093c01d845b00e9003e0028057000a0a5c14d843f023e004c45a800f04ce27940228af50e06007400c80dd00be0172007c00504d2008c46a4005916a007c139802f003609b4002800f0952) (ReplayFast.packedGroup 1 0x2001404b8007005900060028097001e04fc12488b50012031c045826104be000c06780010056029c0ad800d00620cac05e811c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29866 : (runProg 6 (evenMask 217) (s29866,get4 s29866 0) p29866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,Z6978,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4726,Z7646,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1654 u88 88),Z5306,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2515 49),(R Z6363 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z247,Z3619,Z7128,Z247⟩,⟨(R u86 Z1051 86),Z4853,(R Z7832 u118 118),(R u86 Z1051 86)⟩,⟨(R u102 Z1906 102),(R (R Z5577 u90 90) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2739 113),Z6590,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3856,(R Z7248 u82 82),(R u65 Z437 65)⟩,⟨Z1293,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1293,Z1293⟩,⟨Z2130,(R (R Z5869 u112 112) u124 124),Z2130,Z2130⟩,⟨Z2965,(R Z6739 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z686,Z4138,(R Z7515 u88 88),Z686⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5108 u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6118,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3215,(R Z6832 u68 68),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R Z7041 u82 82),(R u65 Z34 65)⟩,⟨Z940,(R Z4754 u90 90),Z7684,Z940⟩,⟨(R Z1762 u100 100),(R Z5441 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),Z6411,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3680,(R Z7170 u118 118),(R u102 Z286 102)⟩,⟨Z1141,(R Z4892 u124 124),Z1141,Z1141⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5683 u112 112),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2824 63),Z6630,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z482,Z3883,(R (R Z7288 u82 82) u118 118),Z482⟩,⟨Z1310,(R Z5009 u76 76),Z1310,Z1310⟩,⟨(R u44 Z2147 44),(R Z5994 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z6760 u68 68) u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z714,(R Z4378 u90 90),(R Z7543 u88 88),Z714⟩,⟨Z1481,Z5145,Z1481,Z1481⟩,⟨Z2326,Z6158,Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R Z6853 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z88,Z3519,(R Z7085 u88 88),Z88⟩,⟨Z973,Z4777,Z7734,Z973⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5495 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2608 49),Z6503,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3749,(R (R Z7204 u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1190,(R Z4916 u76 76),Z1190,Z1190⟩,⟨Z2027,(R Z5747 u112 112),Z2027,Z2027⟩,⟨Z2874,(R Z6667 u118 118),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z550 79),Z4006,Z7355,(R u79 Z550 79)⟩,⟨Z1381,(R (R Z5045 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2179,(R Z6027 u68 68),Z2179,Z2179⟩,⟨(R u44 Z3085 44),(R (R Z6795 u68 68) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z742 79),Z4502,Z7569,(R u79 Z742 79)⟩,⟨Z1516,(R Z5192 u124 124),Z1516,Z1516⟩,⟨Z2360,(R Z6202 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3266 63),Z6889,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z194,Z3578,Z7104,Z194⟩,⟨Z989,(R Z4814 u90 90),(R Z7768 u118 118),Z989⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5525 u90 90),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2669,Z6546,Z2669,Z2669⟩⟩,⟨⟨Z378,Z3813,(R (R Z7225 u82 82) u118 118),Z378⟩,⟨Z1256,(R Z4953 u76 76),Z1256,Z1256⟩,⟨(R u102 Z2072 102),(R Z5843 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2920 49),(R (R Z6717 u68 68) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4077 u76 76),(R Z7493 u88 88),(R u15 Z621 15)⟩,⟨Z1403,(R Z5069 u112 112),Z1403,Z1403⟩,⟨Z2230,Z6071,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z6815 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4658 u112 112),Z7609,(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5245 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2394 102),Z6284,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3321,(R Z6946 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z6994,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4737 u76 76) u90 90),Z7651,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5310 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6375 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3637,Z7134,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z4858,(R Z7852 u118 118),(R u86 Z1058 86)⟩,⟨(R u102 Z1952 102),(R (R Z5583 u90 90) u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2750 u118 118),Z6602,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R (R Z7255 u82 82) u118 118),(R u65 Z447 65)⟩,⟨Z1297,(R Z4980 u76 76),Z1297,Z1297⟩,⟨Z2135,Z5915,Z2135,Z2135⟩,⟨Z2981,(R Z6744 u68 68),Z2981,Z2981⟩⟩,⟨⟨Z691,Z4166,(R Z7521 u88 88),Z691⟩,⟨Z1447,(R Z5114 u90 90),Z1447,Z1447⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6127,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R Z3224 u118 118),(R (R Z6837 u68 68) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R Z7046 u82 82),(R u1 Z38 1)⟩,⟨Z950,Z4761,Z7693,Z950⟩,⟨(R u36 Z1772 36),Z5453,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2547 49),Z6423,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3688,(R Z7175 u82 82),(R u102 Z291 102)⟩,⟨Z1155,(R Z4898 u112 112),Z1155,Z1155⟩,⟨Z2001,(R Z5702 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2840 127),Z6642,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z492,Z3907,(R (R Z7292 u82 82) u118 118),Z492⟩,⟨Z1343,(R (R Z5032 u76 76) u112 112),Z1343,Z1343⟩,⟨(R u44 Z2151 44),(R Z5999 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),(R (R Z6765 u68 68) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z718,(R Z4410 u90 90),(R Z7549 u88 88),Z718⟩,⟨Z1496,Z5173,Z1496,Z1496⟩,⟨Z2342,(R Z6163 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z6862 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R Z7089 u88 88),(R u1 Z103 1)⟩,⟨Z977,Z4783,(R Z7739 u118 118),Z977⟩,⟨(R u36 Z1824 36),(R Z5503 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2622 113),Z6519,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,(R (R Z7209 u82 82) u88 88),(R u79 Z346 79)⟩,⟨Z1200,(R Z4920 u76 76),Z1200,Z1200⟩,⟨(R u36 Z2035 36),Z5751,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2883,(R Z6694 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z557 79),Z4030,Z7396,(R u79 Z557 79)⟩,⟨Z1390,(R (R Z5051 u76 76) u112 112),Z1390,Z1390⟩,⟨(R Z2183 u108 108),(R Z6035 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3093,(R (R Z6799 u68 68) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z746 79),Z4530,Z7578,(R u79 Z746 79)⟩,⟨(R u86 Z1528 86),(R Z5218 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2369 u38 38),(R Z6210 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3270 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3589,Z7108,(R u1 Z201 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4822 u90 90) u112 112),(R Z7794 u118 118),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1871,(R Z5531 u90 90),Z1871,Z1871⟩,⟨(R Z2695 u124 124),Z6558,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z401 u68 68),Z3823,(R Z7229 u82 82),(R Z401 u68 68)⟩,⟨Z1273,(R Z4959 u76 76),Z1273,Z1273⟩,⟨Z2095,(R Z5849 u112 112),Z2095,Z2095⟩,⟨(R u49 Z2930 49),(R Z6721 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4098 u76 76),(R (R Z7499 u88 88) u118 118),(R u79 Z645 79)⟩,⟨Z1407,(R Z5088 u90 90),Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z6087,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3185,(R Z6819 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z763 15),Z4682,Z7627,(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5261,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6310,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R Z6955 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7019,(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z4744 u76 76),(R Z7665 u118 118),(R Z887 u22 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5420 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6392 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z275,Z3645,Z7144,Z275⟩,⟨(R u86 Z1110 86),Z4880,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u102 Z1959 102),(R Z5643 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2775 u22 22),Z6615,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z459,Z3874,(R Z7264 u82 82),Z459⟩,⟨Z1301,(R (R Z4998 u76 76) u112 112),Z1301,Z1301⟩,⟨(R u44 Z2139 44),(R Z5959 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2987,(R (R Z6748 u68 68) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z696,(R Z4182 u124 124),(R Z7525 u88 88),Z696⟩,⟨Z1467,(R Z5134 u112 112),Z1467,Z1467⟩,⟨(R u44 Z2261 44),Z6135,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3229 u118 118),(R Z6841 u68 68),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R Z7052 u82 82),(R u1 Z42 1)⟩,⟨Z964,(R Z4766 u124 124),Z7698,Z964⟩,⟨Z1808,Z5461,Z1808,Z1808⟩,⟨(R u49 Z2551 49),(R Z6442 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3704,(R Z7181 u82 82),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4902,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2007,(R Z5728 u112 112),Z2007,Z2007⟩,⟨(R u127 Z2849 127),(R Z6647 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z3959 u112 112),(R Z7313 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1362,(R Z5037 u76 76),Z1362,Z1362⟩,⟨Z2155,(R Z6014 u68 68),Z2155,Z2155⟩,⟨Z3042,(R Z6772 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z726 15),(R Z4454 u112 112),(R Z7561 u88 88),(R u15 Z726 15)⟩,⟨Z1501,(R Z5183 u112 112),Z1501,Z1501⟩,⟨Z2347,(R Z6174 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z6873 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R Z7094 u88 88),(R u65 Z128 65)⟩,⟨Z981,Z4802,Z7751,Z981⟩,⟨(R u36 Z1828 36),Z5507,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2633 113),Z6530,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z359,Z3764,(R (R Z7214 u82 82) u88 88),Z359⟩,⟨(R Z1204 u22 22),(R Z4925 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2039,(R Z5824 u112 112),Z2039,Z2039⟩,⟨(R Z2906 u118 118),(R Z6703 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z579,(R Z4042 u124 124),Z7422,Z579⟩,⟨Z1395,(R Z5055 u76 76),Z1395,Z1395⟩,⟨Z2187,Z6054,Z2187,Z2187⟩,⟨(R u63 Z3140 63),(R (R Z6805 u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4546 u124 124),Z7588,(R u79 Z750 79)⟩,⟨(R u86 Z1535 86),(R Z5222 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u102 Z2379 102),(R Z6224 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3274 63),(R Z6908 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3596,(R Z7116 u118 118),(R u65 Z221 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4831,Z7816,(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1893 u38 38),(R (R Z5538 u90 90) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6563 u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3830,(R Z7235 u82 82),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z1283 u90 90),(R (R Z4964 u76 76) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2107,(R Z5857 u112 112),Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4110 u76 76),(R Z7503 u88 88),(R u79 Z657 79)⟩,⟨Z1411,Z5096,Z1411,Z1411⟩,⟨(R u44 Z2245 44),(R Z6094 u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3197,(R Z6823 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z767 15),Z4698,(R Z7632 u118 118),(R u15 Z767 15)⟩,⟨Z1606,Z5267,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6334,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3353,Z6961,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R Z7037 u82 82),(R u65 Z25 65)⟩,⟨Z922,(R (R Z4749 u76 76) u124 124),Z7674,Z922⟩,⟨(R u36 Z1726 36),(R Z5428 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2538 113),(R Z6399 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3665,(R Z7156 u118 118),(R u102 Z282 102)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4887 u124 124),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u102 Z1968 102),(R Z5650 u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6622 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z475,Z3879,(R Z7275 u82 82),Z475⟩,⟨Z1305,(R Z5005 u76 76),Z1305,Z1305⟩,⟨Z2143,(R (R Z5974 u68 68) u88 88),Z2143,Z2143⟩,⟨Z3008,(R (R Z6753 u68 68) u82 82),Z3008,Z3008⟩⟩,⟨⟨Z704,Z4242,(R Z7530 u88 88),Z704⟩,⟨Z1471,Z5140,Z1471,Z1471⟩,⟨Z2303,Z6146,Z2303,Z2303⟩,⟨(R u63 Z3242 63),(R (R Z6846 u68 68) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z7081,(R u65 Z66 65)⟩,⟨Z969,Z4771,(R Z7716 u118 118),Z969⟩,⟨(R Z1814 u100 100),(R Z5486 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6490,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3742,(R Z7190 u82 82),(R u79 Z328 79)⟩,⟨Z1181,(R (R Z4907 u76 76) u90 90),Z1181,Z1181⟩,⟨Z2016,(R Z5739 u112 112),Z2016,Z2016⟩,⟨Z2859,Z6659,Z2859,Z2859⟩⟩,⟨⟨Z512,Z3982,Z7331,Z512⟩,⟨Z1370,(R Z5041 u76 76),Z1370,Z1370⟩,⟨Z2169,(R Z6020 u68 68),Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R Z6781 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4482,(R Z7565 u88 88),(R u15 Z734 15)⟩,⟨Z1507,(R (R Z5188 u112 112) u124 124),Z1507,Z1507⟩,⟨Z2352,(R Z6190 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R (R Z6883 u68 68) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3566,Z7098,(R u36 Z159 36)⟩,⟨Z985,Z4810,Z7763,Z985⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5517 u90 90) u112 112),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2647,Z6538,Z2647,Z2647⟩⟩,⟨⟨Z370,Z3773,(R Z7218 u82 82),Z370⟩,⟨Z1236,(R Z4934 u76 76),Z1236,Z1236⟩,⟨(R u36 Z2049 36),(R Z5832 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2910 u88 88),(R Z6710 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4064 u76 76),Z7452,(R u44 Z585 44)⟩,⟨Z1399,Z5061,Z1399,Z1399⟩,⟨(R u44 Z2197 44),Z6063,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3154 127),(R Z6809 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4636 u112 112),(R Z7595 u118 118),(R u79 Z754 79)⟩,⟨Z1542,(R (R Z5231 u90 90) u112 112),Z1542,Z1542⟩,⟨(R u102 Z2383 102),(R Z6231 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6913 u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3615,Z7121,(R u65 Z232 65)⟩,⟨Z1038,Z4842,(R Z7828 u118 118),Z1038⟩,⟨(R u102 Z1899 102),(R (R Z5562 u90 90) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),Z6574,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R Z7239 u82 82),(R u1 Z414 1)⟩,⟨Z1289,(R (R Z4968 u76 76) u90 90),Z1289,Z1289⟩,⟨Z2112,(R Z5863 u112 112),Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z6735 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z669,(R Z4117 u76 76),(R Z7509 u88 88),Z669⟩,⟨Z1415,Z5101,Z1415,Z1415⟩,⟨(R u44 Z2249 44),(R Z6102 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3203,(R Z6828 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4714 u112 112) u124 124),Z7640,(R u79 Z792 79)⟩,⟨Z1631,Z5297,Z1631,Z1631⟩,⟨(R u49 Z2509 49),(R Z6350 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z6971,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R Z6980 u118 118),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4733 u76 76),Z7648,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1656 u88 88),(R Z5307 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2518 49),(R Z6366 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z249,Z3620,Z7130,Z249⟩,⟨(R u86 Z1052 86),(R Z4855 u112 112),Z7841,(R u86 Z1052 86)⟩,⟨Z1911,(R Z5580 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6592,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R Z7250 u82 82),(R u65 Z440 65)⟩,⟨Z1294,(R (R Z4976 u76 76) u90 90),Z1294,Z1294⟩,⟨Z2131,(R Z5870 u112 112),Z2131,Z2131⟩,⟨Z2972,(R Z6740 u68 68),Z2972,Z2972⟩⟩,⟨⟨Z688,Z4142,(R Z7518 u88 88),Z688⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5110 u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u44 Z2254 44),Z6119,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3216,(R Z6833 u68 68),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R Z7042 u82 82),Z35⟩,⟨Z941,Z4755,(R Z7685 u118 118),Z941⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6414,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3682,Z7171,(R u86 Z287 86)⟩,⟨Z1142,(R Z4894 u112 112),Z1142,Z1142⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5689 u112 112),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u63 Z2826 63),Z6631,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z483,Z3884,(R Z7289 u82 82),Z483⟩,⟨Z1311,(R (R Z5010 u76 76) u124 124),Z1311,Z1311⟩,⟨(R u44 Z2148 44),(R Z5995 u68 68),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3016 u90 90),(R (R Z6761 u68 68) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z715,(R Z4390 u90 90),(R (R Z7544 u88 88) u118 118),Z715⟩,⟨Z1482,(R Z5146 u124 124),Z1482,Z1482⟩,⟨Z2327,Z6159,Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R Z7086 u88 88),(R u1 Z91 1)⟩,⟨Z974,(R Z4780 u112 112),Z7735,Z974⟩,⟨(R u36 Z1821 36),Z5496,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2609 49),Z6507,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R (R Z7205 u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1191,(R (R Z4917 u76 76) u112 112),Z1191,Z1191⟩,⟨Z2028,(R (R Z5748 u112 112) u124 124),Z2028,Z2028⟩,⟨Z2875,Z6670,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z551 79),Z4018,Z7361,(R u79 Z551 79)⟩,⟨Z1382,(R (R Z5047 u76 76) u112 112),Z1382,Z1382⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨(R u44 Z3087 44),(R (R Z6796 u68 68) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4506 u124 124),Z7571,(R u79 Z743 79)⟩,⟨Z1519,(R Z5208 u90 90),Z1519,Z1519⟩,⟨Z2361,(R Z6203 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3267 63),Z6891,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3579,(R Z7105 u118 118),(R u1 Z195 1)⟩,⟨Z990,(R Z4815 u90 90),Z7779,Z990⟩,⟨(R u36 Z1837 36),(R Z5527 u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2680,Z6547,Z2680,Z2680⟩⟩,⟨⟨Z383,Z3814,(R Z7226 u82 82),Z383⟩,⟨Z1259,(R Z4954 u76 76),Z1259,Z1259⟩,⟨(R (R Z2081 u100 100) u112 112),Z5846,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2921 49),(R Z6718 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4078 u76 76),(R Z7494 u88 88),(R u15 Z622 15)⟩,⟨Z1404,Z5070,Z1404,Z1404⟩,⟨Z2235,Z6075,Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R (R Z6816 u68 68) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4662,Z7611,(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5247,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2397 u112 112),(R Z6294 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3322,(R Z6947 u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z6998,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u76 76),Z7657,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5311,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6378 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3639,(R Z7135 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),Z4876,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z1954 102),(R Z5585 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2755,Z6603,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R Z7256 u82 82),(R u65 Z449 65)⟩,⟨Z1298,(R (R Z4987 u76 76) u112 112),Z1298,Z1298⟩,⟨Z2136,(R Z5954 u68 68),Z2136,Z2136⟩,⟨Z2983,(R Z6745 u68 68),Z2983,Z2983⟩⟩,⟨⟨Z692,Z4170,(R Z7522 u88 88),Z692⟩,⟨Z1452,Z5116,Z1452,Z1452⟩,⟨(R u44 Z2258 44),Z6130,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3225 u118 118),(R Z6838 u68 68),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R Z7049 u82 82),(R u1 Z39 1)⟩,⟨Z951,Z4763,Z7694,Z951⟩,⟨(R u36 Z1773 36),Z5457,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2548 49),Z6435,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3697,(R Z7176 u82 82),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1167,(R (R Z4899 u112 112) u124 124),Z1167,Z1167⟩,⟨Z2002,(R (R Z5703 u112 112) u124 124),Z2002,Z2002⟩,⟨(R u127 Z2841 127),Z6643,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z503,(R Z3919 u90 90),(R Z7308 u88 88),Z503⟩,⟨Z1355,(R Z5033 u76 76),Z1355,Z1355⟩,⟨(R u44 Z2152 44),(R Z6002 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3031 63),(R Z6767 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z719,(R Z4418 u90 90),(R (R Z7550 u88 88) u118 118),Z719⟩,⟨Z1497,(R Z5174 u112 112),Z1497,Z1497⟩,⟨Z2343,Z6165,Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z6866 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R Z7091 u88 88),(R u1 Z104 1)⟩,⟨Z978,(R Z4799 u90 90),Z7740,Z978⟩,⟨(R u36 Z1825 36),(R (R Z5504 u112 112) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2623 113),Z6524,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z349,Z3761,(R (R Z7211 u82 82) u88 88),Z349⟩,⟨Z1201,(R Z4922 u76 76),Z1201,Z1201⟩,⟨(R u36 Z2036 36),(R Z5752 u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2884,(R Z6695 u118 118),Z2884,Z2884⟩⟩,⟨⟨(R Z562 u76 76),(R Z4034 u112 112),(R Z7404 u88 88),(R Z562 u76 76)⟩,⟨Z1392,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1392,Z1392⟩,⟨(R Z2184 u108 108),Z6042,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3124,(R (R Z6802 u68 68) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),Z4534,Z7585,(R u79 Z747 79)⟩,⟨Z1529,Z5219,Z1529,Z1529⟩,⟨(R Z2370 u38 38),(R Z6218 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3271 63),(R Z6904 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3591,Z7110,(R u1 Z206 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4823 u90 90),Z7795,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1885,(R Z5535 u90 90),Z1885,Z1885⟩,⟨(R Z2696 u100 100),Z6559,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3826,(R Z7230 u82 82),(R (R Z402 u68 68) u88 88)⟩,⟨Z1274,(R Z4960 u76 76),Z1274,Z1274⟩,⟨Z2096,Z5851,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z6728 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4100 u76 76),(R Z7500 u88 88),(R u79 Z647 79)⟩,⟨Z1408,Z5089,Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3194,(R Z6820 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z764 15),(R Z4686 u124 124),Z7629,(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5264 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6311,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R (R Z6957 u88 88) u118 118),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7034 u118 118),(R u65 Z21 65)⟩,⟨Z888,(R Z4745 u76 76),Z7670,Z888⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3651,Z7149,(R u86 Z276 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4881 u124 124),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u102 Z1961 102),(R Z5647 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6618,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z465,Z3875,(R Z7268 u82 82),Z465⟩,⟨Z1302,(R Z4999 u76 76),Z1302,Z1302⟩,⟨(R u44 Z2140 44),(R (R Z5962 u68 68) u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2989,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z697,Z4186,(R Z7527 u88 88),Z697⟩,⟨Z1468,Z5135,Z1468,Z1468⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6138,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3235 63),(R Z6842 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7055,(R u1 Z43 1)⟩,⟨Z965,Z4767,Z7702,Z965⟩,⟨Z1809,(R Z5462 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2569 113),Z6454,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3733,(R Z7184 u82 82),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R Z4903 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2009,(R Z5730 u124 124),Z2009,Z2009⟩,⟨(R u127 Z2850 127),Z6650,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3971,(R Z7316 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1363,(R (R Z5038 u76 76) u112 112),Z1363,Z1363⟩,⟨Z2156,(R Z6015 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z6775 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4458,(R (R Z7562 u88 88) u118 118),(R u15 Z727 15)⟩,⟨Z1503,(R Z5185 u124 124),Z1503,Z1503⟩,⟨Z2348,(R (R Z6178 u82 82) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R (R Z6879 u68 68) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,Z7095,(R u65 Z129 65)⟩,⟨Z982,Z4806,(R Z7752 u118 118),Z982⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5508 u124 124),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2634 113),Z6534,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z365,Z3765,(R Z7215 u82 82),Z365⟩,⟨(R Z1205 u22 22),(R Z4926 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2040,Z5827,Z2040,Z2040⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6704 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z580 44),Z4046,Z7424,(R u44 Z580 44)⟩,⟨Z1396,(R (R Z5056 u76 76) u124 124),Z1396,Z1396⟩,⟨(R Z2188 u108 108),Z6058,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6806 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4550,Z7590,(R u79 Z751 79)⟩,⟨Z1536,(R Z5223 u90 90),Z1536,Z1536⟩,⟨Z2380,(R (R Z6226 u82 82) u118 118),Z2380,Z2380⟩,⟨(R u127 Z3292 127),(R Z6909 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3602,Z7117,(R u65 Z225 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4834 u112 112),Z7820,(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1894 u38 38),(R Z5539 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z6566,Z2700,Z2700⟩⟩,⟨⟨Z406,Z3831,(R (R Z7236 u82 82) u118 118),Z406⟩,⟨(R Z1285 u90 90),(R Z4965 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2108,(R (R Z5858 u112 112) u124 124),Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6732 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4114 u76 76) u124 124),(R Z7504 u88 88),(R u79 Z658 79)⟩,⟨Z1412,(R Z5098 u112 112),Z1412,Z1412⟩,⟨(R u44 Z2246 44),(R Z6095 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3199,(R Z6825 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z768 15),Z4706,Z7633,(R u15 Z768 15)⟩,⟨Z1627,(R Z5288 u112 112),Z1627,Z1627⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6335,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,Z6968,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7038 u82 82),(R u65 Z26 65)⟩,⟨Z935,(R Z4750 u76 76),Z7677,Z935⟩,⟨(R Z1737 u38 38),(R Z5430 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2540 113),Z6402,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3666,Z7157,(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4888,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5659 u112 112),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2806,(R Z6623 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z476,Z3880,(R (R Z7276 u82 82) u118 118),Z476⟩,⟨Z1306,(R Z5006 u76 76),Z1306,Z1306⟩,⟨Z2144,(R Z5982 u68 68),Z2144,Z2144⟩,⟨(R Z3012 u124 124),(R (R Z6754 u68 68) u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z708,(R Z4354 u112 112),(R Z7532 u88 88),Z708⟩,⟨Z1478,Z5141,Z1478,Z1478⟩,⟨Z2304,Z6147,Z2304,Z2304⟩,⟨(R u63 Z3244 63),(R Z6847 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R Z7082 u88 88),(R u65 Z68 65)⟩,⟨Z970,Z4772,Z7717,Z970⟩,⟨(R Z1815 u100 100),(R Z5490 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,Z6494,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3745,(R Z7201 u82 82),(R u79 Z331 79)⟩,⟨Z1187,(R Z4908 u76 76),Z1187,Z1187⟩,⟨Z2022,Z5740,Z2022,Z2022⟩,⟨Z2860,Z6662,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z518 15),(R Z3994 u90 90),Z7340,(R u15 Z518 15)⟩,⟨Z1371,(R Z5042 u76 76),Z1371,Z1371⟩,⟨Z2170,(R (R Z6022 u68 68) u118 118),Z2170,Z2170⟩,⟨(R u127 Z3063 127),(R Z6783 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4486,(R (R Z7566 u88 88) u118 118),(R u15 Z737 15)⟩,⟨Z1510,(R Z5189 u112 112),Z1510,Z1510⟩,⟨Z2354,(R Z6194 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R Z6884 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3572,Z7099,(R u36 Z160 36)⟩,⟨Z986,(R Z4811 u124 124),(R Z7764 u118 118),Z986⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5519 u90 90) u124 124),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u36 Z2664 36),Z6539,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z372,Z3774,(R Z7220 u82 82),Z372⟩,⟨Z1241,(R (R Z4935 u76 76) u124 124),Z1241,Z1241⟩,⟨Z2050,(R (R Z5833 u112 112) u124 124),Z2050,Z2050⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6711 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z586,(R (R Z4066 u76 76) u90 90),Z7471,Z586⟩,⟨Z1400,Z5062,Z1400,Z1400⟩,⟨(R u44 Z2198 44),Z6066,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3162 127),(R Z6810 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4638,Z7596,(R u79 Z755 79)⟩,⟨(R u86 Z1546 86),(R Z5232 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u102 Z2391 102),Z6246,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3317,(R Z6914 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3616,Z7125,(R u65 Z233 65)⟩,⟨(R Z1045 u22 22),(R Z4845 u112 112),Z7829,(R Z1045 u22 22)⟩,⟨(R u102 Z1900 102),(R (R Z5568 u90 90) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2707 49),Z6575,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R Z7241 u82 82),(R u1 Z415 1)⟩,⟨Z1290,(R (R Z4972 u76 76) u90 90),Z1290,Z1290⟩,⟨Z2113,(R (R Z5864 u112 112) u124 124),Z2113,Z2113⟩,⟨(R u113 Z2956 113),(R Z6736 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z671,(R Z4118 u76 76),(R (R Z7510 u88 88) u118 118),Z671⟩,⟨Z1420,(R Z5102 u90 90),Z1420,Z1420⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6103 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3209,(R Z6829 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4716 u112 112) u124 124),Z7642,(R (R Z810 u76 76) u112 112)⟩,⟨Z1644,(R Z5299 u112 112),Z1644,Z1644⟩,⟨(R u49 Z2510 49),(R Z6354 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z6972,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3397,Z6981,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4734 u76 76),Z7649,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1657 u88 88),(R (R Z5308 u112 112) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2524 49),(R Z6370 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z3632,Z7131,Z258⟩,⟨(R u86 Z1053 86),Z4856,(R Z7849 u118 118),(R u86 Z1053 86)⟩,⟨Z1923,(R (R Z5581 u90 90) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6594 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R Z7253 u82 82),(R u65 Z441 65)⟩,⟨Z1295,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1295,Z1295⟩,⟨Z2133,(R (R Z5871 u112 112) u124 124),Z2133,Z2133⟩,⟨Z2977,(R Z6741 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z689,Z4146,(R Z7519 u88 88),Z689⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5111 u90 90) u112 112),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u44 Z2255 44),Z6122,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3219,(R Z6835 u68 68),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R Z7043 u82 82),(R u1 Z36 1)⟩,⟨Z948,Z4756,Z7688,Z948⟩,⟨(R u36 Z1770 36),(R Z5450 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2545 49),Z6418,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3684,(R Z7172 u118 118),(R u102 Z288 102)⟩,⟨Z1153,(R Z4896 u124 124),Z1153,Z1153⟩,⟨Z1977,(R Z5698 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6638,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z484,Z3885,(R (R Z7290 u82 82) u118 118),Z484⟩,⟨Z1314,(R Z5011 u76 76),Z1314,Z1314⟩,⟨(R u44 Z2149 44),(R Z5996 u68 68),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R (R Z6762 u68 68) u82 82) u118 118),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z716,(R Z4402 u90 90),(R Z7545 u88 88),Z716⟩,⟨Z1491,Z5147,Z1491,Z1491⟩,⟨Z2331,Z6160,Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R Z6855 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R Z7087 u88 88),(R u1 Z92 1)⟩,⟨Z975,Z4781,Z7737,Z975⟩,⟨(R u36 Z1822 36),(R Z5497 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2610 49),Z6510,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R (R Z7207 u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1192,(R Z4918 u76 76),Z1192,Z1192⟩,⟨Z2029,(R Z5749 u112 112),Z2029,Z2029⟩,⟨Z2878,Z6690,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z555 79),Z4022,Z7380,(R u79 Z555 79)⟩,⟨Z1388,(R (R Z5049 u76 76) u124 124),Z1388,Z1388⟩,⟨Z2181,Z6031,Z2181,Z2181⟩,⟨(R u44 Z3088 44),(R (R Z6797 u68 68) u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z744 79),Z4510,Z7574,(R u79 Z744 79)⟩,⟨(R Z1522 u22 22),Z5211,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2364,(R Z6206 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3268 63),Z6898,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3582,Z7106,(R u1 Z199 1)⟩,⟨Z995,(R Z4818 u90 90),(R Z7780 u118 118),Z995⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5528 u90 90) u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2686,Z6554,Z2686,Z2686⟩⟩,⟨⟨Z394,Z3816,(R Z7227 u82 82),Z394⟩,⟨Z1260,(R Z4955 u76 76),Z1260,Z1260⟩,⟨Z2083,(R Z5847 u112 112),Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R Z6719 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4079 u76 76),(R Z7497 u88 88),(R u15 Z630 15)⟩,⟨Z1405,(R Z5071 u124 124),Z1405,Z1405⟩,⟨(R Z2236 u108 108),Z6079,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,(R Z6817 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z761 15),(R Z4678 u112 112),Z7615,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5254 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨Z3323,(R Z6948 u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R Z6999 u118 118),(R u1 Z18 1)⟩,⟨(R Z885 u22 22),(R Z4739 u76 76),(R Z7658 u118 118),(R Z885 u22 22)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5312 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6386 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3641,Z7136,(R (R Z272 u22 22) u38 38)⟩,⟨Z1064,Z4877,Z1064,Z1064⟩,⟨(R u102 Z1955 102),(R Z5606 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2764,Z6607,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R Z7258 u82 82),(R u65 Z450 65)⟩,⟨Z1299,(R Z4988 u76 76),Z1299,Z1299⟩,⟨(R u44 Z2137 44),(R Z5955 u68 68),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2984,(R (R Z6746 u68 68) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z694,(R Z4174 u112 112),(R Z7523 u88 88),Z694⟩,⟨Z1464,(R Z5123 u112 112),Z1464,Z1464⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6131,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R Z3227 u118 118),(R Z6839 u68 68),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7050 u82 82),(R u1 Z40 1)⟩,⟨Z960,(R Z4764 u112 112),(R Z7695 u118 118),Z960⟩,⟨Z1783,Z5458,Z1783,Z1783⟩,⟨(R u49 Z2549 49),Z6438,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3701,(R Z7177 u82 82),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1168,(R Z4900 u112 112),Z1168,Z1168⟩,⟨Z2004,(R Z5704 u112 112),Z2004,Z2004⟩,⟨(R u127 Z2846 127),Z6644,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3931,(R Z7309 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1356,(R (R Z5034 u76 76) u124 124),Z1356,Z1356⟩,⟨Z2153,(R Z6003 u68 68),Z2153,Z2153⟩,⟨(R u63 Z3036 63),(R Z6768 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z720,Z4426,(R Z7553 u88 88),Z720⟩,⟨Z1499,Z5175,Z1499,Z1499⟩,⟨Z2344,Z6166,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R (R Z6867 u68 68) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R Z7092 u88 88),(R u65 Z126 65)⟩,⟨Z979,Z4800,Z7748,Z979⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5505 u112 112),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2624 113),(R Z6526 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z353,Z3762,(R (R Z7212 u82 82) u88 88),Z353⟩,⟨Z1202,(R (R Z4923 u76 76) u90 90),Z1202,Z1202⟩,⟨(R u36 Z2037 36),(R Z5819 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2891,Z6698,Z2891,Z2891⟩⟩,⟨⟨(R u44 Z569 44),(R Z4036 u112 112),(R Z7408 u88 88),(R u44 Z569 44)⟩,⟨Z1393,(R (R Z5053 u76 76) u112 112),Z1393,Z1393⟩,⟨(R Z2185 u108 108),(R Z6046 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6803 u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u112 112),(R Z7586 u118 118),(R u79 Z748 79)⟩,⟨Z1530,(R Z5220 u124 124),Z1530,Z1530⟩,⟨(R Z2372 u38 38),(R Z6219 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3272 63),(R Z6905 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3593,Z7111,(R u1 Z211 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4825 u90 90),Z7800,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1886,(R Z5536 u90 90),Z1886,Z1886⟩,⟨(R (R Z2697 u100 100) u124 124),Z6560,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),Z3827,(R Z7231 u82 82),(R Z403 u88 88)⟩,⟨Z1280,(R (R Z4962 u76 76) u112 112),Z1280,Z1280⟩,⟨Z2104,(R Z5853 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R (R Z6729 u68 68) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4106 u76 76) u112 112),(R Z7501 u88 88),(R u79 Z648 79)⟩,⟨Z1409,Z5090,Z1409,Z1409⟩,⟨Z2241,Z6091,Z2241,Z2241⟩,⟨Z3195,(R Z6821 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z765 15),(R Z4694 u112 112),(R Z7630 u118 118),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5265,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6314,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z6958 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7035,(R u65 Z22 65)⟩,⟨(R Z889 u22 22),(R (R Z4747 u76 76) u112 112),(R Z7671 u118 118),(R Z889 u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5425 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3654,Z7151,(R u102 Z277 102)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4885 u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u102 Z1963 102),(R (R Z5648 u112 112) u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6619,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z471,Z3877,(R Z7269 u82 82),Z471⟩,⟨Z1303,(R (R Z5000 u76 76) u124 124),Z1303,Z1303⟩,⟨Z2141,(R (R Z5963 u68 68) u82 82),Z2141,Z2141⟩,⟨Z2990,(R (R Z6751 u68 68) u82 82),Z2990,Z2990⟩⟩,⟨⟨Z702,Z4194,(R Z7528 u88 88),Z702⟩,⟨Z1469,(R Z5136 u124 124),Z1469,Z1469⟩,⟨Z2295,Z6139,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z6844 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7067,(R u1 Z44 1)⟩,⟨Z966,Z4769,Z7709,Z966⟩,⟨(R Z1812 u100 100),Z5463,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),Z6458,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3735,(R Z7185 u82 82),(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),(R Z4904 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2010,(R Z5734 u112 112),Z2010,Z2010⟩,⟨(R u127 Z2852 127),Z6651,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z3974 u76 76),(R Z7317 u88 88),(R Z510 u90 90)⟩,⟨Z1364,(R Z5039 u76 76),Z1364,Z1364⟩,⟨Z2167,(R Z6018 u68 68),Z2167,Z2167⟩,⟨(R u127 Z3057 127),(R Z6776 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4462 u124 124),(R Z7563 u88 88),(R u15 Z730 15)⟩,⟨Z1504,Z5186,Z1504,Z1504⟩,⟨Z2349,(R Z6182 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3259 127),(R (R Z6881 u68 68) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z7096,(R u65 Z130 65)⟩,⟨Z983,Z4807,Z7753,Z983⟩,⟨(R u36 Z1830 36),(R Z5510 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2635 113),Z6535,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z366,Z3769,(R Z7216 u82 82),Z366⟩,⟨(R Z1208 u22 22),(R Z4932 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u36 Z2047 36),(R Z5828 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6706,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4050 u76 76),Z7431,(R u44 Z581 44)⟩,⟨Z1397,Z5058,Z1397,Z1397⟩,⟨Z2189,Z6061,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6807 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4630,Z7593,(R u79 Z752 79)⟩,⟨(R u86 Z1540 86),(R Z5224 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2381,(R (R Z6227 u82 82) u118 118),Z2381,Z2381⟩,⟨(R u127 Z3294 127),(R Z6910 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3613,Z7118,(R u65 Z226 65)⟩,⟨Z1023,(R Z4836 u124 124),(R Z7821 u118 118),Z1023⟩,⟨(R Z1896 u38 38),(R (R Z5540 u90 90) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2701 49),Z6567,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R Z7237 u82 82),(R u1 Z408 1)⟩,⟨(R Z1286 u90 90),(R (R Z4966 u76 76) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2109,(R Z5859 u112 112),Z2109,Z2109⟩,⟨(R u113 Z2952 113),(R Z6733 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4115 u76 76) u124 124),(R Z7505 u88 88),(R u79 Z659 79)⟩,⟨Z1413,Z5099,Z1413,Z1413⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6098,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3200,(R Z6826 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z786 79),(R Z4710 u112 112),Z7636,(R u79 Z786 79)⟩,⟨Z1629,(R Z5294 u112 112),Z1629,Z1629⟩,⟨(R u44 Z2465 44),Z6338,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3357,(R Z6969 u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R (R Z7039 u82 82) u88 88),(R u65 Z28 65)⟩,⟨Z938,Z4751,Z7682,Z938⟩,⟨(R u102 Z1755 102),Z5432,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2541,Z6406,Z2541,Z2541⟩⟩,⟨⟨Z284,Z3668,Z7162,Z284⟩,⟨Z1129,(R Z4890 u112 112),Z1129,Z1129⟩,⟨(R (R u102 Z1973 102) u118 118),Z5660,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z2814 63),Z6626,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z478,Z3881,(R Z7277 u82 82),Z478⟩,⟨Z1307,(R Z5007 u76 76),Z1307,Z1307⟩,⟨Z2145,(R Z5990 u68 68),Z2145,Z2145⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6755 u68 68) u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z709,(R Z4356 u112 112),(R Z7536 u88 88),Z709⟩,⟨Z1479,Z5142,Z1479,Z1479⟩,⟨Z2318,Z6154,Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z6849 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R Z7083 u88 88),(R u65 Z70 65)⟩,⟨Z971,Z4773,Z7727,Z971⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6495,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3746,(R (R Z7202 u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1188,(R Z4910 u76 76),Z1188,Z1188⟩,⟨Z2024,(R Z5741 u124 124),Z2024,Z2024⟩,⟨Z2871,Z6663,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z519 15),Z3998,Z7350,(R u15 Z519 15)⟩,⟨Z1375,(R (R Z5043 u76 76) u112 112),Z1375,Z1375⟩,⟨Z2171,(R (R Z6023 u68 68) u118 118),Z2171,Z2171⟩,⟨(R Z3068 u124 124),(R (R Z6793 u68 68) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z739 15),Z4494,Z7567,(R u15 Z739 15)⟩,⟨Z1512,(R Z5190 u124 124),Z1512,Z1512⟩,⟨Z2355,(R Z6195 u82 82),Z2355,Z2355⟩,⟨Z3264,(R Z6887 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3574,Z7100,(R u36 Z161 36)⟩,⟨Z987,Z4812,Z7765,Z987⟩,⟨(R u36 Z1834 36),(R Z5520 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2666 36),Z6542,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z375,Z3794,(R Z7223 u82 82),Z375⟩,⟨Z1242,(R Z4936 u76 76),Z1242,Z1242⟩,⟨(R u102 Z2059 102),(R Z5834 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2912,(R Z6713 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z618,(R Z4070 u76 76),(R Z7489 u88 88),Z618⟩,⟨Z1401,Z5066,Z1401,Z1401⟩,⟨Z2205,Z6067,Z2205,Z2205⟩,⟨(R u127 Z3163 127),(R Z6811 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4645,Z7602,(R u79 Z757 79)⟩,⟨(R Z1549 u90 90),Z5236,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u102 Z2392 102),Z6255,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3318,(R (R Z6915 u82 82) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3617,(R Z7126 u118 118),(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),(R Z4847 u124 124),(R Z7830 u118 118),(R Z1046 u22 22)⟩,⟨(R u102 Z1901 102),(R Z5569 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),Z6586,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R Z7245 u82 82),(R u1 Z426 1)⟩,⟨Z1291,(R (R Z4973 u76 76) u90 90),Z1291,Z1291⟩,⟨Z2115,(R Z5865 u112 112),Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R Z6737 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z680,(R Z4119 u76 76),(R Z7511 u88 88),Z680⟩,⟨Z1425,(R Z5103 u90 90),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6110,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3210,(R Z6830 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z811,(R Z4718 u112 112),Z7643,Z811⟩,⟨Z1645,(R Z5301 u124 124),Z1645,Z1645⟩,⟨(R u49 Z2511 49),(R Z6358 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,Z6973,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z6991,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4736 u76 76),(R Z7650 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6371 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3635,Z7133,(R Z269 u38 38)⟩,⟨(R u86 Z1057 86),(R Z4857 u124 124),Z7850,(R u86 Z1057 86)⟩,⟨(R u102 Z1951 102),(R (R (R Z5582 u90 90) u112 112) u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2745 113),Z6598,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R Z7254 u82 82),(R u65 Z446 65)⟩,⟨Z1296,(R (R Z4978 u76 76) u90 90),Z1296,Z1296⟩,⟨Z2134,(R Z5872 u124 124),Z2134,Z2134⟩,⟨Z2978,(R Z6742 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z690,Z4158,(R (R Z7520 u88 88) u118 118),Z690⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5112 u90 90),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6126,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3222,(R Z6836 u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R Z7044 u82 82),(R u1 Z37 1)⟩,⟨Z949,Z4757,Z7690,Z949⟩,⟨(R u36 Z1771 36),(R Z5452 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2546 49),Z6422,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3686,(R (R Z7174 u82 82) u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1154,Z4897,Z1154,Z1154⟩,⟨Z1998,Z5701,Z1998,Z1998⟩,⟨(R u127 Z2837 127),Z6639,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z485,Z3886,(R Z7291 u82 82),Z485⟩,⟨Z1341,(R Z5030 u76 76),Z1341,Z1341⟩,⟨(R u44 Z2150 44),(R Z5998 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,(R (R Z6763 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z717,(R (R Z4406 u90 90) u112 112),(R Z7548 u88 88),Z717⟩,⟨Z1495,(R Z5168 u112 112),Z1495,Z1495⟩,⟨Z2341,(R Z6162 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R (R Z6861 u68 68) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,(R Z7088 u88 88),(R u1 Z102 1)⟩,⟨Z976,(R Z4782 u124 124),Z7738,Z976⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5499 u112 112),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2621 113),Z6518,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,(R (R Z7208 u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1199,(R (R Z4919 u76 76) u124 124),Z1199,Z1199⟩,⟨Z2030,(R Z5750 u124 124),Z2030,Z2030⟩,⟨Z2880,Z6692,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z556 79),Z4026,(R Z7395 u118 118),(R u79 Z556 79)⟩,⟨Z1389,(R Z5050 u76 76),Z1389,Z1389⟩,⟨Z2182,(R Z6034 u82 82),Z2182,Z2182⟩,⟨(R u44 Z3091 44),(R (R Z6798 u68 68) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z745 79),Z4522,Z7577,(R u79 Z745 79)⟩,⟨(R Z1525 u22 22),Z5215,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2367,(R Z6207 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z6900,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3585,Z7107,(R u1 Z200 1)⟩,⟨Z1005,(R Z4819 u90 90),Z7781,Z1005⟩,⟨(R u36 Z1841 36),(R Z5529 u90 90),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6555,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3817,(R Z7228 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨Z1261,(R Z4958 u76 76),Z1261,Z1261⟩,⟨Z2084,(R (R Z5848 u112 112) u124 124),Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R Z6720 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4080 u76 76),(R Z7498 u88 88),(R u15 Z634 15)⟩,⟨Z1406,Z5072,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z6086,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,(R Z6818 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),(R Z4680 u112 112),Z7617,(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5256 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6306,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R Z6949 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,Z7000,(R u65 Z19 65)⟩,⟨(R Z886 u22 22),(R Z4740 u76 76),Z7659,(R Z886 u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6390 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3642,Z7142,(R (R Z273 u22 22) u38 38)⟩,⟨Z1075,(R Z4879 u112 112),Z1075,Z1075⟩,⟨(R u102 Z1957 102),(R Z5628 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),Z6614,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R Z7262 u82 82),(R u65 Z452 65)⟩,⟨Z1300,(R (R Z4989 u76 76) u124 124),Z1300,Z1300⟩,⟨(R u44 Z2138 44),(R Z5958 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2986,(R Z6747 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z695,Z4178,(R Z7524 u88 88),Z695⟩,⟨Z1465,Z5127,Z1465,Z1465⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6134,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R Z3228 u118 118),(R Z6840 u68 68),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R (R Z7051 u82 82) u118 118),(R u1 Z41 1)⟩,⟨Z961,Z4765,Z7696,Z961⟩,⟨Z1791,(R Z5460 u112 112),Z1791,Z1791⟩,⟨(R u49 Z2550 49),Z6440,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z300,Z3703,(R Z7178 u82 82),Z300⟩,⟨Z1174,(R Z4901 u124 124),Z1174,Z1174⟩,⟨Z2006,(R Z5705 u124 124),Z2006,Z2006⟩,⟨(R u127 Z2847 127),(R Z6646 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z507 u76 76),Z3943,(R Z7310 u88 88),(R Z507 u76 76)⟩,⟨Z1361,(R Z5035 u76 76),Z1361,Z1361⟩,⟨Z2154,(R Z6006 u68 68),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z6769 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z721,Z4438,(R (R Z7555 u88 88) u118 118),Z721⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨Z2345,Z6167,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z6868 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R (R Z7093 u88 88) u118 118),(R u65 Z127 65)⟩,⟨Z980,Z4801,Z7750,Z980⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5506 u124 124),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2632 113),(R Z6527 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z356,Z3763,(R (R (R Z7213 u82 82) u88 88) u118 118),Z356⟩,⟨(R Z1203 u22 22),(R Z4924 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2038,Z5820,Z2038,Z2038⟩,⟨Z2902,(R Z6702 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u44 Z574 44),Z4038,Z7416,(R u44 Z574 44)⟩,⟨Z1394,(R (R Z5054 u76 76) u124 124),Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z6050,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4542,Z7587,(R u79 Z749 79)⟩,⟨(R u86 Z1534 86),Z5221,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2374 u38 38),(R Z6223 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3273 63),(R Z6907 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3595,Z7114,(R u1 Z213 1)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4827,(R Z7815 u118 118),(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z1892 u38 38),(R Z5537 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6562 u118 118),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3829,(R Z7234 u82 82),(R (R Z404 u68 68) u88 88)⟩,⟨(R Z1282 u90 90),(R Z4963 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2105,(R Z5855 u124 124),Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R Z6730 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4108 u76 76) u112 112),(R Z7502 u88 88),(R u79 Z656 79)⟩,⟨Z1410,Z5091,Z1410,Z1410⟩,⟨(R u44 Z2243 44),Z6092,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3196,(R Z6822 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z766 15),(R Z4696 u112 112),Z7631,(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5266 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6323,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z6959,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R Z7036 u118 118),(R u65 Z24 65)⟩,⟨Z917,(R Z4748 u76 76),Z7672,Z917⟩,⟨Z1712,(R (R Z5427 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R Z6398 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3661,Z7155,(R u86 Z281 86)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4886,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u102 Z1965 102),(R Z5649 u112 112),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6620,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z472,Z3878,(R Z7274 u82 82),Z472⟩,⟨Z1304,(R Z5004 u76 76),Z1304,Z1304⟩,⟨Z2142,(R Z5968 u68 68),Z2142,Z2142⟩,⟨Z2997,(R (R Z6752 u68 68) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z703,Z4210,(R (R Z7529 u88 88) u118 118),Z703⟩,⟨Z1470,Z5137,Z1470,Z1470⟩,⟨Z2300,Z6143,Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z6845 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7069,(R u1 Z45 1)⟩,⟨Z967,(R Z4770 u90 90),Z7715,Z967⟩,⟨(R Z1813 u100 100),(R Z5484 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2575 113),Z6484,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R Z7187 u82 82),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z4906 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2015,Z5735,Z2015,Z2015⟩,⟨Z2855,Z6658,Z2855,Z2855⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3978,(R Z7319 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1369,(R (R Z5040 u76 76) u124 124),Z1369,Z1369⟩,⟨Z2168,(R Z6019 u68 68),Z2168,Z2168⟩,⟨(R u127 Z3061 127),(R Z6778 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4470,(R (R Z7564 u88 88) u118 118),(R u15 Z731 15)⟩,⟨Z1506,(R Z5187 u112 112),Z1506,Z1506⟩,⟨Z2351,(R Z6186 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z6882 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z158,Z3564,Z7097,Z158⟩,⟨Z984,(R Z4809 u112 112),Z7758,Z984⟩,⟨(R u36 Z1831 36),(R Z5514 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2636 113),Z6537,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z369,Z3771,(R Z7217 u82 82),Z369⟩,⟨Z1235,(R (R Z4933 u76 76) u112 112),Z1235,Z1235⟩,⟨(R u36 Z2048 36),Z5831,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6708,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4062 u76 76),Z7445,(R u44 Z583 44)⟩,⟨Z1398,(R Z5059 u90 90),Z1398,Z1398⟩,⟨(R u44 Z2191 44),Z6062,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3153 127),(R Z6808 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4634 u112 112),Z7594,(R u79 Z753 79)⟩,⟨(R u86 Z1541 86),(R Z5229 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u102 Z2382 102),(R Z6230 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3299 127),(R Z6911 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3614,Z7120,(R u65 Z227 65)⟩,⟨Z1037,Z4838,Z7827,Z1037⟩,⟨Z1897,(R Z5541 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2705 49),Z6570,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3842,(R Z7238 u82 82),(R u1 Z411 1)⟩,⟨Z1287,(R (R Z4967 u76 76) u90 90),Z1287,Z1287⟩,⟨Z2110,(R Z5860 u124 124),Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R (R Z6734 u68 68) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4116 u76 76) u124 124),(R Z7508 u88 88),(R u79 Z660 79)⟩,⟨Z1414,(R Z5100 u124 124),Z1414,Z1414⟩,⟨(R u44 Z2248 44),Z6099,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3201,(R (R Z6827 u68 68) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z787 79),(R Z4712 u112 112),Z7639,(R u79 Z787 79)⟩,⟨Z1630,(R Z5296 u124 124),Z1630,Z1630⟩,⟨Z2478,Z6340,Z2478,Z2478⟩,⟨Z3372,Z6970,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7040 u82 82),(R u65 Z31 65)⟩,⟨Z939,Z4753,(R Z7683 u118 118),Z939⟩,⟨(R u102 Z1756 102),(R Z5439 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3670,Z7169,(R u86 Z285 86)⟩,⟨Z1130,Z4891,Z1130,Z1130⟩,⟨(R (R u102 Z1974 102) u118 118),Z5662,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z2815 63),Z6627,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z481,Z3882,(R Z7287 u82 82),Z481⟩,⟨Z1308,(R (R Z5008 u76 76) u112 112),Z1308,Z1308⟩,⟨Z2146,(R Z5991 u68 68),Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6757 u68 68) u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z710,(R Z4362 u124 124),(R (R Z7537 u88 88) u118 118),Z710⟩,⟨Z1480,(R Z5144 u112 112),Z1480,Z1480⟩,⟨Z2319,Z6155,Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z6852 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3517,(R Z7084 u88 88),(R (R Z87 u68 68) u82 82)⟩,⟨Z972,Z4776,(R Z7730 u118 118),Z972⟩,⟨(R u36 Z1819 36),(R Z5492 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2607 49),Z6502,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3747,(R (R Z7203 u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1189,(R Z4915 u76 76),Z1189,Z1189⟩,⟨Z2025,(R Z5743 u112 112),Z2025,Z2025⟩,⟨Z2872,Z6664,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z531 15),Z4002,Z7352,(R u15 Z531 15)⟩,⟨Z1376,(R Z5044 u76 76),Z1376,Z1376⟩,⟨Z2172,(R Z6026 u68 68),Z2172,Z2172⟩,⟨(R u44 Z3079 44),(R (R Z6794 u68 68) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4498 u112 112),Z7568,(R u15 Z741 15)⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨Z2358,(R Z6198 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z6888,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z162,Z3575,Z7103,Z162⟩,⟨Z988,(R Z4813 u90 90),Z7767,Z988⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5521 u90 90),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2667 36),Z6543,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z377,Z3810,(R Z7224 u82 82),Z377⟩,⟨Z1248,(R (R Z4952 u76 76) u90 90),Z1248,Z1248⟩,⟨(R u102 Z2060 102),(R Z5839 u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2914 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4074 u76 76),(R Z7491 u88 88),(R u15 Z619 15)⟩,⟨Z1402,Z5068,Z1402,Z1402⟩,⟨Z2229,Z6070,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z6812 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z758,Z4646,Z7604,Z758⟩,⟨Z1553,(R Z5243 u112 112),Z1553,Z1553⟩,⟨Z2393,Z6267,Z2393,Z2393⟩,⟨Z3320,(R Z6916 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3618,Z7127,(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z4852,Z7831,(R Z1048 u22 22)⟩,⟨(R u102 Z1905 102),(R (R Z5573 u90 90) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2738 113),Z6587,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R Z7247 u82 82),(R u65 Z434 65)⟩,⟨Z1292,(R (R Z4974 u76 76) u90 90),Z1292,Z1292⟩,⟨Z2121,(R Z5868 u124 124),Z2121,Z2121⟩,⟨Z2961,(R Z6738 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z683,(R Z4134 u90 90),(R Z7512 u88 88),Z683⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5104 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2252 44),(R Z6114 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3213,(R Z6831 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4722 u124 124),Z7645,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),(R Z5303 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2514 49),(R Z6362 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,Z6975,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29866 ok29866)
