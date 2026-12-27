import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 7305739396888977145876) (lf 57349)) (node (lf 1324114369164197927) (lf 7084333429808762830864) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14698504331) (lf 14227767348) (lf 14698504331) (lf 14698504331)) (node (lf 13429788191944845590572) (lf 1004418177033715754) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 8707836071577133973542) (lf 11476787339)) (node (lf 3154468903) (lf 105557411659800) (lf 3154468903) (lf 3154468903)) (node (lf 133605361361107) (lf 9298167925027583557696) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980418773) (lf 1004417079266902084) (lf 16980418773) (lf 16980418773))) (node (node (lf 46730922074117) (lf 981879287706239020) (lf 8707773031077955321912) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 7822239228152575868956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 860288693024784392) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 129749620613212) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 15033720928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 8265006130714777223212) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 860278798225293332) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 936846584397053964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3211609) (lf 7674728321559367811092) (lf 1204363)) (node (lf 15570616456) (lf 8264961079325340647440) (lf 15570616456) (lf 15570616456)) (node (lf 61028197556295) (lf 1080987063388209204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484269) (lf 936846585403932722) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301723147) (lf 1135014318145765392) (lf 7674755355251759988778) (lf 5301723147)) (node (lf 7583834159) (lf 1008911876090232856) (lf 7583834159) (lf 7583834159)) (node (lf 46734814781461) (lf 138552827412566) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577798361) (lf 1004417079401119814) (lf 16577798361) (lf 16577798361))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 7969876248729490063420) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 131951865233436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 74773166784520) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 7674512142180183867400) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 1080980469741125716) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 8265105209906579554348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 891794096455729172) (lf 15638241477) (lf 15638241477)) (node (lf 3260711) (lf 972880879511109644) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 936830092528189460) (lf 10000343173)) (node (lf 129205167055019) (lf 8043708236831480463376) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 8265105215404137693238) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1004418177973239864) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 7674692309255023198258) (lf 44531361882121)) (node (lf 133602945163411) (lf 981902372551442456) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1044946177043005514) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846101) (lf 13087719478) (lf 7969885260326791331908) (lf 48932092846101)) (node (lf 35738222026805) (lf 783720896652492844) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 105015708942348) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 882780299929878536) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140627507527822) (lf 1135039058432458864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459212463387459588) (lf 105564793733166) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15503777959) (lf 1044957719029415956) (lf 15503777959) (lf 15503777959)) (node (lf 3277113) (lf 945866977925742604) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 7674674288259443916838) (lf 13356032135)) (node (lf 368653) (lf 981870486713761816) (lf 368653) (lf 368653)) (node (lf 15101206673) (lf 119859653066816) (lf 15101206673) (lf 15101206673)) (node (lf 1990771) (lf 945860937725395004) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 1134996726765027356) (lf 846777891189915704) (lf 5570453523)) (node (lf 31339772698647) (lf 8855211860285916020764) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 9298239996915272777818) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227553852) (lf 1062972121565462608) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12550643867) (lf 1080966176089964602) (lf 945864779573641286) (lf 12550643867)) (node (lf 33538661785629) (lf 1135001672419278892) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 115461539381260) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 1044916484389896204) (lf 3195149) (lf 3195149))) (node (node (lf 12953329809) (lf 7822122127965194256400) (lf 12953329809) (lf 12953329809)) (node (lf 127008023044231) (lf 12214255668) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266891) (lf 1004413778718703654) (lf 8255266891) (lf 8255266891)) (node (lf 3260741) (lf 1062977062656868364) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 7969822183543728963604) (lf 155655)) (node (lf 11745419399) (lf 8855220860888101011472) (lf 11745419399) (lf 11745419399)) (node (lf 14027415749) (lf 16107044916) (lf 14027415749) (lf 14027415749)) (node (lf 132507057873069) (lf 1062954526829281322) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 13087408144) (lf 7453313361573549899818) (lf 13624500363)) (node (lf 131403384971431) (lf 119852807651352) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 119860592590926) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023667) (lf 107764958068804) (lf 2023667) (lf 2023667))) (node (node (lf 83418980840616371656237074) (lf 1080958479508570156) (lf 8560226100085774745656) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 9297996768450533867548) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855819) (lf 1004410478170505224) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 1062977070374420584) (lf 2105595) (lf 2105595))) (node (node (lf 846764701413228692) (lf 16913031292) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 532543) (lf 116559775957036) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1004396185324437524) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 891813885987192844) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3178845) (lf 7453376399873705295892) (lf 1597587)) (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 7822257256844736544822) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 105015306584114) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 1597464) (lf 8707773023381373927466) (lf 9731956871)) (node (lf 7583670289) (lf 14227767320) (lf 7583670289) (lf 7583670289)) (node (lf 51132995510293) (lf 131956428636256) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105561) (lf 122608834805830) (lf 2105561) (lf 2105561))) (node (node (lf 12282159251) (lf 1335348) (lf 7674755365147364638780) (lf 12282159251)) (node (lf 103916399648923) (lf 7896161312436369653788) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 1062954524547579912) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 7453250292487068925960) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 981902379597906006) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 8855446056262632734764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 1004413777510744084) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 891820483057057804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3244397) (lf 945837291782946836) (lf 1105927)) (node (lf 8633859947400709554314) (lf 8855391997673941401616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 116560715481146) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 122607895281720) (lf 7584161873) (lf 7584161873))) (node (node (lf 114908697059465) (lf 864780749122306076) (lf 7969903264829696196658) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 1080983764853276696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 47834326425623) (lf 8265123246295321624660) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 1062972121162809418) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054144109948558278664) (lf 1008913531129298998) (lf 7969930296323065118788) (lf 84628054144109948558278664)) (node (lf 33539064504365) (lf 95669054717996) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 107758515421196) (lf 70925010313297) (lf 70925010313297)) (node (lf 3187075) (lf 747678904554258444) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 783705503086870544) (lf 4362346525) (lf 4362346525)) (node (lf 15369674949) (lf 9298023799943902789678) (lf 15369674949) (lf 15369674949)) (node (lf 197919140266084) (lf 860280998456541222) (lf 197919140266084) (lf 197919140266084)) (node (lf 3506491) (lf 945870276460675084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188963496369373188) (lf 3408255) (lf 7969840207837843128358) (lf 1188963496369373188)) (node (lf 7315234829) (lf 783720896249823256) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 8043708263219759530048) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 103360469106748) (lf 2056435) (lf 2056435))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 7969876246530466807864) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 9297942725255005323292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 122607492390962) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025498287898684) (lf 1044950575089516626) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12550627467) (lf 12886237248) (lf 945866978596896842) (lf 12550627467)) (node (lf 106115557187757) (lf 7896026213243641315372) (lf 106115557187757) (lf 106115557187757)) (node (lf 876647) (lf 118760074313740) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 945847186716147724) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 6420241635954756255760) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 864793387331960884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 122606687322150) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 7674593213570546450452) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 7231970434992514236436) (lf 1138821)) (node (lf 15503515783) (lf 9664102416) (lf 15503515783) (lf 15503515783)) (node (lf 129756332376260) (lf 981901273039798324) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177957) (lf 860290894866645042) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887580933094851559428) (lf 963859940119330832) (lf 7674692304856976687146) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 864791188308672536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 117661971955796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 1044942872669577284) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 107214061076526) (lf 8707809059874974351416) (lf 117108525670547)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868826) (lf 1004413776705437704) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105535) (lf 846751500762972168) (lf 2105535) (lf 2105535))) (node (node (lf 103364630364308) (lf 1008919579315667022) (lf 103364630364308) (lf 103364630364308)) (node (lf 1581247) (lf 131952938975276) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 828743701672427540) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 972878680487821324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73733) (lf 3375457) (lf 8707754996888236507156) (lf 73733)) (node (lf 10994736874783114616842) (lf 9298023783451228373008) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 131405666967751) (lf 8265006136212335362102) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 1062954527366152242) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 123158389325848) (lf 8707836073776157229098) (lf 13892706443)) (node (lf 1369155862459154448) (lf 16107044888) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14295916741) (lf 8265096221399022469198) (lf 14295916741) (lf 14295916741)) (node (lf 1777849) (lf 1062958370959122502) (lf 1777849) (lf 1777849))) (node (node (lf 14429905047) (lf 117660831105076) (lf 8560226102284798001212) (lf 14429905047)) (node (lf 138001394393243) (lf 9298113862040845713436) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 105014500835340) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 7231952413996934955016) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 1135024764781297750) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 864786790262145070) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 945837291984273428) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 1044942872669356044) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3391859) (lf 8707836061681529323540) (lf 9597689991)) (node (lf 368683) (lf 9298140877041540218896) (lf 368683) (lf 368683)) (node (lf 1513271053890756624) (lf 138550948364346) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507057856721) (lf 882808887433527356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114359947894926) (lf 954870333855924252) (lf 7969939293626715226162) (lf 114359947894926)) (node (lf 4094074931) (lf 1135039055815114776) (lf 4094074931) (lf 4094074931)) (node (lf 119311441748167) (lf 9298167936022699835476) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 1004421478118785104) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 864793393975787578) (lf 7969939303522319876164) (lf 84628054252200188107194376)) (node (lf 68723570860077) (lf 819749693805723692) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095471648) (lf 122608834625548) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 846758097832804364) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 954842291477086224) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 123156980039726) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908967) (lf 860288695038050342) (lf 1908967) (lf 1908967)) (node (lf 3408193) (lf 1062963868517138444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907717) (lf 734172510832263184) (lf 7969903258232626429990) (lf 9731907717)) (node (lf 130304812884139) (lf 954857684640038936) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438020456222141603906) (lf 8265096213702441074752) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 891820491177246788) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 864785697394393132) (lf 7674737348549831868472) (lf 14161240211)) (node (lf 101717107957911) (lf 10469408796) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565912) (lf 122604673400840) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249050861) (lf 118753631895640) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237069845) (lf 1135012670153392192) (lf 972891874896052304) (lf 51129237069845)) (node (lf 139100906021037) (lf 7084387488397454164012) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892581) (lf 6376095756) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 846770192460890124) (lf 3326229) (lf 3326229))) (node (node (lf 160532187676676) (lf 7084324422609508073488) (lf 160532187676676) (lf 160532187676676)) (node (lf 12175256455500754599946) (lf 1135009369000722484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 860288695306485802) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 7453250299084138692628) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 7969840197942238478356) (lf 1138823)) (node (lf 15637733513) (lf 1080943082922737680) (lf 15637733513) (lf 15637733513)) (node (lf 15839346884) (lf 1008923970718318644) (lf 15839346884) (lf 15839346884)) (node (lf 16175177901) (lf 1004411580500721714) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605188) (lf 1008913528579162128) (lf 7969876238833885413418) (lf 9887652997286160605188)) (node (lf 4362461229) (lf 981886979388424216) (lf 4362461229) (lf 4362461229)) (node (lf 48933972369477) (lf 138552693194836) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 1062972120760156228) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 954870335063883822) (lf 1044936275599786040) (lf 116558702747794)) (node (lf 1531963) (lf 116558702215196) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 945860934235734024) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 1062924286097981448) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 963886879429279828) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 8265096202707324796972) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 882810540257738772) (lf 893029) (lf 893029)) (node (lf 3309861) (lf 882808885621522444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 909808494763917332) (lf 4630618117)) (node (lf 129204361732267) (lf 119856431841296) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 131953610063926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1004410481391730744) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 774708756574732316) (lf 7674674294856513683506) (lf 1187857)) (node (lf 32439284424723) (lf 981901273039798296) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311307415701) (lf 8265105228598277226574) (lf 119311307415701) (lf 119311307415701)) (node (lf 15638143161) (lf 972888576562495562) (lf 15638143161) (lf 15638143161))) (node (node (lf 31338296188949) (lf 138549404860468) (lf 8707836083671761879100) (lf 31338296188949)) (node (lf 9224227824150620029082) (lf 9298140883638609985564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 122606955347980) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 7674692286165279014920) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 1135026963804553306) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1004421474092253204) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 972886377069330444) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 6936777503711955402790) (lf 11208351879)) (node (lf 3020251149) (lf 774704900767711256) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353743) (lf 9298167921729048674362) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 909830485197799484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 7231970454783723536440) (lf 3422724115)) (node (lf 4094074901) (lf 94568469331996) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 8855446079352376918102) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 1044949475577888848) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 963872585778118714) (lf 8707908145663846449220) (lf 6107144219)) (node (lf 68723839311925) (lf 954857684640104492) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976446263456) (lf 114362027737100) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 936830091722391564) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972785569808) (lf 6420169578360718196752) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217821735768159698950) (lf 8855392014166615818286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974505) (lf 882796792805621798) (lf 1974505) (lf 1974505)) (node (lf 3547567) (lf 118753430536204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 89619861766160) (lf 7969939287029645459494) (lf 2885787659)) (node (lf 129754989961386) (lf 1135001672419213336) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438020456222074355730) (lf 8265123235300205346880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980533461) (lf 909834883244310596) (lf 16980533461) (lf 16980533461))) (node (node (lf 46730922074131) (lf 927848737165393964) (lf 7674755362948341383224) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 1080949679992504348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1004393985495842824) (lf 15101272277) (lf 15101272277)) (node (lf 1153060609606910140) (lf 127556167467100) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51131384569877) (lf 14228676692) (lf 8707908152260916215888) (lf 51131384569877)) (node (lf 139101174472861) (lf 9297996777246626889772) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 127558314950668) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 936842186350477324) (lf 3490073) (lf 3490073))) (node (node (lf 1315106070263595012) (lf 8855211853688846254096) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 14698537163) (lf 1008911876090232884) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930661) (lf 1004410480452206634) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260747) (lf 7969795161945964691476) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 7453313349478921994260) (lf 90117)) (node (lf 1324114368627269638) (lf 95667175669776) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15772246155) (lf 14362001460) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314358828) (lf 122606955757610) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624270987) (lf 878304191582781456) (lf 6936777505910978658346) (lf 13624270987)) (node (lf 3154436111) (lf 426008) (lf 3154436111) (lf 3154436111)) (node (lf 120410819158163) (lf 9298239982621621616704) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554707312852) (lf 945863686705791044) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 46732801155093) (lf 981891932693938220) (lf 7748569360841078079544) (lf 46732801155093)) (node (lf 1515577) (lf 7084387479601361141788) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 1004403881100640264) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007711) (lf 129757338239068) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 15033983072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9298023808194401632412) (lf 8855301941074556616748) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990891) (lf 747678908379611156) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 1062947375842476044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3277145) (lf 7748515297854340235284) (lf 1335435)) (node (lf 127555698213000) (lf 8855256889685120040976) (lf 127555698213000) (lf 127555698213000)) (node (lf 43435743043599) (lf 1135030259721961524) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167084) (lf 1004418177570586674) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301723143) (lf 94568939094040) (lf 7748542331546732412970) (lf 5301723143)) (node (lf 7583686673) (lf 1080969471201902616) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076869) (lf 123159932829786) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577798329) (lf 1004418178912763974) (lf 16577798329) (lf 16577798329))) (node (node (lf 3691192343) (lf 107214597963828) (lf 882808887232200764) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 138548935098396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 122604674056200) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 7969741112153366380552) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 1135023665269669972) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 8265123224305089069100) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941733) (lf 1004411578487455764) (lf 1941733) (lf 1941733)) (node (lf 3309863) (lf 103360267517964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 8560226080294565445652) (lf 13221568645)) (node (lf 129204361715851) (lf 8855364976076177129488) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 105565599039546) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 972882535221231672) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731789) (lf 878301993364799516) (lf 7969840214434912895026) (lf 2214731789)) (node (lf 133603213598867) (lf 1008923970718318616) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 8265105231896812109908) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 1044946171204460618) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092911641) (lf 954870335600754742) (lf 8707755023276515573828) (lf 48932092911641)) (node (lf 35738222026797) (lf 6715398563727063498796) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 122607894986764) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 7748569334452799012872) (lf 17248952513) (lf 17248952513))) (node (node (lf 1318945) (lf 1135039060579942512) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 7822284274044454305838) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 1062954525352886292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 972888576092618764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3539325) (lf 7969822193439333613606) (lf 1122313)) (node (lf 892973) (lf 1008892084880637976) (lf 892973) (lf 892973)) (node (lf 16174948497) (lf 123158187999296) (lf 16174948497) (lf 16174948497)) (node (lf 7718199347) (lf 1004418178241675324) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 65424767508519) (lf 7084333436405832597532) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 9298240000213807661152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227422780) (lf 1004421478253002834) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698127515) (lf 1080971125435793466) (lf 972886377337913414) (lf 14698127515)) (node (lf 68723570810925) (lf 7084369473998944649260) (lf 68723570810925) (lf 68723570810925)) (node (lf 876645) (lf 115455096930316) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 1062930883167813644) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 8264843985735028801552) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442498) (lf 954863182198259764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 936853736994242598) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 6789149498030877360148) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 828743701471100948) (lf 155659)) (node (lf 15503581351) (lf 9297942718657935556624) (lf 15503581351) (lf 15503581351)) (node (lf 15906513099) (lf 16912449588) (lf 15906513099) (lf 15906513099)) (node (lf 16980484331) (lf 1062972119015325738) (lf 16980484331) (lf 16980484331))) (node (node (lf 909820593553129611) (lf 927831143100301328) (lf 7674674290458467172394) (lf 909820593553129611)) (node (lf 131403384971407) (lf 123151745187864) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056162730178) (lf 123159127523406) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023655) (lf 107758515617860) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 1080971124496269356) (lf 8707800052675719594040) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 120410684874907) (lf 891817738707189768) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 666607512983797768) (lf 2105591) (lf 2105591))) (node (node (lf 87971467575444) (lf 954876383787122766) (lf 87971467575444) (lf 87971467575444)) (node (lf 516155) (lf 117659287601196) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 860285395295158292) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 909828284765110284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7674737328758622568468) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 7822284257551779889168) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644899552838074382) (lf 105565330604086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 122607492628530) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 117658683621400) (lf 8560226092389193351210) (lf 11745239183)) (node (lf 7583834129) (lf 14362001432) (lf 7583834129) (lf 7583834129)) (node (lf 12544200349672429617172) (lf 138553498501216) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2105529) (lf 1044943978019749958) (lf 2105529) (lf 2105529))) (node (node (lf 14429642899) (lf 1597492) (lf 7969903270327254335548) (lf 14429642899)) (node (lf 138001394393267) (lf 8043735265026314502172) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839366271999406669852) (lf 105013292728332) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067521) (lf 7674611221371986198536) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 1008923975214694486) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 9298167914032467279916) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 936853735786283028) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 936856480001851404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 8707809040083765051412) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 9298113855443775946768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513271053890756686) (lf 117660227125306) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107241) (lf 1044940129259290680) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114909770817673) (lf 10940022812) (lf 7969930286427460468786) (lf 114909770817673)) (node (lf 1089973376418857106) (lf 1135026961187029016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426780905495) (lf 8855419056655101018196) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599003) (lf 945870283775557712) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210772) (lf 1080963977066709046) (lf 936856480807256132) (lf 84628054252200188107210772)) (node (lf 33539064504349) (lf 7822203208151649861676) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537232) (lf 122608700391436) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195139) (lf 765693303332175884) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 79168327057424) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 113261375242286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 197919610052710) (lf 1004396186532397094) (lf 197919610052710) (lf 197919610052710)) (node (lf 3522875) (lf 972891874627551244) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188963496839159814) (lf 3506559) (lf 7674728331454972461094) (lf 1188963496839159814)) (node (lf 4094009357) (lf 94561490010136) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 8265069192104676802624) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990867) (lf 122608163717180) (lf 1990867) (lf 1990867))) (node (node (lf 12013723795) (lf 878301994438541356) (lf 882806688208945208) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 819740897712701468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 122609103093823) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599021) (lf 1044957723190165586) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111115) (lf 13087801408) (lf 972888576361168970) (lf 14698111115)) (node (lf 106115557187741) (lf 8264961094718503436332) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 118753631862796) (lf 942183) (lf 942183)) (node (lf 3227925) (lf 1044926379994693644) (lf 3227925) (lf 3227925))) (node (node (lf 1466531) (lf 774698304234946576) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 12482723892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1044940128051331110) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 747678908178284564) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 7305757411287486660628) (lf 1204357)) (node (lf 8486322024707295297670) (lf 954842291477315600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13960298692) (lf 1008922871206674484) (lf 13960298692) (lf 13960298692)) (node (lf 132507057823917) (lf 882810542271004722) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652990688889487364) (lf 981874338628845584) (lf 8707709972986590625834) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 12214255640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 119860995244116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1044957722250641476) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 878301994572759086) (lf 972878680756518968) (lf 117108525670533)) (node (lf 12953526455) (lf 8855301932278463594524) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331803290) (lf 936853734980976648) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056439) (lf 936823494652559368) (lf 2056439) (lf 2056439))) (node (node (lf 103364831715476) (lf 1080977171206242382) (lf 103364831715476) (lf 103364831715476)) (node (lf 1564859) (lf 138550008840236) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 1004403881905946644) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 101161244229644) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 7674755343157132083220) (lf 4630585349)) (node (lf 10994736881380184383498) (lf 113259361976336) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 131405532717255) (lf 113261912113206) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 860290895269298232) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 131952334995480) (lf 8707908131370195288106) (lf 11745222791)) (node (lf 1369155863667114000) (lf 16912449560) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 117112149942421) (lf 8855392031758801862734) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248887001) (lf 936859785985917002) (lf 17248887001) (lf 17248887001))) (node (node (lf 963870385950048390) (lf 119859854393396) (lf 7969939299124273365052) (lf 963870385950048390)) (node (lf 138001260109979) (lf 8265105201110486532124) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 91265840758796) (lf 794719) (lf 794719)) (node (lf 2105597) (lf 7674674271766769500168) (lf 2105597) (lf 2105597))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 11677368366) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004418175557320724) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 1062957271447273484) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 1062930883168403476) (lf 10134560903)) (node (lf 4094009387) (lf 8855446040869469945872) (lf 4094009387) (lf 4094009387)) (node (lf 15101206735) (lf 8265096210403906191418) (lf 15101206735) (lf 15101206735)) (node (lf 141303419347153) (lf 1004410481660166204) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233928) (lf 963859940924637212) (lf 972875382221635634) (lf 936836693155233928)) (node (lf 3557187605) (lf 6420241642551826022428) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748119) (lf 9298239993616737894484) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 114362027835472) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 12483584058) (lf 945863680062013508) (lf 1269787)) (node (lf 68723570860061) (lf 837764092583641132) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471083827036192) (lf 111063492804620) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 882786895388639244) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 1008885487810838544) (lf 4362346513) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 131953073193006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 1004403883113906214) (lf 16175145189) (lf 16175145189)) (node (lf 3440961) (lf 972892974139195404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79174032212100) (lf 878287698908119056) (lf 7969930279830390702118) (lf 79174032212100)) (node (lf 12617883818) (lf 981879282806915096) (lf 12617883818) (lf 12617883818)) (node (lf 102157552558725185994768402) (lf 8855392024062220468288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 891820484734795844) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 11544059948) (lf 7748524324844804292664) (lf 14161436819)) (node (lf 135802102669491) (lf 954848888547082268) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509781) (lf 860268901815189512) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050813) (lf 122610042765400) (lf 17249050813) (lf 17249050813))) (node (node (lf 51129505521677) (lf 13825761358) (lf 8560262142076933308496) (lf 51129505521677)) (node (lf 139100906021021) (lf 102266124582956) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 14966030348) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 882798990016725004) (lf 3375385) (lf 3375385))) (node (node (lf 160535408967724) (lf 94567664025616) (lf 160535408967724) (lf 160535408967724)) (node (lf 12175328513094792527882) (lf 12885426228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 1004403883382341674) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 7674611227969055965204) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 846758099980615700) (lf 1204359)) (node (lf 15637880969) (lf 1134986279256490000) (lf 15637880969) (lf 15637880969)) (node (lf 15839396036) (lf 1008926169741606964) (lf 15839396036) (lf 15839396036)) (node (lf 16980484325) (lf 909832140035276850) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 7453376411968333201450) (lf 1171471)) (node (lf 3154485265) (lf 12885426200) (lf 3154485265) (lf 3154485265)) (node (lf 48933972369429) (lf 119861129461846) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023657) (lf 909835989198389318) (lf 2023657) (lf 2023657))) (node (node (lf 116558232961156) (lf 981891932828155950) (lf 1062950674377703480) (lf 116558232961156)) (node (lf 32439015923739) (lf 117658213859356) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 1004418174752014344) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 6272559592575707807752) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 963886881576763476) (lf 221207) (lf 221207)) (node (lf 4362575929) (lf 8855392013067104190508) (lf 4362575929) (lf 4362575929)) (node (lf 827461) (lf 882786897200971796) (lf 827461) (lf 827461)) (node (lf 3326245) (lf 891816085010481164) (lf 3326245) (lf 3326245)))) (node (node (node (lf 172037) (lf 3514795) (lf 8707773011286746021908) (lf 172037)) (node (lf 102815948431499) (lf 123154966773776) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 138550679928886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 891817741928415288) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 878296495806578716) (lf 7969822200036403380274) (lf 1140973581)) (node (lf 63225878470707) (lf 1008922871206674456) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564368533) (lf 8265123242996786741326) (lf 14564368533) (lf 14564368533)) (node (lf 1153056760108089528) (lf 1004421477716131914) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 48930482233365) (lf 138551552344116) (lf 1044938474623041596) (lf 48930482233365)) (node (lf 9224227824150619963546) (lf 8855446047466539712540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 105015306240012) (lf 1843423) (lf 1843423)) (node (lf 2105585) (lf 7969840191345168711688) (lf 2105585) (lf 2105585))) (node (node (lf 1826967) (lf 1080987066810892384) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 81370236551188) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 1044943972181000204) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 7969795171841569341478) (lf 13355835527)) (node (lf 7315234859) (lf 864776894657298456) (lf 7315234859) (lf 7315234859)) (node (lf 123709085573265) (lf 113262583201856) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011731837136) (lf 1004413780195098684) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 7453331383668640809016) (lf 5570207763)) (node (lf 11363464596172608782356) (lf 7822194192156302082076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061571270) (lf 9298167937122211463254) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 1044949469739343952) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 981886984287633466) (lf 7748569368537659473990) (lf 6107389979)) (node (lf 35738221912093) (lf 981879282806980652) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564909216) (lf 114355585286156) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293449) (lf 945837291111350284) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 702640710196887568) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 8855446057362144362542) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1004410480183771174) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 1062968266563715084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033271307) (lf 107212047810576) (lf 945847187387596838) (lf 5033271307)) (node (lf 129754989961386) (lf 864786790262095896) (lf 129754989961386) (lf 129754989961386)) (node (lf 120410953392339) (lf 8855419045659984740416) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072805) (lf 1004413780731969604) (lf 2072805) (lf 2072805))) (node (node (lf 29139004497941) (lf 954857689941966892) (lf 7748542339243313807416) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1134992876326256668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687700) (lf 860280996443275272) (lf 123159866687700) (lf 123159866687700)) (node (lf 1056891) (lf 127550328922204) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 14362894422) (lf 972892974407680082) (lf 51131384569869)) (node (lf 139100905906333) (lf 105564659515436) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925351) (lf 129755190755340) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 972870983906312204) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 9297933711458680799248) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1080969471201902644) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930605) (lf 891817740988891178) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 801722103706828820) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 7674674278363839266836) (lf 155653)) (node (lf 1324114369164140550) (lf 7822203192758487072784) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 129207314800843) (lf 14630469684) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 1044940128319766570) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 7453286339975785627690) (lf 11476885643)) (node (lf 7449468967) (lf 116553870114840) (lf 7449468967) (lf 7449468967)) (node (lf 133605361377491) (lf 116562057658446) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 1004418178778546244) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1008900885470511148) (lf 7969930289725995352120) (lf 46732801187861)) (node (lf 35737953558581) (lf 102265050841116) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694811) (lf 882810539452432392) (lf 67626072694811) (lf 67626072694811)) (node (lf 974959) (lf 1062977068226936936) (lf 974959) (lf 974959))) (node (node (lf 103914386186389) (lf 16107462768) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135011022429847708) (lf 9298023798844391161900) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925315) (lf 1004393986301149204) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 846777889042399244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3359067) (lf 7969876226739257507860) (lf 1597579)) (node (lf 127555698213000) (lf 102264245534736) (lf 127555698213000) (lf 127555698213000)) (node (lf 100948774286038799349235726) (lf 1135039055815114804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 972882534818578482) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 107213926793240) (lf 7969903260431649685546) (lf 5301985295)) (node (lf 4362444817) (lf 1135012667535654936) (lf 4362444817) (lf 4362444817)) (node (lf 51133264076821) (lf 131956025983066) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577667257) (lf 1004421477447696454) (lf 16577667257) (lf 16577667257))) (node (node (lf 5838675991) (lf 107214866432052) (lf 8560172059089269456956) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 7822347314543632957468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 1044940126038065160) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445859000902036996286) (lf 8707610875103090622472) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 1135023667417153620) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 8855419034664868462636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676933) (lf 909808493555867668) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 1044938474622779404) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 8707800032884510294036) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 8043735258429244735504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412305) (lf 8265006138411358617658) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194665) (lf 1004421476508172344) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957261) (lf 837759151358033948) (lf 7674728338052042227762) (lf 5435957261)) (node (lf 837769598262853778) (lf 1080981565829988376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587159) (lf 8855401042256591503444) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 1062960575552520266) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 963877534855512118) (lf 7969903274725300846660) (lf 48932092846089)) (node (lf 35738222026781) (lf 6862972516317008347180) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800657) (lf 105015977410572) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248821441) (lf 7969930263337716285448) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 8265006131814288850990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 1062930883168428052) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1044946171204288524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 828753597075750950) (lf 9739988966106397196292)) (node (lf 4094009357) (lf 1080949679992307736) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353681) (lf 131954281152576) (lf 132506252353681) (lf 132506252353681)) (node (lf 13651140118578511626290) (lf 972882535489667132) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 10403094675) (lf 94568939159596) (lf 7674728341350577111096) (lf 10403094675)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 105013293342740) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 115455097012306) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 1135009371618508858) (lf 8560262136579375169606) (lf 12550627475)) (node (lf 68723570810909) (lf 100067101294636) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 122609640030220) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 828753594659684364) (lf 3293453) (lf 3293453))) (node (node (lf 15101075617) (lf 8855139796094808195088) (lf 15101075617) (lf 15101075617)) (node (lf 963883583311200390) (lf 963870381587218484) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 1004418176765280294) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 6936723450620822208532) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162451) (lf 8560117993903508357140) (lf 9518817189505810874372)) (node (lf 12282290311) (lf 837748699420852240) (lf 12282290311) (lf 12282290311)) (node (lf 15906463941) (lf 1008919572671742004) (lf 15906463941) (lf 15906463941)) (node (lf 15906726061) (lf 860288695843356722) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957921293) (lf 954852740864573456) (lf 7969822195638356869162) (lf 24740957921293)) (node (lf 131403384938639) (lf 131948911951896) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 131955220676686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 122608700588100) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371454885892) (lf 1135001675037114412) (lf 7969939296925250109496) (lf 83418980840616371454885892)) (node (lf 1405158271937331252) (lf 7822284264148849655836) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1126021967331868874) (lf 1004411577682149384) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105583) (lf 765686706262343688) (lf 2105583) (lf 2105583))) (node (node (lf 846764701413228692) (lf 963883580894396494) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516151) (lf 119858310889516) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1004400583371014164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 936849882931986444) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3342685) (lf 7748524305053594992660) (lf 1089541)) (node (lf 25841543503883) (lf 8265006115321614434320) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912858300615) (lf 7822284278442500816950) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194347) (lf 1044940128856637490) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 117660831105048) (lf 8707800044979138199594) (lf 13892722831)) (node (lf 1369129474180087824) (lf 14630469656) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 14564368595) (lf 138554572243056) (lf 14564368595) (lf 14564368595)) (node (lf 1908953) (lf 1044957722384859206) (lf 1908953) (lf 1908953))) (node (node (lf 12282159239) (lf 116561319460916) (lf 7969930291925018607676) (lf 12282159239)) (node (lf 103916399583387) (lf 8265096193911231774748) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441861148) (lf 81370235961356) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657969249) (lf 8707628889501600137224) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 1008923977362178134) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 9298239971626505338924) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 936830092729516052) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 972885277557686284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 972858889547218964) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 8265105194513416765456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 123157785346106) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507192107217) (lf 1044957721445335096) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87970662170760) (lf 13087506460) (lf 8560226096787239862322) (lf 87970662170760)) (node (lf 8929061901273685835922) (lf 1080987063388209176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 9298140914424935563348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 945870277333106768) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252196339615170568) (lf 1080971125167358006) (lf 8560226106682844512324) (lf 84628054252196339615170568)) (node (lf 68723570860085) (lf 8264925065921484406828) (lf 68723570860085) (lf 68723570860085)) (node (lf 106389051217826615441096736) (lf 108864469516300) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3219847) (lf 801722100888010764) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 864770297587499024) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 116559910174766) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 860285396503117862) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 114355383959564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496839159812) (lf 3539327) (lf 8707745999584586399782) (lf 1188963496839159812)) (node (lf 7315365933) (lf 864785690750451736) (lf 7315365933) (lf 7315365933)) (node (lf 50033618214931) (lf 8855365002464456196160) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990835) (lf 1044940129527726140) (lf 1990835) (lf 1990835))) (node (node (lf 14161207443) (lf 837764099630121004) (lf 8707746009480191049784) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 837755296490618908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332377) (lf 105012487356424) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980598973) (lf 1062964968028889170) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698373275) (lf 1008911880586788928) (lf 7969939310119389642832) (lf 14698373275)) (node (lf 139101174472891) (lf 8855256905078282829868) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 122610042732556) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 1062940778772611084) (lf 3277077) (lf 3277077))) (node (node (lf 3557138437) (lf 6715389541134645952528) (lf 3557138437) (lf 3557138437)) (node (lf 1663051) (lf 954865381221548084) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1062954526560845862) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 6789167512429386874900) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 7453331363877431509012) (lf 1335429)) (node (lf 12416508041) (lf 963849490866274320) (lf 12416508041) (lf 12416508041)) (node (lf 129756332376260) (lf 1080980466318344244) (lf 129756332376260) (lf 129756332376260)) (node (lf 16980517101) (lf 1004410480989077554) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997286160605194) (lf 981891930814890000) (lf 7453367404769078444074) (lf 9887652997286160605194)) (node (lf 1071961176664227982) (lf 864793387331960856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1062957277017636932) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 11678277678) (lf 8560262128882793775160) (lf 85771907383428)) (node (lf 1515703) (lf 9298023790048298139676) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 936823495659749384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 972852292208394248) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 1080977173353726030) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 7896161321232462676012) (lf 1564855) (lf 1564855)) (node (lf 860261) (lf 846758100181942292) (lf 860261) (lf 860261)) (node (lf 3227941) (lf 1044936275599491084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 7748542319452104507412) (lf 1409392645)) (node (lf 102816082665643) (lf 116557896908816) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532684431) (lf 116560447045686) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 1004406083345154104) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 131954482479128) (lf 7231952437086679138354) (lf 13892706439)) (node (lf 1466419) (lf 954876376337989656) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 9298113889528636407886) (lf 14295916693) (lf 14295916693)) (node (lf 17248886969) (lf 936859779543466058) (lf 17248886969) (lf 17248886969))) (node (node (lf 48929945346069) (lf 123158389325876) (lf 972880879779774524) (lf 48929945346069)) (node (lf 7010609527555859234970) (lf 8265123215508996046876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 122606686879756) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 7969822176946659196936) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826971) (lf 1008926176385433690) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 954858784151732270) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 972882532805312532) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 936857579513495564) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 8707908119275567382548) (lf 11208302727)) (node (lf 7315234859) (lf 9298167898639304491024) (lf 7315234859) (lf 7315234859)) (node (lf 16174948559) (lf 8855419042361449857082) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014928) (lf 891817742196850748) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114359947894920) (lf 963877533110681628) (lf 8560262125584258891826) (lf 114359947894920)) (node (lf 4094107701) (lf 774704901304713244) (lf 4094107701) (lf 4094107701)) (node (lf 135804250415303) (lf 8265123247394833252438) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 114355585384528) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378251) (lf 13087752250) (lf 972885277826285636) (lf 1946378251)) (node (lf 35738221977645) (lf 864785690750517292) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709622460577) (lf 111057050353676) (lf 123709622460577) (lf 123709622460577)) (node (lf 3318163) (lf 891794094777597964) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 1080943082922508304) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 138550143057966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 860290894061338662) (lf 16175145189) (lf 16175145189)) (node (lf 3506497) (lf 115454895603724) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 774708755769425936) (lf 8560226090190170095654) (lf 1138699)) (node (lf 129754989961386) (lf 1008900880973791256) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438002440724053245970) (lf 9298113881832055013440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072819) (lf 1004411581708681284) (lf 2072819) (lf 2072819))) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7969885253729721565240) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 981870486713958428) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 666607518017028104) (lf 14564384981) (lf 14564384981)) (node (lf 141304224653501) (lf 1044957723592818776) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537050976269) (lf 13826023502) (lf 1044949469739319376) (lf 33537050976269)) (node (lf 106115557073053) (lf 7822257251347178405932) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990885) (lf 127556167467020) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 891806189405683724) (lf 3408153) (lf 3408153))) (node (node (lf 160535408902148) (lf 7822194185559232315408) (lf 160535408902148) (lf 160535408902148)) (node (lf 12175328519691862294538) (lf 954868679756480564) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 882810541734133802) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 7969759133148945661972) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 8560136008302017871892) (lf 1335431)) (node (lf 12349390984) (lf 7084369458605781860368) (lf 12349390984) (lf 12349390984)) (node (lf 1695823) (lf 1080983764853276724) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1004413779524010034) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 7674737340853250474026) (lf 3154255887)) (node (lf 7583686701) (lf 954868679756480536) (lf 7583686701) (lf 7583686701)) (node (lf 51132995625029) (lf 123159664394326) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023641) (lf 936857586962661446) (lf 2023641) (lf 2023641))) (node (node (lf 954848892909928580) (lf 1008913530592428078) (lf 8707908139066776682552) (lf 954848892909928580)) (node (lf 67623924949035) (lf 119857237147676) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 972882532000006152) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 6789068426640514777096) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 981901280086278228) (lf 221199) (lf 221199)) (node (lf 4362543137) (lf 9298113870836938735660) (lf 4362543137) (lf 4362543137)) (node (lf 15906709733) (lf 1004410478975811604) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 909830483788398604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 7748569341049868779540) (lf 4630683653)) (node (lf 129205167038635) (lf 131951059927056) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 7896161326730020814902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 1004411580903374904) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973577) (lf 878297595318222876) (lf 828760194145517618) (lf 1140973577)) (node (lf 11289920813158069854226) (lf 1080980466318344216) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14295802005) (lf 8855419053356566134862) (lf 14295802005) (lf 14295802005)) (node (lf 2056315) (lf 111057050501194) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 1062952873400959036) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 9298167905236374257692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 97862910623756) (lf 1827035) (lf 1827035)) (node (lf 2105569) (lf 7674728314962298044424) (lf 2105569) (lf 2105569))) (node (node (lf 1564815) (lf 1080987068958376032) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 122605479362580) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1062958370958917644) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 7231952430489609371686) (lf 11208417415)) (node (lf 59926403964941) (lf 10469212184) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595473) (lf 116561118134336) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731804368) (lf 936853738470637628) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570224147) (lf 1080953531236483100) (lf 7674692312553558081592) (lf 5570224147)) (node (lf 1499191) (lf 8043555121041219354652) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 8855446081551400173658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019293) (lf 1062963874087403600) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 936857580318883910) (lf 10537361555)) (node (lf 68723839311917) (lf 1008900880973856812) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564843680) (lf 122609505796108) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326217) (lf 972858889278226444) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 7084252365015470014480) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 9298239972726016966702) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 1004411579695415334) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 127550328897548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033385995) (lf 819744752043212816) (lf 972868785151868966) (lf 5033385995)) (node (lf 15839232173) (lf 11677319192) (lf 15839232173) (lf 15839232173)) (node (lf 133605092925651) (lf 9298140903429819285568) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072789) (lf 936856487451033668) (lf 2072789) (lf 2072789))) (node (node (lf 46731190542357) (lf 963864889196724268) (lf 7969903268128231079992) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7084369465202851627036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 860285394489851912) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 127558314950748) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 14631067738) (lf 1062964968028864594) (lf 85835946946058649289785356)) (node (lf 864795044787617948) (lf 7822284272944942678060) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990887) (lf 129749620613132) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 1044928579017981964) (lf 3391773) (lf 3391773))) (node (node (lf 30239724199943) (lf 783705503489703952) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893197963) (lf 1135012667535654964) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 1004413778987139114) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342667) (lf 6936804515414115024916) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 7748461254658811691028) (lf 90119)) (node (lf 12282355879) (lf 8264925050528321617936) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 15033172020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 1044957720505810986) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 10939924496) (lf 7231952432688632627242) (lf 13624369291)) (node (lf 96218744414351) (lf 117653515960344) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 117661569302606) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 1004421477313478724) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 1008913530458210348) (lf 936849883737489464) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 8264979100320919928860) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 882780300131205128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 1062977062656868447) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638229) (lf 16107724912) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898615964) (lf 113261241024556) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1925283) (lf 860280997248581652) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 882806686598234124) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3391835) (lf 882786896999645204) (lf 1335443)) (node (lf 15570763912) (lf 8264979093723850162192) (lf 15570763912) (lf 15570763912)) (node (lf 100949364644900102929465358) (lf 102266795671606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1004421476105519154) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 13086654488) (lf 8560199070791429079082) (lf 9731956875)) (node (lf 7583834157) (lf 13825064984) (lf 7583834157) (lf 7583834157)) (node (lf 48933972254741) (lf 138553095848026) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105577) (lf 108858027245638) (lf 2105577) (lf 2105577))) (node (node (lf 5838921751) (lf 105564055535668) (lf 7674737350748855124028) (lf 5838921751)) (node (lf 103916399648939) (lf 8043708243428550230044) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 1044957718224109576) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 6789167505832317108232) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 981902377450422358) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 9298140892434703007788) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876165) (lf 909808494965243924) (lf 1876165) (lf 1876165)) (node (lf 3195179) (lf 1062952873400696844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 107762072748165) (lf 3178861) (lf 7969939277134040809492) (lf 107762072748165)) (node (lf 8633913991695816810658) (lf 8265096187314162008080) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434513) (lf 9298023806540972556346) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 101161445851192) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435957257) (lf 878304192388087836) (lf 7969876243231931924530) (lf 5435957257)) (node (lf 1089973376620322978) (lf 1008926169741606936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426781003847) (lf 9298122900026426048596) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 1062960569982378058) (lf 16980599027) (lf 16980599027))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 7748569367438147846212) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 7084333445201925619756) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800609) (lf 107764957872140) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 936823495458422792) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 774698303697911824) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 8855301942174068244526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621357445551800420) (lf 1062972117538930708) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440955) (lf 1062960569982205964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 7674692302657953431590) (lf 1188959098322862084)) (node (lf 7315365933) (lf 1134992876326060056) (lf 7315365933) (lf 7315365933)) (node (lf 1080987069898670224) (lf 138551351017536) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023667) (lf 105015977672764) (lf 2023667) (lf 2023667))) (node (node (lf 12013707411) (lf 107213926858796) (lf 7748515317645549535288) (lf 12013707411)) (node (lf 65424633258023) (lf 8855220867485170778140) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 122606687084582) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050138345532) (lf 122609640112210) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 7969930299621600002122) (lf 14698111123)) (node (lf 68723570745373) (lf 7822239236948668891180) (lf 68723570745373) (lf 68723570745373)) (node (lf 827459) (lf 118753161895948) (lf 827459) (lf 827459)) (node (lf 3326221) (lf 846767993437601804) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 1008906378532012084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 1004421475300212774) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 7453232284685629177876) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 8707691946493453205524) (lf 1106053)) (node (lf 15503646887) (lf 864770297587728400) (lf 15503646887) (lf 15503646887)) (node (lf 15906513093) (lf 963886874261880884) (lf 15906513093) (lf 15906513093)) (node (lf 139104396091621) (lf 1004403883919212594) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80999653353768227677749252) (lf 954870333050617872) (lf 8707691958588081111082) (lf 80999653353768227677749252)) (node (lf 855780147877691534) (lf 138546787024920) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 138552290541646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023607) (lf 1044942878508122180) (lf 2023607) (lf 2023607))) (node (node (lf 83418980840616371656237060) (lf 1135014320024813612) (lf 945857082992246840) (lf 83418980840616371656237060)) (node (lf 1405154423445291032) (lf 8043645193033766928412) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999919527894007962) (lf 909832137216704520) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105567) (lf 828737101985054728) (lf 2105567) (lf 2105567))) (node (node (lf 103364831715482) (lf 1008919577168183374) (lf 103364831715482) (lf 103364831715482)) (node (lf 516143) (lf 123156845821996) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 860288693830090772) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 945857082320945164) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3318163) (lf 891794096254402580) (lf 872488965)) (node (lf 32438747488267) (lf 8855301925681393827856) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967755) (lf 7896071254737473241142) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 1044957721042681906) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 119859854393368) (lf 972870984175124522) (lf 11745222795)) (node (lf 1369155863667130412) (lf 15033171992) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 119311307530389) (lf 8043735292514105196622) (lf 119311307530389) (lf 119311307530389)) (node (lf 1908921) (lf 1062958376529264710) (lf 1908921) (lf 1908921))) (node (node (lf 14429642887) (lf 117658683621428) (lf 936852082760745020) (lf 14429642887)) (node (lf 138001394393259) (lf 8855392004271011168284) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492372788973043740) (lf 122605478772748) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8657969217) (lf 7674647250169005228040) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 1080981569252753494) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 837765192095268910) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1004417076045676564) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 107758314094604) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 8560262109091584475156) (lf 4765048839)) (node (lf 1417261) (lf 8265123208911926280208) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 131953878499386) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419347177) (lf 882810542942093372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114358941237384) (lf 954852741669879836) (lf 8707800049377184710706) (lf 114358941237384)) (node (lf 3825639475) (lf 1135030259721961496) (lf 3825639475) (lf 3825639475)) (node (lf 103367511432038939215052822) (lf 8855446078252865290324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 972891875097378896) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 1135014320695902262) (lf 8707800059272789360708) (lf 84628054252200188107210760)) (node (lf 33539064438813) (lf 8855220876281263800364) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537184) (lf 108858027065356) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3252619) (lf 828743699054886924) (lf 3252619) (lf 3252619))) (node (node (lf 4362346521) (lf 9663873040) (lf 4362346521) (lf 4362346521)) (node (lf 47834057990151) (lf 117659421818926) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145191) (lf 1004400584578973734) (lf 16175145191) (lf 16175145191)) (node (lf 3375425) (lf 1044949469739221004) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907719) (lf 107212047581200) (lf 7969885243834116915238) (lf 9731907719)) (node (lf 7315234829) (lf 11543085080) (lf 7315234829) (lf 7315234829)) (node (lf 63228026183699) (lf 8043735284817523802176) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 1044957721713770556) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 878304193461829676) (lf 7453376419664914595896) (lf 12013756563)) (node (lf 101717107957927) (lf 864776894657495068) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346977364) (lf 74773166129160) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139105067180221) (lf 1062972121699680338) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 1080969474624847936) (lf 8560235120479169036368) (lf 1286173)) (node (lf 103916399599773) (lf 9297978762848117375020) (lf 103916399599773) (lf 103916399599773)) (node (lf 13060808272824844976194) (lf 12818546700) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293461) (lf 828755793682972684) (lf 3293461) (lf 3293461))) (node (node (lf 6778429485) (lf 6862963493724590800912) (lf 6778429485) (lf 6778429485)) (node (lf 12175328519692063694914) (lf 1080966172666970164) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 860285396771553322) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 6936741465019331723284) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 7674692292762348781588) (lf 1597573)) (node (lf 15637880999) (lf 1008885487811067920) (lf 15637880999) (lf 15637880999)) (node (lf 15839396042) (lf 1135023662652096564) (lf 15839396042) (lf 15839396042)) (node (lf 139104396091565) (lf 891817741525762098) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652997285959254020) (lf 1008895936393117712) (lf 7674728333653995716650) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 12482723864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 131955623329876) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 1062957271447494724) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 13087653934) (lf 8707836081472738623544) (lf 954848892909928580)) (node (lf 1581241) (lf 113260167282716) (lf 1581241) (lf 1581241)) (node (lf 53332555817045) (lf 1004417075240370184) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 74772964802568) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 8043735273822407524396) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1004406080929234964) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 1062950674377408524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3473761) (lf 7969903248337021779988) (lf 106501)) (node (lf 96218878664843) (lf 117657408552976) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 123157516910646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 138551552344088) (lf 7453313365971596410930) (lf 13892968591)) (node (lf 32439284441139) (lf 1008919572671741976) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368581) (lf 8043744299713359953998) (lf 14564368581) (lf 14564368581)) (node (lf 17248755897) (lf 1004418179181199434) (lf 17248755897) (lf 17248755897))) (node (node (lf 48929945346057) (lf 131954482479156) (lf 8560262131081817030716) (lf 48929945346057)) (node (lf 9224227824150620029098) (lf 8855419025868775440412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 105014769303564) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 7231970428395444469768) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237135) (lf 1080983768276009050) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 1080959575597154350) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 972858889748545556) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 945864778902454284) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7453250308979743342630) (lf 13355786375)) (node (lf 4094009387) (lf 9298239956233342550032) (lf 4094009387) (lf 4094009387)) (node (lf 14027448465) (lf 8855446063959214129210) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731837160) (lf 1004411581171810364) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 981874339434151964) (lf 8707836078174203740210) (lf 1204243)) (node (lf 3825639445) (lf 7084324429206577840156) (lf 3825639445) (lf 3825639445)) (node (lf 119311441649815) (lf 9298140915524447191126) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 122609505894480) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 954865386523361338) (lf 8560262135479863541828) (lf 3959660571)) (node (lf 35738221977629) (lf 11543150636) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564909264) (lf 122609103093772) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326211) (lf 909808493555515404) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 1134986279256260624) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 8855364992568851546158) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908965) (lf 882810541465698342) (lf 1908965) (lf 1908965)) (node (lf 3522881) (lf 1062964968028782604) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812045835) (lf 878297594512916496) (lf 8707800042780114944038) (lf 1812045835)) (node (lf 15839109290) (lf 1080958476085461016) (lf 15839109290) (lf 15839109290)) (node (lf 102158438020455122562727954) (lf 8265105220901695832128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990869) (lf 909834889686761540) (lf 1990869) (lf 1990869))) (node (node (lf 1220629) (lf 13087637548) (lf 891813887463702584) (lf 1220629)) (node (lf 100617327796375) (lf 1008892084880834588) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1004384089891045384) (lf 15101272279) (lf 15101272279)) (node (lf 16980484285) (lf 1062972122102333528) (lf 16980484285) (lf 16980484285))) (node (node (lf 51129237020685) (lf 14228414548) (lf 1062963868517236816) (lf 51129237020685)) (node (lf 139101174472877) (lf 8855274919476792344620) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876163) (lf 127550328922124) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 909820588183601164) (lf 3424537) (lf 3424537))) (node (node (lf 160535408967684) (lf 8264916043329066860560) (lf 160535408967684) (lf 160535408967684)) (node (lf 99740291233317385788735498) (lf 963875879145439284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 882798991828877354) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 7674647256766074994708) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 8707709960891962720276) (lf 1597575)) (node (lf 15570763942) (lf 100065222246416) (lf 15570763942) (lf 15570763942)) (node (lf 44535523139655) (lf 1135026961187029044) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906676909) (lf 936853737799548978) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301739535) (lf 1134996725959720976) (lf 8707755008982864412714) (lf 5301739535)) (node (lf 4362461201) (lf 981890277923356696) (lf 4362461201) (lf 4362461201)) (node (lf 51132995624981) (lf 131955757547606) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023609) (lf 936857580520210502) (lf 2023609) (lf 2023609))) (node (node (lf 116558702747780) (lf 1080971124630487086) (lf 7674728343549600366652) (lf 116558702747780)) (node (lf 94902964506261946789871642) (lf 123155772080156) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 1004421473286946824) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 6936642379230459625480) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 1008922877850550356) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 8043744281021662281772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908965) (lf 891817739512496148) (lf 1908965) (lf 1908965)) (node (lf 3211559) (lf 936852081955274764) (lf 3211559) (lf 3211559)))) (node (node (node (lf 565253) (lf 3162467) (lf 7969930269934786052116) (lf 565253)) (node (lf 102816082649227) (lf 138548129792016) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 8265096208204882935862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1004413779926663224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957193) (lf 107212853116956) (lf 7231970451485188653106) (lf 1140957193)) (node (lf 133603213631667) (lf 1135023662652096536) (lf 133603213631667) (lf 133603213631667)) (node (lf 972894631594852500) (lf 9298140911126400680014) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389615723) (lf 122609103241290) (lf 8389615723) (lf 8389615723))) (node (node (lf 48929945329673) (lf 12215148598) (lf 7674737355146901635140) (lf 48929945329673)) (node (lf 1548349) (lf 9298239962830412316700) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 122607492284428) (lf 1827031) (lf 1827031)) (node (lf 2105537) (lf 7969876220142187741192) (lf 2105537) (lf 2105537))) (node (node (lf 1826959) (lf 1135030264486920288) (lf 1826959) (lf 1826959)) (node (lf 1459221260487139394) (lf 102266258800686) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577781927) (lf 1044916484390510612) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 936859778536783884) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 7453313359374526644262) (lf 13355901063)) (node (lf 499757) (lf 954848888546885656) (lf 499757) (lf 499757)) (node (lf 16175079633) (lf 117660629778496) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011597586640) (lf 936852082962071612) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5570256915) (lf 1080971123422527516) (lf 7969840217733447778360) (lf 5570256915)) (node (lf 31339772796967) (lf 8264916049926136627228) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 9298167939321234718810) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889492573) (lf 1062963868517261392) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 8560226107782356140102) (lf 10537361547)) (node (lf 68723839311901) (lf 1080958476085526572) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397715736690848) (lf 115454224359436) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178765) (lf 81370034634764) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 85771570872336) (lf 15100813469) (lf 15100813469)) (node (lf 127007486173319) (lf 864791188308672564) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 909832139229970470) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 129749620588556) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033517067) (lf 878301992559493136) (lf 8560262118987189125158) (lf 5033517067)) (node (lf 1433647) (lf 1080959575597105176) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 8855446067257749012544) (lf 118211795902611) (lf 118211795902611)) (node (lf 1876181) (lf 936856481008582724) (lf 1876181) (lf 1876181))) (node (node (lf 29138736029701) (lf 963877534184423468) (lf 909828285973217336) (lf 29138736029701)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278171) (lf 1004400582565707784) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056863) (lf 129755190755420) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 1062977062656868444) (lf 85837127663781805736280084)) (node (lf 1135012671898730668) (lf 8043645201829859950636) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892547) (lf 129757338238988) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 1062942977795899404) (lf 3440925) (lf 3440925))) (node (node (lf 1324087980348203014) (lf 6715398548333900709904) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15772377291) (lf 13825065012) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314407980) (lf 936853737262678058) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359055) (lf 7231952420594004721684) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p30794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee0ea923aa4a3178c92852318ce648c28fec59923f94a8e0ef855aa3ff015c8ff521987164862906c3af241947361cb91cca35b16848d64291872e0a4214bc397052d10fe2a0843e848b07a4122424983d20922123c1e9048d143629e850c880f0ee4203519583d6465221cc541087110de2a08436887b150421e42fb872a0bea17fc39505fd0c061ca830089170eec245433d87260cf219bc393066d0cd61c983348427079c109424b83d2092a162c1eb05890b260f582c889270eec249448d877612321f4c3b707d1138e29f84e289c314fc27044df8a7e137a17cc39505f10bf61ca82fca3330e4c8cc42cd83d60b32163c1eb058d0b2e0f582ca849b07a412643eb876e0faa1f3c3b707cd0f8e1db83e287cb0edc1f244918776124226dc53f09b5137629f84dc87470e441d143a587220e921d0c3910741145629e85148a2314f4288450f8a7a143a289c53d0a25156629d85588aaf14ec2ab455d8a761572949c3b7252549ee1dd927aa4cf07a4933524183ba49028f0c53f23c1484e0f59212a3db0e548f652a182964a7e41a877790aa1dda94ec0e902391e1e3c381a2a53700f41e247bb90aa1eea94cc6330cad4a5e302860f0b194a56392828d03814a4e03085c107d54a4605980af00550f161d683c4a51f14cc398854e891f0eec247528d872e02ac8e6528b839620f40bf87838fb21e0a944c15b0d8a11ac28352878d9a0cda2a9c5330aa50f2e02183caa50b18bc316858ca50714cc0e585250a9d49361d6803d021649341e2448f8ce6123a940c15f0311123e079848ea4ff0ee42fa858c86730e4c19c47ab8f9a1eaa93ec0e9092149ee29e853f091516fe2df85bb0e4949e611a8336a4ef0eec074848ea4eb1b3419c52158e6a4852939c3bb091d49c6422875b905e1d6a937c3b70b6a0f9a936c1db06e649a219dc393067549ae1c986cd067549a60b0818ea4cf17d4044824aa4cb076c0684295872e0a52931c39103ba0e82930c26704a63dfa92fc5930b914976148925b8c7618dc2c643c1875a0f02119c07904650ea63a283a8a4b3101c217841a9e1f03140638f0e9e4f3c9c7f6813f2119495e38987090d7549561c986690cda0cf2929c039078d494603f8232878f165c1e347e3905e1f8a927d1db02151dbe417876ea49b1f943b8c7cd0ee1492e2b985750db14926082817ea48f16742db86c6a48b1d140f283a6a48702ac068524186f248fe39c83a6a47b1cac1cf523b8a661cb42248550a47307841d352378d8e1ccc3925235876e150429f83eaa447078c91152338d461ad439247af80fe08c206ac8570f5d033e06a81a9019d48c6079849285d70e34175522f8eb21f72916c033078548ae1db805b016e0faa914c4e709d62afa160c02b233e0b0417e522790661df642f877c8d8f1b24363858ca44b0784911c0ab01a548861c8873f06260ea290fc3910751487636586f88877150405b843aa4371f5441cc83b10714866362815b0645485e1c986d5242b18b4392455b8a76156a909c67301e60b22908c0ab03c203320c9c6670d1616320c8c191034a064a907c59503ed48362d8804f07ad482e0fa920980ce481e3c9875990b21d62902d1f50f2920660b781148ee720644338772909300bc06080928e9f1d3c42485fca4071d243ed520184a207d28ffc5770ae20f9a8fec03704de07e28fdc64323f317742fe47558fc61d543cc81f6a3ef0cb40e051f590a621228f9c281211947c632285c6a3df163c2d390e9075a00fc8f787990eaa1f8c1e151ef8b4e43a401f858f03ea168c1319116a3db1a6409882fc8fe71fcc42b87daa3d702fc79a51e98c8a17f28f3c019002201ca8f2c7f310ae1e428f1c59b03e9478634c813109bd477e0e581a30a9e1e144338830a3bb04348edc7970edb21343b651d98fe6215c3af51d78d361a9c39251d582ee02628e9c4bb02314746318865aa39f06a40d382950e360bfa8e6c6330529047e36585108233047c00981188d67098c1308f188abf14ec2af46038d421acc39245ff8c06158c2ff465f81ca045232cc6590e1a197a8e5c5dd0c0147262068f62a38f163431f86690e4947162b485c681cb039407181c0a37317243ced1b90f3910ee31e843a85270e5c14951c38a8218f421f518d83d646328e0c54108751fbe41787ee8fcf215c3f947498e921f9a8dfc001237b16bc10151bb8fce46e642b88408f4b215c3d251b78fd21fd2408c5df04611d463a88810908716b41ea474d8e9a210a3d9c7510f651fa63a687e88f631fdc429880e8f3f1e7c42c87b08f531fec3d451b58c0246ce3f98857108d46c642c879e851f0e5c14747fb8eaa1fea8d7c79f10b21e9a8d6c4b9235146ae42b879ca3530ed41e551a78b5e17228d2c0e9095e04728d1c1db03154686095812f0055467e096812900550e9e1c883a6a33b1b2c0b18510a337196c2ce865ca3330dac0ee83a6a32f1f0c433885aa32b039c164519380de01c4015519184c609841288f7ea31f463c24b84a321cd463e874849d22194476324864722394636073866d0591462e0f3801f0afe084a8c4c1a90362063a86ec1e70afa0afc109491fa1ba0b5416790c0913b462448f829f1139437685c82d121b9462615082ab10ed461e02c805d0381461624c84a32091460e1d684a707813c2e018803b006e3c2a8c0c1d7073d) (ReplayFast.packedGroup 6 0x2b729bcc26304c23f6a2fdc5fb0dd14dde09884e2a5af074496b4a678a32299a9bac6c123bd4dce091812516d103b607880ed0381315636186c118a94dc60e783590e560c2c1cf536f872605840e0536d82c20cea1ffc16307fe144a9b5c63d016e10f29a2c12726894da61fe8412a6cf061c07253658f8a1f429b1c5eb04914d861bd862104f94c460b09274a4d3077c934524982b2147c92447bd82c24c423c2c1270d0e068c3de82ea817b11ec26f40bb82ae0e2c0e380bd02fa02ec05f87850eee051a05ec77f0ef61ddc3ab80bd028d4d569aa816705894d1e31e9346a6bf0a3c0db8300a6ab484c9aa82c6a6bb17cc125535b82fe4d660cd8146a6af03ec0e2817e8f931f240bf53558ce214429a9c04100e520de2138801900220da0aec15d0222062a90cc2b724314d4615b83228f7f049c3df534f81ce0b129a6c13109c11efe29b838b0d0e0adc17587078f7e1c1a8efc72923bd4d2e94882948803100423d87130a214d261dd83b90a1d4d1e05b8294a68b1a1c175440188f6143c26f840123414d0e02080732683006c08a533d87f24cf299fc78910094cf6384870d0a264cee0d891c0a6670c4490f870b0e1a4cca3e4c7810f914ce63bb8784a66f1e0c37152a58a4e4a92866c64521994cd61c587c30eae0c8c09082b505f94cc61038291051e1c6c9985333840e0a54998c1b705fd4cbe2e0806107d14bbe1b492eea65b08d491ec0b724794cae04987670fc94ca62e493278e9a1f72992c0410b3e4c7a981c39326054c8e020918300554c868ea854ea55f1b2c9575309839613b407e930925054c7e25e91a8a63b039c08d531b8e8a07942ae53198f021f5298bd2cf07894bce39b92b4a5df4bcc11a83a7034a06a497748638e2a218a98ac74324714c4e0ae815f23254c4611a926a864b055c192530f82ba057c015432586a60c9291fc1e1247d4c360b1818ea617154c984d29f02a109ee126827aa60f1a4439253058c56109a981c6d1067219be3378724a60307743a183a6a5ff172497ec74d0f254bee3ea88390aa54bc60b092f0a5f3015c03952f78e8e1e440fc52c3838e4bd41a992c2a5eb149c3948550a5e708d4384870d067606c443152f1846a4bbe43192ed8e2a0cea192c6c306494bae2f58246a5d3169c8d452e784c23de2972c74125694b8e3a1865ca5c31b9496fc83f0fa14b7610382ff036e473296dc163255d4b662fb8418a5af154c94f814ea5ab044c0c552d38e6e4962968c28f052a18dc12547558b3600fc3aa83bea59f1e6c3f252cd873e1de40a752cba33e0bfa964c0a508514b1e36b85148c27184c2c644cf824e133a962c6190cb14b0e36185270e524b06419883f0dc54afe3a09258a57b1b440b282c306794aee0558863846a0a4a412c8250ef51e0e3c18862a1633dec13790b0a573093413b52b7815649928efd1df0aa14ad60ef855ca567058c28952b18bee106a957c3f90a254ab69028600a5570fe421d52a9815a0342953c3f9252b05b436b8512a51303f40bf527983961542930c0ab0525497690d8550a4b3078c230855c8ef31de43ea450782b21b042358506a48f18cc149523d8c7a0a4a916c4610abd48563a887e0a4031b0428351df8dca475641f883287530e441d451cf802649ca8c1c05100a607023c6c1a30f19460631982908f971f2c41e486d81e619cc165486b8eee053a434c3972529219e1dc925885830e5416048658a66477a42fc39724b92176018920a84cb09949304859806a475242bc53525112156364921490a70e5c93c485183ce491a427c38924790f1e1d683c6909b0eb491647af8bc61eba421c1ab239d20ee1d78842905f165490043f787620fda2a8c5330aa10f461d783d087af0ebc1eb42ed871a0bb21f9c3b107e50ba61c682e886430e2c1904803871246021cfc389073d0f0e1d683c28fb300f48c143bf875a0efa23ac3b308e90f4e1d783d287ab0ebc1ea43d9875e0f62238c3b308e111e61d9847888e70ecc23944278a72109a3c4c7d90f111f5e3ec87d68f971f643e547bf8fb21efa0d1c83b03451e0641d87808f9b20ec401477990761de2006c7cd00191e6e3e6879a8ecf1f343b3475d8f9a1d723a9c82f0ea5202e417880a8ecb20bc3b24813905e204a400c84f10011ed642a87b4903b215440e466590be199241fc85f10b9209e42f8826902f217c40b47c590be1f123c5c8670f151d5e4338756904b219c41247ff90ce1ffa3e1c8670f851ede43387b683b321340ec482b909a20aa411c84d10451f0642687c08fef214c3fb47ad90a61eb23b1c8530ec5208642c882090132164404456f90ae15ba3a3c8570e8d203642b880c8e0f21b4383478f90d21c1a3c6c86b0e0d1e2e43287068ccb2144332456f907e15ba0ecc78f03b1068e3c581a28f131e340d147858f12068a3abc785034500363ab800c8ea71d4c006474b8e9600323a3c74700194a960e585330aa220cc42f885d0d861b8a18fc38b063d0c8e1c58322864b0e2c19245078a6a141a266c5370999133e29b84ce884b14e4212442b8a7210aa214c53908510fc61d883f087eb0ec41fa43ef87620fba23bc3b308ed153e299854e8a9714cc2a5454d8a6615328c2c4a723094a3e0eb928ea50f0e4c94343cb876a0f2a08fc53d023d0ea60f283a8a4ff07a493f5275872649d293ec3bb24f9)) (q (ReplayFast.packedGroup 6 0x343a6cfc75b288d340610b8d8b043234046cf8e61240e4eca6c5d4431b16363c1698e0c9b170b5c6c54d9f842e37c268ccd310432389468e8d1903ed347601d803119e534667128d31072a0e5c2db82130036003c10b8219282a06e438f87990ede1f8c6cf8d0119e600ec1e18d05283651642708d1d0282042c24a849b1a32516e3359272a8b3167c25b91a8a8370364a2b8cfc9b3f34c471287990eb6398401894151b3e02fca0d4e618062085ca0a8e609c4b0e5469883970b6e084c0078e25003612f408d544b87260e5ca294e259c4a34c41ca83970b6e084c00d800f042e08646828e37006251648c68e13059e07c43cc87651a0a04540b78d47017e515404a4e259a620e5410b8219007e166c7128d01231a33f41678de29c4b166c1ca8d31072e00fc2db82130036012400783c30fca1d743cd806903ee510c08d944b097605141678e24a8b3093c12893eb1be9362e16794431b15515e1c983950589515603c807b1bea50c473b545384fa09cca28c5eb0499512e10b803f0b3637c4a24d3fb03e937c6127825127d637c2a1ec7dd0e9a497aa0dcd2b289235326cfc06700da013409e8d9e9cc338ec6a0804d1cc1503ea218e2ca7d70e4c1ca8397048e503c12253298b2a166c7474e8385560a8c5e14e67809a01a2732d3eb17e5398605f80669c6712ec35d4d87a82a0e4c1c894431b0e39c470983af05a20b4c1678e4f1b3238dc2d186f7042a39841bf8d05096a093c1388031009a3a0c6a3941b1be9384633580e9096a49ca6c3d41507260e4401f8e1105a20b4c16785a31cce38cc1bf824f04e207d43cc87930eca1f8c3a68d871cca085472593f31c7539967328cf29b0f0e4c1c8837f049e0e040b78e651a56361c05f8079011d39967308495078939861ca83970d0615f41098e55801e006c08d4e33807e50547368e551c661ac47329329078a125424c86830cd63982733c03f282a1bdc7368e551c66399c3588e6509464ca41e24e11a8865054a1e8e2d1c2200fca2581f49c230e4c1c8824f1bae37bc12b93cf1c21513e0fa882f049e375c6f7544d84c607d2a25c7930e9a4fcaa24c04d288f04f403454458f261d348f8544387260e541cb9441858e0b142be801b042550fe1c9839527b2384aa1ec393072a4f6470b543b80f2024aa1cc74d0b8d50dea0a8395072e16a42d6821300aa342aa1ac57b042550ce3cc87e310994ca62d69328a8630e4c1cb942f8bea0224126542da5fa171aa15c5e307e550a63a3879103ed3b2e20f8ed309fa3b2aa13ced302ee36aaa12c2130afa0b32a11c7510fd950862ca92ff241d507e13081f4a83b481c0fa47e98fd21d2a8edc0d905a6476aa0dc07901c207d4a0cc7530f31505e3918711088219740de843d1aea35346a9841f0c92290aa0ac395072e504e2e080610425504601d82d7027a476aa07c57b0032084aa06c59903f248148e5540b828a01a2a04c07b27ad501e2d683d0a80b1344a01c05707d1500603f85e307e94ffe03d8096a7af1e643b28096a79703cc33982cca35b01148d64deb83e2377e9e580929baf0e4c1cb92ea9bab118c0684bfb97f60a7c5db4dd18b2247a26e6c34517e1372603c80969b03008408d4d31a7b637346eb82d3059e0b446c08dd11baa4f5c3578deb0b2a377c698803703ea37249e5c7630f29377e1c98391279604626e4c393072e05bc698809700ea01e403d8dc91bbe17d412653d7a7b637346eb82d11baa0e4c1c8824f06fe1bdc9eb53fd808a4c7a9f0c5a12351375e9f086af1bad378e9fd81f69baf37ac2ca8de31bae00fc90793fb8f3237b63f183c295db2bbc576834715f50aee15d856e9bc737ac2ca8ded1bd61c8c0de87110356103c6988de301a21974062864914314fe63c9874d0f2a47d42ca8263238b19148e251db8216476c9074ded9bda098c32281f30f2a1e4c8fa874d238b47142fe43d78b5a01341eb53f780764fd608591db03ed4fce2d6925ea7e3134493b53ef8b6a0fa29f6c66301c211d29f5cbb3054230229f0d3e11ba14fa625a93e781d2046a9f2ca8b1512146454753e38b4e12dc1e553e1872a0e449efcbe115060c245f953dd808212ec974531f8b4e4c7a9edc393072a4f6633682c6a7af37b41378d30a7ab12f49e9c04523514f462d383caa79f1bdc1bf53cd8b420f2a93ec66b24f94f2e33e8380a7930d6442753c7835206c40c453c5a78a2fcc1a38beaa78b0d341ac8c428f6f0d1c0938687056e0c14175884f0f6e1f3a9e1d3c3278a322c2238a3aa78b11242218a32a78728f4646844519514f065788c0b06a62faa9dfc03f277b0efc9ddd2cf03e9121e2be83e7090d4ee60f481e70521121e24384e2a76f1cec2ec86568cdf19c433753b58d861b929d9c03b03e14ec633c868124b54ebe14982950472082c2c653ad8e1613829d5c1e308ca1d042af5305814a4c129d4c70b0e36195a9d3c5190d821ca40e592f506ca4b0241bc1d5013e20dc2a953a583b6063a9d1c16d0dae14429d0c0a7015200aa9cfc73d25454e760ab86c306454e6e1b8926aa7331cdc31083710df14e5e39485190aa14e561ba83a6a7271a1c09382eca72307849c7c31727114e363dd87c6a717475437453898e7e487a9c3c5210a3e33429c2c44316414e0e22b83e6a70309847cb537f84c23f829bec17902f63d729bdc5190a4e) (ReplayFast.packedGroup 6 0xfb4289927d1ac212745eb4d2b8b3600fc69b93fb03f12eee01f83c09487166c01f8495262e0e4c1c881f9049e19f41bf479f87260e449e747558eaa351a06ac0d50f2207dc2b28561057a1e7c10040d5a35603545214bb59bea0a042b347559a562eec9ed8d3b05a61d52117c56707260e541cb8be317da08bc5da4bbb895235ba5a5c59b007e34c41288bbb0ace0e4c1cb8b7516960ae4117c22f0b3600fc1d681fd28512eee1c98395072e30a45dd822b16cd361e070866308ed35662d186829a6f093c12b826d1a6e375c6bd4d31849e34a698b81f89a4b177c3004d13868e2d525ebc4fd1821290e100856b05791d3e8d582028acf34c4a218567148634ea2b3cbd70e9e00c45218d250b2a159c6e18e311c2650cc67dc26f03e9159e5eb874f006234942ca85671a6250546c38e05241d2f5e3a7803117ae290c6928595081e10246e18e311a76386c714826f0bba01ec0fa87910f321e543f3876523ea33ea3a7cd3128861d3a67ec07b09fa0fd23a7ccfd148634942ca8d130e9e384c1e187e50f3607d4417944f04c634a23a7cd1314862f5c69285951b3e103c20481f51c62386c3ca86450bba1d3a689ca43006e34ea5ebcd3117ae093c9f58a431b1609445ebca431a62344c5218d3117ae00dca218d3a97af34946ac859503ea1e4c3a68bd69ab3290c69894151ab133f65218d3107260e541cb857b0b06084c00d8055059a33f26e1d4431a61363e01082cc9a53290c6988393072a0e5c7188e091a52093402a80212849362ea218dee9ab3510c70b4d5383e6347690285fc9a27510c70f4a439b3e347469285951a62505452181f51a261e548fa8df10bbe17746fd94311d35344e69285ad1486367c68e8595288a07d2680c5ad0c86171a67dc3f518db025c29091ca9487290c6bd8d31282a3abc6cf8d011a3a34942ca81f50f321e4c3b2874d17ae3b742048ec51dfe01ec0498097017202fc0bb8d291a26370a5ebc5ad1b15290e6808d250ace34c4a0a8723037a1c440d583970722103c206843d01a219745218d4d1ab2354ca0b8649083e31b414f8bd6948706f4680840f081a367c68e8d250b2a34c4a0a8395072e462c0f381b31486018c02a8043286e084c0fa857b0f221e643c987e70eca1d3467d808b0056363c03c943b1b92031474e8eb3284e178c07483f51d960fca6c7cd251bfe172e32485ca99f734042078d9f1a3a34c41c9839727d609c412680750126025c0628d8e94871c8c2b387111a02103c32e81bd035603442068d9f1a3a34942ca8d31282a0e4c1cb8a43017e07d43cc87652876024c67d807528a1363e769817b1cb933ee6cf8d1d1a4a165469894151a6e37ec67d8dff009a03049054d019a6234046c74e259a8e09646fa4d8f9a3a34942ca8d31282a363c0fa8e058f321e4c3f1874d109a39c46efc5ad0b91363e68e8d250b2a07d468e8d250b2a1e643f183c30f321d946988d471a0a515402a8093012e02e4744817726a636626c5c6490b8d342e68587909a3b367c68e8d250b2a362c6c787f10f3607ca6c7c037007e351c6988d25006250dc01b8001282a103c2068d4d1ab2363c6a94d8b9a3a34942ca8ddf03e53476018803f005a0b3c6c58d1d263e34126c5c5671a621c4438f82151c6e362c9ee86ba9bbf00dc692879523ea38946bd4d8f883e0f526bac141021534966c785671aea3c1473085991c0a34c469281f30f2a47d430086db072a0e5c02a82130b52505475583af0f2215bc2be8571042a1c4438f94431c5a198c7748683095a1aea6bace051aea377a702c5671a62349410a8e4b059e503a6bac567006e35d26efcd8f0ace07c46ba85671bbe381403c80371b1e1e443cc87e70eca1f8c0498097018a3b64207840b26523a3c7608ef9078a178c28f83f49bbf363c6988395072e349402a82130af6159c10a8e4b07264fac138824d1cda01d46ba82d5006e07c43cc8765012e05ec77c4d8f8ace34c41278251288d34962b38d251aea502c7828ddf0ac6363a6efc5671aea5174a058f051a4a00c4698941b0bb6377c70285e31d8210346c38e8f286607e26efd45d00620e4c1cb824d00ea02fc6ef81f4a8bb159c698824f04b2511e9f58e049b1f159c69894151d5601342b09329081e103476c8ec1083e01ec6c783d4a837159ca058f051aea349401881f50ace34c4a0a8eab0f221e643f387e3109a3a3c207840d1db23b0420f807b07e5502e2b38d751a4a00c42cc826f1cc2502c760807b28361e443cc87950fce1d948fa83f5012e18042908ef8a83709bc2cc803103e9502e2b38d7504de16646928031286238140fa80790f321d948dbc0bf012539862ef85dd1c0a50c47604e259be2177c2ee8e0c99db33b4019802f1a8d33b6682803919d92f1e14d82a5178d383669b94311aa537c62c88d310c8a17f4127825504d24fac69b4db58b5a171a689c05526a5343e3af8d0b8fce0fca521c1bd0e4610f46858d131a1e1924062841f1485363e8db83f29a330a8c1558bc099e70a8c2fe45679c4a34c41ca83970b6e084c024800f042e086468e8d8b1a32166c6cf81f10f32159c3ad8d9919e6363ca2c940b1b69367e6988d01849e4fac13082511a6d159e6988e25072a0e5c10b8d8b1a3234042cc859b0ace086468e85b70426006c02487910f32367ca0d8d051a521d1c2068ced00f6))) (q (q (ReplayFast.packedGroup 6 0x103c25f4b31806e09c46f78d88961f14ec29e8add174605ec9bd8d970dee2e9a3efc4fd1b0d1c5e37b880d0fce12541c287171b6613f467e8d870bc636341938d888e2f1bdc2d184950e2e14fc0da853d077648c4258866b067a36740f485eb0b2600e41e2858d0c461f742d4864128711eae03d849514c216442ee87ab1b6612c46ce8039078a1f6c3f287df0fce1d9c8fa83f504de2cc23d5c5dd14c233f43f3884704de17746e8423394c2125425e84b509762c3c63680790f563bcc7738ebf1d1a0ecc2f1859300720f143ed87e50f4a20341198e6f1c5603843318475001a15bc26180490b5248d475447ab94c2125425e84b5161e31b43d58dfd1cf51eae2f18dfd1d0a13f467e87fd0ff21eac3a88d871c2a39bc119c31904b208ca6fec59300720f143f2879b105d31b66fc8dfd1c02380c2c98039078a1f6c3ee87e70e9a33f42b4925e961f12f45878418966301ec6364b0f896a12f424a8a610b2a00dc1308b0f04e23a6c9de853d1d0a39ec27e8b8c961f125425e84b504c21c5c387853b035a06d429e818f16623a1473d8e8d1ca613f40bd8b350cfa2bd459c83a706b22c3a598c0370b2a0f14547c0370b2a4eea530ca8f14c23a4c59884951d5b166c9df4bd78b362f5a6b0c66d1ac1206600880211031393612c8dc89b8332742218c9e9af31f841e04d2785a60432530cb3109623bac25b8ef514c212f46e0813f1a4e34ac75684c31dfa14fc0d681b51af2062c0bb8b1a9663474c74985a71662474c74985a714c2393477a813f0796349a726d1d31d2629849e88d270d6204f472651d39d663bac8e9849d1df9481602785b107a9474e530853b0a7e13ec6488c9509d63bd28dac4fd1639469e29e8541083e13f4593518b824a074427587291e134a842a74f058bba13f41f74ee989623aca762c5a7096e4f4a695c53f0a823aaa598d3d31b812ad60d681b50a7a03dc0bb818b09fa127c5954a998b06124a542c53b0a7a2cc4666851b19a1132629e8541098f02242fa84068847195453344218992131c21184210f1929e629d853f09f529ce3f087d8814714ec2a08abb156a110c55e40a18142028c3a34a6194c22a145594a619dfa14ec29e8a8514c206b40da818b15323bf429d853d150a29845478a731e0a0dd4784872b14f22a2419f830301ee35e476285190a46200c55c87d3096a12f43da8eeb1d260b6c6c38597007234aa762cefd0a7614f454c85f71d8a2b1c28e8abb097612d425e8ef51dd610642618ee895333bf429d853d150a29845478a731e0a0dd4784836f067e29e41818aaf0e5614644018a990fa21b0c41f86e09e1314ec29e8aa10a322a7a782cefd0a7614f45428a611dff06b40da818e9c5f4b7c3704a8f84c235e2539c53b0a7a29cc28c8a74951314ec29e93e4950b2a3c6e08a8505a638bc5448eff06e619b4163831514f13bfe5478dc11dfa2a141698e2f1df23bac24f867d14bf14ec29e8a5e9df314fc29e8eae9dd33ab429f853d0a820f8c1f2857b0032101a547ca8f1df22a22737c0e71c0f19b416544b9808a12e408d4a89835a06d40c78a89151f19f408c4a89950a39bc16c8dc094f329e45424a6194c22a24563852715952a2628d8521159d297e55c8abb0a36297a542cefd0a7614f45458a890a32145c547867d150929e67268efd0a7614f477f8ee905aa0b5c1678e6f1b8238bc33680e71af20b2c1b783271c0e096453a8a730a3229e2774cec51c9a06ec29f871d0a823ba277fce4d1d8a06ec29f871d0a823bfc774c2d7059e370471791d30232463477a84b51dd20bfa77fce4d1df20b547374ef99dfa14ec29e86f706f63c2433e8d7904de29d4539851714e13ba69498eeb09863ab276ed21f18ed3b6630a86569da714fc29e85190a463302765c53f0a7a331c28b8cd6904320843ee4ec58a7e2aaa760c02f017e0984a0e806c9bdb37b4422448d8a7e14f42464e9d9d3a35e2759c66b24f51236074848c9d5f0eec9184e9d807e164c1e187dd0e9a3a726a8cd51252634d2755c05707c93a762c9853f0a824fcc6a89293234e34d274dcd731dfa3a341308593277d3a2639486e89cdb1cdc9514e619662397628c8b2a9c97117c9724e3183ce087a587c5190a222c3a533d385162d29865308a6714c538b625883ca9c531cec35d4e1f8aaa032c2334e1ba64e171a70bc73d24b1383602782029c1303140494e0584b23cb26ffc56d08ed362e1358d8a9bf71d943cc81f49be347748fe4def8bc601e412c83f50ffa1e6c0fa4dc38d9614326cfc79103e9362e16c817523ba07e2680c5911a024bf40fa4d7b80f6024a03bc3b301be01dc3a34d6f9ad21cec3924d698d1a13ea6b0c3270595350603d8d409a9b16b402683d49a8317741f94d3ba49e47f269bc69926ed2f5e01f81f8969701ec2ee91b507e5290e1b99268845f166c01f8719036634ec11782d1059e35146a086b11ade35a42518a431ac212d493e851307da383498b859b007e2d2c0fa825b1af5290e251859b007e290c5eb8d871a5748541e24bd785a235145a58d7b0b3600fc27e8e0d04b607d25a5c59b007e1e7c12781f49487128c98b422f845e34ac5218d44845f35bc2cd803f0ace2f5c706822f1ac219ac5a584a31ad21ac49f88d411a9a0b7c2d8804f03ee0814698d1b10f2508be24e80e1045d2f5e6b787190366) (ReplayFast.packedGroup 6 0x18ac27e84ff0a8a14ba2f0c2d71c8a08546f34233892a29e411945038fde1e62119c4951d6608cc262c4a5093e3b8a119cee709363bca048c503012212541198dae812302446f185e1282236a435880911bc6131409f80911bc616547608cbe9bbb039c08e4daf94f213126bac00f235135462568eb28bc3036c06c8d751bf219cc6a84233892a126c11940919a56171404880b9197e098456e87990eca2c9c42c8ea8812334ac2f08ea10a7615042338d2b0b2a178475087210e1e171432b840f081632fc7548e75012200d456e84a9262d17862e28e191a56377401d85e105ae08546d445e180d217826bac53f0a7a035c06d84931bf1343606d849b1ae917862ca85cb25fa07da034c5af0b5a17846a880690b8a0b4c70c45e19a1a1394387871d0b8a1aec2f080690cda0b642d785ad0b5236bc39081bf1bba395c17782c9058e006c19382930425354629f85411c1134362d685af098a1ac42f085ad0b5e36a416b80688bc316b42d785038b8a3862119ceb31bf101a62d685af00d237bc2624069846638042d685af0ac216a429f853d00d237e46ce8eb3096219ac2f085030926035c00d924d246a04fc6ee82151a1901a61198e010b5a16bc29d853f0b8a35440348e1d1a5e12f460984eb181d387609f8e1d1bc538fe33e838680d3354471f85af0b5a378c2d382330ac2171401881f70f321dbc3ad80690012382c9ea8d2e9c7f38042d685af1c3b34ac10a8ddc9c332c9c65f4e0b8076042a6a8ce0b08d213942e284bf01ee3542705cc01046712542d685af1d6637e424b82329c1338649498dce9c0337bc6fec71d0b8a1c3c35d4df98a7e15046f292931d4537be6e985e1007615840fb87990fc6158429d853f09f6125425b83c50a05378e29f85411a1a4a4c67c4dd38a7614fc6e3c4bb09f536be29f854107c536a629f85411c7a4a4c6e94d51964e29842d785ad197f14fc2a08d50995f32bc2918cbe9b4700fc6f14d9d896a12326c6ce9d1a9534be5938d2e9b1300fc1e14d858b2a00fc1e187e50f365132675cd390992355a674c30b19c3052c636c779073d2e9676484fd1ddd2cc65988b3e972f05ec04b4b3199c2146c6714b2b84de09647054b27806e29842ca80910a7a15041308add0f321d943f18b270bd2102c2068407078601d47048e80964f024426482770e421c3c32b8a6115ba1e548fa87990fc61d9413080370b2a2cc45958f031c1650ec0628ee1081229e45938ef709460f12598c4c904ee2b743ca91f50f321f8c13080370b2a125426481bf0a7606b42a083c5164e10240688b2b27863b82595c53b0a7a19148f485ff17522e942ef85191c052c9e74c8df90bbe47a2587c16f012d2bd6073811495bb00dc2ca941e951f4bfc0fa4805883e48123d5c5af0096080a38bc59503e9178e2f5824a88df1d1c237856e8bc314fc2a085af0b5a36149498da28a5f4cfc21345038a7e15042d785ad1bb64a4c73a45018a0614043c644c58a7e15046f392931d4911de022846d8b4a46a2119c53f0a8216bc2d680a19bd24a4c754409194c208cc7598717105e02447738e8d0142126426240a18466298438b882f0142024474680390b263acc773807b035a06d429e83c50fb61f9c406846d07ea361c2f18e2b1c0639bc1938c11031e39ac5478361165511b67598ee7076211b429f8c9088db11b43a384771d52130c262ca791de511de024853f0a820f92048c091079f0f3c24e849714f23a1a1e7ceb30a7614fc74284a309f63b8a048c419014201ec759809109fa3a142c98039078a1f943b38261012e05bc0bd85211cc61bdc54240df8bd6188a048c0a100f63acc0488e850b2600e41e287e50ece131406ec261012d024620c80a1035a06d429e809101ba063c729817b1655037629e853f1982150465785a300f60ec437b8683006e15f43368e150fbe038440a800d00920f3c91a8e748123150429e8caf0a76332420c85a30bee028403d81ad036a14c42c98039078a1f6c3f287e10fce20343b3882b19fa1f7c2b685e108ee037406f84c5165614bc048818f0db61ca404f81d5067e1b8434188610cda33a40d144c5883209843d540a19d663adc75f8e7b0b2600e424e83c50fb6203496c8ec90b46104c0508d871c3a19b434186f715ba05ec72d40a188823afc7598eb7093a3b2401c8593078a1f6c05084258a763252050ceb31d6e3afc27f85a3076633ac29f85310a82146428d8add198e32d423680a1182e1a0c3368e1d059e38fc3588ebb098a130c2a38789100a109256ec1ad036a188437b818f1cb609ac56d482f8b4e4f4a3d5c53b0a7a1eac6648b970a4e188466647ab8a7614f429285291746188466f47179d6606b40da853d1b7a36a40c58db309fa1c5c41787ab165520be6d48dbd1d6636cc27e853b0a7a05ec6cb882f1992149c66686f704de371a417ceb31b661eae24b8a791b711c5e27e853b0a7a1c5c5cb8add0a4a2e8a38bc4fd0e2e371c2c885dd19fa1f9c42391e88e2f1c5c0bd8d970b2a2cc238bc53b0a7a2cac59a85230c422ce2119ca61035a06d424a82331b7a36a40c5807b0f56371c1308af5096236742c98039078a1f6c3f287670f36025c0bd8d970e2e09c44178d8895eb36f40d681b5031614ec29e85411b6613f458785951662365c0bd8b27166a2bd430c82d5166e364c22186b11b5e)) (q (ReplayFast.packedGroup 6 0x27ca435c4e5039e0e7c92787d310d604940918b6909ee2daa947c0fb24fb4a842a9527b8206052a04cc09924e306dc0665225a44a034c934c0ad0c7d494e947921b1005493e39892fb100549369388066a46b078490f51fb809a47ea918c2a3169148565a482a116f527a64f482a3054227c24f4cb47055627a2907c131040e0bfa56dc10315b5482e3b28d7a813315cc2b88723239603345fa80ab0c7d025604c8003012947ee01991faa40b015c93751fb80ce48bc42651f181563baa8f4c0ab051d47764fc8b4f853e2d3a8edc36318cd474e5ab8b7b06b22e4a5c2c2890c7d2de65c2835906822de25c2cb71069a2e128e5c1a5036203328dfc0eb059106260ed8188a36b19245c851a780ae0f9a8cec5af0b8e210442291ab0fc646fc1e14e1b9c360f0a824c4311b953fe63228b909dfb10c48ff4ef5821a002c04b4eeb83b60332770c01904913b4e38a870d0df1354e2cc8d529be300dc6f84ecba4b64eba3c2c5370f093b260e8930a90cf17b443342c18b120b02117d3db045d3b0601c83c29b1700dc6c54eb78b2247c2752c51926e93a8e01d91da906f111441b4e9d84c64dfa2fdc7270bf53a6e23192a89d330d349524dcf8b66373a27fc59b09fd33ee01b8cfa979f00ec5e74e938b264a6a740c039078939ee7698eca9cd7165c8e54e678b2247ea731c51b270d36261b792f08a0f147c28348118b36362212ec25d102108363a1921e825b04b41064e6180621c5a716c5a71c59396e1a9939c895f12bc9f84e578d9a4e623dec3710f79394e0ef930c9c9b072c97a43ad875a494a401c73110051dc622987709c9312d493e4e1d89f24e7a70cc53d233938260d281b101a138061bf838702c20cf26ffc5931099204603c88109bfb4b441224df98082046a6f7c6992699379e0ee93949bcb058c2884de383be15626f0c04300e5376e02f83e49ba706bc0d3818a890f006c09584869b9f17942ce858c9b9716e41f34daf8e461c6c29f812f09c2367602d81c0841b083417f4d5d9aba031c0628f149abb3d1405f8fca9aaf0b641688ff89aa3046c0c54d3b85520aac5bd422f845e351a694c66f05952fd62a080ad03812bbe0e7814a915b079c1db85c10d8d22ae45588ad0b192a765778d2917ea03ec54e4d29820a03f45404aef94b62bbc0818b0c99ff11ac28f904885b70adc16d4ce78c6a16323b8c3f90ebb4cf42ae81a50352144c3a2c715238118ae04f84470c4e10a22f0c1e50e8a156a27fc03f1a51108e0f1846501a10f4605681e101a10e960ee83a48467118c32d4135839605fa085c53b0a7a328c58e8527194d024604881ad036a17142f084ff1dd2042c6b68ee3164e03dc0c585c5164e3bcc0bb853d026a10248da8eba826b171476891a708463aea085c4ff1dd21d7477384ff0b4e4f542e28091098634bc06d85c51a5e08cc034809109fe1d741de862b1ae61dc409a810b02820854724410b806a34ec0858f030ed2103420787491d7e3b5c20f83d08ee314fc691813f15551d7604884ff0b8a1dc424b84c30a7614fc0d681b519ce2c6c0c580f7097a2c9c3ae8cc309fa15146ab84091ab9339e261853b0a7e14f464d851b19391dc627f8ee90c5606b40da85c51aca2c9c0bb80f703161dc46738141042a3902673c1ad036a171427f8ee91aca2c9c07b818b02ee29723b8cd1b027e29723aec53f0a7a130c24b8cc089ff17842e28771164e35b467385c50ee234bc6ce85e109fe36bc048862b1bfa08542c9803f07861f6c3f2880d0eba35447338d1b19fe371e26193ec9b5f164c048853b0a7e4fcc42287e3007e0f1427684e91939354624c84a31dcd339e2e287711a5e1784315918d05de37f2648c0db01b2388a249c53f0a7a19ac2494c0380aa01ca3b8c77109fd2ab664884eb192913fe2f0853b0a7a3a1c673823309fe342409f8aa9155a2abc33e8ab30a323a3227fcce70bc214fc29e8c031d0a19ac24980d70466165401d813527ea18ac743814109fd300e67381350122178474384c30a7e300a673c5c5164e352a2f0c53b0a7e17142f08dc71a5d17866938ce70b2a3544742823301b6352c6d78dcb05ae17826e5c03b23ba07da6d7c1771d1936a69e98d2e9a6b39845964d27896e29e2673c5c50ee2374c6974bcf85ae07da3b8c03d0b2608cc1e287dd0e9a01a42e4462b8b8a339c6f482330c56376c01f8593078a1f943b387db101a1f9c3b88de5179e34d40bb8cf91bc213247268dca99f313f46ff8cfc8c5718ac6f384b719f1108e390870f0a7615042068423163d33e63158a791bcd1dc63158d511bcd18ae048853f0b8a1dc46ed8ce7046618ac67c813f15522aac26184b11bc91dc62e2877119cf2c9c69a47718ee237a25e7c53f0a7a036c06c8de51d5e373a3b8c0f70a7614fc0d681b50a7a1dc464d8c9d0a36062c58d4771807e02442c98233078a1f943b8853b0a7e14f42618de5077648c46e780d9179e339c169924c99cf13ac65fc0fb180d2f3e06c8d268c57024407b853f035a06d46f485a71c5a34d40c58de502ee130c58d413585ae04d49f185e18d6238e209ac2d70bc204d46ed84ff842a38e209ac70f0e3a171435d85a7008604d48d4413b846a4e6a09ac4b1012204d410a8de4826b130c39081bf042a0a546738de90a7614fc298853d0a822aac5e78c871936327409a813b014a) (ReplayFast.packedGroup 6 0x115c93445fb8bf60a741538a7a8bf72a8c14c8a7e898302645e184c08b1f0a9c54d44c18132080c3868bdf1a15116e2758cc480eb080c03a863d04fe17ec22d809904c20944131858f0ae2130410d8215234e3db43d58fe0898318f405c858f0bae08840fd820905123c946e590b30062427c026924d1b6901d62fd809904c2098c10185750ae615c439187210e1a18fc20e80ad17be01bc038821b042a30b40f08311074e2dac7b68fe1232249a47c185af048e092477e919902d201d40108fbd022a070409983af009e3d8c260803b01b21fa41ec4bdf8132080c2eb82211e5a28ba2fdc70d040648d422d809904a2098c2fd859f043e0a24103908f18ca0c2461c45fb8e1a080c91a8c2c88b7026413082630406163c2b8829d054e17ec5ef85d708b618f45e18215234e3db47f08fbd0b5e46e47064bc38bae2f0c110445b862e15cc2b8863f178a116c6cf4c2f81ca04ca616ca2f01312f7e2fd830301320a9c2b8871b0e5a175c18b831518da28bc31e8bc30442018c8d38bdf09da19fc62e4bdf9d924b5c0908123024a2f7c617810309c213d46164f2d8ae615c431f81e1042a115c91245fb81320a9c14e825f040615cc2b8870d0e3648d42eb86bb043e139433f867b178618fc05685fb178a078c74ec45b01a117ee153829d17921c9c0e88c6d0bf647542a94bc3851246422fdcbc31792148c2fd4d0ba46a28ba636c2a708864bd431e8c5a90d74ce40a5409981322e420a6c1cf01f60d5c636814c8ef31de40a6419581de070204cc099040621ac68582a10e5e2d2431e8b87032a2e3c2218a6f0606018c18a8b6502464b5c276867f1711342e68582029b3f078c386855c90d7080c04c80630e1a1c6c91a85d70d76087c33d8a6f16f64b445ab8b9305421cbc88e83591692081c4354a0986160c245a840999722080c05c8d9f088228241818099038607840ed81e316f629bc56c8b8f05421cbc5a4863d1d3a4c245c4868117260d7c726921b073d3a762c793af006207d43cc875b0eca019c0038049009a024c6e585a71f51387e1508b4c9b3f033c1014d318b620f62685d39116f510be0188e61009a4822101c2030ae61c34685863d085e098c8c8826114024cfc123824923320c9c00880211f062edc08a93949a17080c2b985710c7e10bc131919104c20a242eb8f6d0ae615c431f827f0b1e3a7411091a70f573ef495291ab108236d2217c20317210fae09882fe851713dc35d42038b3e080c154829d267e09848c882631e5a3a7421787ab0aea15cc2c785710e461c8431f846705120a2c1d481e504423db4918831107d62dac8c18fbd1f0601cc9528d31273110be7f086491fa1080e2eb8f2d0ae6163c9f891e71c3e1914101803719f61e443cc87a523561f9c3b28d0b279e107431e842f1a8209246cf90a69a17191432391e70ae6342c31e82492156367e03c825d0546024a685c5730ae218fc8d3827f22be097485582891c1a41d2101c6450c8e479c2b9858f1f9e080c20e863d085e09247e28f7d00fe169c2ee8d0b27d5080e77e8fbb0ae6163c2b887230e4218fc233827f248a0ea40f282151ed648c402785b12306080c03991ab005a367a70fcf2d1c3e3f844f98b69018a18f49e791789c3f4fd456e87990fc61e448d580370c923cb49f8857313e62da4151863d20da010c039804900a201548de828f20ee4c7c9228e1f255141b62b891a70b1e4e7423383a9275e08548a192a520d94e762c783c327394fd62c793af0b4e3eca9f8d3bd1e594fae0fa8cfb007e3ec23a7c74f0f214f966fc93dd803601ca796d22b1a753c9679682891e494f3e23393bf862e0ea29dec317044d4eee1b986f8a75f00fca24539da29e19248ac539ba4564e6a706c5b11c194e6e69d8b90a73300b402081f7272b0b4c7b1432981de0ca29c3c1c9270b0d7c427537f904e1f429bdc1e308c203429bbc0371bf650ea9bac0371bf602528f2c0fb028d06563869258830747941fa4181830206540c14197807607d20a8c47b274505360a8819702994d6e0e385271c9a489c41a8833017e1ddc3be935aa69b066c0bf533f84be098c1308fa6a44f149c726922703053a663948e98a64f0f9c059828ea63f479c233863d04911fbe2d8804f0fde080a934c5730ae2490c934531798ca30e41848ab0a61b0a9c1548a2aa61705948c94a098bae089a4ecc9d9139203ec4fe4a0194120a9c154829d14014bfe88e910b0c8a4422934d26901a14b360e792cca54b013c8de4e1f8e461c8431e92311c3e460a915d2a524554bee0e88ea4945f28bc97ac2a7053a2f02978cc9f195213ac55852e582da0cf2954c5e108cd1eae31e8a028f3b16bc3d5879d0b8d4a9615482a7145148c60d89231051d36be4ea829b14fd2ede50c829b176d2f1e51e829b17a50ca619482ca945f319414c8bd294132f1c517829914110fae6d792a507d548ae51e82a518c90fae31e87230e420fac915801925514b66322914e9b5f18f46d752a58c7a1c8c39084d71b96006405992a4a0ab19243239054a5a32d5c5bd830b14dd48962b9857124494aa602f92a5a5a247dc1474daf9b960f8c00c80b31b5e4b44196828ea35f46bc10147ef8f461fbc906529b83ae493a69dcd3b13e5488e2309222a45b078c9165231865a02149684b6b8e461c8416482c7065203ac0e04b69a462)))) (q (q (q (ReplayFast.packedGroup 6 0x219628d815910c9465e8cb9218a37b17bc1234f2584c609847b14b0181f6040c5804ee18552287a553c443154d396e131938096d3149472d4a7b83d2079c0f5935e91eb1c6c09888f51a6e0edc92d81e703d60c0247ac6370c761c6c1dd91bd24b6079c180407d96d201f403a8677266501f603a8a7b16d21764386871b00fa4c8477086bb26664afc47a84fa9dc329bc77084e527562e3a770cee106060c5499988f517124afc9b98b8116ba073c0818f25029523d63178631171e1c6c27b866b025d01f603a8a7b16d24c84537862d0c6218bc47a85430bb21c6c38686bb09f64cfc7708b8909ca282403e533f8e3604b48f681311b9646f427148f5971223d499cc4ed14dd23d65378ee106060c545c4807d96f6176403e844116ae19647c18615172501f639880b90c6218940e88b87169223d45b2812300f94cce317862d1e114c8603a8a7b16d24474770c5d90c5e18c43168ee10cee3c22770c3170e1a0e8c38d86bb271e07740d381a5277e13ec784871b0cea19ac1c284e324aa3b841f34f0991ee23cc2c641018e523c2207cc6f70d0501f627685330aa649f496b883101f2040403e531f803a0f9a984c1c906ae0e7a97ac1e704394b460ea84450aa53e0e2918f82a23b44745bd52c98afa160c31f52a99b96138a5b4cb6917214a961ab88baa54305a4124529f8e5203ec2938e5aa51f033c0688e0902ba062c02093a0a51706dc068528388c6033a90ac34b0175427e031814688fb11f426f47ff834a0e9a3a5c529213d01f61c787ff014a4b249828757009a01f43a54b6994f62da490a4f0983a213b408185231e112da69c88b68a4d3076c056845701a1120624083f90a1949762f28622a49b079c0f582fa9cb707142a7883510661ddc3be934d0295141e29b85070d82209c3c747c99cb60d4c0ab87c895a70a84569523180624824730522585422d02673c63919cd2da65b48a7b94f618cc5c84d3b8a4a03f42a6929f029129ee3868a7b24b234ea670c30b19c134ee53d93bf1a75413e8288645209d33860e78ce08fd30c143f44bc389ea2f0a90dc12303a20c1c947515f8ebe025a53dca7b171d338607d835719c13c963bb87d326e219d45d54a7b94de3c948ea8a7a96ab0c1c5aa4f259e4a18dc31d863d00ea1c6c53d84e522be13b469d8adb0b1a2e245e1c47d025f137c26d812f07cd29ee79280751a762f0c53d4a0994122dea53dcadb03a229ec41e87d70c6e18ec5bd88f70b1a2d5c9b886751725483e1dd83b709b546f60f583bb0ce61632792c63d120e46f45c7872d14de3c948eac4eb17153c964218b651e4a0c1c5ab4f25a72227cc9c7870d062e0e8c19f81dd15b23c945ab484386224ccc1038842a37b18f448386370c7601d438d91bd27224e3c18b81c3034e07749078b8f0e5a4752907d1a707ce082410e51d58a66138427184e50776154c4798b8714de2d944f98ad9106216341c68123013e12143ab81591719241e5c78443170d241648289070b1946f6188920e857f0afc19c51b989da074407e92a12505457e1dd83b7120e136c27588fe95b707a40f391e894b32b6c5358a71020a29628a1d1a109c142ce8a182992165450e5e0829b145144765a4829f13e542ce50182a5178142c60408248a0ef098c83b50ad8d82056484fc6e30f071e0c0bf508f824a4b3283bc25121591e1e3e28786a0db1b0c1904fe18f760baa7e2c25121613e0e1ac925280eb01d47c185d31fc13e0e7c1846300e93e0e7e28f8300ea27cc3198a290532280a0c0c0fd03013f167c180750c663f145bd829f16913f16152829b17813e0e03a85d520da3e0c5088f83139e3ea47e2867b20ed3f1603a85d51f8a3e0c51d50778e1a3e0c4f98317243e070c4ef8a3f04c241d27c1c0750baa41b47c1507581f63db27c1cf83053601d43198a7d00ea17547e28f83053618cc5e88fa900ea3e0c31981cd05362ecc572808d01f63db433d8bd49f0701d42ea8f8320db11047f0c6110cb13f16308845f0cb13e0e7c18a6e9f7b4a842a64f8396ae3e0c7ddcad91f5307749c74f8380ea1754308865908be2e3c7c1867b17253e0e07d81cd0e1a1c6c1b2922726b602fc181813509ca1aea7b7c131060104d607d83651c9a149c41a88330eee1df40a4819b02693db61b292269d134c847444f6b824e1332796c5271c9a0d949c54b2f9e5a2cbc57c4f2d81f603f460a4b2f82062cba56dcf2d15b62b52796c0fb01fa2d62792c1d10aa620cc3be80fb24fa3b240cd80bf02f93bf6945855097c70a7415489fc95d72bac07e8be29b3f20fc7444ae784c209447b749e593ca0a6c5734d5180ae10e2685c29d055227fa5b4cb69198b0a741548a02969b331415482a316993316503829d13ed1c1e1c686870e0e4e4a636c1a50a21275655182a513a91dce3b9814e985b149c1af925297bf00840af8d5097872e3c22192150c7a2e1a5b5c12325ad1d2e03387590e952d3e1aa929a94ff1cc492e880294f71cb42a94a018f760bb203ac5a300e91fa61ab929a8f5728044f489f9169e2e0a2fdca2f098348545c8420394da026653482a114ed01d62ba87230e421c34101809904c6098403a84c100e217ec05587ab246a078418883a716d62a0c5498f83056e0b4c54b8f632332197a3d5c0750132163e2c78ab08bf7080c03a80990ae615c431f85fb03c2) (ReplayFast.packedGroup 6 0x14e429b940687e301ec1f854cb82ee14aaa64c5350a6e036c23954c787e21f9c41454c58c86112aa61c0e90055530629c94bf8a66322a331c04d07a511e63318478857b198c15e54bd8e720e8a1fac5dd07e952ee03c93770502158c11854b98e5a154253fc1d714fd52de33a867b19cd1a161ca868f0e490bb6342871b05da07ec14a46138c12184aa5ac633291952ce03094b28ba7174c2e6858ca33701d48cd5187a30e084aa59c5c107cd52c634a84e0a6bb0cbc9ae54af8c664734a54d4a9052152b633782c6a95746ec6da42af84c22b743ca87ad055d52a6057824aa94f117c32e54a58cd2199c39244818d9e1202960c6cd06793916088811325210c869b283208a971ca429186c32582152a721ce451c860702a51c617276d4a5e33a9296a94335ec8ec8d40a93f1cfc91a549d8e5a07542248552a9370de498a4bd988c6105a26cc1db1d3501b626c805f07d101ae34684e0800301b4000806a829b0c2c0a64a0597b22812a4cc5e9080d525e2de8724976315cc2034a49a78a29224fecbb113f952567088e18a63f4cbc14a863d27f54c369dc802b2522015414a4c7383ce0a5a5cdc3b9076a1062524cc6706823142515c6230831122e335848a93eb27d463982ab054a2e6a4faca2b14920a9c4fa4c7396fa4c3463951db8b024c7a8e9d1d323b62fcc1ae8c0aa3b70d548ed537391e623dc0154d138afa4dca02dc3e900b647025a9cb7916a6344c5b054938bce188a5eec7d30f9e1eec3e18bdd05d5524638a87090cad17562e785d50d8d523e0488a60a91b1764087c73b0cb904260878005021148ce2f39232a917012ca0cd41903e1509e2ee82631ba1316662c942699071cb43948c82a913337467185211675521e6558c6306be2c7a760c5971d812e162f78b8488fb1a4423e44878d22121aa42c59919f5520e36592b287d71a641f543ff8da60ffa988c3732621140629a850088df0ecc23744218a721082297c5390a5d10069a48400a8e351c4133c26704de096c7b8548188862612a3fc0571b95116e22d8cce961b31c4586851b18dd51f62dc8433234d51ee0d785109b47166c6d14abd8156033222dc45b157a2b162738ac488b713b422d4b858b762e12483c90717213dfe1358f7e9f7b072c07e8fbc9e1b09bc78644318b7210c431f542b954e2ac203fc07f285551e60f4827497af2f5c9678810a8ef16542cc859b22b151d664b8c850886325278ccc9d09d22aba786c25b1e1938167028f18a8e709bc95640f38ce603ca6f5c07904b237aa9f5c59b26ed4c1613182611fa12dce8c8807c94c72dcc5858b7b069e310a52dca6314b52006400930496e74fac1ad834516e54fae56c83431609296e52d93eaa8e33e9c12c9092a8df13f44bf546b98c651ac632546d8b2a4dda619cc39088630caa35c44318b551a61fc8438a6ef09649bb52a1a50e4a8493a4a6394b6073c0e48a6298b331641a3835f160d316662c83451679511611a816106de0cea372c6c302ae1b923e5c23506e209d23c1c71502ca511419e46e58f061b923dace4d0f960c9216dc7b505b52ba61bd921c95c72f24574836515c52f760cd832297932f741558bc8a8cf2fcc14f8bb2a8cb01cc1105463a3ce0882a30cf8d017e3ccaa2fc619279d51760f48272946328c41b28a0ea8a321b469b5449809e0812944c52925114ebe1518bb29d07069c2ad4bd185462f4258ac34b069a2c52698c36518b10bd611382f504412f667418bd918e52f765e4829f17b92f6614f8bd897a7071407d9448940b28ac52482a11409282e5058a309627112455840f381e61242501cbd314052b8e58982a315c52f2664182a3179134662cd93ae97f7013c69849e793ce0d641af89da93cf279c1ab8a1a97b70a7c4b54a5791360a8444249fd94ae27f25e2c45326352ec65fd82ab05462ec252bca190542283a505ca0b0542295a529c29f1535280e5148a031479281e5038bdb05562f12503ca0714a52f4e68c8bd297b731fc14f8bda94070a845014bc585462f12a05c9cf15620a8c53e4a07940e0a845164b01869a2c12575cb0115d53d167a2940b2209513e5e8829f14752f4e5e9829f18c9513697e81f2a8930adc3e45447806e3d72553caa7155d4fc615b852727e15116391872101d60652a21c23b01154c2e0b4930a9d3b078c0568e9ca86f1cbc1cf5433867e09f2a14c2fd042a0c02a13cb11188a0d4c640542582460ba2a0fc11901e9507633682c8a83702b421c50d5a22e191488a504fa09e0b4c86a5417809a2172904c031241207c2a08c47f09bd296e0eb81cb03a2296a602cc0b180e146460250d78e461c8432f50d5a1aa191486b540f8bde0932a05c13d207d4fee2dc83e2a4e3069c93853f5a67e08828a1d20f22852c261a0835706b22c229f8c0fb0f9141be2d7906ea7d72a840e28b10a79f07a413b53ab98c64e2e9c58ca8a73b2c841508ae4a733325c1508bcca72b09e419c824ca44f072c9134b3f86ae2c8a574cb3f05420d5c1ac8ae8967f0d5c1ac8b3ea67f1c8c38a87210e1a4cfa9c5c2a117a14e064338418a3ef1c8c39091bd216247da9b9c05b07cd133623080ce88d311a4266535f8bde09229adc2b726894d3604281c0a67f16fc1094f6d83963db2999c029004e4af4942532183620cf295fc36106ce2ff2945c1a725153ef627685251f79)) (q (ReplayFast.packedGroup 6 0x206401b839707262ed4a1793ff1ced023e1cb8393176a50bc73b807b0762093c19f856703560e541c88d99250205d406c808f0e8e0a7c0fe8afc81ab093c1008393072e1e7c6fa942f0bd639dc1268d47076201ec6a380370042159ca2b8e1305a20ae40f880d50f2200248d581fe8573351c1c9839705a22ebc2b3803705a207c415c948b1a0a1e9c05c91e68f4f1e543d687990eca0ab41a2808e8f3f0cfc2b0c22904e508062b38e4f177237d45da82011a0a012c3cf824f1a8e33b46ca42019c9e2ee45da8df5072a0e5c1c88b0f040209445a38b43043638dc1848a6884032ee45da8df50ace093c6a389ff006e39dc3d787a70f4a46c43c881f50ac20804a1f86af05be38da587ce4f1d1e1e7c1278d47006e2b743cc87650c42351ca2a839307222c3c1c0479f8f3e393a5dcc2711bad27fea188e25006e51542b38bb9009e39c44ff821b1c6d2ee66fa8567176a36424ffd431176a0e541cb9205085a39f46b98bb91a8e03144ff830913912ee62b38395072e0e445dc82df287d35ce90281bd035635cc21680d09ae706f4902872308ae4702691c1cf03a6274a3a9c4c32419177e29f8541135502866b992491d1a028475f840d1e0652143ca91f50992380c2ef85991e0e10242fe86471dad02860508d2324923a346958ea90a7e15043a985991e06103c77493e31dae3b9c779884d883e130c64347539ae601ec0508d2324923a3401b8f0703ea1e646958ea9075e213477c8753009e523c10c8de8909b36f49928b26885f4cac42640a19ae600dc78380bf1c563aa41d7842f14c2167c8d78ebf00f64924746809301421d7c3a38ef927aa36f2924cf071a3146be2648e0326ee166c2cc8e8d081a3c0a715c0a1006e3c1c29f8541252637a47158ebf0992380c1408d949c573c1c7158d191d1938ae03d83b10a8214fc9498de9076e02fc05080371e0e3ba477380930ebe1d943d287470f3252ec77c80e1290a380c6de8b271c563c0c2f584bd0b6a19b4a6240a18a7e1504025804d01413c1e1308d729df3036c06c8e2b1df23b9a744c7291d11365603c8d9082cf059c07a4d919b22158c2b08231a35e08c26c8c1f50e9e1e442b487a5046133962ca8e6125fa377a3a7c74f03e932fe3a1865685b70b6c3e34c9b8a3a215a412c51f2492209442b4c7789f2156a413c68d09b5206e413881a988319fc33b858c96670e5c31d87248ebb4a1432e474589ee32da0ccc1990eba1d124d5c5b507c51d1622094d9033105ae0b594ea8da739a472884a91b2914c636788070a250666a6085310332110499e43a183c20e82298c53129bd19560f185588a631cf40cc4435963e32fc5574199886a537c2988435033214cc22083f9267611ec64a4531886a1d12202c6cf0b1a10142894435888210d42ab84f3033214d43b88c92886b1dc464d44338cd219ac6f2419f82da1b5c19c4199886a10cc29b8533158610cc21a85350a6614dc66a819916663064081819f19b638647088ce50a61067e36d8537086a14cc2198c1902060664599853519aa12540cf86830cd24b6a0cfc5370a6611042d385a30b3e195466c86471d2e37147088eed093a3c020ccc5370a66306429b85330da631dc1c880fd02de1254381819f03321bfc08c853119b60d9499b45318a6e14cc4d589ad0a6a335429886cb296e1a143928c410d3e0c1c6c846d381fa05bc29b8533135626b429a8cd5092a1c0c298819f03321bfc1cc86d319b61b2ca5b8c1902320c2c6728d910d3e1c92369d33706ca0d7c5fb44358ee210d2225c5b5280510d664d8433888210cc0d4843529be13dc2af4435886a11041fc843707b60edc2198771037a14c4a5284950a661a3439286d3298a10442d189810b1910d621981b703621c0c0cf81990dfe14cc38d8715086a138427b8aaf25b64abc58f8cab266e0d9460344339e0e1104a748f070896535c268843329a1535e2209468a66f14a499b9288a98b169c8d480150b193c1ea70844a9d8f1ec41f8444b889611042ab94de900f0ee42d194d68897110422594e88a2b529433586670372137a225c51507f2112a28ac4410a2a19ac38d920f0c6a18e4a76858c8897169c2cf88071d8e39e42258e909d8f3b1ca6694c51d853b1e3f387db1021201e2cf85a31d8e201c78345158e36539c26f84330a2953b62998771130153ae0b3802a8e8b14dc2998c9c8a2b06bc0db87450a2953a61fc91c0a9cf137426d81b70e3610f2970d2e1073d538e3658514a9a3110499dc50d0a1e1c5499d52c782da4b1a3aec4f71936538c220875d09ee5342367c6cf0da61632a71c5370a72538c1fc8c8709ee14e429994e307f2322aa72c0ad0879538e64d94e18a6a14cc27b8ca2a9bf14d42998ca28897190c22552f980864be2a62d4c5101253763ee8810a9b7010497c54d98e7a155aa6bc5e90b19533e01c83f10fe60f0a3facd63299e353c677857d0fe9501639b85568feb50146b5444b8a7214cca66844b10121fd232ac5390a6e14cc65c86310e761952403c5390a6a14cc324844b100e202c3f3884507de15a42e554c58a7214cca6254d590420f1264dc5350a6e326aa69c5350a6e1344a6883f91935534629c8537190d208641084ee87e314e429a83f0a99f358c6968d4f095e35aa40fc5370a6604fc24d84f12992203440f54cd8a7214d42ee83eea80f) (ReplayFast.packedGroup 6 0xe8a4e1c3bb076a45441dc91451256162401489410592431c15b88ff137b13f48aa42698d1e09a24dac5192315267e2d89448932f253c69b89b2932b0e341c7891292c70ee41dd94e292bf11541db83b924c5257627c88d888b30edc1dc863108b210da2a8c551129b4e444b5494986ca0d8448749378e7e379a492c4eb25ad242e014801f004a005c9b948ff87720eec4aa92c712fd23e61db83bb024604944a48d3713591546444896b1f521542475c90311ce23bc4758b9711fd237e27a920e8aa315444b548d980520ed400b83bb260d231e31988b58c324eda3ffc31706ed15461da83b90832231c2a88843255e007c1da80170772104c3ff865100e64ef23ffc589005215dc2c2894d1216265446f86230a720b2449b87ff06c222d44b1812301f60c1c05d48c78aa20ed41dc92ef114a2e6c20986190882237c4b189c3126e3a649df89bc914b18845cd455190864abc1da83b90aa222949778419114a18844cb8967129e14e449d88e3118e22da452c6410b1200a42bb85851736188c16487ff055223ac47c88a511ce22ec4778539118f0c1c09180fb24291ffe39c836d0ffe49d22a8c6410aee16141da83b90db628ac1da83b90776106420985f708824efc4cf8551269214340d281b10e121c541d382710525154697787271086231c0e38551136a257c4a4893506a6465c96d45518aa220cc41f92db12ba24941b28ea4918f236c45f88c711b20754754499fa64a236c28c899f11b14c962908527136a267e9a481a5271d234646885290a4e267a468c8d10a46236a907c68d241d1d2e082874aa60f045425f52fd8d1a13dc90752db86a64ed296cc3b90776370a957c63d076e0ee405b843ea52706bc0d3818ca5030edc1dc8631087d45ee1da83bb22f64554250904ca4c718c421b524f82c64d224c5c3b70772027404f898aa41b0edc1dd8123024a4832924c0b7238548364a18d371335262e4c591c31231482e18983a29b9b0c4c34782fd034e48822e6c5710afa173406a4aed86be2bb2584caed161237328f9d365270d477699793471d550c863618320a363075c185924e9b974d1c6e58294a35f168c744519d83c248828acc38104f94436a1784189edf05a4a214f078a4e072c8ef4f038e661aec33e84fa9df3115c8d34ef38b7a1a34a014ee98be60cbc1264ee78ada11c276bc63128fd367e293938506be367c3e84ebf8bca179c3924e7d89da39f2754c34d1d493a562d18e8f8cd61a0a746c61f0c1a1632744d25b0b1a17ac1494e7d8a463a22532cb2f14ca04145464e778bca17ac9304773848618dc93044cf8d0e04943b984ce9ce313b466c4e4f8d1a504271bc71b0e1a1aea715c6750cf61632712c37524c5384e3c985692871380e701864925b1380e8a6864722b137d62248e989bd31c541484dd58b964bf456e4dd18d1a137a6dec73b0eb9366614a91cd00ea49726a9c5eb1aa52ebe2c18bae9b2b00f41e14d91a3e6418a6c7c593233935ce39a865c9aa7178c12380810529351e43691ec9a3b02ac14a4d05815a18c422e91c099db185439a929898e701f432b4c2f8d323dba5dad43d1bfd2ebe11c885e972f0d3415b9219271a4d125bbc0cb23cd2dc621694b296db081c14a4b15a8a247b2581c5730b061a0a12ec28104b92bb65768b09162a2c0a5a3c07b172d2d1629f93069687076c6ea4b4181564dea18fc157063d2c3e072811a95fb4c4419c86d10d05205e02094c28f130e3409187888957153c2558817106529a6380832293ff1d0c1d1437786ee52f24f7d4b31bdd27a62b8857d0d05091612280812699206634786ba857b038415e47a78bb219623cfc5d10bae16322edcc2f03810b36209949908350aee874910d0942402215cc1e918e509a62ec873b062a1aea0cac3950252065412ac68f05f907fe38a833881ab4a1432b408f83fe03540478276846710b490241ff9a8e07fc05f8d0504660e5c1c9942f1cee023c74a85dd01aa093c2b3948504021e4432291ab0fce3a3c7068d411ce210749024233872e0e4ca178e77011e3a546a385dd01aa093c0ff82a30403166468e948483ff351c1cb8393285e39dc06a824f011e3a54a42803703fb482c3cc40d5811e3a5406a82691a8d035606a8e3703fe023c3918711040207f411980d51c6e07fc1ca82a104a72db41848a7684031c8c1cb839113d24edc8ee41ff8ace0e4c1ca839707222d1c5b18bb505be091c1228e130b06363a06ac25301aa08041508393072e07fc1238583072a091401082cd1c26023c74a8d4704d2499c73b83b10bb6159c39187111d1e195c2d78dd10b222db45bb82bb108d094e1c9808f1d2a07fc6a380d504020a7c1508397048e160c1ca824500420b3470982690bb606f40d5821b019a354c4f782b713d908060478e951a8e09a40de81ab072e0e44100864513d23a3c10d80cc84030e440478e9503fe351c134839516c60e4c5b88397048e160c1228021059a384c15b85db1aa503561cb808f1d2a07fc6a38269072a2d0c1c982470b06091401082cd1c2603545a241ff811e3a546fa8bb504aa07f61ca839716860e4c5a293db1c26035615b8b40811f0e4c1cb83910402023c6eb8df5176a094c5a38b4506822d02047c20107260e5c06a8bb50bd609346a3808f05a250fa047c0370042093c0f887910f321d94a2b8e13011e))) (q (q (ReplayFast.packedGroup 6 0x45c1ac872b19c233a446680f70315119604d80a5250225d222cc459130614cc0128029003e005c9b9892b071e25042c482c902460744232898902a62334988877f069225520a9c99b013a045c07d886b02a605644b1897e8eff24ac1c789411336162401482c907764c4470c895512fe056c3c3921888cb11644c180250052007c00b93730ef624ac04e811706c626b494f896b1f52233222cc77b004a16141248029003e005c9b9891712560e3c4a089870b120b2407092fd08b213e44bd88a912ea046c4bc810308ca257c2358af512fe0c6415b822b06924b6492783852105119600b838f003e15fc3bd8213130e176423294648ef7261c495809d022e00a400f8025002e1544a5a84410efe4dcc5a7877a8eff231c4c343b78e764a620f7c073044903861c7858900520b2408b81ef0822038404e801f002e42ec18b821500e625ac14c8917251a261a1c7c315071e1a3c1db898725ba26b23bdc45f13050ede4c3801f002e23dc1db807308c615de2ec92c4876f176411343a58e7e0e8c1b483a4871f0e3c2ec8986871f089c4b5801f002e4e44039409d91520274181949f071e25aa1d2c58900520b2c6e6409d813a0c0c2c48029074a15441848941040e0eda1d2c3a5122e02742c48029059615dc6e68bda8eaf3c347024577813a162401482cb10f63734185896a8773056c0ab89a8876f0b2c4a443a591be250204ec09d071f0c2c495409d860625ac39f809d0745079634782fe813b0c0c4b5873f074a15441b4809d117622f49c8829b10e502761dd83b9258e0edc2a8896b06062c2439f83a50aee0da445f8d37133a0cfc0e281e501f6527c43281590efe265c490890f11420e3c04e808d0eae1dec0be48659236225414d89028eff03ec0e2811702b214849ab877f0ef61df43bb88330a9e219447c895d2419219608b81491132018c07084f9120a223c4c587568a9f1ca42a741e587760ee496383b71a6e25ac584873f0aa224ec49989111262049490f88d1022e07940f0893510f61ca404e8864917f0cfc45f88c311bf0c1c49548c3838a26544a78943128e248c489852111be14d40ac894526ae04943bd93910eae027443f48bf917e0c1c46143a586d60e922bbc49506062c242c485770d052c26584896a9317026c4c54b0986da52f2482c389071e241257ac97b08d623fa577caed1036326a576c46b1ed526468dd8dde92bf0edc1dc83bb206a40f420f902c923b074493e48db92be261a44cc8db123a22640ac89910ead270e0e281cd10e526fe0928aee937b02ac5b649ad8532245a4d4c97f249e23324cec5370a6a26a24cdc389071e3aa21dac3b50772104a4c8c09f013a26424cbc3b7077604940918996822f1394907811691b3146c0e58729215923567f087c69157126c8a9411789ca267446c89ad273e139401483b5002e0eec983899d11b223542c2857f0aee16244558029076a005c1dd899b022e03f48c290271367125c81148d989ca26f446c89b2937b13949cf8982923b0e241c78551123926d613e827706d209324c8c991255e24724d9c8a909d225e24d2c35f26ae4c649b8499d92f613ac454492d8d821cac37148d187120e3c2a88910914f09441308f7a8fbf06d439241ef933a07bc3ef83b5077624b490784bf0cfa24c407b893b11b2229c9278e1d126626d449a47df8052005c24a811b076a0eec3ef917b093e12a48a841ef85a607bc3efc3b507720eec81284bf206e411c82684fd093a23420f7c41107761f7c0f782611fa51f7e20883b904c23f0a0f7c411076a07bc1308fac83df10440f681ef002e00a408d8495078a1f6c40687df04c23f624cec2cf1255252634782fa923346ac4cf49058aa22462475c1610669239e01b807b25ed23461dc83bb133a4b649a4924f0a1a26940d287090ab6234245bd2a511cd22c639f9238915f2bb4584441192920cfc2c480290aee16141da857f0772270c4578e6d06e60dec1bc94830596239c482890312d62e6c167929b08821bdc20848af867e16242bb83b507720eec3418e1d249e12fc07b81870832104c2fb8441115e24ec49a88a725f624ca457d20f067e22bc48789b3137e22dc1ba812503a225ac3988ce8915f1104927920f067e038403183b507720eec475938912d622c41858d19115e45144de915091d70cfc18188b112d60dd41b5831311d522c6395929b135a423c45849c38b1215dc46c8683076a25241dc86f7083125261da89491a3244824a4c92b138616242bb80250b0a15fc1dc82d105b22bd440887db0f4a3a9445d894906960d5c96c855112d6240c12485e1120a146c8b59251215d3a961da83b90832188475288cc95eb0ed400b90c715ea40925cdc3b90776434c86884fd2191270e1da83b91736270c68c914497370ed41dd8d1922a1270e927946f076a1d1e68c915487571f8c40840e1876a3c5407090e9062a270a070c3b51e2a0c0c5cd91211f5a0ed478a8f3f00620edc8a0804d077645441dc91450b1200a41d5801704c202fc03d80930ebe1d843b287470eb21e6407080db00ca07c4863902506160b2c57a836b12d53c5678a8551122e25ac014801f004a005c8c5937305364e4444449ff862e27fa78ac3b70b3634648cb82a51e2a47ec7dc519784c234628c5c24f1a313aa62a889169d4b0d944c44b9b867e0e6c4b58a2b8e7e) (ReplayFast.packedGroup 6 0x490418c8345068224a21a2c31903d607a418d928700520a7c440431983d607a418d928712a2249c1a4831885cb07ac0f4831b250e254a133c26706361884a3c826784ce09440f581e906364a1c476831d10ea48fc478834505ca0b9c47482b716ad0c7601481e7053e0a8c47880251211099e18d82670e720c5c1d14267a8ba099c0f581e906364a1c47883452106009c00a88e505a6045418e426783d607a418d928704ce0d3c1b38950869f07ac0f4831b250e00a41c6829b1101099e18d8267247e07a41c4834f063600a414c829d04c625bc1e6c61521250e3691f831a8713099c0148389053a23721c4c029262a0a64464426783d20c6c0148267071221c415188dd071a18540f48f7e871b0c6c0f4861528e10e261a7858486cf0a64014431b86ce161418d436787120c6c12781a303d607a41ae83670a0e23ac4644389863600a40d1829912e10d1e290935686370c6ca2e890d068e0c0c0f3831511d22394451812306b24dc40e782e50fa60b4c3578777213e08821a3c31b28ba00a471885d90542242218ec02903ce07a47f782811fc90c6e0d18319a8ba23c2173c1eb03ce0c544a442e5805207ac0f381e921060a0482c42b98332397a0d1c317145500a648a81e703d247a4014412786822392014c9150572068c014858908cd00a648a82e700522b6c28f831b088a162444d402985ce245409381eb03ce07a456d93b923020a3c38d86250e2a226c04d81b1035206dc53d833d271e1cb44428029054e21d2014c88503ae220443e853306320b941a3889f10f200a41828a7f2536146429184e506390d1e0eb838d06f621e44388305056e055c3f48a7f0f0a1394292851b11220c7644680bd11250b961c681eb03ce07a4860909105ca419a18cc33f28b9049e48a812712d207a40f3828f04eb06a49c7412785ce245418e82ab06320e640f4831b0b12049c19f8347099609d44e04127813e07540f381e927720a3c38d86250e2a06c40db8a7b1296049c18488b2824f1cc41c4880314fe4a6c3ea84e50f9a10a421383cd07da138428989af136e1a1c0938500863b245415581eb03ce07a49dc9181051e1c54990896086370ae40f381e92302264a173c1a3122a16244dd81e703d22b6c147889703520aac9c7896c85cb0c6c18e82e505ce1e322c4c1e703d246022bcd2c106f9147e0d18915057215e428f88968af3068c48a82b90892111c4c7451f8886222a1a2c51f11720d14476451f86860d6c462450791e225c41a88950899724244b7834312c1124627c8556857302dc31e82b88347245456d93b90346007438681e7002a4a8c039822103ce1ae410e41a3922a4ee40f481e7051e06a4386858b0af2161c2c081a30aba102c37341a3922a2b6c443891527721c340f481e7051e06a438a81b10ab61394289871b14f616240f5833d0346232c49f868712fa25dc4a98aed0a3e206c42b438b8b1615e42c385811e11068e48a93b903ce4d1c0f49181051e026c0d4871b14f616242bc80150e1a1c540d891a9003a06dc2ad858b004e144c24886e909ca07ac19e8625131a266446989af134e147c0d184190c420aa447e41a38e96068c46088c511ae233c3ba88e08347068c4ad893d12ae25844b2838d0d0e1c9c28341a38af2161c0f4877b0bee188c139833f0346252c4db89c10eea26820d1c1c70346268c4dc88251271068e0ab838b038e14e4361872725b6218442d87cd03461e2c265862a8ef707a48c893cf1202243447488fb0eeb1a1c577474b933226c44ac88d3135e269c36083530e4e055c0e3874b125d1ba638d92a88dcf46449e78f088b131c3463b458583d215fe12882611ee1154630c947888cb148449642758c4209d2175ca6905d511661bd819088231ba437d86e6878713d403543bb89d626fa1dcc69d0d521c921dac64d0ca652921d2c593009e37b42e384431076480c1e1438f99562c7c2908ca283df16bc2ca85c882a7304c2248a1282971a2c2e14117835206c40c540e18a3e14a42928cde813b3e7c8978177202d00a643e888510f2227c44087b71121007e00b86770cfe3b2a00bc92b0052005c153801e8053253400b801f053a0aa4153855110ed005e1da81170822038427c92fd0296493c00b8029023602741dd897b115225e44bf810308d61ac4803414b88c213e446680170052046c97e809d022e0eec4bd88a912f204944e180fb19fe052c4bf88ff0eea4b641dc834b0efa4a244c440e19306242c0a980e11299054e220801f03de15444b5873f062e379c1d281530546245a0f7c01f0c82027408b929b113a0aac1ac83570682228443987bd1105054e00f872d022e21bc43f921b10e50386220801f013a045c94d82a106b20d5c1a080e1114a2484471896701563622070c8b7121e49b44774025862e176410f401f9152261c3bd838f003e15fc10985d9002e00944b58317272207ba012c02511b625d41c78941024624ac070809d022e073c0a9898906b21cac9b892cd19c233a43ea8063119a040c41c8eeb12f2222427c92d11305054e0e788db12ea14e41c789410246261c3bd891708ca24ac2c480290592054c46693110efe0d044aa402591b625d429c89870ef6245c2328459071e2504091892b0b1200a416480250b0a06c40d4938f12d6073c3c389892946185c0a98715119a0dec9ca4787839e)) (q (ReplayFast.packedGroup 6 0x11ae29d83470a7a33242468eff07761bdc3c74347891a3bfc07b83bb0a7614f41a38373084a2c9c6b284971ada1bdc358878f1a8611ac60d44259dfe0eec21284970d5a35b437b826f1ded10962468eff0776359437b826f1ddd0d1e24680f70a760d1c4778c231aca2c9c3578e41091a232c33682cf1c450d1e2468eff01ee14ec29e851d18360d1c1b586c5062e1092362c46b091a39bc35682cf1c46125c713446b81ee2c9c1678e6f1a7d0d1e29e853b0a3a306c77f833f18f223e4395853d0a76147460d848d01ee10941a3849711ed0d1e29f853d0a76335407b8346884b06fc0dd81ad036a39046a18497164e1ab472143bb877606b40da818a8777109477f853b01ee12341dd837b06f211ac5ae8b811aca2c9c3578e41061629d21ddc48d1dfe03dc1dd86c50a3a109429d8bab11de308c1ba8d65164e23ec3578e4091f714ec640830b159d1b1621283bb1dfe0cfc29d81ad036a14f45d1837506f6062c60d8c790d8a23e61858ac68d8b14f429d8cdf0e56123407b86c5092e390447bcd650d5e2c9a362c0f70a7a14ec60d853f19aa0d1e56381cf068d10961dd8eff0a7a148c28b86c511ee109447c8ba706ea31f247cc37b06f22dfa47bc53f0a7a335c1bd8b9e8d8b307c1bd8b5a884b0eec28b8eff084a0dec29e8b8c884b0eec27385170a463bfc19f853d084a4a6c1858aca884b06fc220926511d90eee1dd853d19250eee77f833f0a7606b40da842511ee1b145ce83750316305c63a83bb06162afa1ddcc750a7e331c07b88030fa61ddc1dd8abe8d8b06b40da818b1dfe0dec19f837916fa14fc5ca8b590a76109447b873106e62dd436281d70d0e2d9c0dd871d01ee23e473782fc91f314fc5ca830310061f4c3bb83bb14e123de5cc837b19a1109628c842488d714ec29f853d17422e8c2358b9891df14ec29f853d19b6337c2358cd091db150447685170a3232d42228a4a91db14f42a088eb088a32ba475ca450a462942343c687060a0adc5ee839e8f1f1e3c47584c9165523ae1378ba48f1f35fc6b2825b09fa33aa332c6650f1d23a60d681b50316363407b8b268d131a2c344871b0c264eda472c5290dc5238e30386110b192386305861b0325237e0e880fb0a4e4d649ab48cf8b6616849fd83e708fa35d21e0c03d07810f5e4c883d68d231a4409584dc803b233c00e4347824a33a218cc159068d007600e831891bb07149f848db83ce236a00ec01d002a0c5c03992f491b7088446bc6af0439234e8269185204d22fe29088be91a3176411048cf803a079c00a85d928c9233622f857681f3168c07c48cb8b3e1a0a464c59d0c45017e02f8d9c918f1cb493c487990f2062a462c1db1187224c0c548c1811217d412442db85b648623e3c7c70f76509205ac0b5005522fe0ac920126fe4e1a45ec2631a3107f613080bf006207f4a42469189b637bc34882c886630cc41c048bb85aa07ca45cc4f30ab6069c05e48b7808a03a4259811a916719ac2589272915f16dc0f3859f0d4e475ca5288a98be616322dcc5b9292d005e00b8dbc914b005c74448a3802e46ba450c0171c55227e00b8e8c8b9b005c2e6489d802e4d2a44dc017175d205e00b88168f3f005c3cf4899802e3102298c0170a61101600b84048d9f005c36740d5802e03520b5c01702d51d7600b875c912f005c9864895802e3912449c017261d175600b85d49123005c94b488f802e4b2a446c017296d174e00b85d28c27005c309488b802e4c2a444c0172625221e00b8ce6910b005c9474883802e373a440c017276121fe00b93a090fb005c765487b802e496a43cc017264521de00b928490bf005c42f4851802e214243ac017246d064e00b81928d8f005c3634873802e471a438c017233d21be00b91a090d7005c8c9402b802e00aa2c6c0170b1921961af938725be104242bc34d243120ee276927a85d71f4c3e787bb0f860baa412c25125cd206e092873112491fa600b91d70be631023efc2890f7b09dc5b9478d84c2098c7d9411f823e0e023c5c973290226023c3c5230dc51e1628882cc8eff1c5432e41b383661f7a1c4c4ed071111961af84648ef70e64457458b80720f0228ac53f0a290c76344831c84af162c12b44918e7a12423bac03f23c51d2e27a8e4e8e0f1cfc90546e98b2a2f3a373c1d71a451b963988c82833306646d6462b833239fa2c4c1991a2916160cc8eda8aa3066476a451f83323882283c1991ab514060cc8ede89b3066475a44cb83323b32213c1991d3d0f360cc8ece8747005c13f802925210e361a986e48717072c77e4389838a34ea09ac1cb02690d9e01b8dea869f17bc8fb431d8afa2f0a18dc365253d0b960e2907485831ca479642678a6e1c1a12bc693058108ae50087d2824f07a4093802905ca099c11582570636098c1e6426784ae1544133831d10e9099e18d82570e6a099c30a921d0046161c26c840717b1095ea2e834f04ae24221a7c1270b090c660148319053e0a8c4b7431994ae00a2093c12708820c641338e092749049ea2e81270715095e133831b00520a8492088f0824f00a414e945d063207ac0f4831b250e049c1b3923f0995049ea2e8267063207ac0f4831b250e0d3ca4d825711da049c478425783d209ac12b8f7886cf118c18c434f805207a44848961045609ac7bc4345815a470218cc2670636) (q (ReplayFast.packedGroup 6 0x63a434c04102112156a09831523d921463188455238210ec858482f810a03ca40dc0f3112604223f4c59d10a2524a3eec4b51d291e3e231861908351db61c88dcd0c0616fc45440698e3616f41a283e680bf01a402f476b80d222ba2dcc0690b711d8e0348878876b01a41da472580d21fa21dcc06907711c8603494ac8e3b01a475f45db80d2176a387c069161d091603482448d8b01a4599419580d20652342c0691a5119be03494a48cbf01a48c3465b80d248ca301c0690d09177e0348d6e8b7f01a4337456980d24d9a2a0c06926dd03b603480ec8a7f01a4981453d80d2460a29dc06910d1139e0348854899f01a42df44c980d221d2262c06923ad124e0349216891b01a430141c180d221ca084c0690cbd039603480e4820f01a439240f380d2070206ec1db1109036683e8177006e041c83180d920fe4f3424a80f3006e1dac3b687630f2e47f4840840d20e201ec06e4107820e086c83f4107a0fa00dc2ca81f700861e649748177006e041a06cc59520fa05dc01b86e901b21e64083c4950ede03ce08680db096241e206cc0d927a23c8a06cd07d02ee00dc0fb87990eb61dbc181813d0212041c24f800901ae036483c806520b622cc06080f307d641cc9e58409252911ae034805f07cd109603485ef0fd1028603481e70dd61bc430585bf0b1901a603480a0879f15a41f943bf86be29fa1ddc4ed183108b62d8856e837f1e4c3a68db483773c6427384ed155506d662f84eb1535034e3a487528147168c1b54091801e4d02034c425036a034c697809114c201a4051830700765082051c0a3037612dc04880d314c2523c0da8d2f027a12540df8e930fca1e6c37441bf9a1216545e78d2b0f22246473a4091814612540698d2f14c202440df8e391d261f743a68091037e38e40698a6100d2497a0dfc0a3096e06ee06980910e1e1c7435d41b581a60244051870f0e3a0eec04881bf014612540698a61291e11ac7518e0f01ee165429e853f1d5e390406d93f7036a1c740dd81fb05fe19b416383271be60ecc01d83cf1a0638e41df8d2b0fb61f9471e91ab0f36013c70681f5045a0032235c1bf0122034c5938d42837f034c23580910e3a06ec069948f03f60bfc5308595014612545e782d727ee1e6406b876f0926324433681be879f034c1e7846b9a5e1096069809101461c3c38e8e32879f02440698a6100d2028c387853b0a7e1c7435d8f03176a12dc54482d71c710eee25b86ba857b1f9c4068cf8837f382c06b82c9192106d60da8d9305aa365a0dac2d705b238d20d6c2df059e0af2085c4c30ea6508c9f640d38bb2034c1dd80a30e3a0244387867d037e1c8414a81ad243e06ec17f853b036a14f40858c05145e062c25e918d059e346470a43bb8146024433e81ad036a350c130810b1a32062c25e8e3881a7028c0df853b0a82086406985d908ce19f4775810a81a702440d681e701461c840df870f243e034c1dd865b2736007c50143bb837e06b4069870f0122487c2db81e7077619dc05143bb91c6227c9cd43a58082045207fccab01fe2aca0f7ca99080d024604886af14c1024604880a301ee06b40da867d0316042a048c0a30b8a34bc25e8b27012207bc42287e31022352a1b5c5eb0dee09c4311410b8a7614f41c7810b0a3614645914347818210ba07fc4eb1941028e53c83bb291e298403480a3079e0d1c387853b0a7e1c7429e86bb06d60c0c2128063062e0c54586846b0232296c6978aeb01fe03ec5968b2909d6133c40d83a51d0d10961e7836b0776298403480a3068e14ec29f846b023234bc07d8b2d165213ac7438bb51a3d0eee356853d0a760f3c1a3870f035a1abc90f8b0d014614fc2ec836b077611ac22d830b1c720a9c68c43bb879e0dac29e853b068e1c3c0d686af243e2c340df81bb036a390c185846a81470eec0518a60877706ec53c81ad105e4f4423581bf036a0eec68f8db9027a1abc72143bb8d5e0eec6c9814519ed0eee09f81411a05028e53c882f27a211ac75985c51a5e028c20483bb027e346c6888ab519e10eee7598ee31d762ad46b640a3905e34bc53c846b079e0eec1a387211ae6028c768842506d5028e9e8846b079e04fc68b80a306d511ae1e7834714bd109629d854101f62cbc59684431649028e1e783470a76151405180fb16590f3e212849f092e0f3c23586ad0b4e4f4c6dc446b879e169c212849f1b5110967598347084a3a1425481191b65109675985a7084a4f4c6d944259d66349c26243bb868e10941dd8a84884b14ec29e80e1084a145c28e8b3c884b14f429d80e11672148c59a43bb868e14ec29e83bb1cba2cb21ddc53b0a7a149c2908cc886d70d1c29d853d1826304428d8af2868f06b40da818b068e20bc4744347868e11ac2128e7b09ce0eec53c836a88d70eec127834708d623bc3c78b030c46123432884c9037e06b406888ed104912361dd824f068e39ec477848d037e1b1431186511686104c47691ad0bbe3b442618ea091df464426493d308311e3e77f837906e60eec30a824f0e4206fc0d689f5019a08646a9826104a234e2235c59d0b421064264919086d709846b64347868e14ec609853b068e3bfc3c78c7106d6314c2358cd10a7e14ec661853d19921c3c0d6921f06062e5c9108c3e8f1f14ec1a383bb037e0a9c66782a51686291a362c2611ac9) (ReplayFast.packedGroup 6 0x5c60b5851082cf05c43058167003a05cc9e6417182ce036410c85a102e2176492e86230bd6081614887aa82e316842ec839124ba524c2624167a722103c06c800d0432001407b93cd2516382418181e502ce182c8d1817102e507660d581bd01a105ce2e8889882e307a40f58579024d059e2d081670b0e176431141679c12168406e8e1702e20c0c1c385d92926188c2c185eb06760b1c482891f02cd05c6945817282cf209404e8ad482871b3c286405380a64a2c039413985ae4eca06cc1d9001a0c0c10c85a1008609dc13e93cf01b2131c4428089111e04e419393548273076413b80d9098e4f3c10c800501ee4f3402184b102864e8c2d9942f052a22740db816681b30764127800d043200149028e2d01b1043601a876f0eca3bd206cd3cd096e0b5c9e68495008600ec0f887990ede0b7c1d980db1a1a043409c80d902ee458c102916a827300ec0f887990ede036c7058139021a34343c8880d0fce0b847ec8fdb1f72359ca0684fd1e0a05c436f86dd084211ca16fc03b03e21e548fa879123560e741708fd71faa3edc7b48d5f1ac60ec4a0685990bba16c4706899f0dbe1b742fe856f0c520b7c1718664873b00ec0f8879523ea1e643b2876f0f2246ac77a817722d241ec8b0917d1af638342cc85dd19e50b867e08fc701b616649fb945902823f0a141c1e500a601ca0ecc24f03b20a0a142c66d0f3d0a0e006800505060b5c5414283881a103c9e68141096e3f2c8b89167006a05dc03d82d727ae07c2102c07b009e50620ecc40f279a24442078923001905ce1818920801b086c00640d3970e11145c74077a21e05dc7c7400d8432001407b93cd092a48142d08043001a102420684b100ee1744069814304ee19dc353867d0d3624444799235113201bc9458e09118a100c2f8802b05fe0e1c07a833b058d050e0f485f51131034e206840907da03dc83081d91f1a43c48859103009e16c401a81770b32036c6f8874f11fa0a04336927f2115025e0bb859926e9003600293cd092a481402180d328b212c404b906121e243e488391052206013c1d7803b09fa130c06d8473102a003403d8f8c812f103c04b90ef20be076487e90fb1f16440472d803b009e16c40bb84c301b61664a42874f26ea1e44151880d040215b423a40978076025c7cb8f911f123e3c7c98e5b0b32130c27e828303e9025e130807b0076025c888911b01b605dc15e915e812f01ec01d85990bba52143c887990fce1d941fa809702ee43dc832910f009e16c423740d3a79a1254902804301a643bc82f90ff28b212c487e875321f5034e00293cd092a481402194590962034c87990f71f1200ec13080db00f6031404982bd0ebd034e20f80c31f223e3c0a18f92800b48149e68043043608640028285040a034c25e9003201651640b940d3881a12f47f190011e9e403ca42945909621e4480480d3200d0a1620784091cb612f480185651e9d0a0e4928790840b12f480241d9a20e102487f4173888240248008545083e322c32a8558800b4f3425e80048287107c220884c818709844894077849e46444869266800b08649e692050086243c220840f08123c9400290291fce40e481d8f57009e16c42cc9485006e1e443cb874f23560a14141820505c21d246d29459096240dc81a84c300ee0f642978143018605cc2a3839d03b1001679284950aca3d547af8f6328b212c42cc8f5d1eb6130c0024565892a18042cc90532062516425890512096130c2b2460180f600dc0fa87910f321e548d587e70eca47d448d80970f6217748fc83f50c020a8c29089268f6320343f3849520a640c4a2c84b120a2412c26184fd0f61249e8178e0d1fd523a613088e8922723a42b18928921f243c25b93cc921f08649e684951c5a249c4898fe9207e40f402785b109864104487840d1eb240cc01b826109fa15940fa87910fce20343d8cee719f9159627e85630aca33f43d88470800b13f4492879103ea000c00283f50f6211ca492c7e7101a0fd40058472921f41142cc8263082e3d6401b874f04fe0a044878ff292272494489492b883e28ca474c0c5006e37ec48d484d909a15144748c8a9253031403d8d0f1235249e49293cd240a249a2acc3a90ab2155c0d4870d0e820a545014927922240aa492d205124638b49e684b7207e4a2c815806f0432086c021903d09ba130c9458dab0ba24e44353867d0cee1a6c0f2892511fa0b540f582c7202e231444c8387064e1c7413b492597ee2a1c1848be49247010ca2c86550432086c94589218bb24e440f2931728d623e41858aa6923700dc6bd47538a8a130c3a987ed1233208c27749178d1a04ba0c1c5dd0305245600e8219279a010c03991e70036014444b828f0b6617bc44c4913a79a244624885d92785243ea17890da746131a485c5bf0591241619f877b28d6247c5f949038be2101a480c6cf0a251da606d8177006a0af43b4810c84db09b4135c26b1fb523fe0b4802a91fb23f416b82cf1fed23f680282d3217123ee81f82d3219523e66048bff0886301a47bc5270a322c72477c16902ca00aa476c02f236d23a62ac8557034e4eb2459c45d23a120064008e4c915f1cec2ec929891530c5499848858bea07a40c9473189da040c185873106ae2da243cc23f02d24bb4149487580ba0164079434780660d1a439c1271112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98e13f8029072e078412782630ab2163c37a821f044e0ea410586b523221f7c36e873f1f52479c9ae81071de6470c2fa88990cc91bd618b858e8dbf273c1548ab08dbb119c9e193048d9f1b3c0b585128ccb199408c8f248d6f09fc014863b0c6e226235ac0b7050e119c9e190768be317c4083458fa45615669c885590b1d17f611f837c8b1f087c10382630bfa396a2acc2630dba163c13f802903c2093c10a8d1d0c7618dc35a81db0ab208fc450837e8ab309fc01480ab072e21ac07285591e491ad613f8029049e085468e86370c761adc0f0458f84fe00a40f0824f24c21c5403a887b0cda19d470045598b1e09fc014824f042a347435a807510f6040c33b85588dbb4e4411086df049e078431b820b015609fc01486dc8dbf089c0558263072e078412780cd1dd6078c1c3837d0e661b34300810726f21a3415345db8d3e1aac083456f8e7a48b22b4c68d020d135e2b78ae688eb17ac2c6426384fe00a4127847527360c5c9c7821f09ae06a410582930bd6098a23ac6df04fe00a41cb81e1049e39dc038806f27221e7410f84d70416081c93084750c361bd40558397070e0dfc0ed8541047e15a42ed8dd28f3b02ac0f0824f042a1bdc6cc47539dc230e239cd23d2786119c412445d8072192422e46ef84a2422a36fc227049e1b7c12f456984fe00a41cb824b10de1bba1cec569030e06141ce46f5865a02142f146ef865a03ca36fc221041609fc01481e1049e02ac73b92110dbb3bac35bc8a1070d0a9e0da82a725e106d60da8c628d6b30241538bf28d4b30241548a108ccb0414154864f965e299455446298dde1bd408346018d4a1adc08345fd8bfa0a9c98b45fd97e6174e61583071535173e435887f0115172e38887230cad171e8c291350952406226bc63b09ad15fe9db856e8aeb1cd432b80750cea21da2b7d3170ade0a9c1548a1d060e283a2b7c56f054e27522b7c9cd05522a8a0c6c1a903190d6e1ad92bf16150d6e1ae835b1645159609f87d9245e00020a9c1531829135e03a85e511424972237c0572966372a1d5c219268d098e1cb85a31146135c311425f862e4e6a0f0c25f04c609840f08fa6873b04cc07941e183c20eac319846f0bd6093c2b294af239a06c41ce825f04c23e942ca825f04c215947b381e10756190413f8d8f1f323d9c8e680b3251a190413f879d1bc23c422b2c1e1075618cc23785eb072e049c2b2859d0c9e16dc337858c8807183c39a83b50dd6100a2b2c1e107560e5c2b2820b024e0ed4471456583c20eac319810e8ab3325c1538c5c8a7f0e5c14485b708890eae0f083ab0156049c127853f03c211bc2f58397049e0a2410585590b46037a2acc1270c361112161c2c30b1914fe6cc82950c3619d443d44758c4611160c984c88757097c13081e108ea4d1c12784451f3e0eac233447588de098412f81e1072e0a2423a876b1f4911d6130825f03c214fc7cc840f081a3e7c21d8649296611d4646453f88de078414482870bd6098412f8397024e093c103820b2456491429f8f9f08ce102c21f932f0b46188c456858d0e722d1229fc649147a30e455880c71e22368c10a83071f09135e378866e88bb16b415f4445a7860eae922939a874f135c1f242bf8b26386a0f0c25f04c609847d3855907560afc22281e10d6a0e9a222c3ab04be093c2bf853f145e192c9b185eb1aa602141ce43ab84c2098c12f82bf049e35142bf8fa726c617ac0108081010a091c2ac83ab03c24c5491f83a701e6188c384857506720bc416443ab8ab2097c130844504c63e9c2078f991f4a28bc320845d0aca0eac11085ad29663e6a2b2c25f04c609847d38a2f0c82103c7cc82bf042a3d9c2d783ab8b2a0eac2e34559857e151e18b90b287570eac4224445857e0c5c12f826104c63e9c7d2824f0afe4d8c04088c11f3a3e7c15f90b30172033c068821503b63d9c2d78a2f1a0a172c22288410e6a1d2432e88051dae3e6a222c5af049e097c2bf826304c23e9c2f5824711823e7432485cb108221143a487e3101620147cd91a71d5615c440884511f320f2c0a88fa311ee2f5414c8c6688434b2444142bf84c2098c237825f049e3e9c9b185eb010a091c15f84210c960e7215fc24f08de098c12f82611f4e17ac1239363010a0064460844507423e942ca821f145e190468282bf29663e6c6da88450fc6151c20788111f31151ea468a2e8a7f16dc09393630bd6167400c8085048e163486e86d1067114be8f3936288eb3e747cd841f1f3d1086210844488df097c2bf4445945642ca212c5d90e76495c13484cf042510861d08a2e8807133c2c643b39c52168c0c942bf824e1c5403a8877057e4cfa1cec1270b9e1674327853f0b190b86073802a85bf118c30886070ba6005a0b9c0511aa1059e2d384b11d1d04160b38173139604144e2417381fa040c4ed416793a2284c07d89e08133076c0b0818a801b381c163812903c900160b393910bb203640068219000a026416b8bf28133026415382d71811026603e8d1d02e60c2c04c4173a44a2d7a0b3d3cd008601cc02885d10bb2059c06c800d0606086416f817308ce0ea448a87aa82e700740b98417072201f417042e38d9e240a170c8990be2131216fc21901b2479c021807300a2059c8c88dfd07264f3400e85d1084a22620b9c07d052a1eaa069c0d313e5) (ReplayFast.packedGroup 6 0x11ae2938b18874f2ae455d8519157d005e2d1801685bf0e4c07942bf8a2e2ce2136c26d1f410a6e043816b080d09ae135913884cb017c1d380f284a327bc617423f84ca51c20f0d4b1042501d643f8eea804b009411f807504a20a6c10d81e126621ce49df84d683c3078401282bf00ea16741b5429b804a094410d824f047e01d43d581e1057e167416f8219102a4e3c0d38ae703ca0a6a212c1cd13c50b7e21280de84a301d411f846b05be4efc18b8251247a210c23393c30d261bba128c02505be0c5c10e8fa90ba211ac356824f004a01d415f87e90e7e08fc00e82510232024444c82130bca180a128c075047e20541288f27091a1f7c7fa448d8282051478d446b80ea009415f859d047e00740f0824f0bd6037c212853f04be0872212d2eb06da1eaa17ec55905f9108e0448418857f01d411f824f04be464401282bf072e01d411f82df07521b7431e876b268d0e0e4868c2085bf093c03a823f27350afe03a823f049e1eac9df824f047e01d43d5839103c20afc9c7873f23ce06a48c886dd109a23049af843f1de6041a15fc24f047e01d43d58391004a078418b88150d66464472d884d028a4de4246881111d646f2106c1dd04190a7614e821c854f0214125423fa72208fa14ec5b70cbd08fe012823f0b3a01d40f0824f05be39dc37b8622847f01d414e8025047e17442eb82a70432086c0378a2f072e02ac9a38d1d000a18dc43d878d0d5a396c14e81e1049e4de444c86750cda0e1c4a4839d1e4a05042538aa8854f01d414e802503c2093c0d582df01563bac8c882a70d720afc1a7c28904390a9e03a823f019e1184153937885bf01d451742619662149c28c8b36847f0094356826124d201d414e8025047e086490285d70d1a136c5178d1d0cd621ea11fc26124d2076c0129271239606ac11f846b00d5098601286ad0d1a00942e88075053a07841278261043201c48c882df08ae469c8a185fd145d0b7e012928b00d648149a38a2e84c300942eb85d100ea0a7405c81e1049e033c93881ab08ae01ac937919126f21acc13085ef0f3e02444678f250aca1e3215fc5d70d421744264848d07060a6636886d50f3d098634684c9070d08fe2da94b0837b1b4419e40758bb2009601284e50fb206f411f8261062e01d2130c21f00aa0b7a03ac075047e42ca012c02526f2009403a81bd047e093c29788a6804b01d43ec81bd047e093c0129191276e479c9af402580ea00743ec81bd047e093c859874304c24b8c8cd875d0c5e18b476b8025277e226433580550bc64cfa130c24f047e06f403a852f037a103c44187d9108a08fc03a90b3072219040f080250532015413080730b5a00b415f42998ca600740128ef30b821c741da889901f104c639a8ed880eb093c3ec81310cea18548c893b703d201d443b4131847e1f640de806f0262093c0f0826927220e1c0ed8e9b053246449db81e90e3601d4317834f26be21dc010866b025e04ca14cc7d903c24e4411f81bd00de04c4127838703b60dfc1c982690e760a6442693630042029c06885410c9a15a409942df843e38a438f842482631ac40984299a7220b7c014829912d10b7e0f09391049e0e1c0ed837f0fb21cec0de807105be19748cd80d1266621fa16fc4630fb104c63ec81e1049e38c409886f70ae904c612787d91c6208fc0de873b043e1a749c881e106fe0e1c445849303b60b7c858842303f6159c42690b10ec6133c2a08131113213ea16fd19124aa0b7a3ecc7d9121d0a6e14d83071021241638e8622853b00a414e8904921f08fc662890e909b17cc426490f847e2f1a486cacd01f62cea482c029053225ba36bc6d725c9098612882611ee923ae0f091911cb60c9c1838dcd053522b634582129147168c1da86828d231a4430145478c36182c2ac41bd837a08fc2a38226910b47b4997488384a209847b9484d865e091a422c25104c23df23d8c3fd238106f694187b0835706ac0de80cc8eff1c243bf429b9a160a6a40acdaf05520a744e4481197c62eda402cd4723c11f7e3ef8bb71b5e03ec4f2429b94460a6c5de47df85520a744ec47b1a77a1ec23ecd3910f6308fc5174763899e197a3a9c559020d1a46389832b05f9180602f83e48bcf1ccc30145e39a6e13ea13ac193020d098e9098690847f098c2f1823f04ea491a2f1c26303c2093c2f185e725321cd41bf45e78bc6098c0f0824f0c2a0dfa2f1c5e3115e098a2f1c23f04c646041059247036218cc13f8029072e1cec2f1833d0b7e238a2f1c5a30659177e300832d8bce1b442c6423f84c633b41318633047e4b8c65f8753049e0cb42f594af0bc608545bb820c8aff2d1434a858c865b098c11f87430c660e5c0f0832f020e32fc2f5827f0052064c131823f0c66184465f423f83c2093c1bf832d047e0e1c3d8875304c609fc01483970afe47340d480b300e6004c3b1457f83c2093c1bf832f04821ec43a982630c66082c10382150afe177c13186330afe09fc014867711c515fe2bf8e5a8bbf078412783871c9618cc13f8029072e177c1d947b18156098c0f0824f16860e1a3cec1d11cf91d4e9de826319da0e5c0f0824f06fe098c3198227065e176a37ac8eb0a2e146452546df83a2273235ac741294d1a9695e833d0daa1632349c6a50dbe0c1c3a9466581da49ca2c7c5b907cd156634b86930b19)) (q (ReplayFast.packedGroup 6 0x1b940eb8c6705822c2a0ebc1d70ed230ec62886871941270e8c69213097d270623189a1871e26824d9c9b3020d02d605880b4937f3ab48a549bb88b6137a4dcca110892301a4dbc0111b0126ce217863e93633ab4047486f811621ba4d7cc5d192e0aac51a4671a69e4654338936c935b3ab488f433381e60ccc4b749ab82ea3f724d4cc6717aa0a8465649a798ea334c1558a4a934713dc1f249a19d5a448a28ccc170a32304228bc5170a46307a4b2c70b12c9267e4cf85250a46188457d499f95ee14a43108c22933b147452782ab19b9266e0b1850e92fb2cf428e8b3492cb1c4c38d857e8777119c16643a792ca0e9c1dd448d891a0b1c9648720891b0cec24681b1259225f24cccbf3180e2bc447b8c0a92ab25541698d19217d255668c9010869b2cf41a68b0688b71c4c38d871f0afd0b7e16f82c8877730fc6618c53172e33220a9c15308b625541dd84491515265e05f94a0932b3cdc05f8f98932703140638f109323009488e482f810220ba342c0e70d090a2e346828a8aeb47ac7c8435b86b615d24c7c0bf1e81163e27d858f09c521160a588988ba74f7c42285d2931b2824537498b93ce28c44ee4463929a118a249c1b7092522560d488950315071e0e389d2928307540e589c4837706ec4a049898b424f4a02dc05b1355261e799813f2009260e393838c92ff06a42ad43e3a9660f8a4bec5cb059125ee75690d892f312f420c472583d21c9446549779e1e51821f1c3eb07c6376c2de82fe92eb18f405b82968be717bc2f984c492e716bc5da48cb8d4e1a6c264866f119525c622b94e492df172c16542bf81c2148c15f494d92de319c1b28b0a91a7434c169904c9157461445584a5136522ae8c288ab11a51b66355866f0db11a969d1894c874f0e9c27586a492df0d6459f48bf963e328c45f8caa92db50ac07d88e692d751ac1ab88e684db4f145248c0a84d709ac137826c92cf048c61e46d98db2176a4b2ccd12452331a4b1c91303f1204637886eb0ea51a96663851919810c06347830082cb059435245cb81d620422e1c5cb0c5e170a4b0c6b71a39206639e881892bf302c5f587b515e12576443843e92b724cc44c495986ea06424abc02516ad24862d1871d0dd6188a22dc92108b5255650b89cb09d628524a9c595151d24f613b893d04f9151e31085470dd625462fe8106929f507433682df81de03ac16f82c684cf189c133494d9bca0e024a5c0251a31251e310827704fa0dc4a174945a59219ba2f8c5ed0be1250e263827692832ab4554493f9d56500c31c8344927b08d41c0493b8cea21ec35049398c420e0249ac4c90c52049a274c67b09910eee27483ba926717cc2f785da92630e54347871c913b1aac44e4913807e244a497c06b0ad115d62ba8b7a925b06a421f4753872a1d4a494d12f1f9a05d482049279fb205d48264923a47a499c924423f811208fa490c921158a2b32490c4e91ce1247e0838d1d1dd1246e29285231645244e01b803b1ea5244602b9048833f50bc0cf84c6921f16549ba48e794ce2c7a350c7330d4123968dd93f291c72f5c8a448a5910e10f23d7c87b05291ea63d787a92801227634f871d113109862a182608143186c050489b86ca23923c3c7290f0d007e267801e9077074441d464b899e2292210c64b08410f0625483c090fb4ee444e4879804a31ca2b9c5731135217e267887c8e97133c42f42ad804a0ab2159c02505650ac601282b08d2719c434940af815e21e22e5c5cb11c504ae095874a8b97172c00e44cf95b60072217c1fb099d00ce019842e87630ec4473490d82c22bf2485c1cf19d123de0e58d9e840309bc100454b869a152a32dc5e50cb51dee01582c382ca0b0a24dc77b1ffe126c873477b8932129c80342fd8ef64f1463342f985fa079c17c48eb9f4244dc6ea912c919f2a6c07d8b0a916709dc193827c914f3ab4872488fa49a223a448cead21d1220e11d833c909b0c241858be6908b4f7c182830b152520561b8824c8587049c161833a902303bc07947d998c6521c3ec47e9862e0e023efc1c90f1d1f66655838f0f1d121e1628487058d1e3e39592e08ec732ac58f8c6323e61d8a3c6cd5720320b4c8614085911602123b4c72b1c5e213a3b1cb1f064a31323aad40f00324cfa39cc5d909cd0b0e11e82c306711b4643784de81db01c4435886f01da138a2e6c62d11410216042824c8b97517c368446395e22fcc1af8c0a81b3118c06785cb0da2173406c878e8b9b4b1436845cb8e761b4430c88b2880717642e68e310b96100c10f45cb9c62139e39a85cb09cd173639a865d0e721962273d3a90b9a139c450440383f6159c30284028e7318bc44886f7024d1bbe68c90e88dbb032c06480f28af32dec2bc85588aff15fc08346d58e761732368c46300f91ace5378b6516d62e3a03ec02500fa5232350c1930dd6041a349c32b058d13fe27f91208bfb009403e45e397124ce45c7457995b20d5c5ab457597260d7c56c456994de47545c745658af20e1a267c567099d15665bd929b171d026604c837e8a831cac37092df26e10e3e1c788f71646146c653453f89ea12c46e8452f824e063c0c88041112505ae0b5850e89af406489a90c322663e8489582d3093e1da2249c1af011621c2246c33b02ca242c19b422f845e1d52180c39510e200ac07980ef0601) (ReplayFast.packedGroup 6 0x7fc13883810c1a0cc470492551ab21ac418a86cf24aa16340a5871513860cf2198c62103fe0e04306819f00ea085413891e9025e032c064840b08ae3dbc36783810726168c10a886b0d561a7c3c1814b038107fe2d1862100ea09cc2f58127033e01c410a812f049e17dc18184630d620c5419881d91c124a2c32a806b133207fc4aa866d058e35642c68235092a16a40a589ad11d6221c4d481b511ce23dc9c541ff824e463408a8119004222744b0814b03fe514a198c46300e2093c18180cb0192118419885cb12aa26620cfc0750f0a145410a812f033e09c430685df1406045c14745df803a177c6fc87231089067e03a85150f0a1adc2d1812f04e6064418a941d003a4d4c6fc8051082619dc00f88a5033d1e1603a85a3042a188428a878504e20e0418a941d117d1e1603a85150c42118c9a1878e8ed34d1c3c246b780ea085409786210a2a1da41388315283a1ac4471939f0d6e280a471c5a3070222fe501874b8e960a3c0d881bc8ed301d4310812f0ed214540c884630f1f0c54a0e824f12aa27223b4c01d0b464d0c9a9851500a237e433b8e1d08ce102c4ae47118d1a450a2e5c273024e1c44010944b0b951c46435823b05890cc608a80e30212435c010871f0e220cc4a2546d9942218069d78c088bbf4d4c2a0c187030a14f228ac01327b90e961c985de85a302d421e41b9809e1e3a097c6b1025e01d4a3e8911082504be03a88bf00ae188412785f7060608540388d1d0372014c70481d91de60c5c18a86550d56176c28a86bd092a0b440958dd1017a1f7420991a3074a09cc19f86cf0f6204bc47c942b28d615044d443a583d21ec426342d180ae145424a865503b2382405c824f0bee18040e181db13860b4419f82710db20e940da46d99d5a3eb48ab946d21310b464cc82d1036a25341d2c76913510b4675682d0837301d445f8621049e0324306840b08ae469c8ed8eab13d204ac24a886b1ede06e425f847b13621b620dcc7dd074a37444cd81b90db11ec601580b50f6122fe03a8621042a0c5c30688bf140514564f48d590a2a0fa245fc6ab1de6015c1cb91dd0422372c11a866f036e1b6405e8d5885a3431c168912086630e041c983308fb316546c5460197ea18023c7c2810e9d1dee1089412866303cc19881068ec72f245054211a47a0842372d31f016602dc1f245718e964af41d14211842252cc2b8932680eb1abc03a46cf8052261415089688d0f040454d461f82f205ec7ac461d824e50bc044877a80eb0c5c03a43a387460a3a199c333148d0d361a6834b1a610cce52a851d149d06267e680bf1e8d01d603a84cd140601d4310818906660e5c13882210412082c44f86b1113a4e7c1c0811924aa4af402388fe83130624110426d8cd619b433b941e83af27f4571898a8313062403a84cd140506260fd8567066601d4105873d113e19bc14482728123192451e407580ea09b431080910c3a07a41388189092a033c2209271239608a412785f706060c5432f84631cca0f0c20589c1252a144c3b186bd03ad06268e589d103111876055801e8123188403a826d019e06ac2f581e90122187c22b819313d21aac0e040918c4201d4110826d019e1104138822903d20c0c8f882350412082c08c84630ec6011c4af84410bee187c20586cf012109b65018075046a0e5c2f5827103d2093c110820b05120a1c30e889f04da1ac41cb86e50d0e4aac36c4687a78652cc34346e58d6e4c7c35585148c3b17ac0f4861d08891ade233840b2491197e1108315282514161558c3885eb4cbc8f0941280eb1ac403a42f198162fcc6038c2d15e1084691e94b30e96344c147412f871e26fa048c38f2036141446740758122084403a89d3140501d6108862104e601d4048824f247a47c44f48e950d3e03e43368467025e06ec9e188fb11c50846310827300ea02441998187030a084450181ab24e22fd42d189e90d3e1aac58181c085b7088418a865e84230884310833304e601d40488303067e0dbc4db923d030e2af430f860d0326061407b85f71d2a03e43558669086614ec3c2812105ea110417886b704221e3c1558c4518f22fe416d8c308d6f1b9435b87d909da24723ecca91152a2a0416d8a9e8d6f4a6c53f84ed0a461ada3c7ca21142e289c16d8a4e8d6f275c55282ab15a10bc64d382f10d6e31c466782ab148d1ade97d8aa885e3291463782ab199508466718c7f18aa2674373878e81231884199827300ea0464023838101f2495495e91cb02d200ac1108209140501d6199822103f6159c03a8047012222741058211118a280a048c22103f6159c139833f0c4217dc1818a5b0122033c22087e90d6e183422b840b0d3e1aac4d489b3252a1f62048c075008e0884139862106661fa4501820b05e24af444f407586660244088811305e201d45014091862a09cc110833f0c420ccc2fb830314b602441c088bf2396033c22086b7042615f44d4919508164a5419e87d9871e1af48ef87d88d6f1adc95d48bf940608840fd856704162272282ca5b14fe32ac45f8b1f19462abc3ec85051349274e8e591a293a3044408980748667079c11042f18d6e0e8c14941b385e20bcc19981b301e527369e089cd16022c8a4e6c365069631424e4ca1117e60aac60449c5a59e3a02221ccad1956110c6474687a2623ce4672912683af))) (q (q (ReplayFast.packedGroup 6 0x524200dce4b003503c636693ba810703c4924401b80360644979846106f60de200dd2f30036102c97984610036020c39b92f3054e4874574837324cd0a9e22984c6810749040418ed3231209e4149835481070a9c70c924100361cdc736837b0bfa0d541cb80830d3a041a1aace4b0f55020e91e82930106240a153ce491cda13dca4a401b9cda0e1431092f308c20a9c00d8e6d0aaa392c00e801306aa0de61bc939a86eb00dca04896c854f392c97984610e6e0a9c38f8374854f12242fe82a6891312e473642a7a4824bcc230801d1c96290c73685550832182c15388e1031d0a9e0d882a708fb0a4c3d543859d8a106216fc889239508361c2820d06fd06ce0d982de887b06444938ad88873484c9d19354880f17f49db87aa880707ec2b381e709d10dd61c8871911ed0c36091830710750c0618b840285cf0dbc95c42e380ea0dd215dd24d05f619b42c640238b0e008c203425b8cb62322129cf4b04b63d8a072c7c10619009e129939100e2175c013800508ae02b49e6806f25160aec4b480e4857700149e684f5089610e421e840d0f79094e03885d7004e001422b80ad279a01bc0f4928b0d5a0396072844b046319dc45240e5825611f444387b0804f094c11882e7004e039415d827681cb03949c8823105c646445bd42e3804e0b9c11882bb8bae174422b82ba81cb039410c802704a60b9c064806f00e2032c18082e30616036460480e50432009c12982e7019201bc03880cb06020b8c18582a1176647a411b895685c7036455882a114fa00948f4823714dd0aee03780710832022493f84c710d60b8c244817084db09c406f42318462094e07293910ba508c610c821b12920b9c01385d70ba201c420584930cda11d20dcc253170503960138457043608640138025019603240378071017248140dc81e90d5a039471d90f521c617cc756879f093219ac87940e583d21a9c34d86ad0bae174406c8d19011e417487487250be617f43cf81c10cda19ac13f8237216a439c706802b0f46039440982bb1b8d06e60dc8d19210d06e60dc85630b363e1c82e90e300f208c20dcd3771f0e3d947c4803f0b6206e2129c0d904a5079606c942b28d60c2461980d9109a50aa013c21b04324a2c0f28027240a4e4470b826d0d5a01ac2e981bb082b252c874426d83b2174434d86a7130a22642f8871d0829009e0568e092516076406881db131e009c2eb869b0d4e09b41a2866f0be21e7a136c02704da221a4ccc47d087108ee13b827d04760e024c7c07100de4da40158985a72225a64b4881b054200a2118c5b1046125f68c790eb221e126488944458b3a111245cc47b1172156c3898c6c92eb041c179872092db00dc0fa485184e217f41388851177207a4470c8e10c5121462f5885101bd1f7e1ad8ad917261f7c5bd495d972227cc2248b8e8937126c837916489c30f6c270495594fa294c4e7494d804a15a24a0cdc1190d19960128b9086eb0dd413e420381b2199407d8202924f25049be8926928340647d08177226923c60128b811c3e2ea23ecc8f105421f62494c0d912d90bbe17782de8dcf19141584665804a1b9c56b44d389a61992101c02501b2080a118c281009e08c224dc5ad0b6241fa15dc49b057524862cc9473290924762dc83e8921300945c448ff8c42251c20c429d853a089a373cad315c10cb6093832c8dbf116c271450b80ea09da14bc6ab0d3e2412078d32f052e25d49fd408781e2021a0f7c7130e122482043c0870a1607ba08fd3a3023d154e37386de839b1b9c2a981cd1459071e0e281c68aa71b9c36f8aa0891f1ca42a9447f804211fc36842639bde098a094c48f24e604a4a1448fb840e4d1a47bc5fd0f560e5c08346df83aa1b7a34bc6970d8923ae68c8ffe91c714cc29b853919711d7639d86770eb9237e3c1806a917f103c455c61900e921ce45081930d89187e21782128117462404542c380420b0c12645c9a26e16bc83441898c3e06220afc15f225914662ca944d0b91124e24981e48a2f146428b8c230a3a306a437d15d1e8e33948ba4059a4920162422c4e511551ebe26787ae82cb009c0b2434986922de2145c73d05151b562c086d48ae7133c2b942e183d60b8223ac1e908e9206e00e80d913091f6600e80d912110036336800c8edb1cfc3b6478f86ca237a00bc0170cb11e160f582848a63168c29842bf9a6a0afc4be45198a32304a3c1c1af036e21ba391c6b702f605e47a746f5931e3eba1aac893031d022e045811086930d541a48363188d04460898111005517a62f488c8813b027449446b79ffa43840bb8f8486c31adc1b0835717011ade56f83551621187e06380c51e2d177e2f592a125d505060a081451e41173e0e8894081df0b2416380ef24d5116e385845a865b0cb419d45cb8e163a0a17fc20f05fd057e81f916d01b63f2c3ec91728117057c0454439a38210e431c83e8872726e46044333862a0884144933e86632c7c58d84eb14b9016621b843900b24cfa117c03b006e3d6204ec61f013907fe7a1915b19ca45ba0cfd4b308760bd2097c6f5066501d603a821b062e1b3c097819f0c4207fc9348075042a09c48f4824f0d5608bc0ec80dd128a3562117c88903b605bc03780710172032420591a30b9e038c40d932926ea08ba0ffc1db10e601d2097c075033e168c10a812f0c42) (ReplayFast.packedGroup 6 0x233463144b3853e110c63183e91322280c00e873b0d1217641348e2918560c0c4aa81230202317433f86770c320352221c991119a280a14fc9911406110c1f484b3053e2552259c9911406007425982c3147d12ce501801d07d20d6425986d5276e1e9c316844109aa29fc2918899146913561f4830b12a912ce5018619132111761828a1e87d3519c508429f9322280c45a81d306160a7c00e8a0313220b0c5ea93c90faa20e4395862f0c5a18c45e583e908872334a2743e9a5a213b444c8bcc8587185c39c4275905e0922112c0d9003a1cd433c80d483b30114259929c835717f439b861b1bae17ac0f481ab25d61b3413a41ab8e6e186c2f581e90dd621ca0a7cb850449021686e858d041e0b22034c7230d6e3e4c0ba900a80a717ac0f485a3014606ac03480530cd211d41058085274a06ac051802708ba168c06f8069042a014c3348475041e495c9f187090742093c92c814f09f6125423185d312f5057e0f493a3285e05aa0a7c5a30cd211d427a89e880d3168c22e85eb01be06ac0378027014607a4221821f081a4f4420793e327fa38b4181849503b24a2c06e856f029e24fc03484de829f009ca0d804b029e057a029c5a30bd606ac01380a303d207ec2b38053081a4f4420793e327fa38b424a819f01ba15bc025941b00d6057e1f4815e80a7028c0d582150742117403780530586118a029c1ab0bd607a42d1805308ea082c04285c10b7610bc051845d01be25c41278d59092a1cf403589ad08164e9428989a080a7028c0d58215074207ec2b385a308ba037c127807103d219b4335866700a608d411b80ab16820a2433786a9003e1b440dd846f02320bf43c691210b8e13fa237c06f0587076c29740538cce19ac336857d014606ac10a83a103f6159c2d1845d0bd6037c037807103d20b0c04282130c3a21fc19c942923da4dec0d3805308ae07049d286a9021219dc17e81bb09ad1176310845c8357135423785a30bd607a406781ab08ae064c35385d10e4a0d3c0e044d58d5e11be2d1846f08ba037a237c46f044d134e05587ae88df22fc067445d83d2168c39985eb0dd6064c6eb8950888701d410f4345910e0d121e1c5e50c7d01ae03580d909a90d7e9e8835f08824a2c29f430d8156217a035c06b08824a2c1af853f27a201aa0f2c777061901ae22085bf06be1104945806b004e1a3427181e1a966087a035c4d300e201bc220928b06be009c2df939103ca01ac1e181e1043d0f0e06c946b09ca134427a947507864d8447c84431f064eaa1e1d42b11ce469407e8fff1e9e400422e900c80d7134c9c881e501b21104945835f2856009c03180ab256e11bc47383c300d651d427285af01fa1de22dfc8ab0835134e269831507c5134e06c844125160d7c34c942903d637bc69b867327c6106c03a889f041e0faa1afc14f01b2134c47c414f81b250ac9c8946b039e1104704814f0eee1f4c01289070b0e0cfc13e862108864e941af88e68b0f50dc2c3414fa72203643c5942b28d6073c4a081250882018c0a781470376037449488f88b5f05bc06c946b08824e1c221862111f24bfc4b58587900632a226ac025120d134e06c942b06164e44a3544c7955e2c4c4e743e9813a0cc21efc27d102a09da058c639238206a41a2843b01620f7c9c787aa87bf10ec31c8345086e16d405892e3132102c631c84370b6a4b1431c91c1016210dc1ef834508760fa42e085b50af608845018073136a010c03a43e98c7210dc2e085b5043d0f569a385c126d504f621691a680ff01fc8ec813c879f190c244418380f652140c185dd04de0dd429089208123033c048435d89ee01aa069c19101a6027456c40618b4601842e083e909aa0f9ca0a81e70d521c742c686690cda2d1431e885486a31f9c3a4804d083e0f3c1ea43498cd6134a1a1c26129110786a0981e0861f50d412641b981b206e20fbc34903ee2ff45b0834317e107de36d8b5306a20d745f441f182c219c419a41b38dca4daa0a2c5bf036504f601b82592875019643188528097259426d40018002019479440018002012c10a905680cb00040259057042e012c82b8065213601842e0806300020f9c91e865e80cb000402590570172013410b8587214d000684480011fe2051485380271e5204f4025905705ae00ec05c802503e21e643cb875b0f820194187804d05ba1dec84d414580023fc484486e90f321dbc16b803b129642540a284b70962429468690a2828b252c84a814527a23ca20a2d08900023fc405c84c6800342244a59095004a00047948027214e16540a281f3097a11dc9fc90a8828b01141679085097a4c72000d089129642540a290a5097a00044c490a6828b018c8d68226800300c42ca894b212a011405c8145097a00043ac879303ee0b3c98e908489d30134012885c898f1ba409e84c68097012c274894b2129012e0678f290062012c05c80670eb21e4c2ea85af21291756018804b0172019c3ac94dc8b5f3ddca42840f2151161e012923089d313a401390a70b5e3ddc85080271baa429a274c027214e036420790a9232209dc7fc44c7a40e000214bc5a3052d12262ca8488837f16540df8e6089731d94424449993d6271c18389ec892700948da4489a90a384c1004459804a25721a9c6c306a63c1a1c2d3fd08b10de643d940e86ab19d43cf42a78baa)) (q (ReplayFast.packedGroup 6 0x148e1c8871c8a270e4438742458722091227fc3910cdd13ce1c8853c89930e4426444c5872213120e0c391038104261c88108820f0e4408340f3872203ca271ca351712023458c44e1817a11eca3d44d7a26e3cec89085c91769135623180e1037644d215fc39105121daa070c2bf1cc6038466685271991133625b92e8896700945a489f305462e42255cb89171633fc5c6448fa9521eba050c391014105060a08f44891721ec930446986de0192228c391099e1764457873b0c6619bc309820b043d0c3633d867506190efe29383be829b0d5c0a6929b00c6113622080ce86a318cca07425d81f6300207ac0f50a26122a0f1c3910b3a1a9c34d85d10e3a228448240d386a240740f1901100ce407c7a8844d1e3e001420e827d04320b04a428fe50f221e943f3825d1a82034a226c067203e52143cc876500ce407c226901704de2124003859901822172226d01b03c64044033901f0306102480a43519ea2019c80f8351079e405a1a8c1e32022019c80f84091ea240540c1901a83c7019c45e901e81a73fbc46090148123009c067406788d2078c2348f51012240741a88067004a110406780d3083a1034061901481a71104069861927850d467a8840f081a001480b84832029024603384691ea2406c012840f202e03143248091203215141d78ca8812311a49f18f511e3e02fc01283af0122078e207901681231104048406788d24914207806703c6490c019406788d2103480a8f51081e405c06280671e3e378402b81731256404a033c4691ea2103480a807b081e405c0628543004a00bc476875f0ec21d64404844d08a20d4420e864920264074033804924dd120e20e80c288ff17f49cd9261006511a64a5901080ff107c03f4275872209d222dc2350ae10cd627a882680cb08d419a81b100c9110e11a82728823102421f440193d23be21cbc8ab04ed0e461cb8391006505e60bc8ad887db009c039436386c60d9404a43e988b61b420bcc179203e3d8c0bd9052818f031c4fc417987d205e40ba8fde87d33e9c0bb913c87670ecc0bc81771f490ece4d5913a824b04944b343af81b218644f9422d875e08b21cac68d0ad1051e1ca8146871717641d941838b32060a1bcc1e906f10e262cb91f8810702dc0414353802611fa047c399011d0cce34a84e085b713cc45c41cd85121d520b4c1691105072e0e685430aa5071e0e581c68583009c48a405381b2014a141cd690b1d094616d822682e30ccc113415f8b3e232a0adc397127505560138282828f1bc42a3413583d21db202dc5b500b504a62cf8724823f168c40840a59a323e1a019c13501b200cc01282a1098100ce09a808f17820364367802509820cfc01982df06f60dbc9348c5b014a385c9d591a303b62a6c6338bf3188649a406c82df1c2e51ac0548c5d02ba074462d853918ca1c9c07b811310fe3bac031811f09ca06d4200831d18c20b2c0ad939704a220f43c48c2a823f0744361848f1d9220d441883030ba61ddc347814903364cd2054c4ed0a9500ce19f8135011e2a6c06c802509822c2c0198c6706e22fcc621815701524d5c3be8833026a023c54d81c501b2319401284c10c424b4c9d594b90882191c32480cf004e45fa054c08f161604d406c803318ce04a49d585250cfa3172019c08f161604d406c86cf0066149c29085292756318462e937b099a496405480a700e21c24435848302e100ce09a8e17011e04d406c833f161600cc5f984e5153607145e093ab0a9e20cc3be814726ad00ce047813501b2319439386db15362c2c0e2833f004a02e42b793ab17e60e0446788d918c2057c0cd815506a6393417282c1106a20cc2fc881d107e1b8c380811f18ba13b425580330711047e0b68151023e317c0da846886a74a9ca35415f8e4e4d5c1c587810c8e2184208414782ae05646218c61252a4a9c1f6946b1002316a094d2d30269023e09a80d9011e04a4969938a8253023c09a80d90d9e0094260814702524e720a3c1db05be0dec0c74129811e04d406c815f0cfa39943989398811f04d406c815f135204a49d58353011e4e742938e6526e21f4441f87d50f021f4c3bb830b01b229fc20884410c8e033c59080630f1d023e09a80d927561b3c16f8e6501b2057c9b887d30eee0c2c0ed81cf004a0fa4291818b273203dc9fe92d502ba21fc68c8eeb011e018c0798121028d0fa693480d924a629fc276844101ba51d2150c0d9054209f21a9c13501b226a41ac8e648543014c1394129826a04a401384cc825304a409a86b10add057e53e82a1156104a609a80d90252089c10f806f0b463a740af4129826a03643678025025213020afc1fb0ace1cf414f894509f21a0a094c28b0e7a0364113821f00de01c40fd829f0ace13e434e8b0313d2084c74e827d04ee25144d981c1065e04a40af924a853f1cf435d8819115904d614f813485870d4c3da85f7045209da0eac5d90cb904d62598a031322186427282c318ce280c2ec8a29276e5244312863118b604d42218c630e5220dc1f692b3140626449db87a708821394514844318c607541618c67091e20cc41f801d0c5a1b541f4889918b90fa663086c118c650cc3c341359406264426a82c3140628a458583e90f4e11042728c6712aa04d405f82e48587280c4c8801d058512ce4c88a03003a12cc1618c6689ab) (ReplayFast.packedGroup 6 0x341a03dc1d90b464ff401b807b0c8219441da860910363a442c685950b5250b456e407b83b2002c9fe8e8b051601d412785350a6601ec1f887fd0ece2d1c0498e51014637dc10887a900660a8c1d48ca883b314e42998025023b2e3c2298b868017002c9fe8e72801714dc005862b07821614a0387ed0fd61d4441587f709b214042c88551023a05bc1c483cd27c60f5c2c4411d808a12f429a853703b2377408e84cb0a3e035c23c43c1808a12f429a91ad279a0f342c485030fda1d444158551071205bc0ec8ddd0996147c24b8d86871314d4299852b0a5a125c36d816782ce132a005d3fd00160e243f8879b290a18ec74b43898cb6140c318428b881639e201ece91280e1fc43cd859119f5002e9fe8e91280e1fac3fb83f11cf21d2442085ad08163adc74b4009807a34b400493fd1a9100261e2828b1a9e0f046b18389001213941de803d1a5a141c29c85350a6e2eec3ed87e7101a361c23884731a7a15b40058e6f13860fdc9d191e11aaa10b465b43c58712198a1e0c03d1a5a0e2400485370a664fa4016859b29a90e261c48008851700241458389894635c2145c28b0e921f6c5dd428b8cb6140ca038d3319de08646bb40099ad600246be85970d5a35dc322828b2956501a145c5071ad60a2c6778025001235f401e8d2d09761ab46bb8645071235546b885391a9e1fd402b842d093a4d4c06c8cb2851735ac28386ad1aee00246be8dff12e61f6c69987490fce140ca668d4f16e23552004c009007a34b43568d771ae212746b1866b095e17346a74009801200f46968e11097614cc35686b105163252004c5a3007a34b425d85390a6a14dc6b18bbb0fb61d243f3880d08e2361c239856d0ad6198469e800907de07ac73783d91aaa201c34186a90d9a14f46a7403d8a0e14e429a84d1092a155c6a4803d078e35f42058d55078235ac2568d632992203c3a887f70fc20fbc2b183c48783155c6a484d1092a35c429b853310420f021e3c5571a9200f426884950a6e14cc1e387db0fc2203441194c91ac612b46b584f109a212542ab8d49007a0f1c29a8d710a661f84415852b0fca1e6c2cb80f701f600944b1455789a212542588d632992203c3fb85571aaa141ca66840f1af9155e204850689a319bc26886ad1aed13466b884d11a9e19c46a484a90aad19c6283853927a233bc20784091a9a35f46aa87eb0fee5332268c66f1ae2198c24f84a91ac6352433584d1239e1332337cd6b1ae21294331c65d0a0d155e2ab8e928cbf20ac3f08bba8cbb14e42998c9508a6321232dc5390a6e2fea321c5350a6653042aac3f919450f961378b4a810f01ec29c8535298e183a02fc4d1085a0f9447180870aaa017a31fc26f1cc1136620683f109b118ee3f587f708160fc473c46319bb20864683460f8a6a14cca65460587e21fcc74045cd91ca501a2abd203280d154e0128996871353348d983888a0714e429b8662891f00940fa447d84fe023a1e9c025007e14e429b804d03ea140c1e9400180f201ec00040a5814a11f405f8d1921da438c2cc84e888fb3464798442f8e82195a1aac45325690b7e03a827c85a3183c3028552853f015c168427b92122f340558029053e2f3416f8209041609ec1cc802906aa01c418682a1070208d4477827724aa227a1aacbcd04f60e6418691cb05420e0411a92551ab209da16fcbcd04f60e6401482df01560a3c11a80531a3a18ec2b988a122b10b7e5e680ab00520a7e0ed82df019a468a13dd39118b908160128a58819b144c02080cc83574b4c10281ab0c4200741aa85f104ed081633e820527a2089a102c1ab1cae169c33e91a90022003c9e886210e6e1ac42ad81a90cea0c5442f82050c3e0882120c599255a07d2102c6c90dda09ea0d5c7370356117c2ab86ad08be4b4c00e8d730c5e17320d5c5a725a64efc39b81ab040a50142ad840f03520904376869f11ed090637c86c90d9a18c423e42058d6206ae0d586ed040a17f41dc4205840a4b4c9df8737091e156a102d2d3040a4f8c021940508a601cc0028055043d08160d586ed040a0ee40d582050b4e4b4c39b85ef0dda0074266801110e60922102c5a725a6007400d93bf280a114c10e8b851c7e1cdc27f86ed085e006c8d4800f0b1a0df40af8241053d06ae2d38737040a06ac37c86c90d9a18c612580110abb19f48d44205a5a64efc39b82050df2103c2ae848f835211f2102c48f25a64efc38a8204891f4b4c00e8737091e1be4217860b1141123e2d392d3003a1b1c2db848f0086089a247c5a725a6007436385b71806089a23ec5fd08f90e46105848e8647055c191434987220d222a0c3910a8118a61c8882e852f0e4414b425b8722096a025c391009511161c884448c4b0e444ba461d872224720a2c39102890a761c8829c8c370e444ad4617872226ca246c391091909461c882508bf30e44342428387220a0a0afc39102bd17ce1c8896e82530e4409445f1872217ca2edc391120907be1c881ee8bab0e4449945c9872217c22e3c391126916fe1c889448b730e4448f45af872218a22c7c391113903b61c880ec8aff0e4436e45718722228a2b3c3910afd154e1c886a084cb0e44132439d87220e722a7c3910bb5152e1c888748a8f0e44434405f8722017a29fc3910ed514f61c885b8876b0e441da43b987220ee2297c3910e41)))) (q (q (q (ReplayFast.packedGroup 6 0xf648d846b193100e62cf84ff0b19002e442877a8013019c00480e901ae002c01c80a30cb900e601e80668017035c0ec8066801303a404380d70012002c29a853302c600e405e81770a5620a4415880d0fc201ec1d6840b010e035c758805f1dd902f606b8087017a002c6d08b7102ea360c67a8973023900e605e8167007204763568dbe8073002400580390a6a14cc08e417581ae019c043842d00ae268a0b1c0bd1b76002c2cd81630d622f3c723416381d200244e2800a81d3002c0748163095212847788ee502ea3a9c0cc81671df506660058163095203a43568ef082c703a405e800b1b7636dc24e8db102ea36840b381631b7d05d6a69808682cf17340054163817a03a43568db681d302f40b1800a810f02f400580e9010e058e25384a31b75021e004808707e21f9c3ed858b0015021e07484e5017a002c00485350a663af46d3808702ee14ac4158a7281d302f4004800b0a6a14cc0748ebd1b4e3ae40bb84a90a5620ac3f08e930d5a3b0a074c00907e21fe441580e902c61ab400580090c0a164c05e8efb0c1e36fa0b1c00907e21f9c3ed80bd0016058c3568dbf0b26533a0b1c00b0952058c3568efa82c7002c2c98d9481d302f400580091de236dc254860e810f02f400580e91b4d019e29a85331946019c29c80d708aa52fa033c02500ce035c29c853308ae322a033c16301ae002c1de85370a66059c23383f90832168c0438ad9174205d403386f70c461a3439f8522810f035c233800b077a0fe420c86210332125404341999ab23a54334850c810f3ab40054067817a002c1de80091cb2019c36980871cd105d605e800902ea05ec6dd41678a66059c5d48b81055627da0b3c0d702ce0fe4233416782c6035c00583bd0e061bfc2998419252a17dc2d1862108ce31640b381a119c6066462b41a1a52a007429b853303420aac5038a4d249202dc1ed885f0cd6050a0d0c7030dfe14cc6228c8103331b8442d87c3064a08a40ef41678a66278c59d82ab1621058e05e80d70a66059c22b84550332168c205819110a206840b1818b03ba077e91e8a06834302f406b816708aa115c29a853319ba293c1558c7912b200945d1419982ce002c1de85350a66155420c41678a6a14cc29c8cbb11c602f400583bd02ce11ec27a84be82cf14cc29c85351976058c05e818b03ba31ac55b8191067e002c0d086ff1962059c6dd84a3121630320b3c5330a7232c455b8103181903a62538eb8817b02f40ef80e900160ef43ee8418817b077c33580bd24ee06640b380e900160ef429c85330d9610642d180f90de2182c0938567110e322a0efc0e9033202f400583bd1b86143420c86691ab102f60cc816701d2035c00583bd0a6e14cc25a84bb0a1a143c3898709034a06bc05e88e308ae11544bc8a4d19b207bc15588ab1db90666a6f816781ae114c0b384bb0332028c01e419982ce14e429a84bb0bc231a406b846108be29041558cbc82cf035c22980e900160ef429c85350a6e10640b380f90e7a04644cd87452545059e06b84530a7214d46448e53023103a606b864308a603a408c86430e7a14e429b92a309ee321a074c0d70a6a14cc25a84bb01d2059c0cc842d09b6137438981af0a22328a0ccc0d7096a12ec07494c102cf14e429a8167085a3224051c2db0e16028a0b3c4db0b961372074c0e9007b035c29c8537007903a629a85370a66238c1fc8cd481af059c0cc800b0a6a14dc29981df0a0203a413782b90dee03e42658bbb0fb6203423884731b0e198406b851f1ab246347038491097647849d18cd484df03a42a8800b001214d4299817b0cbe14aa07cc4b50cd603e2074c5510016127426584a3079a059c0cc866b095e109c24a80e90b360f4c6fc858883bf002c1de92b082cf002400580390a6a14cc2a884a9023b05dc295882b1af1028e38484e080f7127ca64400b80f614e429b85330016327401ec453190d002e00580a31b36002401e811d1d1500f6051807b0a7214d4299803d02ce328c64589810866058c21683db0a6210620b3c07b001609ba01ec07b001614e429a803d03be062c0b18166807b028c739800b1ba6002429c85350a66328c64589810866058c0c581a90516168c2cf803d1d2d0a2e20288870af60ccc21f86df0a120ee2051c07b001614e429a85370a66169c05184090516328c6458c9d130210cc0b18405110e062c1ed892c8517028c137c1df0316058c0ecc5390a6a059e2298c888147002429c840f0812059c01781d9014605dc78085531d790766204840f0a7236ec6e28da707e21fe441180a303b21974294859907c9076629b8533092a12dc2778db682cf102429b853302ce33d46d393d127c60fc424a8db712321fe20b3c40902ce4f4408e8d2082cf125425880a302ee3b9475e8ec7299101ee00580090c56066403d8551023b05dc051c5390a6a14cc58b8b1f0ee22c7203dc16f0012066403d83cd0aa24f8c2c480a3105220b43f3879b09b2140431f86ad0b09028e29a85330a5a14ac36d849f02cd01ee2a8816f0332129403d8589014620a41c440a3901a532471684ca80f713946f18199094a14cc09f881f099612c455d400b80164ff4315400b80124ff429c853300f63a5c005826f0239002e004800b27fa01ec0048e970a7214cc20c842d191623342308c8d1466191405f8e910466) (ReplayFast.packedGroup 6 0x30c01a8599008607e43cc8795021a47d403b817701b643fc1d8942700920fb488c424582ee058a111c5f10f3d030e0619005048a403c2078222848b091478e8f4f018640140fe82230812400a122cf4f2016092c8078599004a030c802896d03061e6480187e308123b047ff40c39e9e1104122826b1e3a092c807894b1ffe001401380250bb210742cc80c50582191ca42937513f2030c3cc816f2006202c1fc8947089e0984805426b80c6252c7ff826b0b32403c20690030186107420f900129660872135c02512963ffc4749003081a001c8074259812227ca03cc0790b3609641a3424b8446103c20690051e9e400c12284830009091680690050c92091412586591e9e094e0628a3c849740348028649004a3d3c06283af1479091680680b9048a403c0298f4f28da3fb2122d005079e3d3a112c2b108fa0aca111c02511d507ae06c89f283c30b4427341df8d3e03a433a867b10f5077650689db142e1ed450d41d991ba32b2060d2350752119a003c0c10b3225b442e8799000e12e20e2c5d90c2a1a0411241c1881a43f2046cb89011a28d20d0c05324c1066e2be86690a76084a0b4c45703c1053e31e821128fe053a07ac0f502d217942f6841882d3009c38688db0b3e16cc38d8899033605a4066c11903b603320cdc0d9015a02ac0e041698b66009c46d859f0d5e1ab407a84610b1a19ac33688a111321c3491a871501b2472c93891a30a2226ec26a8387070205a492a836b270103d62d9870d0e36009c06c85a12722472c35788db27fa468c22b840f033607042c6866d069e09dc2b280f4833718dc049d3910065000605c800101250666389868d0c39063e2de83e106a600aa0bfc051087d05e613e827706de44320bac38111660e1a0b3c02504fa06440bc4163857a1d7c9ff4145867e06444c5413f80824d4c2a08114823f505c87a40ef8cf603bc33686cd062a0b1a077c73301de008437c40ef81de069401086f10dd6014c19d862501eb0a842fe40ef80420364336811f01de1bc4375805301ea123417981070c4217f2077c0211da603bc4a7866d0be61b342f340ef81de008415040ef8cda008409f831501dd04fe0db866d023e175413a411f89a602ac17740f583d6221c056814481e309ac21e40218dee19ec37986ed01e2180c3de866d064e3584010837881e3006c37b867d01e219b48c691bf27b2484c21c8dd106e20c9c07a8fc515b2296425540f58cfa19b437980f1242646fc6e880f5245a06ea07ac6f70cfa484c33693d906e219ec1648013235246344228b89064e006c28a8757146a2c64554808d027e094a078c0f127c61ac4356822681e303c406c811f0de61bdc376866d0836496422b84190cf61a3c30186ad0d623c0c47a85c90c2e0faa078c6f70cda03d41b882cb002603c207ac5fd01ea047e37b816281e319ec08f84190de61bb433681eb02c603c434786030d5a1ac42e4887b10ee185c44791e70445058e08f84190cda1bb416484390042219c1dc415da226445c7c8818321f9047e336811f02ba0b2a08fc11f02bb004c2d3855c823f0dc42fe866d059203d637986ed0c0503c644383fb0ea500a613f802910f5028e0088bde8037006c37b9189014603c438d829300361bdc0c880f501e1047610f822700aa187a07ac71b0dd61bc434f867d098a395410f86030c3d03c69b0801b0dd61bc42fe81068147006c37b81910b461bac3789361014600742f580f10cda463423a811f0b6616ec34b946326bd03c600d85eb0dee1bac37893610146007498885df049603c40838881136d03c62f585a30e36199c1c88474803719f400d400980121e2205dc009017503a637986ed020d006e08e93b7023a4d84051801d24821ccc33d867501e2006c36486c707221eaa00dc73301e219ec08e80a3003a041c2a784c50c06064c345868d043e089c2978055042603a408e9361014600746e9801b1126230c0d4829324ce090c07a889680374d84051801b0022004c021945b2806386449183ba81d3057472a9361023a028c00e924126a619ec357869f044203a4264415d823a028c72a801d26a6089c10e85b702bd04769b085fc81d3082c3d540d78c1616d422240d1854e180a051c0d103b6028c8e580e8814703441c280a3081e035c0f4919111e5035e06881db111203a2068c1db01a2049c8c4818f11123baa068c37b06e6028c22080d92482006c068841924ce11fa068c5fd067e009406c80530b5e49841ca80d711e1029e272892e8147076c704818b03b6034405380cf00e2382427982e12622047405580ad2516028c8c4837b048a05749f38e19059905760ae882526e504760ed80d1014e02ac05680cf00e23824279928b014649041c2918923460dcc45b82451c32209408e81110fb200a208ec47723522ec420b40e9a7fa062a06bca6f16ae46c45bd40a38036028a05ec0cf01a202b403540a3a4d2021e03580ce80f70c54181802500f6071407e80871f7a1494276819b024615344f688330efa05fc19f8b5106361cc45b7923f16c5021e01280fd092a05bc2fe811916ba0c5c1b080d3070e0df4366854e80f7009453a8525060600944e380d914ee1cb4463883d0fae29ac984831714d9019e06c80671476318c1528b8e80cf036402f8527172628fc1528c6680bf009456c403d807a32ac58f85291929)) (q (ReplayFast.packedGroup 6 0x1fc9c885fd1a3a08244de81a1099e009406391f115b203f404e9223004a2b6407e939100f6035a04ec217013901ee05c802520aa01ec4c680c281af03645d48b83175a06e42768c2c818f4e4406c8025004e01c410a8b91131a030c97f80fd0196230c56c409d804a030c1848b5480ff00942fe89bd16c901e60ab935080bf01fc25e819101a601e4002805f04fa009456c8167076616649fc819680f3031c04e80430812115c03c8072818f017c063409d80fe0f249f1809c818f09f42fe409d824e010c04e83fd07f638b41f493fd00be031c32a827d129a03c2063c127008601fc03992f900a208c204ec41700bf027402f840d081e010c0b982a100e5027602f8619081e01fc04e80bd892201aa04ec00500be093c206840f22623e7c89480bd2122014c2ca8add06ea1e4c04e874d1bbe536c89340bd8ac2017e9f1840d081e169403f80c700be05cc06b93fd0179035e2b78de080bf031c20780d700d64ff402f40d7818e103c98d856f273501ae03593c2817b049c02f8459251602f4035806f035226641a240c78bb2103c2d2807f024e1d7202fc191013a017a062c5ad12a5029671b814a812b0b3c28c407f80fe034c021846d0322009413e8a5880ff0464237804327c901e602b817e80db3d140a08986805f16ec1e14007800e1054207806c800f001c88280c51f21001e0179115220a05740038f35049e01e405c8027043e44547c8859526ee00dc56e890f211a1e643ca805310161eb48fa911721aa02942ff82b302d252cc6169105083a113a03cc24f00f201fc207840b21d222447c890fd222625f42cd83750952025203fc0790c32462c03f90e880f3445c06390e900f200bc6c2911480f3031c874803f222e093c0038f350eea1e548fa8079043244540529427030501e612780c721d2001c79a87750f2a47d43c887e71122445c10f807921ea08cc90290fd083a177473583ef0a3a444a03cc21f20c6093c06390e90eea1e448d591170b3200747068d9100f243f42ee822d0cc2088a03cd1ef049e031c87487750f2246ac10f8079112212544a38e8f12f9031e036802f0cb201fa052d115222e093c87a8d01014a441204ac17b018603e486f407fa20a00bc88a8649004a3e440038f3500fe38242b7835f07a22e4488280071e6a47bc021802f235215bc1af8e3101ba031c04a9116818f441401791150c9247bc2068621016224040634095a20a001c79a91ef008600bc8d4856f06be38c406e91150c92009404a884b1cce17fc87e86db07f2031e1a19112812b107406280250eca1fec40580951a82113c87e83f92226152428d8c7b183a0534564407fa20a00bc88a864904a63e42017d105000e3cd4013801d005e43a49e680050086009402d840d222e3e448898599018a4dd40bb93fd0185016e02d80b10c6a226203cd063000e3cd413f93471c1a481487a402f804a0ef43774007800e3e440318575005e423403c9105081e4fac874407980c6001c10e802f211a3e4403c90e900fe43d420694b3090643f203fc02f211a3e4403c90e9000e018c2ba807f038100be09991150ba2031c00382711456014c86f85eb03d2018c2ba802f0b3643a49fe88a1028900be0318133222a001c2ec80c700a608741388a2b21be07a42ba8f91005e123c3cc876502520a245c2888d0ec60d8c4fe4007804a3e4488b841500da001c88240c7804a3e440318575043a035c88b80c70b3207f487e8b71023d035e03185750266445401280d7081e096206bc133222a018c2ec85fd25ea15d40128f9123de43a42cd941726ee43d406b80df2119031e09991150bb2441404880c6814b029488b418396e243f20aec02503d6124a099c5c500c6089a052c6ef0bee01b6204815c80bb1ab49fe821901c6017410b81b7034e06bc2db806d03060a7409980a502c6209c335864a83070bdc1038dcd0065029672d80a480db01742db93ef00da47840c14245820a2a74155864e848313dc9cf41f98bb2180204cc0990321060ea0982bf0ef505d618b803282c71674113405b886e470402d812b01690436997821c818f009432380c681b71ae403bc5d90e7618cc94c806901b2007439d929900ee181c1c5407780ee1cec94c80d9003a163a03bc73b2532186439d929901b200742bd838b06061a2c36286bd009218cc2fb81e10d6a0c5c033c067004a1f7a024c0db01b2007403b88990092082c8e640db8e76181c94c40778e764a64319806981b200740f08571021d01260d88894806b10249e884951c5a103c0618e5b007601242cc81970f221e543f391f5006a3e4c7c58f8f1e0a509c20e80051f2900d6061840f1c5a4f4424a84091cb600ec0248599006a065c3ca91f50f321d943c887e700d243fc42c80b925f101a62cc81831a8247e420e8645000a4462024cf972202444488d80db048900d62078e2d27a212542048e5b008613340618599006a3e4c7c58f8f1f223e2427e84c3124a1e440cb4035881e38b420485991cb6030c01a807706ea43ea01ac40f1c5a4f4424a84090186396c02482d905a600d42cc8043099a110406d8069021a058c85b90db02ea02546e480b9211214546b041758eca1e64a42410d86ea43fa034c0c305a600d472d816f00d205dc07d90ff222643dc85e85dd098600843368263065205d428785e1158209049d38ac28093) (ReplayFast.packedGroup 6 0x4efc0168041002a003c10e82270b6e17641098005023200fc49e860d113102d602288ab005900a601480b5005a011418b80e90bb2085c03a8033268e119c20d40e9805200b4022839700520c5c0198041044200b414380e9003e0462074c02d0082003c0b888b5000902d60168041008a004400780d90542142c34f86af02e2153c0748ee9065e47c43f440298082089c2ec800f043a16dc109802d004a011405a932d25de08d4221827701ba00a423393c3092a174c45340b58082089c2ec800f043a16dc10980b50882033c9e182bf247902d600982c50082089c2ec8005001e08742db8213005a009402280b5045209dc91e821101ba119c0798977020202fc7c08fab059e2f5a080cf2f1e7a0b3c756899f1e8d03ce23381011e5e3c4c0798f32820304047d58fb50b36505a080d3770b36439486280f3859e0d9a05ac041044e1764007821d0b6e084c0168025008a02d413b923d0422037423390971ef23cac84e859b017e505a06ec0cf01ea068205ac041044e003c10e85b7057e084a058c123017501a639986ed00bb19ec4394005805a0104022807f00d20174002407f85c63892034c31500820874103802d1c4a00ca02ed1f10065001600a8011001e0444022805d000a00a420d4005802a00440078111005a0104022827305be01a4002822680bb0054008800f022200b4020804500fe017413982df00d200161a7800480bb01fc00a8011001e04440168041008a00a40bc805d043a4d1c23386b9273d017603f800f008a00540088111005200b40bc8277030e0614143805d01e501fe00d80150022003c088802d00820114113822106060b7c285833f06de06140c3830f050e03cc1ce8121135e09040e580b100fe273c51d8a3f02022842058cc6718c61a1c5f9407f8b0e0aac3e98c3918122ac40f28ca8805300b4022807504e200a202ec217003600b41b781b70702061c0c280f30082089c2e9805c80d3089c10e85b7042500a60208227001e08742db8213005a09cc0148069051a0464120839c80d301041138015000900a60078041044e08742db8213247a00b413985d7007e005423380050e2a0a3401480450022003c16684390dae1a941c08485073900fe33e801b023100b601f802d0bb24e6c01685d9007e01ec2fd40498d1e175c264402d807e009401680d900f61302016c041044e01240898495007e17f4022802d002a0c54034807f03c24e6a03fc22103f6089c181802515b20d6c1c38ead00fe26544e3407f804a3ab44ca8f37224a27c44f689fb026e254c9c385ab045501a601280490226125401f804500d219f41ad83871d5a4482034c041044e0c0c0248113007e13e403481c5273501a6012835b070e15e44c989f2809302d401f80b1023202d401f8069009201fa034c5fd0f5601a420340b5816a01048e5807b0232076c00d89e90d5e094205ac03f016a02f603d8032816b0104113803f016317649cd403f8bfa00fc056c73f0e0e3734301832b0bf100fe0208317044e08742db85fd001e084c9c781a90a7e0a4a01bc03f006e3eaa02dc1f70ab100162e8815e8007244c785800327c602c2001c0ad12263c2c001802d007600dc06180b5004e4f84002801d0bb2086401282c102aa02f4117849100b6257420683fd23920fec1fc827d07be26d417386471ebe098450340bd804a001420e8027003a168420784091ec63d5c2cc85dd07e61ff43cd81f311760b3c02f80dd0d263d3205ac03b006e244c78580031ec238b47ad8f5f016a103c2048f631eae13f41fa87e7108e509a05ac03b006e244c78593d11ebe3d8411784910a8a301c0f68b8f258a192465440b18076511a056c0b10d62047c4898f0b005a02b405a80bd272201bc08780c90215043e8ff83e707963aac8ed857b0cfa0fa4462823b0251042e08f86b11e1602f410a80ad0196244c18a93d1129e125408540bd816a02b405886b1021e244c785831708ce4e7c0d5812904ee09f41c08235006502d605689131e1600b405e801d0a2a02d497c84110c6a18e444c93d0817b115c056c0b10d62043c4898f0b005a08bc9e880ad29b201aa056c5a70d561a7c33b867d082e0ff4056801d0a2a221c14f802a815b4e440569265042a04a413e8277279e221c2dc40b18d62047c08789131e1600b4206840f045e050405e80b10d3e01cca0d928b09be500a0a0c9131e16103c117810f081a00b40b980bd881e02f4236413384fa04a61ad838700bd047e4898e2d1e15043e7858913023e18b408780d9003a00b42d38128823f3c2c39d821b023e195a085c03b006e511c7a48f5b1e9a042c7aa4129913246a208fc913081e5232087c21b0d161cec3178107021e103ca4840fd8e2206ea07cd353044103c6083812924ad037633b88870989035e18b807fa73601ee2fe89bd00fe01ec06b9391004a006c56c80d904fe29bc4c68b9116f62e3c091872f237219f413d40d7a5a601ea066c5d5114102763998199080501ee0128a6f1c2e01ec55e80cd00f6076c22681a70bfa34744de9391004a115ca59809c819b01ec067409d814e26341ad855880f701ec2fe8d1d042a009c9c889bd0342009404e898d25fd01ee2fe8d1d00c601ec9c8820b24c226f4267802508820274063886b025615a44c68b7b0e5e1aca063c2431131027606c8b9080f702ac066827f04f6))) (q (q (ReplayFast.packedGroup 6 0xe940fb80250ab1019e31985d901b20a5407c811680b352d400740498c32003a017c00f005e23441048174805f015c10a800f0c32184430380d9003a176439d81930b860ed40174041801e18640204047a96a1cec18a861e8087082c9a34041801e185418b8041001e19342ec86b5001e010432686530086041c35e83030bee019a021c043001e036400e86110325010e303800e808301f4007402f8bfa0752007c0470b46016403991a9001e00bc310840d0092010c00580411ab219a418a854f00ea4f0c21d93f480eb00bc03986211ab219a42a783150d56016474a801d0b4610344f481432352003c30680490d62010c00580410606093c00e8221033e187c146804b03fe21bc09780e11aba362424b80d080e7010c0058317005e00742c7822100a3082c019404380b200bc02385a30796010c18b807300a2007c019405f85fa017a02cc317005e01d2023c02f04bd010618b802f117e4e6a017c0c1117e037c9c8805303de037437b80ef066e298c01780710196032408480250082034a017c05301ba03bc06088bf03de1bdc19b80df2722012453181270c16002c22b840b081e028c02c867d0d6200bc218811909ae011c46f81ba81bb037406040df8182006c06ec8bf052d036e7ac904328da3fca060c053002a033a024c0c101b60a5c0d586b10091036e14b86b1280901d603a939a81831ac445f94d8814707bc2a740a194c61b341ad405d838e173c21240598dd6017201cc6a70071012602c88ab0b46012405080df08fd028633a80a0809322ac2d180590092028c0858032809322ac2d180490ba21a8c2fe85c6814707a42f5805301be518c0ad8248810738dc0d0803280b30c5c02c406d971e2e4c53792fb171901662d1938f0352527c00e80590af6160c30686070c9612ca02cc00b0e7e036a024c5d904b5002e357859f0bb2043c2e8869b0d4e1ab429185db0f0a093c088826d009200743cf8899007219a4335800b279a086415d8059081624440a1810b09b60f0c229806d1c4a28142e9897c80db4f34089405984324f342ec826d049e1744060805900da487c0d381a91ba20a3c08683c328d2044a036c2190bb209b41c0874b006501662ec826d1c4a08649e691e700b21da4019405983620a3c019400b8bb2043c35385d10d36148c024801d00721e7c33586690d5a1abc2cf85db022209b43c2821d0016136c04180c1020a389403681af030a0162036c5d90b3e1abc08786ad0d361a9c2ed811100921744291801d113208743c2826d00161e7c33584db010619a406081051c4a00e405181a7030e016617c806d278618f402c840d01b901b603688fd151a2a0415589ca8147062c2a580a3000a046c12b80e30335041600e889904da047c1c0921f034a046428880e10209047e36b80e1023204160c481051ff641340619041059e054a060c3a9273e04d42af40838bb2043c34d86a70a46012400e879f0cd61ab43c286af0222167c13685db043a002c26d86690ba200e444c840b0286047c041846701824e7c2ad81358702069419e411f881e093c1e1845301ba044e07081bb0e8d037603f8032809317642cf869b0d4e148c2e88027019e037446d84570091044634d86a70a46174409380390222009c07a80ce8223176408786a70ba21a6c291812700721abc2cf88990bb6068c3c28113084201940888273069e14540c880050235044608c82fd0221044e2ec810f0d4e1a6c291859f0bb61e142e88127007222640d1863d04e6047c8f381130499047e2ec810f0d4e174434d8523024e167c3c288990346047c089c90d0232044a08fc6af043a17642cf810f0d361a9c2ed81270ba2148c44c878504e600e431e81a328a607344db82552526075c088410d88960432089c46302230914069410f8bb2188437b812703c5042e8f4934705220a3c233870d12fd040618593710fa220fc3ea87810e5614a4432818111361afc100404180822d5a07bc515027d03ce1c18bef15f228649618c2481d3191433240db83261aea068c3a70a2d0336015820910f90176399805c80f30d2c03c40b586ca0c62056c4cf0915022e0128138806300c4247403f895a00fa024c5bf0b190116093808a808301ec101403f836e0d22016c1e90c3500a61bf801b06f9005610a939123d200ca009ca11002311745144009801220f2002c03f005a00140098045002205e406d83b6802300440168041127a0122008c02d04ee09f40028029002a004439a837106a20342002c041002600b4022807505be0014024802d127a004c00a81de809300cc020c013062600a201fc0b50027010411385d9043a16dc0148015000a00fc009873d023224c444c4013805a00fc306802d001e004400980150052010410e8227007e058c2db85d9019a09cc2fb8005040e011407b879f009224e4056919d06ee4e3c1e181190386120424a8085071e03a451e8a251306277a074c0251d5a1bd2042ccad147e0a8c5ea4049840e0054009800f010a01240de40cd840e09c42f594530532021419c8049835e095201fc041044e1764002802d04ee09f40208227043a16dc01480150bae00fc2f7823d026a01241c0403f8082089c10e85b7002a226408c4029807e00b402288ab008203a4110803f00524efc0168015001e09dc0b8842f000a00cc10580cd127903a6357803f8052) (ReplayFast.packedGroup 6 0xa410c906b06060ea400a8e2506ee00841b4803101ee4082018c02505ae00ec079874f05460a040ee402d802200ca015c02b229e44fc79e85991f5602fc274402b8016016c8a68f3d227e009470181be80233eac008800f229e09fc89f8025290a1e448d58e0d20d6085c10a914d1c0606fc79e4011a27e009401b802321ca00dc00880371f5609fc0128399005207d43c8879523561eb470682ad20d602fc10c8f3c80233eac13f8021004a00a40fa8791235638348358219040e3cf4012804d017e00449044023a27e03148a64021804a033c013914d006e0084062913e8043024c01080cf006e0094013914d0e2e1e543d680d9017209fc0a786e70342453a010c0cf006e0094013914d0e2e1e543d680b9001e380c11240158056008c00a914f001e089c0108025005a453489f85ad006e254a016c00500aa079c2fe85c1265e469c3d880e710aa01ec9a9402b804600548a7800f21ca408416b895680470084018914f0b3200b484b8023042e086479e802b0f2a47d401285d91722349404887ab07522d348a585271f7500c601085b70bb2079c01885e9082500c62fe860b088900b60118066805700c4014c5990016453a011c021040e01ec10c8f3d042e43940128fab017e1262010c5fd004200a41488295035206dc05980810d5e4d1c13f8023003a41ac872821d240a44fc70687a123561ecc3c8808b204200140248817218a06b48a340298042008c2ec84b28047009c46b4021802a01cc8a740158bee453432c80e8800f4e4405e4003804600840158419002a01c406480cb000e144c01380030d6238c403788c5004227a434e9391004604f40148381111615fc01f93a308ae250a014c0c9019609e4044846101da13ea00ac0710192032c0038513004e000c3588e3100de231434e939100460084015838706b61184016841901a613ec52c823f01d9001e01380030d6238c434e86a92722008c010802b0832172444c8051043d000e9c880150052001c10a803500e2032406585130006009c010802b004651dc0f480b908c20094019807b127a08dc0b780fd0936254c68c93751f6100d60108400800f00a401089e900de4e0c9c880350ba600a400a800703d24e44038803300f6118411b80fc806b4e4401383151c6e26f4019402988c200540f493910052226401a886b0ee600ca01ac03500964e4406480cb032a174a014c04b00be115c9c880271d5600a42e9405f802a07a40118021005604ac211886a809700d400380271c6e00540f4802300e2032410f8e5b0126082c00f80c7019a04ac2b44035842a25840494015a722009c01980151c6e4982014c315041e0292011c0210b46102c013800f1c62014c037807108c2115c01186831d2a19a401486a909f61e0c1414029804e003c9c8808280474e442d180530cee02b401940218042009c0078e31028e19ec33a802100a602b43758027001e1ccc08e402180e219f497486750cf64e4406480cb0036151c01a802101421bb410280d280430324038867d0cf619d4974803508ae01c433e92e90e664e4400d84190df20084014802303d223042fa80688047159436b8023111500d642f88fe805b115c03780c901960f9c03a8264805700d4038840f0b4e46a49fe802b272200b413b8099025100ae01a84571c5a4f8c48b802b00e201bc0138e3100f100ae038806f01964ff40138e311186012c716840902d64f8c015404b881e0e84099403580be01c42d3840f1c5a10249f193fd00de15ec2c0804b02d6028c13e802ba72201c403780cb118615bc207840901921104013806301b20cfc1c0888b1ede15fc0158871024203ac01a830301620bc4827834311a502c652d8331036a03fc42783bf0fa61f443bb883f08ca306c8f28ac6806b4e442e98034814701c4037858100f3032c9fe88c300f1017e038845727fa01bc06591db1186017c03cd3910251017e03885a72352115c75591db27c601bc1f3818f01964ff4461840901923dbc9c8838100bd01d622b8eab0b7a06bc03a93e31c5a137a03ac4570b02015c038857b05361704013841900e7003c10f405d9642277c1558b0a80b7003c1134059846a1b5a024c0e705c218a41d1404798ca111c51440419f522c649df8fa91552017451a8047192a046412e8c97062e030c2248aa905462f340d18843024a0124275949d106a20cc3bb877d02920cfc01280bf244e05f40ab804125de0db45ce4049987a0c1c6074047a77e32540d18a35192e11247d4804706da0da4024805916b229645ce84e31ed9016664b82a9146901261548ad8808f046458c833f192e1a3439f80470626201458a91ed09ca0f8c15a949d10621f0c62483230d7a041c31e82a31799011e5548041180230d455480fb067e011618380b080832fb461480fb060e0c5c061402f856e1f1c42b401982ae0c2c0e4835702460adc175839f0df61bf446a8078801f003c00c804900f9006602c800f0ca60104023801900920c5c0144019801e00bc20580410036012406c84410032392c3088303260206449a98045004a23442f1805b02c20cb410781f08033003c020860700b2012412380190ca6011e8cc8032803301640249363001e17643bf801901b2011ca3140679182104a02cc00f0c660124020801b01b2007418186111c960164220802f062e01dc27280670416)) (q (ReplayFast.packedGroup 6 0x1eec50f932d00320ad4234805900ba02d451c4019947a28cc313821104fe4d14a128a3703f61fbc147809b036e10a41ae93c2801b004400b8a3d07322724047827f004a28941a0800d247a22a45198a1f0026189c15b943700321f4c3ea87cf0f761f343e1935b2432001c091942505d61fbc0ce8022802f0e640e78006801b00441cc89c90452003400b800680330e644e482b70682004451e8027286e28fc3e7801b0f860c7c02e4017943e28941cc81cf002e009c01a400d801a023a008c3991392023c0e982ab002200640108229005a003610383150d1e003417d402d873230e41828027005a32b2013c2b7060a0d0419093c880430e644e4801100320d0415581d3011e09fc012923d1152323461c809f060a0adc0108b21003632b436193c90f6e1f4c3ea87cf17ba1eec3e687c30e0a48648368007004e5092008c2ab073227249cd808f046a0044454803706b232b201bc13b06e206940d8894f00c900b600d802c80230e649cd82ab03a6023c11a8211002201744548c39006e32940b680590276272490982b5195a0c14395839f0fa61eec9a28c9f066a001c08089ae806f0e64008805d02b20aac9cd803706e227246568521134a001a01bc399011e110c9cd4011811e0e649cd836f1b1211a405780b300224f1a01aca3f0036277a018c01b0012003c00a939b00661f2c181802d80420172013c7ef00471ea42154021800e007e00b80190016048c2828c2a8033310c1558c4e802f287c51480191449005600480330bb218cc00a8131004a2d5c5bd80330c66176403e91d3088222bc03b800f043e13941038b65060a1ad42ac40158c32002445780328013002400a89ff067e0c5c7d493bf06021d0c2ec8025002e01f45378b8f16ca2b6443c820d17262d5c22085f70e520b943ce921b00da02340a88568802f002400a83170e86114430c85d92922047200ad38f034e0c5c9df830113fe1d0c2ec801d04d237343478031025a19b400b801506d2184c436949101aa115433f8282802b17f4348820c8013008c010801500124efc7d48a3b186e007c58f8123060e002c626402380124efc60340218012210c18883a90041007e012802125de2e3a00ac009277e2aba005c0fb069602ea004c025003e2d5c00f8a83062e28ac9c781c31f5200542a193c300161ffc1b48bff14222fac57888431816027c0ab8be10012393200fc31714563ea401187ff06d2007c55889cf152e29746fa8ab2803f008c0058843062e28ac1b487ff1f5200542a193c308ce007c57f8b21162e2c1459183070c4e1cb415b86c30f7e42e42438b1a803f008c0058843062e28ac1b487ff002a150c9e1801f18763a64613401fa71e06a409183071f7a007c0204023a71e06a40d38fa9002a150c9e180250bfa12cc5c88a6f15b2210c14a872d16ca52cc053921a802b009400a85fd09662d5c5c88a6f008623ec91e8b65178a25745c780d70e5a3ea439f8ad9243613941ca80f0802b002c47d932d002a4efc49b87ff1476301c5578435186e313458f834d00890056005923d04524cb42a18023002a131c54b89370ffe29741618ab28047150c1c989370ffe257a00ac00b247a08a49a381fb265a23ec00a8a1f144a048c18382b705d224dc3ff87b913be28fc3e28324802b002c47d932d268e07ec00a923d0472010c31e80b7003a24dc18b87ff004620d43bb87bb004e30ec57f8df5184d009e39f8123060e20eca1282ed2726010415b80f109ea312a011c5432476226401e40159872313c7d487ff03b22c82005c00b0ffe0212005c00b277e0082005c3170e52502c0e886d91c4a005407d852714560da40058bd31d321f241c682b50c8e373461c402199522f4451d401593be2c841518ae48017313c51282a3177d001e54d8ab10556273a000c003019e000c8c580150172009c003800f00a6036c0008fcf221242ac16b83668003093c001918b002a08bc38b800323160054005800700a61034117824f0f221e643f3876500023f347df8f79280213f47168fc8800f009c001918b002a02e412780071fa245e4822890f02ee45da003c24f0006462c00a8027000e08bc38b87930e9a1e548fa85912389001e00180b91f9e45d404b9042800700b400393910046000c010809280630c5417f402da72200cc18680068057233c5f94023804603d40d0800f293e00ca011c00f004500a631e92ba8047000c1134021a3e224f200ad3fd0015004600282e08017008c00586af21c9002e0058015005248f411c863d0022008c2da8021003a00e2014c011060652cc0088023001608741d59204801700a4011801500560b5c1679021218a002c4598e6e8057008450881f9004500a60ba90e4804700549628011002a008c0148e03001e43941088271223e188411a82d50736273403f8bf2805300a4007841a805300540118011229a3eac108827f21ca0abc1cd911f04e212248a740238836003c872914d00220084113821f00ae504c16e802307323eac9a98add20421e5c16b80e48047003c10f8023001e4394010911f05aa27f2011c00f21ca004401089fd05ae408437b87dd00c20bd2008c0150aee00b4008831721c900461818011227e00540128029229a16b40d18369043e008ca2080952189008e0128dcd004639bc01d902080530c0c015913f043241ac2d8804f1456) (q (ReplayFast.packedGroup 4 0x174c005400f8012003400d8c67001e318c0088017002607ec0028c430d861cf400d8c670e4e30ac120835518be316c2e98266801f002400680051886006c6338a29000e00cc009820b03f6005c6158011003a11244e485d3005e02a463089af07fe2262002c009273600cc11a80130412082c00b800d0032003c2e9801f0056030c0029353022a039c0b18164803f08d41b781611b1207c40c64019801200cc00f939a802700249cd80330032003c009801f846a09da009c0110012003400b8013139200640188c670e4e001c007830300664d1c62d8627008e30ac621801f056e1b0c58587bf18be121c0108e1d08ce43348674021802e00240199347001a00641818c43139200c46338c5b000e007c5858047135e02a463186b10d564a8a00cc21f00270024019939b0bae003400b8c2b1392004c002845b18864d3c15b86af0ba600949fe8d192169004e35780170012003400985d30056030a009c00900664e6c2b9801d0f3e00349a380110036004c6338c430e4e1b0c00489c90022003462d8627002e30ac00385d301861efc0818c5f063a26ba00bc009273600cc00e82070ae60c544a48285043d004e11a8de928890046006800918c900361cc80070732272400880172736023c00682351152004c01b8a3f27921f543e687810fa6) (ReplayFast.packedGroup 2 0xa00044588033054201ea000c005000e00cc055937b000a001c019807b00064adc0048381000218f41ea936b03660f7404e934680030004001808680130004055800301b200a49bd806b019d001e9c88005802a002400680051886005c6158a29000e048c007805d1392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30794 : (runProg 6 (evenMask 217) (s30794,get4 s30794 0) p30794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z7109,(R u1 Z3 1)⟩,⟨(R (R Z939 u17 17) u20 20),Z4802,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u102 Z1906 102),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2778 u38 38),Z6328,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,Z7390,(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),(R (R Z4968 u76 76) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2115,Z5749,Z2115,Z2115⟩,⟨(R u122 Z3008 122),Z6544,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z474,Z4294,Z7665,Z474⟩,⟨Z1393,Z5120,Z1393,Z1393⟩,⟨Z2303,Z5982,Z2303,Z2303⟩,⟨(R u63 Z3237 63),(R Z6695 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,(R (R Z4574 u36 36) u100 100),Z696,Z696⟩,⟨(R Z1549 u90 90),Z5369,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2533 113),Z6106,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z6964 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,Z7130,(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4834,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z1989,(R Z5581 u90 90),Z1989,Z1989⟩,⟨(R u102 Z2799 102),Z6423,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z315 15),Z4048,Z7461,(R u15 Z315 15)⟩,⟨(R u24 Z1191 24),(R Z5008 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2145,(R (R Z5778 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u124 Z3105 124),Z6576,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z512,Z4368,Z7692,Z512⟩,⟨Z1469,(R (R Z5154 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2358,(R Z6015 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z6741,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4662,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),Z5404,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2570 113),Z6135,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3503,(R Z6987 u70 70),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R Z7154 u110 110),(R u65 Z63 65)⟩,⟨Z1064,Z4878,Z1064,Z1064⟩,⟨Z2030,Z5639,Z2030,Z2030⟩,⟨Z2859,Z6472,Z2859,Z2859⟩⟩,⟨⟨Z366,Z4138,Z7581,Z366⟩,⟨Z1277,(R Z5042 u76 76),Z1277,Z1277⟩,⟨Z2189,Z5838,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6618,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z581,(R (R Z4432 u36 36) u100 100),Z7736,Z581⟩,⟨Z1501,(R Z5313 u90 90),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6054 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6844 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4726,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5454 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6160,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3585,(R Z7010 u70 70),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,Z7336,(R u65 Z130 65)⟩,⟨(R u24 (R u18 Z1088 18) 24),(R Z4916 u76 76),(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨(R u102 Z2071 102),(R (R Z5712 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2912,Z6510,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z4186,(R Z7639 u110 110),(R u1 Z426 1)⟩,⟨Z1349,Z5085,Z1349,Z1349⟩,⟨Z2240,Z5867,Z2240,Z2240⟩,⟨(R Z3199 u58 58),Z6648,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4502,(R Z7783 u110 110),(R u79 Z647 79)⟩,⟨Z1517,(R Z5339 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2509 49),(R Z6078 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z6898 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z792 79),Z4761,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1811,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1811,Z1811⟩,⟨(R u49 Z2717 49),Z6264,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3637,(R Z7034 u70 70),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,Z7113,(R u1 Z9 1)⟩,⟨(R u84 Z949 84),Z4810,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1951 102),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2783,Z6342,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4012 u36 36) u100 100),Z7426,(R u65 Z239 65)⟩,⟨Z1168,(R (R Z4974 u76 76) u90 90),Z1168,Z1168⟩,⟨Z2128,(R (R Z5763 u36 36) u100 100),Z2128,Z2128⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6554 u110 110),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z482,Z4302,Z7670,Z482⟩,⟨Z1400,Z5137,Z1400,Z1400⟩,⟨Z2338,Z5992,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z6704,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4588 u36 36) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5375 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6112,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R Z6973 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,Z7137,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4849 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2002,Z5591,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6434 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7466,(R u79 Z331 79)⟩,⟨(R u24 Z1198 24),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2154,(R (R Z5783 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u124 (R u122 Z3109 122) 124),(R Z6588 u110 110),(R u124 (R u122 Z3109 122) 124),(R u124 (R u122 Z3109 122) 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4382 u36 36) u90 90) u100 100),Z7705,(R u79 Z550 79)⟩,⟨Z1479,Z5172,Z1479,Z1479⟩,⟨Z2367,Z6022,Z2367,Z2367⟩,⟨(R u63 Z3267 63),Z6785,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),Z5412,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2594,Z6140,Z2594,Z2594⟩,⟨Z3524,(R Z6992 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7159 u110 110),Z88⟩,⟨Z1072,Z4886,Z1072,Z1072⟩,⟨Z2050,(R (R Z5665 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u24 Z2878 24),(R Z6480 u110 110),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z386,Z4146,Z7607,Z386⟩,⟨(R Z1285 u90 90),(R Z5048 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2204,Z5843,Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z6624,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z587,Z4456,Z7749,Z587⟩,⟨Z1505,(R (R Z5317 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2468,(R Z6063 u70 70),Z2468,Z2468⟩,⟨Z3318,(R Z6885 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),(R Z4736 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1755 102),Z5463,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6234,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3595,(R Z7016 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3882,Z7348,(R (R Z165 u20 20) u36 36)⟩,⟨(R u24 Z1092 24),(R Z4937 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2083,Z5727,Z2083,Z2083⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6519 u110 110),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4262,Z7647,(R u65 Z441 65)⟩,⟨Z1362,Z5101,Z1362,Z1362⟩,⟨Z2246,Z5902,Z2246,Z2246⟩,⟨(R Z3203 u58 58),Z6662,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4514 u36 36) u100 100),(R Z7804 u110 110),(R u79 Z658 79)⟩,⟨Z1528,Z5346,Z1528,Z1528⟩,⟨(R u49 Z2514 49),(R Z6082 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z6926 u70 70),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4784,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5521 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),(R Z6280 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,Z7061,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7118,(R u65 Z20 65)⟩,⟨(R u84 Z953 84),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5567 u90 90),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u102 Z2791 102),Z6406,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z269 u38 38),Z4026,Z7437,(R Z269 u38 38)⟩,⟨(R Z1177 u88 88),(R Z4980 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2134,(R (R Z5768 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z6559,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R Z4316 u90 90),Z7676,Z492⟩,⟨(R u84 Z1425 84),Z5144,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u110 110),Z6000,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3252 127),(R Z6720 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4636,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5379 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6123,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,(R Z6977 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3758,Z7143,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1046 u17 17),Z4858,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2009,Z5604,Z2009,Z2009⟩,⟨(R u127 Z2840 127),Z6442,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4108 u76 76),Z7481,(R u79 Z341 79)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u122 Z2170 122),Z5819,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u124 (R u122 Z3113 122) 124),Z6595,(R u124 (R u122 Z3113 122) 124),(R u124 (R u122 Z3113 122) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4400 u90 90),Z7715,(R u79 Z557 79)⟩,⟨Z1483,Z5177,Z1483,Z1483⟩,⟨Z2401,(R Z6038 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z6819,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4690,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5420 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6147,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,(R Z6998 u70 70),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,Z7165,(R u65 Z115 65)⟩,⟨(R u24 (R u18 Z1077 18) 24),Z4897,(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2897,Z6495,Z2897,Z2897⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4164,Z7618,(R (R Z403 u70 70) u88 88)⟩,⟨(R u18 Z1293 18),(R Z5055 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2217,Z5849,Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z6636,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,Z4470,Z7754,Z591⟩,⟨Z1509,(R Z5327 u90 90),Z1509,Z1509⟩,⟨Z2478,(R Z6068 u70 70),Z2478,Z2478⟩,⟨Z3324,(R Z6890 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),(R Z4744 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),(R (R Z5469 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u124 (R u84 Z2682 84) 124),Z6246,(R u124 (R u84 Z2682 84) 124),(R u124 (R u84 Z2682 84) 124)⟩,⟨Z3615,(R Z7020 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3978,Z7372,(R u84 Z179 84)⟩,⟨Z1111,(R Z4945 u76 76),Z1111,Z1111⟩,⟨Z2104,Z5734,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6534,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4270,Z7653,(R u65 Z450 65)⟩,⟨Z1370,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1370,Z1370⟩,⟨(R Z2264 u36 36),(R Z5956 u70 70),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u122 Z3214 122),(R Z6675 u110 110),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z678,Z4550,(R Z7823 u110 110),Z678⟩,⟨Z1535,Z5352,Z1535,Z1535⟩,⟨(R u113 Z2525 113),(R (R Z6087 u70 70) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z6935 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4788,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R Z1893 u38 38),(R Z5531 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6302,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,Z7074,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7123,(R u65 Z24 65)⟩,⟨(R u84 Z1006 84),(R Z4823 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5573 u90 90),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u102 Z2795 102),Z6416,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z273 u38 38),Z4036,Z7448,(R Z273 u38 38)⟩,⟨(R u24 Z1184 24),(R Z4997 u76 76),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2138,(R (R Z5773 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u127 Z3063 127),Z6564,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4344,(R Z7682 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5150 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2351,Z6006,Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R Z6729 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4650,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,Z5399,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6130,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3495,(R Z6982 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7148 u110 110),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z4863 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2025,(R (R Z5614 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u127 Z2849 127),Z6456,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z4126,Z7571,Z353⟩,⟨Z1247,(R Z5037 u76 76),Z1247,Z1247⟩,⟨Z2177,Z5824,Z2177,Z2177⟩,⟨(R u124 Z3117 124),Z6611,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z577,(R Z4418 u90 90),Z7725,Z577⟩,⟨Z1496,Z5186,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6044 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),Z6832,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4706,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6152,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,(R Z7004 u70 70),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,Z7321,(R u65 Z126 65)⟩,⟨(R u18 Z1082 18),(R Z4905 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2064,Z5704,Z2064,Z2064⟩,⟨(R Z2908 u88 88),Z6503,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,Z7633,(R u1 Z414 1)⟩,⟨(R u18 Z1305 18),(R (R Z5078 u36 36) u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2230,Z5857,Z2230,Z2230⟩,⟨Z3175,Z6642,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),Z4490,Z7766,(R u15 Z622 15)⟩,⟨Z1513,(R Z5333 u90 90),Z1513,Z1513⟩,⟨(R Z2502 u110 110),(R Z6074 u70 70),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3352,(R Z6894 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z784,Z4753,Z784,Z784⟩,⟨Z1791,Z5491,Z1791,Z1791⟩,⟨(R u124 (R u84 Z2691 84) 124),Z6255,(R u124 (R u84 Z2691 84) 124),(R u124 (R u84 Z2691 84) 124)⟩,⟨Z3620,(R (R Z7027 u70 70) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3994 u90 90),Z7383,(R u1 Z200 1)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z4951 u76 76),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2109,Z5743,Z2109,Z2109⟩,⟨(R u122 Z2997 122),Z6539,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z463,Z4284,Z7660,Z463⟩,⟨Z1388,(R Z5112 u90 90),Z1388,Z1388⟩,⟨(R u124 Z2280 124),Z5968,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3227 u110 110),(R Z6690 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z690,(R (R Z4564 u36 36) u100 100),Z7830,Z690⟩,⟨Z1542,Z5362,Z1542,Z1542⟩,⟨(R u113 Z2529 113),(R Z6092 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z6939 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4796,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u102 Z1899 102),(R Z5538 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,Z6312,Z2764,Z2764⟩,⟨Z3666,Z7102,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,Z7110,(R u1 Z4 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4803 u36 36) u100 100),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1907 102),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2779 u38 38),(R Z6336 u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z4004,Z7412,(R u65 Z233 65)⟩,⟨(R u24 Z1135 24),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2116,Z5751,Z2116,Z2116⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6546,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z475,Z4296,Z7667,Z475⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨Z2304,Z5984,Z2304,Z2304⟩,⟨(R u63 Z3239 63),(R Z6696 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,(R (R Z4576 u36 36) u100 100),Z697,Z697⟩,⟨Z1550,Z5370,Z1550,Z1550⟩,⟨(R u113 Z2534 113),Z6107,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z6969 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,Z7131,(R u65 Z29 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4835,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1990,(R Z5583 u90 90),Z1990,Z1990⟩,⟨Z2801,Z6428,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z318 15),(R Z4058 u76 76),Z7462,(R u15 Z318 15)⟩,⟨(R u24 Z1192 24),(R Z5009 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2147,(R (R Z5779 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u124 Z3106 124),Z6580,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4372 u90 90),(R Z7693 u110 110),(R u15 Z518 15)⟩,⟨Z1470,(R (R Z5156 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2360,(R Z6016 u110 110),Z2360,Z2360⟩,⟨(R u127 Z3261 127),Z6774,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4670,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),Z5408,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6136,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3505,(R (R Z6988 u70 70) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7155,(R u65 Z65 65)⟩,⟨Z1065,Z4880,Z1065,Z1065⟩,⟨Z2038,(R (R Z5653 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2871,Z6474,Z2871,Z2871⟩⟩,⟨⟨(R u24 Z367 24),Z4140,Z7583,(R u24 Z367 24)⟩,⟨Z1280,(R Z5043 u76 76),Z1280,Z1280⟩,⟨Z2191,Z5839,Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z6619,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z584,Z4444,Z7739,Z584⟩,⟨Z1502,Z5314,Z1502,Z1502⟩,⟨Z2454,(R Z6056 u70 70),Z2454,Z2454⟩,⟨(R u127 Z3299 127),Z6863,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z758,Z4728,Z758,Z758⟩,⟨(R (R Z1735 u36 36) u38 38),Z5457,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2645,Z6162,Z2645,Z2645⟩,⟨Z3589,(R Z7011 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7338,Z141⟩,⟨(R u24 (R u18 Z1089 18) 24),(R Z4917 u76 76),(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,⟨(R u102 Z2072 102),(R (R Z5713 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2932 49),Z6512,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,Z7643,(R u65 Z434 65)⟩,⟨Z1350,Z5091,Z1350,Z1350⟩,⟨Z2241,Z5870,Z2241,Z2241⟩,⟨(R Z3200 u58 58),Z6656,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),Z4504,(R Z7787 u110 110),(R u79 Z648 79)⟩,⟨Z1518,Z5341,Z1518,Z1518⟩,⟨(R u49 Z2510 49),(R Z6079 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z6899 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z793 79),Z4764,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1812 u100 100),(R Z5514 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6266,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7056,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R Z7114 u110 110),(R u1 Z12 1)⟩,⟨(R u84 Z950 84),Z4812,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1953 102),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2787 102),Z6344,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z244 u70 70),Z4018,Z7427,(R Z244 u70 70)⟩,⟨Z1171,(R (R Z4975 u76 76) u90 90),Z1171,Z1171⟩,⟨Z2130,(R (R Z5764 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6555 u110 110),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z483,Z4304,Z7671,Z483⟩,⟨Z1406,(R (R Z5138 u36 36) u100 100),Z1406,Z1406⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R Z6713 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4624,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5376 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6118,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z6974 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,Z7138,(R u65 Z34 65)⟩,⟨Z1025,Z4852,Z1025,Z1025⟩,⟨Z2003,(R (R Z5598 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u63 Z2826 63),(R Z6436 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4098 u76 76),Z7471,(R u79 Z334 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2162 u58 58),(R (R Z5785 u36 36) u100 100),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u124 (R u122 Z3110 122) 124),Z6590,(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7707,(R u79 Z551 79)⟩,⟨Z1480,Z5173,Z1480,Z1480⟩,⟨(R Z2370 u38 38),(R Z6030 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3268 63),Z6786,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4678,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,Z5414,Z1659,Z1659⟩,⟨(R u49 Z2596 49),Z6142,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,(R Z6994 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,Z7161,(R u1 Z91 1)⟩,⟨Z1074,Z4888,Z1074,Z1074⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5666 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2886,Z6482,Z2886,Z2886⟩⟩,⟨⟨Z397,(R (R Z4150 u36 36) u100 100),Z7613,Z397⟩,⟨(R Z1286 u90 90),(R Z5050 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2209,Z5844,Z2209,Z2209⟩,⟨(R u127 Z3153 127),Z6630,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z588,Z4458,(R Z7750 u110 110),Z588⟩,⟨Z1506,Z5320,Z1506,Z1506⟩,⟨Z2475,(R Z6064 u70 70),Z2475,Z2475⟩,⟨Z3319,(R Z6886 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4737 u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1762 u100 100),(R (R Z5465 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6236,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3596,(R Z7017 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3885,Z7355,(R (R Z166 u20 20) u36 36)⟩,⟨(R u18 Z1093 18),(R (R Z4938 u76 76) u90 90),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2084,Z5728,Z2084,Z2084⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6520 u110 110),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4264,(R Z7648 u110 110),(R u65 Z446 65)⟩,⟨Z1364,(R Z5102 u90 90),Z1364,Z1364⟩,⟨Z2249,Z5922,Z2249,Z2249⟩,⟨(R u122 Z3208 122),Z6664,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4516 u36 36) u100 100),(R Z7808 u110 110),(R u79 Z659 79)⟩,⟨Z1529,Z5348,Z1529,Z1529⟩,⟨(R u49 Z2515 49),(R Z6083 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3415,(R Z6929 u70 70),Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4785 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6282,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,(R Z7064 u110 110),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,Z7119,(R u65 Z21 65)⟩,⟨Z969,(R Z4819 u90 90),Z969,Z969⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z5568 u90 90),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2792,Z6410,Z2792,Z2792⟩⟩,⟨⟨(R Z270 u38 38),Z4030,Z7442,(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,(R (R Z5769 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6560,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,Z4320,(R Z7678 u110 110),Z503⟩,⟨(R u124 Z1427 124),Z5145,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2345 u110 110),Z6002,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3253 127),(R Z6724 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4638,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5381 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6124,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R (R Z6978 u70 70) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7145,(R u1 Z39 1)⟩,⟨(R Z1048 u17 17),(R (R Z4860 u36 36) u100 100),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2015,(R (R Z5609 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6450,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4110 u76 76),Z7486,(R u79 Z343 79)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2171,Z5820,Z2171,Z2171⟩,⟨(R u124 Z3114 124),Z6602,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4404 u90 90),Z7718,(R Z562 u76 76)⟩,⟨Z1492,Z5179,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6039 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6822,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6148,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3559,(R Z6999 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7168 u110 110),(R u65 Z116 65)⟩,⟨(R u24 Z1078 24),Z4898,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2058 102),Z5689,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2899,Z6496,Z2899,Z2899⟩⟩,⟨⟨(R Z404 u88 88),Z4166,(R Z7623 u110 110),(R Z404 u88 88)⟩,⟨(R u18 Z1296 18),Z5073,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2219,Z5851,Z2219,Z2219⟩,⟨(R u127 Z3164 127),(R Z6638 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R (R Z4474 u36 36) u100 100),(R Z7755 u110 110),Z618⟩,⟨Z1510,(R Z5328 u90 90),Z1510,Z1510⟩,⟨Z2479,(R Z6070 u70 70),Z2479,Z2479⟩,⟨Z3325,(R Z6891 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),(R Z4747 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),(R (R Z5470 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u124 Z2684 124),Z6248,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3616,(R Z7022 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3980,Z7378,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z4947 u76 76),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2105,Z5735,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6535,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4274 u36 36) u100 100),Z7654,(R u65 Z452 65)⟩,⟨Z1371,(R Z5108 u90 90),Z1371,Z1371⟩,⟨Z2269,Z5958,Z2269,Z2269⟩,⟨(R u122 Z3216 122),(R Z6676 u110 110),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z686,(R (R Z4558 u36 36) u100 100),Z7824,Z686⟩,⟨Z1536,(R (R Z5353 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R (R Z6088 u70 70) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z6936 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z4789 u36 36) u100 100),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R Z1894 u38 38),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6304,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7075,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7124 u110 110),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),(R Z4825 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5577 u90 90),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u102 Z2796 102),Z6418,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z300,Z4038,Z7453,Z300⟩,⟨(R u24 Z1185 24),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2140,(R (R Z5774 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u124 (R u122 Z3099 122) 124),Z6570,(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4352,(R Z7683 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨Z1464,(R (R Z5151 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2352,Z6008,Z2352,Z2352⟩,⟨(R u127 Z3257 127),Z6733,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4652,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),Z5400,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6131,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3496,(R Z6983 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3763,Z7150,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1057,(R (R Z4864 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2027,(R (R Z5616 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u127 Z2850 127),Z6458,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4128,Z7573,(R u24 Z356 24)⟩,⟨Z1248,(R Z5038 u76 76),Z1248,Z1248⟩,⟨(R u122 Z2178 122),Z5828,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u124 Z3122 124),Z6612,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨Z578,(R Z4420 u90 90),(R Z7727 u110 110),Z578⟩,⟨Z1497,Z5187,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6050 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6834,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4710,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6155 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7006 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,Z7327,(R u65 Z127 65)⟩,⟨(R u18 Z1083 18),(R Z4910 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2065,(R (R Z5709 u36 36) u100 100),Z2065,Z2065⟩,⟨(R Z2909 u88 88),Z6504,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,Z7635,(R u1 Z415 1)⟩,⟨(R Z1311 u58 58),Z5081,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2236,Z5859,Z2236,Z2236⟩,⟨Z3177,Z6643,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4494,Z7776,(R u15 Z634 15)⟩,⟨Z1514,(R Z5335 u90 90),Z1514,Z1514⟩,⟨(R Z2503 u110 110),(R Z6075 u70 70),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3357,(R Z6895 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),(R Z4754 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,Z5503,Z1808,Z1808⟩,⟨Z2700,Z6256,Z2700,Z2700⟩,⟨Z3632,(R Z7029 u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3996 u90 90),(R Z7384 u110 110),(R u1 Z201 1)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z4955 u76 76),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2110,Z5744,Z2110,Z2110⟩,⟨(R u124 (R u122 Z3002 122) 124),Z6540,(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨Z471,Z4286,Z7661,Z471⟩,⟨Z1389,(R Z5114 u90 90),Z1389,Z1389⟩,⟨(R (R Z2290 u76 76) u100 100),Z5970,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3232 63),(R Z6691 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,(R (R Z4568 u36 36) u100 100),(R Z7833 u110 110),Z691⟩,⟨Z1546,(R (R Z5363 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2530 113),(R Z6094 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R Z6941 u70 70),Z3451,Z3451⟩⟩,⟨⟨Z917,Z4798,Z917,Z917⟩,⟨(R u102 Z1900 102),(R Z5539 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2768,Z6314,Z2768,Z2768⟩,⟨Z3668,(R Z7103 u110 110),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,Z7111,(R u1 Z5 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z4806,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1911,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1911,Z1911⟩,⟨Z2781,Z6338,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z4006,Z7415,(R u65 Z237 65)⟩,⟨(R u24 Z1136 24),(R (R Z4972 u76 76) u90 90),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2121,(R (R Z5761 u36 36) u100 100),Z2121,Z2121⟩,⟨Z3018,Z6548,Z3018,Z3018⟩⟩,⟨⟨Z478,Z4298,Z7668,Z478⟩,⟨Z1395,(R (R Z5128 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2314,Z5990,Z2314,Z2314⟩,⟨(R u63 Z3241 63),Z6702,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z703,(R (R Z4578 u36 36) u100 100),Z703,Z703⟩,⟨(R Z1551 u90 90),Z5372,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2535 113),Z6108,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z6971 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7132,(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z4839 u36 36) u100 100),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1999,(R Z5585 u90 90),Z1999,Z1999⟩,⟨Z2806,Z6430,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),(R Z4060 u76 76),Z7463,(R u15 Z320 15)⟩,⟨(R u24 Z1196 24),(R Z5011 u76 76),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2149,(R (R Z5780 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u124 Z3107 124),Z6584,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4376 u90 90),Z7694,(R u15 Z519 15)⟩,⟨Z1471,Z5165,Z1471,Z1471⟩,⟨Z2361,Z6018,Z2361,Z2361⟩,⟨(R u127 Z3263 127),Z6777,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4672,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1655,Z5409,Z1655,Z1655⟩,⟨(R u113 Z2573 113),Z6137,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,(R Z6989 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z7156,(R u65 Z70 65)⟩,⟨Z1070,Z4884,Z1070,Z1070⟩,⟨Z2039,Z5659,Z2039,Z2039⟩,⟨(R u24 Z2872 24),Z6476,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z369 24),Z4142,Z7590,(R u24 Z369 24)⟩,⟨(R Z1282 u90 90),(R Z5044 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2193,Z5840,Z2193,Z2193⟩,⟨(R u63 Z3140 63),Z6622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,Z4448,Z7743,Z585⟩,⟨Z1503,Z5315,Z1503,Z1503⟩,⟨Z2465,(R Z6058 u70 70),Z2465,Z2465⟩,⟨(R u127 Z3300 127),Z6864,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),Z5460,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2647,Z6163,Z2647,Z2647⟩,⟨Z3591,(R Z7013 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,(R Z7339 u110 110),(R Z162 u20 20)⟩,⟨(R u24 Z1090 24),(R Z4918 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2076,(R (R Z5714 u36 36) u100 100),Z2076,Z2076⟩,⟨(R Z2935 u58 58),Z6514,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4258 u90 90),Z7645,(R u65 Z437 65)⟩,⟨Z1355,(R (R Z5092 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2242,Z5883,Z2242,Z2242⟩,⟨Z3201,(R Z6659 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),Z4510,Z7788,(R u79 Z656 79)⟩,⟨Z1519,(R (R Z5342 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z6080 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,(R Z6920 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z794 79),Z4765,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1813 u100 100),(R Z5515 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z6272,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,Z7057,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3697,Z7115,(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z951 84),(R Z4814 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1956 102),(R Z5562 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2789 102),Z6402,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z261,Z4022,Z7429,Z261⟩,⟨Z1174,(R (R Z4976 u76 76) u90 90),Z1174,Z1174⟩,⟨Z2131,(R (R Z5765 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6556 u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z484,Z4310,Z7673,Z484⟩,⟨(R (R Z1416 u20 20) u60 60),Z5141,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R Z2342 u110 110),Z5996,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3250 127),(R Z6716 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4626,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5377 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6120,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z6975 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3749,Z7139,Z35⟩,⟨Z1026,Z4855,Z1026,Z1026⟩,⟨Z2004,Z5601,Z2004,Z2004⟩,⟨(R u127 Z2834 127),Z6438,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4100 u76 76),Z7472,(R u79 Z335 79)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R u122 Z2165 122),(R (R Z5787 u36 36) u100 100),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u124 (R u122 Z3111 122) 124),Z6592,(R u124 (R u122 Z3111 122) 124),(R u124 (R u122 Z3111 122) 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4396 u90 90),Z7713,(R u79 Z555 79)⟩,⟨Z1481,Z5174,Z1481,Z1481⟩,⟨(R Z2372 u38 38),(R Z6031 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3272 63),Z6791,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4680,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5416,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6143,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3547,(R Z6996 u70 70),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R Z7163 u110 110),(R u1 Z92 1)⟩,⟨Z1075,Z4890,Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5668 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2888,Z6484,Z2888,Z2888⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4152 u36 36) u100 100),Z7615,(R (R Z400 u70 70) u88 88)⟩,⟨Z1287,(R Z5051 u76 76),Z1287,Z1287⟩,⟨Z2212,Z5846,Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z6631,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z589,Z4460,Z7751,Z589⟩,⟨Z1507,Z5323,Z1507,Z1507⟩,⟨Z2476,(R Z6066 u70 70),Z2476,Z2476⟩,⟨Z3320,(R Z6888 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),(R Z4740 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,(R (R Z5466 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u124 Z2678 124),Z6242,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3613,(R (R Z7018 u70 70) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3886,Z7360,(R (R Z167 u20 20) u36 36)⟩,⟨(R u18 Z1094 18),(R Z4941 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2096,Z5729,Z2096,Z2096⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6522,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,Z7650,(R u65 Z447 65)⟩,⟨Z1366,(R Z5103 u90 90),Z1366,Z1366⟩,⟨Z2255,(R Z5954 u70 70),Z2255,Z2255⟩,⟨(R u122 Z3210 122),Z6667,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4538,Z7818,(R u79 Z660 79)⟩,⟨Z1530,Z5349,Z1530,Z1530⟩,⟨(R u49 Z2518 49),(R Z6084 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z6930 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u18 Z881 18),Z4786,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1871,(R Z5525 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6286,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,Z7070,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,Z7120,(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R Z4820 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5569 u90 90),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2793 102),Z6412,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z271 u38 38),Z4032,Z7445,(R Z271 u38 38)⟩,⟨(R Z1180 u88 88),(R Z4991 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2136,(R (R Z5770 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6562,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4330 u36 36) u100 100),Z7679,(R (R Z506 u76 76) u90 90)⟩,⟨(R u124 (R u84 Z1429 84) 124),Z5147,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨Z2347,Z6003,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z6726 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4640,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5397,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6127,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3491,(R Z6979 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7146,(R u1 Z40 1)⟩,⟨Z1051,(R (R Z4861 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2022,(R (R Z5610 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6452,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4112 u76 76),Z7568,(R u79 Z344 79)⟩,⟨Z1235,(R Z5029 u76 76),Z1235,Z1235⟩,⟨(R u122 Z2172 122),Z5822,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u124 Z3115 124),Z6603,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z569,(R Z4408 u90 90),(R Z7723 u110 110),Z569⟩,⟨Z1494,Z5183,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6040 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z6824,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4696,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5424 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6150,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3566,(R Z7002 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,Z7170,(R u65 Z117 65)⟩,⟨(R u24 Z1080 24),Z4900,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2059 102),Z5699,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2906,Z6498,Z2906,Z2906⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4168,Z7624,(R (R Z405 u70 70) u88 88)⟩,⟨(R u18 Z1299 18),(R Z5074 u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R Z6639 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4476 u36 36) u100 100),(R Z7759 u110 110),(R u15 Z620 15)⟩,⟨Z1511,(R Z5329 u90 90),Z1511,Z1511⟩,⟨Z2498,(R Z6071 u70 70),Z2498,Z2498⟩,⟨Z3326,(R Z6892 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R Z4748 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),(R (R Z5472 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2686 84),Z6250,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3618,(R (R Z7023 u70 70) u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3986,Z7380,Z194⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4948 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2107,Z5737,Z2107,Z2107⟩,⟨(R u124 (R u122 Z2992 122) 124),Z6536,(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨Z455,(R (R Z4275 u36 36) u100 100),Z7655,Z455⟩,⟨Z1375,(R Z5110 u90 90),Z1375,Z1375⟩,⟨(R u124 Z2271 124),Z5959,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3218,Z6680,Z3218,Z3218⟩⟩,⟨⟨Z688,(R (R Z4560 u36 36) u100 100),(R Z7827 u110 110),Z688⟩,⟨Z1540,Z5356,Z1540,Z1540⟩,⟨(R u113 Z2527 113),(R Z6090 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,(R Z6937 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4792,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z1896 u38 38),(R Z5535 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6310,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,Z7077,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z7125,(R u65 Z26 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4827,(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z1977,(R Z5578 u90 90),Z1977,Z1977⟩,⟨Z2797,Z6420,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z308 15),Z4040,Z7454,(R u15 Z308 15)⟩,⟨(R u24 Z1186 24),(R Z5005 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2141,(R (R Z5775 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u124 (R u122 Z3100 122) 124),Z6574,(R u124 (R u122 Z3100 122) 124),(R u124 (R u122 Z3100 122) 124)⟩⟩,⟨⟨(R Z510 u90 90),Z4356,Z7685,(R Z510 u90 90)⟩,⟨Z1465,(R (R Z5152 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2354,Z6010,Z2354,Z2354⟩,⟨(R u127 Z3258 127),Z6736,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4656,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u24 Z1623 24),Z5402,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2568 113),Z6132,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3498,(R Z6984 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z7152,(R u1 Z44 1)⟩,⟨Z1058,(R (R Z4865 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2028,Z5632,Z2028,Z2028⟩,⟨(R u127 Z2852 127),Z6460,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4132,(R Z7574 u110 110),(R u24 Z359 24)⟩,⟨(R Z1259 u17 17),(R Z5039 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u122 Z2182 122),Z5829,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3124,(R Z6615 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z579,Z4422,(R Z7728 u110 110),Z579⟩,⟨Z1499,Z5189,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6051 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6841,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4712,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6156 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7007 u70 70),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7333,(R u65 Z128 65)⟩,⟨Z1086,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1086,Z1086⟩,⟨Z2066,(R (R Z5710 u36 36) u100 100),Z2066,Z2066⟩,⟨(R Z2910 u88 88),Z6506,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),Z4178,Z7636,(R u1 Z421 1)⟩,⟨Z1341,Z5083,Z1341,Z1341⟩,⟨Z2237,Z5863,Z2237,Z2237⟩,⟨Z3185,Z6646,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R Z7778 u110 110),(R u79 Z645 79)⟩,⟨Z1515,(R Z5336 u90 90),Z1515,Z1515⟩,⟨(R Z2504 u110 110),(R Z6076 u70 70),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3359,(R Z6896 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),Z4757,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,Z5507,Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6260,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R (R Z7031 u70 70) u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3998,(R Z7388 u110 110),(R u1 Z212 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2112,Z5746,Z2112,Z2112⟩,⟨(R u124 (R u122 Z3003 122) 124),Z6542,(R u124 (R u122 Z3003 122) 124),(R u124 (R u122 Z3003 122) 124)⟩⟩,⟨⟨Z472,Z4290,Z7662,Z472⟩,⟨Z1390,Z5116,Z1390,Z1390⟩,⟨Z2300,Z5978,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z6692 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,(R (R Z4570 u36 36) u100 100),(R Z7838 u110 110),Z692⟩,⟨(R Z1547 u90 90),Z5366,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6095 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z6943 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z934,(R Z4799 u90 90),Z934,Z934⟩,⟨(R u102 Z1901 102),(R Z5541 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),Z6320,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3670,Z7107,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,Z7112,(R u1 Z8 1)⟩,⟨(R u84 Z948 84),Z4809,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1923,Z1923⟩,⟨(R u102 Z2782 102),Z6340,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4010 u36 36) u100 100),Z7424,(R u65 Z238 65)⟩,⟨Z1167,(R (R Z4973 u76 76) u90 90),Z1167,Z1167⟩,⟨Z2125,(R (R Z5762 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6552,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z480,Z4300,(R Z7669 u110 110),Z480⟩,⟨Z1397,Z5134,Z1397,Z1397⟩,⟨Z2318,Z5991,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z6703,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z709,(R (R Z4580 u36 36) u100 100),Z709,Z709⟩,⟨(R Z1552 u90 90),(R (R Z5374 u36 36) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2536 113),Z6110,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z6972 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7133 u110 110),(R u65 Z31 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4845,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2001,(R (R Z5588 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z6432,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4068 u76 76) u90 90),Z7465,(R u79 Z328 79)⟩,⟨(R u24 Z1197 24),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2151,(R (R Z5782 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u124 (R u122 Z3108 122) 124),(R Z6587 u110 110),(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4378 u90 90),Z7698,(R u15 Z531 15)⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨Z2364,Z6020,Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z6781,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4674,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5411,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6139,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3519,(R Z6990 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3810,Z7158,(R (R Z87 u70 70) u82 82)⟩,⟨Z1071,Z4885,Z1071,Z1071⟩,⟨Z2040,Z5662,Z2040,Z2040⟩,⟨(R u24 Z2875 24),(R Z6479 u110 110),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4144,Z7592,(R u24 Z372 24)⟩,⟨(R Z1283 u90 90),(R Z5047 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2203,Z5842,Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z6623,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z586,Z4452,Z7748,Z586⟩,⟨Z1504,Z5316,Z1504,Z1504⟩,⟨Z2467,(R Z6062 u70 70),Z2467,Z2467⟩,⟨Z3317,(R Z6865 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),(R Z4735 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),Z5461,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6164,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3593,(R Z7014 u70 70),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3881,Z7346,(R (R Z164 u20 20) u36 36)⟩,⟨(R u24 Z1091 24),(R Z4920 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2081 u100 100),(R (R Z5716 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6518 u110 110),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4260 u90 90),Z7646,(R u65 Z440 65)⟩,⟨Z1356,Z5099,Z1356,Z1356⟩,⟨Z2243,Z5890,Z2243,Z2243⟩,⟨(R Z3202 u58 58),(R Z6660 u110 110),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z657 79),Z4512,Z7798,(R u79 Z657 79)⟩,⟨Z1520,Z5345,Z1520,Z1520⟩,⟨(R u49 Z2512 49),(R Z6081 u70 70),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3380,(R Z6921 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5517 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),Z6276,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,Z7060,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,Z7116,(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R Z4815 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1962 102),(R Z5566 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2790,Z6404,Z2790,Z2790⟩⟩,⟨⟨Z268,Z4024,Z7432,Z268⟩,⟨(R Z1176 u88 88),(R (R Z4978 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2133,(R (R Z5767 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6558,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z485,Z4312,(R Z7674 u110 110),Z485⟩,⟨(R (R Z1418 u20 20) u60 60),Z5143,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R Z2343 u110 110),Z5998,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3251 127),(R Z6719 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4634,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5378 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6122,Z2541,Z2541⟩,⟨Z3472,(R Z6976 u70 70),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7141 u110 110),(R u1 Z36 1)⟩,⟨Z1037,Z4856,Z1037,Z1037⟩,⟨Z2006,Z5602,Z2006,Z2006⟩,⟨(R u127 Z2837 127),Z6440,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4104 u76 76),(R Z7479 u110 110),(R u79 Z340 79)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2166,Z5818,Z2166,Z2166⟩,⟨(R u124 (R u122 Z3112 122) 124),Z6594,(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4398 u90 90),(R Z7714 u110 110),(R u79 Z556 79)⟩,⟨Z1482,Z5175,Z1482,Z1482⟩,⟨(R Z2373 u38 38),(R Z6032 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3273 63),Z6811,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4682,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5419 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6144,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R (R Z6997 u70 70) u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7164,(R u1 Z104 1)⟩,⟨Z1076,Z4894,Z1076,Z1076⟩,⟨(R Z2054 u38 38),(R (R Z5669 u36 36) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2896,Z6494,Z2896,Z2896⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4162,Z7616,(R (R Z402 u70 70) u88 88)⟩,⟨(R u18 Z1290 18),(R Z5053 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2214,Z5847,Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z6635,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,Z4468,Z7752,Z590⟩,⟨Z1508,Z5324,Z1508,Z1508⟩,⟨Z2477,(R Z6067 u70 70),Z2477,Z2477⟩,⟨Z3322,(R Z6889 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1783,(R (R Z5467 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u84 Z2680 84),Z6244,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3614,(R Z7019 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z3976 u76 76),Z7365,(R u84 Z173 84)⟩,⟨(R u18 Z1095 18),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2102,Z5733,Z2102,Z2102⟩,⟨(R u113 Z2953 113),Z6524,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4268,Z7652,(R u65 Z449 65)⟩,⟨Z1369,(R Z5104 u90 90),Z1369,Z1369⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z5955 u70 70),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3212,Z6668,Z3212,Z3212⟩⟩,⟨⟨Z671,Z4542,Z7820,Z671⟩,⟨Z1534,Z5351,Z1534,Z1534⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6086 u70 70) u110 110),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3418,(R Z6934 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u18 Z882 18),Z4787,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R Z1892 u38 38),(R Z5529 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6298,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,Z7071,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7121,(R u65 Z23 65)⟩,⟨(R u84 Z1005 84),(R Z4822 u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z5571 u90 90),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨Z2794,Z6414,Z2794,Z2794⟩⟩,⟨⟨(R Z272 u38 38),Z4034,Z7446,(R Z272 u38 38)⟩,⟨Z1181,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1181,Z1181⟩,⟨Z2137,(R (R Z5771 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u127 Z3062 127),Z6563,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4332 u36 36) u100 100),Z7680,(R Z507 u76 76)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R (R Z5149 u36 36) u100 100),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨Z2349,Z6004,Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R (R Z6727 u70 70) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5398,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6128,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R Z6980 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3761,Z7147,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1052,(R (R Z4862 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2024,(R (R Z5613 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4120 u76 76),Z7570,(R u79 Z346 79)⟩,⟨Z1236,(R Z5032 u76 76),Z1236,Z1236⟩,⟨(R u122 Z2176 122),Z5823,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u124 Z3116 124),Z6608,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z574,(R Z4412 u90 90),Z7724,Z574⟩,⟨Z1495,Z5184,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6042 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),Z6829,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4698,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5428 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6151,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z7003 u70 70),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7299,(R u65 Z118 65)⟩,⟨(R u18 Z1081 18),Z4902,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z2060 102),Z5702,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2907 u88 88),Z6500,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z406,Z4170,Z7625,Z406⟩,⟨(R u18 Z1302 18),Z5077,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z6640 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4486,Z7760,(R u15 Z621 15)⟩,⟨Z1512,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1512,Z1512⟩,⟨(R Z2501 u110 110),(R Z6072 u70 70),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3327,(R Z6893 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),(R Z4750 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z5485,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u124 (R u84 Z2688 84) 124),Z6254,(R u124 (R u84 Z2688 84) 124),(R u124 (R u84 Z2688 84) 124)⟩,⟨Z3619,(R Z7025 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3992,Z7381,(R u1 Z199 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z4949 u76 76),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2108,Z5739,Z2108,Z2108⟩,⟨(R u124 (R u122 Z2994 122) 124),Z6538,(R u124 (R u122 Z2994 122) 124),(R u124 (R u122 Z2994 122) 124)⟩⟩,⟨⟨Z459,(R (R Z4276 u36 36) u100 100),(R Z7656 u110 110),Z459⟩,⟨Z1381,(R Z5111 u90 90),Z1381,Z1381⟩,⟨(R u124 Z2274 124),Z5960,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u122 Z3221 122),Z6684,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z689,(R (R Z4562 u36 36) u100 100),(R Z7828 u110 110),Z689⟩,⟨Z1541,Z5360,Z1541,Z1541⟩,⟨(R u113 Z2528 113),(R Z6091 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R Z6938 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4795,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1897,(R Z5536 u90 90),Z1897,Z1897⟩,⟨Z2753,Z6311,Z2753,Z2753⟩,⟨Z3665,Z7100,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,Z7126,(R u65 Z27 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R Z4828 u36 36) u100 100),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z1978,(R Z5580 u90 90),Z1978,Z1978⟩,⟨(R u102 Z2798 102),Z6422,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z309 15),Z4046,Z7459,(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),(R Z5007 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2143,(R (R Z5776 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u124 (R u122 Z3101 122) 124),Z6575,(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4360,Z7690,(R (R Z511 u76 76) u90 90)⟩,⟨Z1468,(R (R Z5153 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2355,Z6012,Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z6737,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4660,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5403,Z1629,Z1629⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6134,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3500,(R Z6985 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3765,Z7153,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1063,(R (R Z4867 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2029,Z5634,Z2029,Z2029⟩,⟨Z2855,Z6464,Z2855,Z2855⟩⟩,⟨⟨(R u24 Z365 24),(R Z4136 u90 90),Z7578,(R u24 Z365 24)⟩,⟨Z1274,(R Z5041 u76 76),Z1274,Z1274⟩,⟨(R Z2184 u110 110),Z5831,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u63 Z3126 63),(R Z6616 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z580,(R (R Z4430 u36 36) u100 100),Z7734,Z580⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6052 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6843,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4720,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5444 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6159,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R Z7009 u70 70),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,Z7335,(R u65 Z129 65)⟩,⟨(R u24 (R u18 Z1087 18) 24),(R Z4914 u76 76),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨(R u102 Z2070 102),(R (R Z5711 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2911 u88 88),Z6507,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z424 1),Z4180,Z7638,(R u1 Z424 1)⟩,⟨Z1343,Z5084,Z1343,Z1343⟩,⟨Z2238,Z5865,Z2238,Z2238⟩,⟨Z3191,Z6647,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z646 79),Z4500,Z7779,(R u79 Z646 79)⟩,⟨Z1516,(R Z5337 u90 90),Z1516,Z1516⟩,⟨Z2505,(R Z6077 u70 70),Z2505,Z2505⟩,⟨Z3372,(R (R Z6897 u70 70) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4758 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1810,(R Z5510 u90 90),Z1810,Z1810⟩,⟨(R u49 Z2707 49),Z6262,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R (R Z7032 u70 70) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,Z7389,(R u1 Z213 1)⟩,⟨Z1129,(R Z4963 u76 76),Z1129,Z1129⟩,⟨Z2113,Z5747,Z2113,Z2113⟩,⟨(R u124 (R u122 Z3005 122) 124),Z6543,(R u124 (R u122 Z3005 122) 124),(R u124 (R u122 Z3005 122) 124)⟩⟩,⟨⟨Z473,Z4292,(R Z7663 u110 110),Z473⟩,⟨Z1392,(R (R Z5117 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2302,Z5980,Z2302,Z2302⟩,⟨(R u63 Z3235 63),(R Z6694 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R (R Z4572 u36 36) u100 100),(R Z7849 u110 110),Z694⟩,⟨(R Z1548 u90 90),Z5368,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6096 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,(R Z6944 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),Z4800,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1905 102),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2777 u38 38),Z6322,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3680,Z7108,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30794 ok30794)
