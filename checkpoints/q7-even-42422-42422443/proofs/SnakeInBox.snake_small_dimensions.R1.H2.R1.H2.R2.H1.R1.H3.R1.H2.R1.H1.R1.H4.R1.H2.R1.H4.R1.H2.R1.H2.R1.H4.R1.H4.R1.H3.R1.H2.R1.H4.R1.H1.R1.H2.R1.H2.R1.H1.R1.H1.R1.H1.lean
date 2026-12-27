import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34790 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195219) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 1008908581313396760) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 9150548940839411433544) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 9396092940) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900803498022609030) (lf 107212584583192) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538124898317) (lf 8043708243428550230044) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 990868890211549196) (lf 44535388921925) (lf 44535388921925)) (node (lf 1675405039932047412) (lf 101166478721066) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 10805715085) (lf 837768497676632116) (lf 10805715085) (lf 10805715085)) (node (lf 134152566751380) (lf 864790088797028396) (lf 134152566751380) (lf 134152566751380)) (node (lf 16443482323) (lf 122607492530226) (lf 16443482323) (lf 16443482323)) (node (lf 2007261) (lf 828753596807315494) (lf 2007261) (lf 2007261))) (node (node (lf 84628054252200188107210760) (lf 900799095143464976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 1008911881727377460) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 630578719991365640) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 134148203937852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 1117015863091724312) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 9150666036628746534988) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925325) (lf 945832893065166860) (lf 1925325) (lf 1925325))) (node (node (lf 1155085) (lf 783715955829489692) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 131948911886376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 14966636582) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 12348522552) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 123157785894970) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 900825483422728236) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 122608700489796) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056415) (lf 101160438956088) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 7527172381168909221904) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 7379562420672666271798) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827031) (lf 9127526408) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 108857557385286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 123155771654172) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 107764958093380) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 76972793987084) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 98966985670696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816619602099) (lf 123157516566568) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 13556768842) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 852028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147957909) (lf 123158725419080) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136281) (lf 123159127375916) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549287205854838808) (lf 1099000917913403462) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2105537) (lf 909828286778523704) (lf 2105537) (lf 2105537))) (node (node (lf 51129505521685) (lf 810731499300388888) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526433) (lf 8043645209526441345082) (lf 12953526433) (lf 12953526433)) (node (lf 1925351) (lf 74772159889416) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 115455700959314) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 9150422815860589019164) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 74773770788872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 81370840432660) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 109962102112300) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 927853678659469352) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 1826920) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 120959835799626) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 131956429054064) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 8855337970971087274030) (lf 136901614297241) (lf 136901614297241)) (node (lf 8191345281055680184474) (lf 1004423677276291154) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375377) (lf 909835981346619452) (lf 3375377) (lf 3375377))) (node (node (lf 121506572181645) (lf 963853888912719896) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940559313576148996) (lf 9150503900445091135552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876165) (lf 74773770731528) (lf 1876165) (lf 1876165)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 1204357) (lf 1204357)) (node (lf 1826971) (lf 9150449835259330035736) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 1117015866312949832) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 765688906493804556) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 878300893584719896) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 14966489108) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007283) (lf 111062083518506) (lf 2007283) (lf 2007283))) (node (node (lf 3422724115) (lf 123157383241780) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1080962874132037676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443400341) (lf 105015709139000) (lf 16443400341) (lf 16443400341)) (node (lf 1056863) (lf 91266445148198) (lf 1056863) (lf 1056863))) (node (node (lf 101715094462601) (lf 837748699420786704) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078634) (lf 8855337974269622157364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 666607515668217864) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 891820484265033796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 12953329821) (lf 837755296490520604) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745223) (lf 9150566958536455831630) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876173) (lf 8117450174931155845132) (lf 1876173) (lf 1876173))) (node (node (lf 42334217707533) (lf 837759151358033948) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174817425) (lf 123156979630120) (lf 16174817425) (lf 16174817425)) (node (lf 1695823) (lf 14966734898) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 12348686392) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836929063844724740) (lf 918839888039215168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 1116998268757737516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 990899676537126980) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023615) (lf 1098979471933276216) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 9150503874056812068880) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 1008916279908171830) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 6272640657369000624136) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522863) (lf 111057654382666) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 6862999529118679597084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 12818907144) (lf 110514207752328) (lf 110514207752328)) (node (lf 1974385) (lf 9932767252) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379332) (lf 109964249595944) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133603213615283) (lf 918836583665713192) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434569) (lf 1826896) (lf 62127843434569) (lf 62127843434569)) (node (lf 113643749955258445950812216) (lf 13153992772) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925125) (lf 963882481382768716) (lf 12147925125) (lf 12147925125)) (node (lf 31339638497305) (lf 123159932780588) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398278219) (lf 111057050468426) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248952545) (lf 101162049732664) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569869) (lf 918817891967893528) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 1008916280176607290) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1098953083654209544) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 79791760605869319544422404) (lf 878287698908119056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 1008911880116764700) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314784459) (lf 14966423564) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662515) (lf 93469628776486) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 15033720876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 123159127375912) (lf 64325255864341) (lf 64325255864341)) (node (lf 12470512451469747699730) (lf 1004410480183771174) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056411) (lf 852048) (lf 2056411) (lf 2056411))) (node (node (lf 7896026202252887867526) (lf 136354475827320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 9150566940944269787182) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810525) (lf 122610311200856) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 111056043720764) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084556) (lf 7084333434206809341976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369576645) (lf 1080987068757049408) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 1564815) (lf 9150485864056349065240) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 1008919579919499340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925291) (lf 828739302619283468) (lf 1925291) (lf 1925291))) (node (node (lf 11476770955) (lf 878307490654584856) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 98959536521256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140365) (lf 1004413777510744084) (lf 51132727140365) (lf 51132727140365)) (node (lf 2040053) (lf 11409358890) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 878307492667850806) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1116992771199516716) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 101162049855544) (lf 16443285653) (lf 16443285653)) (node (lf 115457138689183988937637950) (lf 93463857561642) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349897) (lf 123154966347792) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 1008919578308886580) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810589) (lf 93467615510536) (lf 1810589) (lf 1810589)) (node (lf 3375401) (lf 909834883848290372) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 15100813465) (lf 1080949679992406044) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874309) (lf 9150566962934502342742) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584210991) (lf 909804096448970764) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 900827138327379996) (lf 86321394720907) (lf 86321394720907)) (node (lf 131954281660560) (lf 900818886352863272) (lf 131954281660560) (lf 131954281660560)) (node (lf 100949364644900102929432590) (lf 1826876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 134152767569976) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 981890282822516800) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813353) (lf 123158724673580) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 1004413780866187334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445859000902036996286) (lf 882806687940509752) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 9150566924451595370512) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 1008919578443104310) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 765686708812726280) (lf 942183) (lf 942183)) (node (lf 3391797) (lf 115454627168336) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 127005338427527) (lf 1008905283046899740) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033081294923) (lf 882780300131205128) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723024) (lf 765693305882492948) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 3154255887) (lf 131954482479144) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 123158187737128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 1564760) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905775554745) (lf 134153572876356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 981897979403911246) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023593) (lf 6862999539014284247086) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139091) (lf 1099000918181838922) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 990893080071340088) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 783709901133545496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 9150503897146556252218) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 882780300735184904) (lf 1990819) (lf 1990819)) (lf 3473729))) (node (node (node (lf 84122371432581) (lf 819744752043212816) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 8855337961075482624028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 1004411577950584844) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 107763280150566) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389073414974177288) (lf 878301994572759086) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716799950966136852) (lf 1117012562409111592) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14430134419) (lf 882798991828877354) (lf 14430134419) (lf 14430134419)) (node (lf 16846250203) (lf 134154512400466) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 9150269686876188377104) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780440) (lf 7084369478396991160372) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 191321265094684) (lf 134153237332056) (lf 191321265094684) (lf 191321265094684)) (node (lf 3293461) (lf 111057654333500) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 7084360455804573614104) (lf 270359) (lf 270359)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 9395732492) (lf 16577781959) (lf 16577781959)) (lf 3244363)))) (node (node (node (node (lf 1335435) (lf 3293529) (lf 1335435) (lf 1335435)) (node (lf 2214830105) (lf 1008923974476415000) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 1008926176989364300) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 9002839847275296391180) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 1116982327987077144) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 112155286667304) (lf 16040452267) (lf 16040452267)) (node (lf 14832738507) (lf 1004423673115541524) (lf 14832738507) (lf 14832738507)) (node (lf 2007269) (lf 11946033202) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1116992774085738550) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 927843783054671916) (lf 135802102669463) (lf 135802102669463)) (node (lf 134154513055892) (lf 891820484734795844) (lf 134154513055892) (lf 134154513055892)) (node (lf 2105567) (lf 97862441107506) (lf 2105567) (lf 2105567))) (node (node (lf 828746454143238280) (lf 1008905282241593360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064438813) (lf 1117015864970772532) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 107761266884616) (lf 778327) (lf 778327)) (node (lf 3522857) (lf 990899676335767620) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 864776894657429532) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1117015867520909402) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 990868890010124300) (lf 16175194319) (lf 16175194319))) (node (node (lf 112709673787525) (lf 123158389817372) (lf 112709673787525) (lf 112709673787525)) (node (lf 32439284441139) (lf 1080962874132037672) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998051014) (lf 13289119814) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9150697582724241866934) (lf 655420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657349) (lf 1080971125838446656) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 963882476215304236) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 108858027212870) (lf 48934106505241) (lf 48934106505241)) (node (lf 8657969217) (lf 891813887195267128) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 7084252369413516525592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 9150666024534118629430) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 828737104132898824) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 134148203937872) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 7600896313666168111132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918146) (lf 945830694914506760) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2105585) (lf 81369229656084) (lf 2105585) (lf 2105585))) (node (node (lf 9731956871) (lf 98966985670700) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 927851479636181032) (lf 33538930286643) (lf 33538930286643)) (node (lf 12396576851988690042896) (lf 14764728412) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058410315284664) (lf 120959567364166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893319) (lf 123159665205334) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 7084369475098456277038) (lf 101717107974297) (lf 101717107974297)) (node (lf 138003407855819) (lf 134155384815696) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 107757508788284) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 864774695634173976) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 1008916280579260480) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852597349) (lf 909801898499457032) (lf 7852597349) (lf 7852597349)) (lf 3178821))) (node (node (node (lf 684626317392527492) (lf 123156242235408) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944579064422562) (lf 8043699236229295472668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634004080183119200394) (lf 945832893937762316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1675405039932162148) (lf 11140792358) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9731956877) (lf 918829992434565166) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 900815587817930796) (lf 134702591025301) (lf 134702591025301)) (node (lf 133605092909203) (lf 122607492366386) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056413) (lf 14764802140) (lf 2056413) (lf 2056413))) (node (node (lf 84626873552489231146975240) (lf 7379400270195359711248) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487963) (lf 7084387492795500675124) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853197) (lf 76974940848136) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 6979977276) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 7379517368183718068248) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 7896134315027861192776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 9395896332) (lf 66527500755017) (lf 66527500755017)) (lf 3539279))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 7379562404179991855128) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 1008926176720928840) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 134149814779916) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 900803498022609028) (lf 89620398571544) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1351112876580225036) (lf 1008919576698273820) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132727140427) (lf 76972794044428) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712114419) (lf 11408998442) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715081) (lf 900827139937992756) (lf 10805715081) (lf 10805715081)) (node (lf 134152768102548) (lf 900818886352863276) (lf 134152768102548) (lf 134152768102548)) (node (lf 14832787605) (lf 1099000916571226162) (lf 14832787605) (lf 14832787605)) (node (lf 140754267570396) (lf 909818389160493094) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 84628054252200188107194376) (lf 918813493921382416) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 7527172400960118521908) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305037) (lf 8117197971152999383048) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 134148204068924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 4362346513) (lf 9150666008041444212760) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852103) (lf 1008923978100293710) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974501) (lf 76971720015884) (lf 1974501) (lf 1974501))) (node (node (lf 24740152582149) (lf 810737553593761820) (lf 24740152582149) (lf 24740152582149)) (node (lf 12953444497) (lf 136347495268392) (lf 12953444497) (lf 12953444497)) (node (lf 13758931085) (lf 12819185706) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 107764488110136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 123158390063162) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 918839882200645676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1004418178778546244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056383) (lf 101160975827000) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 1008916277358034960) (lf 6107144219) (lf 6107144219)) (node (lf 11658630518499585720364) (lf 1008911881861595190) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1827023) (lf 120955406614536) (lf 1827023) (lf 1827023)) (node (lf 3440943) (lf 108858631127110) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 1080949679992438812) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 12818645087) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 97866467393556) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 102265520603176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617462112403) (lf 1080963973643681832) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523156041) (lf 14966931530) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528305946681) (lf 16375513148) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99516339626117) (lf 123158725681224) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 1080977167783411756) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691900403601495359512) (lf 122609103142986) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249018097) (lf 9002920936257845018680) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537050976269) (lf 819738698689347608) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559289) (lf 1008911882130030650) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 74772696760328) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 120953259130968) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 7379562406379015110684) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 666609717040283660) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 990873288056700948) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 109964249595948) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 123158993141800) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033618214931) (lf 16376127604) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 13556842570) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 131956429316208) (lf 12282159239) (lf 12282159239)) (node (lf 106115288703129) (lf 1008918478394589230) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956933029675162) (lf 115455701016658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440913) (lf 108857020432444) (lf 3440913) (lf 3440913))) (node (node (lf 720662262378037388) (lf 123155503218712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512599404548) (lf 1008919579114192960) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1098953083654569992) (lf 16443547845) (lf 16443547845)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 1237135) (lf 7527172385566955733016) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 9150666034429723279432) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958123) (lf 828739301277106188) (lf 1958123) (lf 1958123))) (node (node (lf 5033517067) (lf 819744752580083736) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 1080987066341130268) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 891794096455729172) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662517) (lf 11409162282) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 123158390014004) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 864791188308672556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482309) (lf 105015709204536) (lf 16443482309) (lf 16443482309)) (node (lf 974959) (lf 801734197529428010) (lf 974959) (lf 974959))) (node (node (lf 88520954912905) (lf 864770297587662864) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 7600977391653600460852) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304989) (lf 8117233999950018412552) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 891820485338775620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 900805692213231644) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964745) (lf 1080987069696573518) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957100675276) (lf 882782499758440460) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 42334217805837) (lf 878304192388087836) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886327440) (lf 819754091852234792) (lf 12886327440) (lf 12886327440)) (node (lf 44535523139655) (lf 12819300408) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 12348751928) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 918841539252813888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 918844280247222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 107759119622212) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958111) (lf 7305793459875714990136) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 1008919575892967440) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 8855337975369133785142) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 6567788562548890320904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162419) (lf 1098989367538090058) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 7084360458003596869660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514207752328) (lf 9127583752) (lf 110514207752328) (lf 110514207752328)) (node (lf 13577380161132323209296) (lf 9932832788) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1171471) (lf 15033720872) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 123157785034792) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 14094426194) (lf 44535523123217) (lf 44535523123217)) (node (lf 113643491687329514818043960) (lf 13154058308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6641530511650192507012) (lf 981896879892283468) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279119913) (lf 131956428636204) (lf 66524279119913) (lf 66524279119913)) (node (lf 67626072694859) (lf 122609103208522) (lf 67626072694859) (lf 67626072694859)) (node (lf 17248952513) (lf 1098979471933440056) (lf 17248952513) (lf 17248952513))) (node (node (lf 85835946946058649289785356) (lf 123155503185944) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 9150485882748046737466) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315)) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 89619861667856) (lf 84122371432583) (lf 84122371432583)) (node (lf 1333122668064743432) (lf 9150449837458353291292) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 120410282221707) (lf 860288693293219852) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880275) (lf 97867675353126) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 15033983020) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 123159664312360) (lf 64325524299797) (lf 64325524299797)) (node (lf 12470512453668770955282) (lf 91266445205542) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056379) (lf 16375513168) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 684626311150501904) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 1117015864568119342) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 51133398229021) (lf 12818645080) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178773) (lf 945866977925742652) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 8043564126041450856472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490495621) (lf 1117015865776078912) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 93467883945996) (lf 6912794663) (lf 6912794663)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 1826959) (lf 1008918476918194200) (lf 1826959) (lf 1826959)) (node (lf 8486430125394151096454) (lf 8043744298613848326220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 828739303156154380) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 900827138058944536) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 102258474057768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 122605479264276) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712114357) (lf 101167015591986) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013707411) (lf 900827140072210486) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 864793387331960876) (lf 135802102669491) (lf 135802102669491)) (node (lf 134155184259268) (lf 1098983324787834936) (lf 134155184259268) (lf 134155184259268)) (node (lf 2105595) (lf 93465468338218) (lf 2105595) (lf 2105595))) (node (node (lf 6789122479188201341064) (lf 1116971880478507024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026781) (lf 1008923976355463220) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832738461) (lf 97865662087176) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 107758045757508) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 12953329809) (lf 1116978477548240924) (lf 12953329809) (lf 12953329809)) (node (lf 44535120437257) (lf 1080987070233444438) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 8117477196528920117260) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787531) (lf 918841536836894748) (lf 112709673787531) (lf 112709673787531)) (node (lf 131954281660560) (lf 918833285130780712) (lf 131954281660560) (lf 131954281660560)) (node (lf 131405532717255) (lf 13154902084) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 13153894460) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 981891934036115520) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 1080973869248479276) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 122608834707526) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105473) (lf 8117450199120411656248) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 1080987065535823888) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 1008923976489680950) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 828737102253850632) (lf 942187) (lf 942187)) (node (lf 3424565) (lf 115455700910160) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 127005875298439) (lf 7084387479601361141788) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829174317131) (lf 891817738707189768) (lf 58829174317131) (lf 58829174317131)) (node (lf 13577380161132323209296) (lf 828743699323617300) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 136350381572136) (lf 5301739535) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 1080969471201902632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418129) (lf 778328) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303956283577) (lf 13288210502) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175955) (lf 123159128072270) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023577) (lf 7379508373079091216430) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439131) (lf 122609640030288) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 9003002001051137835064) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 810731499300421656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 1008926175781404730) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 891787498379329544) (lf 1597603) (lf 1597603)) (lf 3506497))) (node (node (node (lf 110510650499205) (lf 837759150552727568) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816082649227) (lf 9150485866255372320796) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314768011) (lf 909804096918732812) (lf 129207314768011) (lf 129207314768011)) (node (lf 16309182643) (lf 111061815083046) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728588) (lf 837765199141748782) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101716973740181) (lf 131956428636200) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309248211) (lf 1004413778987139114) (lf 16309248211) (lf 16309248211)) (node (lf 16846250171) (lf 14764703832) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 702640709391581200) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120764056) (lf 7379517383576880857140) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1567303803656044572) (lf 134155384815704) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3326229) (lf 115454224498748) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 7379508360984463310872) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1008918480139419720) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 107761535320076) (lf 16577781927) (lf 16577781927)) (lf 3260747)))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 2214830097) (lf 1008926173499703320) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 882782497342455820) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 1116999920173121560) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 113254932512808) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 81370840555540) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443547829) (lf 11946098738) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 1116999922186387510) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 123157785034796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269451923604) (lf 1004411581708681284) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2105535) (lf 97863514849330) (lf 2105535) (lf 2105535))) (node (node (lf 828750302635278472) (lf 1008906381753237520) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221977645) (lf 7084387493895012302902) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 108860778528776) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 107759119564868) (lf 3162411) (lf 3162411)))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 352291) (lf 900805692213264412) (lf 352291) (lf 352291)) (node (lf 57730333810761) (lf 9150666044325327929434) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194287) (lf 76972793921548) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479126669) (lf 1080953531236483100) (lf 112710479126669) (lf 112710479126669)) (node (lf 32439284424723) (lf 864791188308672552) (lf 32439284424723) (lf 32439284424723)) (node (lf 999912930287337614) (lf 13288333382) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2039929) (lf 14093533244) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 1116999922857476160) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023607) (lf 123158993141804) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882073) (lf 122608834773062) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105593) (lf 891813888269008952) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 1008892088638734360) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 7379562422871689527354) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 828737105206640648) (lf 1990885) (lf 1990885)) (node (lf 3473719) (lf 120953259130960) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035927981061849222) (lf 8043618171436002656284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1004418174752014344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 81369766526996) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 100066497314860) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 123158724673576) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716465226540187664) (lf 14967079004) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136905708437688) (lf 13288407110) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12282175639) (lf 1117010366271782998) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297269) (lf 1008906383766503470) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 115455096979538) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 945863679390810172) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 900803493190008856) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512800755778) (lf 9150485886046581620800) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 74772696924168) (lf 7047258181) (lf 7047258181)) (lf 3195205))) (node (node (node (lf 7379382255801213173892) (lf 123158389719056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 1008918477186629660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058123378647646346) (lf 1004418175020449804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1675405039932162100) (lf 120957419880486) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 9731956873) (lf 123156980588590) (lf 9731956873) (lf 9731956873)) (node (lf 101167217918100) (lf 123156979630124) (lf 101167217918100) (lf 101167217918100)) (node (lf 133605361344659) (lf 1004410480989077554) (lf 133605361344659) (lf 133605361344659)) (node (lf 2105589) (lf 16375513192) (lf 2105589) (lf 2105589))) (node (node (lf 84628054144109948558278664) (lf 7895909104260166680592) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 1008908583192444980) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810651) (lf 6124949611188743929864) (lf 1810651) (lf 1810651)) (node (lf 3490073) (lf 134148203872316) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 1008906382290108440) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 8043708267617806041160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 115458116829196) (lf 66528037642313) (lf 66528037642313)) (lf 3211601))))) (node (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 1008911879848329240) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 9150566955237920948296) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751456828358694338600) (lf 6789149493632830849036) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 107212584615960) (lf 1138699) (lf 1138699)) (node (lf 1351112876580225036) (lf 9150512887853136592924) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535388921869) (lf 12819005460) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712114419) (lf 107763548586026) (lf 16712114419) (lf 16712114419))) (node (node (lf 720655664502898824) (lf 963869287243235380) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 918833285130780716) (lf 1499191) (lf 1499191)) (node (lf 16443400389) (lf 105015708975160) (lf 16443400389) (lf 16443400389)) (node (lf 1056887) (lf 882796793409601574) (lf 1056887) (lf 1056887))) (node (node (lf 84122774184073) (lf 123154966315024) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260044443) (lf 7896107282434980642868) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843421) (lf 630578721601978376) (lf 1843421) (lf 1843421)) (node (lf 3359007) (lf 7453376426261984362564) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 10805813401) (lf 85764860084252) (lf 10805813401) (lf 10805813401)) (node (lf 57729796874311) (lf 9150548944137946316878) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175112397) (lf 7453367388276404027404) (lf 16175112397) (lf 16175112397))) (node (node (lf 24740957921293) (lf 819744752848519196) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174817455) (lf 810743593928343592) (lf 16174817455) (lf 16174817455)) (node (lf 14832738445) (lf 14966669354) (lf 14832738445) (lf 14832738445)) (node (lf 7986667575) (lf 108863999754296) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 1116994973108994106) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 927847081589604396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 107758515585092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023663) (lf 990893079265771576) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 9150485859658302554128) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 9150449851752004452406) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 9127657480) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457327) (lf 108858631192646) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 1116978477548273692) (lf 1368103) (lf 1368103)) (node (lf 13490503876) (lf 630578720997998600) (lf 13490503876) (lf 13490503876)) (node (lf 16040714415) (lf 101165002326036) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095555379338) (lf 107214866432040) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133602945179827) (lf 1116992771199516712) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434573) (lf 1564752) (lf 62127843434573) (lf 62127843434573)) (node (lf 66527500640313) (lf 108864805060676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 1080973874818842696) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542169) (lf 123159664312364) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549304248486395928) (lf 945866978798223434) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17249018081) (lf 101160975990840) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 864774695634141208) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 9150449853951027707962) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892547) (lf 990866690986704904) (lf 1892547) (lf 1892547)) (lf 3473723))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 7527136358968959959068) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509478091) (lf 12818939916) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 81370840498196) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 117658683621420) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 1080976068271767592) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668972421186) (lf 16375513183) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056435) (lf 720976) (lf 2056435) (lf 2056435))) (node (node (lf 14429642887) (lf 136354475565176) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184565) (lf 1008919577906233390) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029609626) (lf 1099000918718709842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457297) (lf 108857557303356) (lf 3457297) (lf 3457297))) (node (node (lf 8117288054694580748428) (lf 1080947480969183256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758963909) (lf 1008923977160769600) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 666609716033650700) (lf 1892455) (lf 1892455)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1564823) (lf 1008916277894905880) (lf 1564823) (lf 1564823)) (node (lf 127007486173319) (lf 7896134317226884448332) (lf 127007486173319) (lf 127007486173319)) (node (lf 2056427) (lf 7231952416195958210572) (lf 2056427) (lf 2056427))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 1117015863360159772) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132727140421) (lf 1004411578487455764) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443662517) (lf 11409227818) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570453523) (lf 837769597188259894) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 123157516566572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832672917) (lf 101161445818424) (lf 14832672917) (lf 14832672917)) (node (lf 974943) (lf 828755793951522858) (lf 974943) (lf 974943))) (node (node (lf 101715631349909) (lf 900799095143497744) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998013082) (lf 1008918478797242420) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810637) (lf 666607518621007880) (lf 1810637) (lf 1810637)) (node (lf 3211559) (lf 909834882774548548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 10805780625) (lf 918820090991149084) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 1117015866715603022) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 891789697402585100) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 864780749122306076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16107700398) (lf 837768490630152232) (lf 16107700398) (lf 16107700398)) (node (lf 61028197523471) (lf 14966784056) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712130743) (lf 120958627840056) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657363) (lf 927847087293972544) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 927851479636181036) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 1099000917779185732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1958079) (lf 7453367412465659838520) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 1008923973939544080) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 9150485880549023481910) (lf 1581247) (lf 1581247)) (node (lf 140752589668512) (lf 7231871349203642138632) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309875) (lf 990902974870650954) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 7379508363183486566428) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490503816) (lf 14966390792) (lf 13490503816) (lf 13490503816)) (node (lf 1657395039200723048) (lf 9932963860) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 15032934440) (lf 1140973579) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 900825483422728232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 14093639762) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445145505848) (lf 120959433146436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 123158993854540) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 136354475212844) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 990902975072010314) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248821441) (lf 990893079266000952) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 1080947480969150488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1008918479199895610) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 882780299124572168) (lf 1925283) (lf 1925283)) (lf 3408193))) (node (node (node (lf 110510650499207) (lf 89619861700624) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 122604942229516) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 101166210285606) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 136350381572140) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 1117010363385823272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 1099000915765919782) (lf 14698602707) (lf 14698602707)) (node (lf 16846315739) (lf 14093582418) (lf 16846315739) (lf 16846315739))) (node (node (lf 13745439023113) (lf 7526956208386795044880) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780468) (lf 9150666020136072118318) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 191321265094732) (lf 6980100184) (lf 191321265094732) (lf 191321265094732)) (node (lf 3195157) (lf 111056580591676) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 8855220865286147522584) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369609413) (lf 9150666030031676768320) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 97865930522636) (lf 16040911047) (lf 16040911047)) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 8191210140627507527822) (lf 1008919576429838360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 1008923977966075980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 8117396131735627300876) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 123156242300952) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 105557411594280) (lf 11745452199) (lf 11745452199)) (node (lf 13758980293) (lf 81370236518420) (lf 13758980293) (lf 13758980293)) (node (lf 16712114405) (lf 11945869362) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 123157517459510) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 900822184887795756) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960373522580) (lf 122609103093820) (lf 120960373522580) (lf 120960373522580)) (node (lf 2105591) (lf 909824986230259762) (lf 2105591) (lf 2105591))) (node (node (lf 720660063086346376) (lf 1008901983706660880) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064504365) (lf 1008926175378751540) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 101164197019656) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 990899676335702084) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 15100813457) (lf 810733698323677212) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745221) (lf 1117015867252473942) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194347) (lf 909804097522712588) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 927848736091652124) (lf 112710479093899) (lf 112710479093899)) (node (lf 16107700368) (lf 927840484519739432) (lf 16107700368) (lf 16107700368)) (node (lf 113813078204559) (lf 13154115652) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 13288128572) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 123158188548160) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 1117002666804314156) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 945864779774967878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034801) (lf 882806689014251576) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 1117015862554853392) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 1080987068085960758) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 7231952413996934955016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 120952453791824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 819750800901554310) (lf 7379535384781250838556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 891787499385962504) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200673872) (lf 828743700665794580) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 5301985295) (lf 136352529055784) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 1116998268757737512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843385361) (lf 1826904) (lf 62127843385361) (lf 62127843385361)) (node (lf 140754200477940) (lf 115462009143366) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5838921751) (lf 123159128334414) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 7527082325669036064814) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003542139083) (lf 14965997648) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 891820483057057852) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 819738698689380376) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 1080987068354396218) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 891787498916200456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 878307490117713936) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361715851) (lf 7600977378459460927516) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478226456770) (lf 1004413776973873164) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224480056519836713138) (lf 11140726822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512728584) (lf 878304193596047406) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702591025331) (lf 136354475212840) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698569875) (lf 122606955659306) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 852056) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 6641530507245635469328) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 7527091336166825705524) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 134153237332072) (lf 15101305051) (lf 15101305051)) (node (lf 3375385) (lf 5906235452) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 1008905282778464280) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 8855355999663247949896) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959)) (lf 3359055)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 4362346525) (lf 9150566928849641881624) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964805) (lf 1080987069562355788) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974507) (lf 891789696731414540) (lf 1974507) (lf 1974507))) (node (node (lf 13624500363) (lf 89620666974236) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 119852807585832) (lf 16040452263) (lf 16040452263)) (node (lf 13758980237) (lf 1099000914557960212) (lf 13758980237) (lf 13758980237)) (node (lf 2007221) (lf 11946229810) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 864793393975787578) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 1080966172666970156) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155184144532) (lf 909834883244310596) (lf 134155184144532) (lf 134155184144532)) (node (lf 2056439) (lf 882806686598266936) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635262088) (lf 1008908580776525840) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738221977629) (lf 1008908583326662710) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 111059801817096) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 7748542346939895201862) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 918820090991181852) (lf 417827) (lf 417827)) (node (lf 48933703852041) (lf 1117024664016584816) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943823) (lf 1098955282677628940) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 1116982328255512604) (lf 112710479093893) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 900819985864507432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998050958) (lf 14966898758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926621122649) (lf 720956) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537345173) (lf 927851487487967304) (lf 10537345173) (lf 10537345173)) (node (lf 31339772715033) (lf 1080976068271767596) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426767385) (lf 990900776048754758) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105585) (lf 909828285167910968) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025421) (lf 9150287705672744402968) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 7527136375461634375738) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 882780298319200264) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 1098999263142838352) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 1008908581581832220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 74773166751752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 7453376399873705295892) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 102265520603180) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 1080973869248479272) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226405969936) (lf 1564776) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140754200477880) (lf 13556645962) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429659287) (lf 123159933378650) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719513) (lf 7527172397661583638574) (lf 106115288719513) (lf 106115288719513)) (node (lf 138003407790235) (lf 122609640079442) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326217) (lf 990899676335603772) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 918817891967926296) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953832472922519257092) (lf 1008918479602548800) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852564549) (lf 990866690986868744) (lf 7852564549) (lf 7852564549)) (lf 3227973))) (node (node (node (lf 900799099506311300) (lf 1080971122617221136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 8855355975473992138780) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 76972190007308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724918087124272316468) (lf 11140923430) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88520417976457) (lf 123158389964846) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768102578) (lf 1080959575597105196) (lf 134152768102578) (lf 134152768102578)) (node (lf 8929206034056095482002) (lf 891810589130145842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248985309) (lf 6789167522324991524902) (lf 17248985309) (lf 17248985309))) (node (node (lf 84628054252200188107210772) (lf 9150287701274697891856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 7379562419573154644020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 6789032397843495747592) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 120952453791804) (lf 3522841) (lf 3522841))) (node (node (lf 1319055) (lf 8855256894083166552088) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 1008919579651063880) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 9395961868) (lf 66528037642281) (lf 66528037642281)) (lf 3244369))))) (node (node (node (node (node (lf 1138821) (lf 3293523) (lf 1138821) (lf 1138821)) (node (lf 1564827) (lf 8855301930079440338968) (lf 1564827) (lf 1564827)) (node (lf 127007083520135) (lf 1080987069293920328) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 747674510937079820) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 810737553325326360) (lf 2885787659) (lf 2885787659)) (node (lf 164930771066892) (lf 1008923974744850460) (lf 164930771066892) (lf 164930771066892)) (node (lf 51132458688581) (lf 9932890132) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905641320629) (lf 108863060230186) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 981883685752750132) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 123157382332460) (lf 31339772796967) (lf 31339772796967)) (node (lf 14161584277) (lf 882810542673657912) (lf 14161584277) (lf 14161584277)) (node (lf 1056879) (lf 91266445082662) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462613) (lf 810727101253910544) (lf 101715094462613) (lf 101715094462613)) (node (lf 855786745484361882) (lf 1008916279773954100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304989) (lf 81372987424776) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 891820483728162884) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 810733698323644444) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 1008926177123582030) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974477) (lf 882782498684698636) (lf 1974477) (lf 1974477))) (node (node (lf 42333143965709) (lf 878301993364799516) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 900815587817930792) (lf 16174669969) (lf 16174669969)) (node (lf 990904631520952460) (lf 12819251250) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130803) (lf 111063023042616) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182728842672787832836) (lf 900827140743299136) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 123158187737132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 122608700555332) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023647) (lf 101162049568824) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 1008918476381323280) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 7527172402059630149686) (lf 516155) (lf 516155)) (node (lf 123709958095008) (lf 134149546344456) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506479) (lf 111056580640842) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 30239724216359) (lf 7527055294175667142684) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514207752328) (lf 1004384089891045384) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855513644349823500462) (lf 9932603412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095354028164) (lf 107215269134376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 102816485367955) (lf 900822184887795752) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523155985) (lf 778320) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643749955258445950943288) (lf 111063828348996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147990677) (lf 1117002671837872200) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023605) (lf 1117010363385823276) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 1004418179181199434) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 990893079265935416) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 900803493189976088) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 7527172404258653405242) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 74773770502152) (lf 1892515) (lf 1892515)) (lf 3178813))) (node (node (node (lf 79791760605864921497911300) (lf 734172510832263184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333122668064743462) (lf 7600923335263932383260) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 113813212455051) (lf 9396019212) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662547) (lf 1098959680724336660) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 119857706909740) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 1117004865827602472) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470404365078690807826) (lf 16376389748) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056427) (lf 14764703824) (lf 2056427) (lf 2056427))) (node (node (lf 14429905047) (lf 136354475212867) (lf 14429905047) (lf 14429905047)) (node (lf 136901614280857) (lf 8043744282121173909550) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956382669815962) (lf 120952655151192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490065) (lf 108858631045180) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084564) (lf 1116976278525018136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713432342661) (lf 9150566950839874437184) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 666609716570521612) (lf 7047274567) (lf 7047274567)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 1826967) (lf 8855337958876459368472) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 8043708269816829296716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925323) (lf 7453313345080875483148) (lf 1925323) (lf 1925323))) (node (node (lf 10403029131) (lf 837759151089598488) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 9150666010240467468316) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 909808494965243924) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114405) (lf 120957688315946) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 878304194132918326) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1080963973643681836) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482261) (lf 105015709335608) (lf 16443482261) (lf 16443482261)) (node (lf 909407) (lf 828755795830571050) (lf 909407) (lf 909407))) (node (node (lf 101715094446217) (lf 918813493921415184) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026805) (lf 8855355988668131672116) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832738461) (lf 91268592222216) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 8117477227315245695044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3260777) (lf 9463472261) (lf 9463472261)) (node (lf 12953329817) (lf 123155771621404) (lf 12953329817) (lf 12953329817)) (node (lf 48933703852101) (lf 1008926177660452950) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584211023) (lf 909804095912099852) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136196747268) (lf 878307490923020316) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16107552912) (lf 864790088797028392) (lf 16107552912) (lf 16107552912)) (node (lf 100949364644900102929465358) (lf 1564732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 12348883000) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190675) (lf 927848738507571264) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 963880277192015916) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 909835982755938374) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1827007) (lf 882806687403638840) (lf 1827007) (lf 1827007))) (node (node (lf 12550627475) (lf 1008926172962832400) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 1008918478931460150) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 747672310840082440) (lf 942181) (lf 942181)) (node (lf 3326259) (lf 111057654448202) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 7527082315773431414812) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490487432) (lf 747672311309844488) (lf 13490487432) (lf 13490487432)) (node (lf 1657386792662138960) (lf 134150351650836) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1140973575) (lf 15033983016) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 918839882200645672) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843418185) (lf 14966997074) (lf 62127843418185) (lf 62127843418185)) (node (lf 113643749955257345633878072) (lf 13154189380) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691192343) (lf 123158994116684) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 1117024657037197356) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 111057654505546) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 101162049798200) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 1116976278524985368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 8855355991966666555450) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 882780299661443080) (lf 1990851) (lf 1990851)) (lf 3440961))) (node (node (node (lf 110511187370119) (lf 810737552788455440) (lf 110511187370119) (lf 110511187370119)) (node (lf 32438747504683) (lf 1008916278163341340) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439435) (lf 891789698409218060) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 11140562982) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 136352529055788) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716797751741530132) (lf 123159932780584) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16309215443) (lf 860288695306485802) (lf 16309215443) (lf 16309215443)) (node (lf 16846315707) (lf 14093713490) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143619751945) (lf 1008889889078575120) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116994424628740248) (lf 6863008549512073887796) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1567303803656044572) (lf 14966128728) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3277077) (lf 990902974870536252) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 6715425574329711493144) (lf 270363) (lf 270363)) (node (lf 13758931077) (lf 7896125307828606435400) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015)) (lf 3195211)))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 8043744270026546003992) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9150548943038434689100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 828739304229896204) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 123158389784600) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 109955994976296) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 122605479329812) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114357) (lf 111062620389426) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013723795) (lf 123158390030390) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 918836583665713196) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155184259220) (lf 122609640030268) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105583) (lf 97861904072754) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278484) (lf 7527082309176361648144) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504349) (lf 1080987067951743028) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 9127297032) (lf 778331) (lf 778331)) (node (lf 3506473) (lf 107759119499332) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 15101075617) (lf 837755296490553372) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 1080987070501879898) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194343) (lf 76971720179724) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 123156242333724) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 123157382332456) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 14966882372) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577650871) (lf 13556596796) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 123158390112320) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558569) (lf 927853678659469356) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882121) (lf 1004418178912763974) (lf 66526426882121) (lf 66526426882121)) (node (lf 8658034753) (lf 891813886658396216) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 6641530511643681980440) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 1117015865104990262) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 828737103596027912) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 6980042832) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 7527109337371195686940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979639883) (lf 1004413776705437704) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 828743702276407316) (lf 1974511) (lf 1974511))) (node (node (lf 9731956875) (lf 95668450738220) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 918844280247222312) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540220488) (lf 14765514844) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1153058410315284664) (lf 13288276038) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893331) (lf 123159664943190) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719541) (lf 1008905284254859310) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733373595) (lf 122610311200848) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 909834881834975292) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 837753097467297816) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 1117015865373425722) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 891787499989942280) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 918823943845543952) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199679471754) (lf 7896125283639350624284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 122604942393356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007157) (lf 115459861659686) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512712200) (lf 864786796906020910) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134702322573461) (lf 1117024657037197352) (lf 134702322573461) (lf 134702322573461)) (node (lf 133605361377491) (lf 93464864423978) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056437) (lf 16375513176) (lf 2056437) (lf 2056437))) (node (node (lf 48932092846089) (lf 6862891436130552741904) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064487979) (lf 1008906384169156660) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 120952453726268) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614215221262) (lf 7084369463003828371480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768226848834) (lf 9150503904843137646664) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720617126) (lf 111060070252556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490127)))) (node (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 1080987066072694808) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 1117015866581385292) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175161549) (lf 76971183144972) (lf 16175161549) (lf 16175161549))) (node (node (lf 7453250302387237781643) (lf 89620667007004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 15032746024) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738501) (lf 12819152934) (lf 14832738501) (lf 14832738501)) (node (lf 2023543) (lf 134152364916786) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 927848738104918074) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 1116994970222805036) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1004413780731969604) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 909828284765143096) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1008911879311458320) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 9150422830154240180278) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 9127460872) (lf 1827035) (lf 1827035)) (node (lf 3457325) (lf 9002920943954426413126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 927827290380140572) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1564767) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 990868890010189836) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 10939105320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 927841584031383592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998018190) (lf 13557555274) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077785) (lf 14764703804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268876933) (lf 963880284506996808) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136297) (lf 1117004865827602476) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248486510664) (lf 108858631249990) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2105569) (lf 909828285704781880) (lf 2105569) (lf 2105569))) (node (node (lf 51131384569883) (lf 83565836828696) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806492703664705568800) (lf 7600923351756606799930) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 891787497708158984) (lf 1876131) (lf 1876131)) (node (lf 3522871) (lf 134148204068944) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 8855274910680699322396) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 122604674023432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 990873288056635412) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 105564055535660) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 1117002666804314152) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 852063) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 13556711498) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12282159251) (lf 123159933640794) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1008916279371300910) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 990907373118521426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 107759119401020) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682637) (lf 927825091356885016) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 8855355995265201438784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007269) (lf 74773770665992) (lf 2007269) (lf 2007269)) (lf 3260741))) (node (node (node (lf 900803497552822404) (lf 734172511369134104) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633913991695749628042) (lf 9150503880653881835548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 122604942458892) (lf 1679437) (lf 1679437)) (node (lf 1675403390463279156) (lf 134151559610406) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 9731940489) (lf 819754099167117364) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296319124) (lf 837768490630152236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832787653) (lf 97862910869554) (lf 14832787653) (lf 14832787653)) (node (lf 2105565) (lf 828753594928267302) (lf 2105565) (lf 2105565))) (node (node (lf 84628054252196339615170568) (lf 79167790317584) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 7527136372163099492404) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 630578718649188360) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 6980042812) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 9150404799263056248856) (lf 1564833) (lf 1564833)) (node (lf 127007486189767) (lf 1008923977697640520) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 120955675049996) (lf 62129453998121) (lf 62129453998121)) (lf 3162451))))))
set_option maxRecDepth 524288 in
private def p34790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcaa1c4c3af07110e1e1d7838684b708fc12d4257847e095a12ec23f04b909f6120827c859b090c16642d184860b4227ec3d509f9095611f8254882b0f4420a45358b4214d2299c5a10a6514c62d0853086470ec4191432787620c9a16ac24305a90b3e12182ce85a7090c169427f848209fa20bc3d1082d104e1e88412881f0f44207441187a2104223cc3d308f111ee1e9847a8a5b1684296452f8b4214ba1e2c3ad0789159e2cf85668ac7167c2b145618b3e15822b2c59f0ac93f561e98fd48b4f16742d345a58b3a16922d5c59d0b5542961e890aea1330d848525079848241e22e9c5d32131405e2d0901683db090c0f6501d87624072865c0312122052a3bcc84f0ef1432609e819484b317d412c45538aa60852863c10b17491e4e4278792a18b01746ca50c382ba2f140ca47b9909e1ee2860c04d042942fe33e90bd87c21f8442350bb82122e9285cc297012a09ea85bc771108d42d630e86230ba942ce0da900ca163012402a844aa15f01542fa8416a15b090c37586e505a942ae07180df00410f861e383e0a153171400a903ca14b0ec4356815b064d42168529085138e0ce455e5085869e4212853c6e90b021c0a852ca0317420cf456650a382ba42726e2c1b501ae08520c9c22d0325362e37583888c6b18dc31a85d49b130ec40ad8322909b213c4264d839b0636244e2833b138536261a983411575360e1aa833f06a227da6bfcd7f11020d4c4634d7f86aa0d444484d779afe360c0e381c91aed360e6c581c31b0535fe6c48d7f038a3712850c049213f00c403c50978f561f625d2c3c7005a04a483283e0963f2e9484b4a45963e29ac5308391148942762d086b3080614ca5e2c5a11fbe4234359853291ab235449d834f11352c7e5e28b2907262c7a84dca2115ea01744da50998b8a005412d438b875e0e2a2d4c2310b512e965d2834f06722b125d2cad5067a2e9284bc9ff139e0cdc5045095801a005403c5093a1164232848c01100f1423e16a802104e606cc1c6508d8092096a845c5f30bde1cc215ec23d05792f161cc839f17894226375838a97a32f8453f839317a140c639e9030a10f1d041e2508593f20cdc5014fd38e521c9c7e95083845a066a840c32902b6058c03f4ff3875a08bc1e247a19fe61e8283fc2270b2641ea1c6c3af071941f61d786eb071941ee0d581e8a0f3186c04e827ca0ef08e401f824aa0eb176c30250738c8618fc2ea45438a42150a2d6c7490b593e6e4d08a6d014a2caa7c4d0731f3610b47c45073887210847d250718a7a2ffa837c53b0a7230227c7c491091e12147c7506d8e3a1c4c36e506b82ba14c2834c1f904060652138c23b011609c23f0c8250fc1419e0fc820303351dc64128770a0cb1f8c3b9c7c90ee53f7e2fa8fdea0c70eb43a68237078941863a685aaa0bf1eac3b5505d81921cec398505b87a2168c2d08416a0af1d3482b50598542025c07384788f57215c3d550578b3a08dc2d65055845a067606e8104833306640fd819ca0a7047c27e430b87520c2a828c7590fb5413e01483dea09b0f4402780e7082d096611f8055053a0962165c0211fce0b2c193504b812611da824c1ad035211da823c5a11fd200840d38214a08b1f2c821c85f0f4141060ff821102091dfe42d877ea07f08bc0ae819aa06b1a8c81a40c98dce1b942ea40c5818a001c064503d847e096281dc09308f13f7e11f8fde897b168c07384bca073024c23d50378dda13cc2b150358752091c318829303ea0c32819c15b045e0d740cd46f3875e1bcc818c6350e6140be2ce85870b5140b62cf83af0dea1cc2815c03907e140a6348870283db19cc08f82d083d707ac0fc81eca04f17ac02183fa8eb321643ac502589563d1236fc6eb0e611b6e36f87150db5408e405885f0ee940863a787d887b70f1c1ed501f805e03fc06143e3878e0f8a3aac755108a19fa80ec6b702ce0c9a3f6c7ed10ae1f620c5c18b030a085280dc5dd005a0f8a80cc10b0255405e35b81670a611dbe419876ea02b00dc1f8501382a21a840c086cd0ef6209c42950118752053c351830d201f1b343da885f1095403637485628107024405f408181060014040500b8b3a16b2802c3d320094026803818d0295401e7fe8215030e052a802c61b013a11e2801c6f307114006048829504f53ffe0a580171ffa040405f4ffd8222043c10a482b8a561ae23c5c82b0f1512f632284bc9ff7168c32284c09ff3014c0104fd984860bdc7ec4ff782b60d640c94ff58b4612f242ec7110ca621747f9c85f10691f9642b87ec8e9f1d3c3f2482b90ae20aa3cdc8570f353fc63f387ee9fdf057410a48058eaa2012416c5e707f11d4e3a9882c8fcf1d4c3f34fed8fe22124401478d90b21e327f5c8570f151d9641d87649fd305840b280209fcf058c0af80209fcb05640ab80209fc71ba40d685629fc3034407a4fdf80aa096a1dec3a507793f76179811305a13f6e7ed8347065e0d0c5624fdb9fb62e941988ad49fb70cd41a58aba9fb3044c33482d09faf07ec10181e89fab06a40d6847a9fa7075c0ee82149f9f07f410281e89f9b107c21c84351ba93f2e7e58fcf1f993f467548eb905b23a627e7cfcf1d853f2e7e582e705b23a7a7e7c2dd1d293f367508fcb9d620b847494fc9899230427e3c4d1098626aa7e2c4cf098a2ff21eec3c707b9) (ReplayFast.packedGroup 6 0x28845068537143141c68379071186946e65a68b310a7a278a6f3c1c70392379a329c5fd0ca546de0b38534a36b069c0f14119823a046410a51b389da14b28d8c14703c546be08d8bc4a35b06ac0f151ab936a131c61651a9875e06ac10a514981ca18e48a451a783560e328afc27b0c7a457a8d2c64501ce12fa8c2c1552309468e16b918d1f9546862888702a33f02448cec61104f546668cc89b4a33706ac8445199987a134c60f5197840a42e41c65195826204fc0105193805e02fa8c8c4ed0a61463e0d3813503c9463608982cca317059c299518982ba14ca8c1d183230f13b438e8562a23b0f541e98560a1d306ac0f34fe18b1e080c0ac815721d244747f051858d4a0c2a8c1c4ed0ac214c42358fe8a30311ac0da8564a2ff00440a5517d88c645e28b9d17303011dfe3bf81caa063086c0529030a2f706c410a51798e261c5c8bbc56522eb08147fa51738ef21e128b8c035017d45be1028564a2db1d4c3ed516b83d63f3c0f48105006201b489e5115a22a0efa8b4c031206a00828b3c3fd097145960c7803122c740d403c51618ef21f3c1df515f8c363fd28adc5f108292e668ad8b9922bb1cfc2d2515b8b0a2e628acc7490b49455e7ef844ca2ab08dc3a690e4a2a7141c227515182b6065a8a7c235225145360658750a29708d42d35149880212fa8a3c6270569451631380c4839f0ef40e791438f061f4a8a0c22700e200840d3812d03c544fe33686b8a08f02dc823513d834e06a4010513b835a07a289cc1ab20f944de112813d20d2078a89ac1a7026a079a853d0a70a12079a257c7f5095d44ce3578730a26318cc257512f8cda1cc2148c633052144b6114907aa257158c38e8530a2531cfc8055127a01a07b484451258e3e0e32891c61104f13fbe2d08feea217088c054910aa24304e40968020a23f13d4010511d817a05140f2511b8e7e439a88cc2052019153637184510a99445e1dd9115a19a0602889cfe70651444637a8566a21f1a940aa8524a21b056c193510b877a436c0795109907e1942883c1a50dc60df2882c3e5088d440e0fe820b032944060ad8328a1ff012481e50fd8e92433a87dc151030143e60d68564a1ef18bc25750f580c203d2879c5f5082908ae11585a6a1e3081408250ef8456161c2d350ed813a129a875c5890b4943a6112813d03c9439e11a90e58b0616aa871c1b70dea159232ac7250a65193e32a87070c9d438610e90df8e720ef286ec26f0521436e3b387d2a1b316842768fe2850f0ef4143879f0fa1435e25e82aea1ab0f9422750d38126031a41fc7d5107d434611a85aa8eff1dfc3bb50cf846a402a866c77b0fa5432681a807c8ca718bc32950c38fea1d8285fc6330525424e135864d0f3220fa814c0f52052194a847c8050fbd42062448ec8a0c3129406250598462402a827c095013a3fd281ac045008e0852818c0f30ca240a63b4883ea02718e425f5011801e01e2800c5dd217d3ffe11290c89fc302d40104dc587fa14ca6c1c0d301e935fe08f867305a52f16121908e963f00d47ff42cb87620b2a46ac23f218521961d8908090c708fc849486187a6416242fc33f2069216e29d901290b308fc5e2485786824042427c59f1b8921263739030908b35fc46a483b9b062c7a41cc59d20c120b61e3904e87930f2441648278d521b52412c73b205120761209000877f0e941df429187560a42230c3cb08c11f5e1118fe087ef0f241fb43fb87920fea186c3a90619092611c8248849708e4125429387560a4a146c3ab051911761e5845c86130ea4184428f87560a3a15fc23d057d0eee1d283ba87730e941dc43b7874a0eda1efc3c707bd13a61e684e887f30f241fc44e5879a1392273c3cd09cd15362cb854c895f166c25747d58fae1f523dfc7d70f7d1ea63eb87a88f331f5c3cc477d8fae1df23b4c7d70ed107de41381f68f07209c3c147f7904e1fda3e4c82710391d9e41387668ef7209c3bd475f8f921d7a3aec7c90eb91ebe3e487ae9033209440c4807904a201a419c83b10711e9641d87a48f3f20ec3cf479590761e523d9c84f0f652036427880c9037216c40d47b190b61ec23cec85b0f391d4642f87509017217c40547f590be1fd23e0c85f0f811ed642f87b4905320cc42248239066208a40bc833102d208642488208ffb21243fe47f190921fc2409c85910251fee42c87fa8b6b215c2da47ff90ae1ffa388c8650e211e2643087108f0f218c38845b5905216d20fbc78903ed1e163c381f68ea31e140fb40038ea2000a1bec3a706f9148e2cc85228a4b166429244b18b3612c27e4c4cf1f91116e1e5845a88bf0f2c22f445987961162275c3cd09d542e612090b8a167167c8594d8b875e362a806c59f201916b62ce85aca10f0eb484345a98b3a16a2846c23f211941ae2d0906aa1130ebc844507f817641fa857c3631fe509c63048270a0930f4c824504b87a6412a829c67320a540e61e99038a0370f1c80d502f845640ba81dc3d32075409e1e49026a0570f3c8155015879e405281bc59f206d400e1d790029fc716047f142a187660a82260c5a3098109de120827684f7090413d4279848209e21f8c3cf07e1157e2cf855e88fb0f4c23e447787a611da23ac3d308e93f761218fdc8977168c25d44b98b4612e225fc5a3097d0c961d8832486530ec4194432b8762)) (q (ReplayFast.packedGroup 6 0xbe4391871b0a061c0a4f4c3770cbe0afc3d588410cfd201e091869d06011eb624d92128ee71cdc1df43078a8e1c0412e8cd70a9232fa15ecca7004a0c1c6328723040e1dcc2d785dd19c648046519239173e27a45cd8c850a12332c287810d1fda335c2b182bd24321eb465f88070a9213aa5cdc109005a04a482f82bc93d348046518025060e0ebc1d883ad02d60d4c4f48b9b04de2c2a5cfd20119462e7c1bb8cae973f0ebc1d88b6f0d2e2e7a3b9cca70ee6321491c8025060e406c6718c9f20a2332a64fc65f004a0c1c0868c9ea037009418385091996043480d8cc4a0a3338c196871b03fe0ec439485030b56334436c86c3176d327e64f82bca03714242878ccb19ae3344330848d085e0af484b83da993f1eac420867d0d8633423b9cca702120b6c9198ba5198a10bc6684001875e0ec49238cb318ca48dc0008ce305ee19a464f82d51956002400b8773198a02fc01280eb01fe3124219803f04be41423b9c1ff040e1c040f3400198ca00043aed20119450006659924718ca48dc00083af07620b54083920d199619747f6920d199619749238c65246e0b5c659800123ea32141d783b105aa00240838017005a406c12e854709d620243b9875ca03732fc92487df203612046625249805a1dbc3aec12b0376031a000d20d1996197416b83c70b921d7465180011fda19fc42087ff09d6151c81c8cbf0c12492a7f6c47f094a127466b8cbf011618242a484eb1fda117a000d20d1996197416b80012492321492787558eaa1f7a927c5c91996197416b83c707c611fc33f8841006a1d746518723040e492c3048cbf012648642b181e1018d492e01282390b6a17a466e5237a41a0ebc1d882cd231a0b3c00480170cd2338c6658cb3190a00b432d8caf05d61c8c38d87030cfe129442380c70ee206ec80c523382ea3342918c009002e030a7f8c00f0185344e84784e89973002400b80c6993f0ebc1d8866905ea0b3a629c1bb017d1d761d783b3246109fe32e867e84bb127490c40698a92117a020c04109560fe2012cc9f23e609740348c49004a319212ed23700d2097492584a3196501a6034825d08fe327c68783af07620ecc12a825723e600f400785c104fe337465c8c49194632cc21684a318ca021c24a8cc5197e12ac30483c90ea73fc422e406999ba0ecc64f83b104ae09542f2803d0bb6097423f8d0f23e6314c1ef87db0ea60eb4624806919561d7432486030d760db416b92328ebb0ecc1d682ac80d31f6c3a987e30eba0ec41d682651a2601a483a8353157549360858128a49700a462452498212042c653920d1995414601483e120a2019a689c26500521f8c3ed875d0ea601a41a0907498a7107c21c8c5284bb344c12e924799ba176c65952458f721e12921c3b3075a0aaa12ecc9f1a260972920c6490c5548fe2db923d8b8218aa91bd1f3193d47d61d783b107f7044c16a425d87f609746598cdd23ea48da91dc60f207548de6878cb9083e48ce919923b194e05ac0a09236a4770ec41d691fb90760dc465551f59a1e32e466e841f0d7647cc62492330052329c34b83e119c61f7c32f91fa87f709748fa923b196608340ff91f307f6065291dc25d196647d46878cb919ba107c8f983fb18923214668844b02e627ca8fbd1f7155547d666e8ce323ea2e6435f8cd0a46f42ec642425d99660b5c12e8ca7247232ac91a82d704ba329c1fd8c8505be32ba1fdccd11a1e32e48f98c49008200a466e841f0bce48dc3ec85090e9e332c29083faa4730b6465752379a1e0f8421b8f88a46b0ec41d691f8a4670ebc1d883b304aa004416a85c304ad09761d783b107660b3c16685c300220972918c09104fd48be04380aca45b0ebc1d9861b013a09fa689cc9f1a260ecc1d885b704ad489e9138c14a45700141f852298c121172913cc1f0a76284a90dc44d2055344e64f921b1a2535d62ec82e31ae9489640287eaa44720a433c52218a7626b290ec71b07621ca41d6921ca43f166c06a81f6a43b0dc41b586970da9486e1d883b3000a09526bac65f16b135c67e38bfd098e268a6b5c723040e141428585629a27486c1f84d0f87620ecc2fa805504b9342e6858d0f1ae21b046b54d0f8d8a1b0c6ba4d0b9a16343c35f8d12a4370ec47ef91f3089948663079038a42f05dc03452158bce0fda909c54f207148460258414a41f022c304845e96b31afc33e49e987620ecc1d68b59068227a2906c3af0762482e08f867305a9482601983f0a40f128c1f85201875e0ecc9005205875e0ecc8915203886e0f82900c09104ed47fe330810d09d147f60ba8128a3f720a433e51f9a3ea0db28fbd1f7066e0cf44f851f793820ce455751f58e361ca436a51f387620ecc8f8c04904a9148e29d8522a3df1ed43e551ed980e2ff426689a2a3d713e429a512f8ce244ba8f4c5e32029479e3a490d0a3cb1a2434c9072a3c707f47fa51e18406159a898c0d52261477e0ae8194a3bb02ec8edc22703d1476601f802900d2475e82883dc9ff3085408c8ff8a3ab06dc37a8562a3a71cec34886d8a3a3035c06c8020a39f06a40d391cd80e201ac01051cb8e7e439286dd0db077d472611b8838a38f1ad419551c58e8a402a352c6a502aa0c32291c1510d42148a8e1c2b70cee0c028e0cfe700420b0c19351bf8682053c351830ca37b17f442b51bba0e2) (ReplayFast.packedGroup 6 0x124187878d04aa170c16782950719497e1f280c2a4b713145745237a4b61c84104859f0b460e3430782d3002e11f2623c5a10b46311a674c5a10b4633a28fec123049541de08591fc9fd700bc07f807c994b13f428c4c5b861e0b44008878c903b00cc2d8478b8a1a1c0a3abc02f00fd0f367f58756847732241798113049601a467087210e3231a46738035078e08ec308919f0512207465083cd0296078438143cd878e17640c78cd5189a1afc131803f0c0a1e2c12443c78b42168c62d423b8b3e09746618ca50c1208ec2ec9253199e19741e685b510820f1a125cc8900d233842cf8509199e31a412e85110a1e330c65b8cdb0bb6121c1ed87d91fd61ffc1838ca905ee3f6492f830f194217a412587210412467c1c64305812209ea125cfd9061e32841828243051241dc1258c4d007a063c07f9095246d497e6448fd905ee01a46348721041e08243938329071a184440e4d3b80d231a25fdcd5517f634ea92ec5a10b4646da928c0ff00f148de01a87210412044c17b802101220e32910d22113e9488e2908c30a40f178401b9206a1230a9c06150758b3e168c24b904aa0a710a420f8d26992f43341dd406980d2496c90984951912325c6528cc920ea167c2d1860f08fa003c0039213092a11fc6708cb707c61f8c3ef875f102e414c0758c4d00f210c40b58cd5031e15143628caca0eb484c24a847f19c241d43af87e307c632da83ad07501da3322057c281039202ba83ad21308fe414e9178281196135ce8b690749a6f005c0a54c9d831e052a64cc1130295010e25580428cff0e5c33f482d887220b262fc5e9007e098c12443e38bb6317a034cc8900d2143464b8c9d0a06333c670850d1932143c1f18ce70fbe197441483c7878e19e2681c18f00f132762868cb69933176c65b4c97805632da646c61104f9317e1ef8435086235521f1d25f07c6123c6a14c5b8bd2179c623cca1214a32f2034d09100d23264648851d0916327467087190b3a1c9c64b86d50d7e48dc2208429188e49846464bfb8b3e168c21284ab17f501a68488cdb00d2494462f848b0a0e338438c87270daa35cc283859d20a6152462d92231a05316e220842918b6498469b4d738b3a167c6ae85491871317e66d909100d24944245850719c235cc35f8d5d0a9233842ce85a10b3e168c6178c19184e0f9460183f50c0234ec9308c5e9ae716742d0859f1ae635942a48c2f24ba3062928cce11aa249c492886bf1a9549c638c87270da9494667092511a9549b662b92611a6149462ce8d43092210ec91bcc0924470f9460f4ce999d2429468d406980d232da829c59d0b3e30e2681c59d181101a639390910e321b5466d8ce119ce01a41e3c6bf19a901a61e3806899db00c40c785b1809201fa1e3c5db0b6217a42f383c70056488c92843c78b42168c67690a51a8101a6249802b0bb60f1c05085a10b3e49b46a892510fb21f94034851307aa414c681823d0b6a48dc2538c1aa46f16742d18457185916ce2d0859f246d01a62d0859f0b66196c03492371ac949b601585db24a21f7c414926d0a2549be08982d2a4db176c2d0859f022a13f432d8678980316842cf85a31862300461283e508a2305a848d09119110c1e2a4830685ef19a408982f705a54246284851119c232dc66d8ccf1986176c015849324a215243ef8823196207242b945eb801242421fcc60f08f9010e02185eb07f149ae33084e89503167c2d184ab0a922a02934c59114f5499e24c9212a447488c3ef52658b3a16842cf853b185d416e025905aa4c316842d19260a4c7120c2558c10a4c3012c2218410a4bf12241f1525d87ca14dc601525b8b3e168c92cc09d0c3611f292bc66905a5495600780bea4a716842cf9218a4a3124c1f150b78d3a1c0a094c129216e19fa927c20f040214340cb429181aa0a42093d065024d492e40987daa49316742d089ad0b3a16842d18c23098e3052923c7390771317e2ce85a118be35be29b8aea98bf35bc62f843f1aa941c635d859d0b4241c291cc44500fd48de08a84fca46720a441752218a762e4a90cc3d520a5484e2cf85a323eb183c23a51b780961042879c077056943c637a81b70719425e02a90f2a0bf1d0c36e46df8e7a1b7a828c4350bb61b14130860499c707e48784ca799c600cc01c8d87194e0bac6cb501ba44226d2653cca7108e00cc32e8da11b4a2d662ec8b58994f00cc01c8d8700461dc46538d96a03308d48e24fed8d7e19e2034c089091601a2671c0331b4d335e2e4827c9997475423e4cbf8d7e14fa653c2eb03864062651c6e90abd327e308862a990b0a548ce4bc18c1e11e25cdc27b0b8240f25b7c61b08f501062f3842d00811e36187825a80071e340014b51a44a139a52dc6b7236d27a620784170096113a403c53d15191d762c881e6839f08740e74307821a198427542bd8faa2152000c001194e32cc63282bd100e0c1c6428caf05be00941d783b107664804651837716a227a45b74307800232cc63282bd100e32bc6558ca717360c1c1bb875c860f32bc1708ce30e460ebc10383ad0a12143c6658563173e04f41838bc1073a296a5cfc3b1075a0daa5cdc3af195e00046538cb318ca0af4403920119460ddc1d88b6f004a0ecc5a889e9848e2ab2403cca7100e32143ae8cab05f2338c2ee82d7195e27a40868ccb1956))) (q (q (ReplayFast.packedGroup 6 0x105c029832aa6232d3429b8b44a61f17ec3008aa0a61b3fa429946cf89de41aa365c6cf0e0a1b2a985c4ef0a594c262779016a60f08c42d65305835a0792981c09504f54c067db8f93083e3e8297fcbf30a7a307a0e8c0ab03a14bf65988b4109862cea79bcf491e6e107c797485b8432216a97dc58121f12d965b184c716c94be60538a3aa5ef005c00880e8a5eb0b0480e52f382ce0caa978c18f089d4bbe38b87250da94bb638b872506ca1b5a975c21f13094b9672692e51df5192e2fd864aa5d304940be52e7809612ea972c2e31d394b8e20d8ecea5c3301c29e8c3ca5bf3e2c7745023a046060296ec5910e053e2e7c58ec8a5b70b0484452d985824224101832aa5af053c8f652d5856e47b2292c6a10a491dfe10c877f02f94b4e2bb85649f131ee41864dcf9f12373a968cd9f1d9210e477441d1824a0742967cffd02d14b362648be2992f0884092839d192e05fa965c11b04292d1e29c8b46a59313245a052c782ce0ca2807d00f0d493c5e15c8f16a55707ec80548578a7a215a0f7d2ab1699074e092817883a307440f781d28307140480b417f830607c40bf516da2da0f6a561cad306762b0a88bc737222d281e1aa8a06a58b014412d52c386d2020288bc221222d4b066bf832aa57f271c0928a2aa57b4aec95e843d085e366295ecec9086e367a95dcda11dca10cc76552b980aa40f2954c05125514ade6d0843f1de947be39b822123dd4ad61dd8fcd857a1b326e7cde11f9a373a959c27b2563001c007807ea55f0124023832aa4ab001492a52ad869a2a42955c53b16894aa618a825aa3df46fc8f783ba8c971cd432552a787ea1492952c11305a14a8e7fe814aa543046427e529f82820c0a94ec6a30d994a6e17981e2a533126c81d464b8d46192c3669297909a20da3f0c7e110594a5604880c2879b045c1684067805210e401f8c5f079a019a949c22703c54a460258412a51f003c13d5239813209ea165c5cf059502be3579238810f021c0574fe183f63f82431d1f310c521861d98860a0eb046c83a528d81fe464a36fc3af0dbd41462f49050a43f0eac90f454d834a1532943c39f21c147ae35791ea907308cc41c501381ba404a857c741215d3f8e2cf8fe29d8b10942188ec4905b176c41650d3806e125c86952038bba480a935c54f08f548e62e885cf1fd200842028532a2d7089c8b5518b8d6e462a7e1c57d1f8547b6351830a9f8713b49354fc1a47247b27d7cfaf1f8615247e0526b835a158a932c0530821498e10181fb03c948e691c84cb09aa30aa91cc9ab099226ca8f4c5ed082545ee02782149f8f3f1c4d384cb18213e1e7c389b3099e269a7c3c4d509a230726ebcbe309962f626e9cbb109962ea26e6ce4b05be3a6a6e5c22701b20852210cdcb1b9a10842168dd69b9b372c6e98dcd084a37426e5cdcb08423e1c6eb4dcb9ba6372a7c3c421087e3e1a6ebcdd71f2d108621984209f17107c2188ed2884310e42108fa29baf10fc2138f8a9ba7375c6ef841f1ba5375e218841b1bad4306845825b02b2430283ac209040e414e89782d29ad3168c06e82149ac308840be4d5d847e0f442fa80c8860f121c2a483070ae620844014d5796d603444da42ed85720bb2689c63d0ba912c606984cd0c5e12c263fc09b0aae11ea600c09104f92fee39d86d4950f08b442791cd0b3e45ea540c2270176067253cc2290789286634b86da942f0cec19c8a2089bb311c10082090b3e13742828a17143231fc6ae80690246142c0f28d69038a2a0453c92131a9529e62a4848b14f12a060348d69038a355454084951a95286626e850b19b6311c2148a1709ba16742d082010412167c2b48a190a422fec28881e5150e30542b58c2e950f16742d08a8697f714842ce85a107ca2ffa50cc4dd0a0a333a50bc4dd0a0a311c2ce85a320ea142c5fd8429094647a46ab8a171a8e498c6a94a178a0a142c28891e91aae322483a859d0b42167c2908a171a26350c2a48c2e942f1444107859d0b4208040ca8a1718ae05cc50c4a178b42167c2a48a1724ca1a446004d579ac214841f9844d1aae344e07f924897f713742858d6920ea352c2828d5d0a92311c1f98bfb1a2635525fdd0751a960f945fd4d138b3e168c2558483181d1376623905309ba092a5d2c661021a344a274c7ff09d11e3629091fe89bb32dc623905307e64a1c91c844509ba494c3c6810b199d1f6e17a82d08f1b176c0918ca1174a0b5c107859d04021e3226ecc4707e63354222923919424a1c0248cb720a6176c01683e10fb61fec3ef88170fb21ffc2ce8cc91952042493585012512336c004848d00fa151456d80eb0bfa13723c6c78d032e2832935cccf0a4249aa945c35d032d4a262d0859f24eb199c27e523999424a1c62383f30b42167c0b592750cce13f40048049247149d666a816b250e32dc623905319420fcc2ce9289251614846b0925118f611146a9848f24ea2fcc2c78a6ea517311c82983f30b3a16842228bfea513048c2b48514a50f4a1c66a817318994a1e0918201041e065462383f30896414c2ce8a0ca50b16742d08bfea5074194095528198d2071466d527f9016212a928c02f24a149f666d81c7196149ee65482df196149460249250a4f3125490952778a0a1b5293ad06f024a1a5c5c35273802e002405f5271838a29ba3c6c7210412) (ReplayFast.packedGroup 6 0x177477d4e739dc6098c7394b0b86a20cfc58549ed8cae27b29e5c30327930c3c1805383a70636946c782611b294e0e9c1826504be39f29c1ce6d04c63aba9b4c5ef20794bb632282ac9ce317bc14e903c93db39c44f693290946113a968c0292001019e1318066994b15ec652445f8fb21f9422f4e718bc2113c4f64d999d9e39c41318d9884ff20a413f51bd9b2e3b041318e6e857b17f415e4fc587222f2250bca1717e52b0e5618af69edf253426789609adf35bc57a4f2b9d52367c12f8e749e0b27f46cf4dd19e5e36dc21c8f4893db1a7448889ec9b7b3c047a782631b7127b634e872517f6195c305862b0bc22bfc9a689ed0c8a47a421082a3053216ec2db87170202402c34e80f90e3e36f40a0906903320d64180838d14c136f638f87170d3a1c0c57f87251b5a46ec990918b0a060dc41814dad95b62f647b78bf3180e17f47e28fb693db040432b860b0c5616dc5e185e10e2e402c34e862d055a42bc84392ed27060cb41ab825d13da2b6c5af8ba91812301c12385fd1cf92ee66d68ada93db36f46ec89ed17722ef46cf842f1ba137664e5853d15e936f632589ed17722ef46f04dad941a2d7c5d48c09180e091c39a91bc8c972b0457a8af30c962b8a610c69317f52f0e14e82ad04ae0d5c8434bbd8c0217fc6104bb993fa10fc2198ece96db3a441318e6893fb3ba41318e7493db27b46cf84cf13fa18042188b6d1772091c6d649fd9ba212046ec49ed80c64b44267843f086627f44f682471e092eee5dd8dc71b7a10c46e04bbb977610fc21c8f5897773d7c2198f7882e3392c0b88eaa962b2c545344a5594aa298c590839917752a165429368962b2f0c1cc8b2694ab29541cf83931629295651d839114a904ce099932a963b3cdc21884251e552c5e1c9839f162d154e396872b202e059c2a942bd8e6e0af41df4a5f87322ef2521cb1d14860e4452f53ad801600640634a179f8a301a48dca17275a0d4c4fd48919122246a9e3cbd9259b4b345f453c58e720efa9c7cbe50a762812448d38f06a62242184c6a306114ede39c865095ff1c7c38b8afea7632ed419c8a1e851f0c343d2828ea52f14f45ec49d7a52e19321dec737077e0ef41a989d713753dbe316872527623dba52ed3b714ba0e4452053c3894a04129e0c7390c99394e0b98e52a77f1c5c39293bd8d261b629ddc7390c9a20fc86f4b1d873e0e4c58e53b984de3c329dbc39f07262c6a9dac0b301723f9a99dcd8b267642229d9c1fb041604129a9c71f0e2e42da7b7ca851ede0cb49d69353148a437c61e53b18fa220cc61e8c1f18121ce49d84f6f876e0efc39c8f6e93af0e7c1c989d6a763133c3284f6f951e0e7c5a74f5d8bf619327abcf5d091a120c7ab4f5d9ede12047ae53af8e5a1cac5308ffd06012a261e883cf088d2a16110821d137529fe08f851894c34b2c16a454d950a298453f854d15114eb650b8bb6a75730f461684c91811246e48d889a9e7b122479e53a98406082c04f8fe4857b0af43654e2f88a238ba9d3c14703d54e960a3932ea747161438147bb8d160c023d2c7a50f754e8698691baa73f131c615539d8e3e1c5c2c290b6a7373d2435f8f4aa7333d149cbcfb90d823eda9c8d39114054d46160935107154e560fc85aa80af102c02b52b5843a4ad26ebcdd7133d4ad61ce92b4a64f1c949938d12a72704542895391869a2df29c7c891067622329c6d1bb1e8924ee79c8f4f083e3cc248dc93b0672246a3c2ca0d099228520dfc1bf0f094a6e0d5929b07154e2e34582c505f94b2e396872b022e4b2a9c4c2b9175d4e1e29e8940a70b171c2e68646a6f70f449bd53838e3e1c5c2bd90b6a70330f450f853b18654dfe2f68416a68b4d14972537d8cd20b429bdc3d3266a4de606e84baa6ef1cdc5f45375898a2a0a95ac73725694dce06c8056a6e313c42984fa19f4237569b8843f084a37529b8cde1084e3e927d0cddb1f4210b47db536fa6de10d42208dbca6df3d7c21b8dc6a6db462c8dd536b8bda103a8a1c5b722854bfe97f8a12a61b4c7c9865369940a0864534536786a60d1c4f9534b8cd24d2a9b2d18505722f0a9b1c96912b214dc4a1536197d22f8c2628bdca28716e432343bb843a0e741dd914303954cd62e293349163249c458839d12054d7e047808d04294d760278412a6b7185413d5359857246129abc09904294d560ea80c6a6a70b04844935184060c9a9a7c3d5079e144a9a6c005001e031a9a5d31d0a314d265f18bdd09862f629a3c5790abd162e2c591e6a68b19dc36553438c2a09e2488c71f0e2e1294381489191220d04488534193d211121ddc21d073a0eea99fc5c30b92191a3c4c59b0a9a1b8c3c452dd868a2e6257fc69d25b928de51b8a3507262bfa51bc39d071e28da99ec327064a058c81e5239871248e41c5533b836609ea99cc4ef0a614cde101900ca66b172c323533387ca1472325c4cf0c954cc605d932f8b1e07aa996c23f04860c9240dc71f0e2e1c0c2c693288f13206c3c4532b8e5a1cac0eb814323a20852994c60b0c554c9e1fe930a9a2719046895325824619dc28c42c985920e2a991c00d0036031a990c5310a5a0594209531f87aa0f44296531d84860f5433985d4910b220c44285d491df23b447785d491d723a447585d4a6370764063531986764a7298bc2eb1ded4c561718e9aa627)) (q (ReplayFast.packedGroup 6 0x6a48904ab98bf62ae2995c23f05414c2e83c82a0a4eb147493a8514a263013c20847a18c6219443d082928fef18cc89887f705254bee86d80f2a1bf18bc86f48e3827a079a470c8e111c60082976c07d008a012c25f52d784fa0a82969c04b00f90af61a882bc9f9b3f341df52cd8c2e11d242bc60110ad4b2e1b18a78a583059c8c590171f5a4b02963c69117f54ae60ad83728fef1fdc3d344dd89ba33828e2c2312389442639c9109077136b61e88dac9e770d3c19b89fa9e6f08b409d91cf03c52c7679b8b1d1e6a106c79d52038d5e4ce28f5c73526ed46be37492d2a3070d0496b51438d5e4c2a8a0c0292405447637492fa8d9f1abc3674ff98d6e4b1a7d6c5f525712f0e0b091ea97430f447fc4affa23a460a561c06b22812afe34e830293d3191431c82ac84ff4e140e6d1af067e0d445d041338e2e433c0e689e9277e04cc9ed87250cae0ab45e186430c8a4a4413f910123124b2c7d68abf108a450c7648aff235e1b0c362869d1f7d2afe73d8ac3270a4c0496693ab09920cec55f52cb8c1617849ea869d0282145c98e90929f5b3aac7548fad163a10bc79a4fad942e163434e81410a3921166b78ada84ff19143219291277e1c947d6883b108a4b1c31485e1237609fc73d8ada9f5b192c95886450c864a449df87251f5a00cc9654fada77e192c95886450c864a443928fad25974e847554fad8c86182c006803121263eb49a59072a53746ec75551af975a0cdc5ed5143a7560d449e350bd8bfa180460350938d3a0bfa7d6c69b06053e8e38083029cf73bd41308e789b5b17b42ea4bc59f3238fc2448fac93d3195c34e860b0e3e1c5c38193d513d2163431549e9839a0c0c17e8113026601cc03693db0e3e1c942db85bb0b7a2f0c15684450c8a2f1496389e8994b14a428948458e4a20ec422932d064a0b148394bdf84c239ea5e7c493091a38425dcc009002201fa591c8950a76255a0e6c65703992b265648a2c94fb2f7c5e7839314f92b265648393159d2c5e5918b1714792bfe21a841d1f4529867c9881b892638da325c00b002601fa0e6c1cd0c52206a2a9c04b23d107360e6832d02664ca42f08553054642bc1ab92b101fe467438b90cf02661c9461080590c5a192c6ec8a6115fe3b2421a8ee895ff4ff42178f5f1d0a46e2530cc0721263022325cbb90c964ff477a455395fe154a52ec1890429154e97693290d3616f42dd81330e5a1c7c395914301b6154c1168071031e06241ac806b235e08522a9c7172652073409985b7252217843928c2106e2462c8678725184246ec6d6827f89864c020e6d3530b1a04cc03b8717219e01b40e682a304660d941ab937b01fe03ec52e935327aa111425983fd0e02106402c871f265216ec2df827f253629849d7830102d24caa13fd3290b764f54380860b065a09fc99d82f32596329213fc2d70c5a4d0c53083010a06154c9c093df04fe42f4849c5fd0e6a424a9f5c79304d507be0f789e2a7bf2bd4575853b1395154e2a98ee4948738dc7d384891f25154e5218ebd1dea154c85ecb4d17ae2f561cc8a8c94872a7c75e93ed1d0a123c9f845538bfa2d2c545839917a915361fe918a839b4d4c5e1813300ee0cb43928c2106e20ab49ea870115fe036c32286430e4a4b6461085690e2e433c099807708320b5c396872b0c5a2a14081844513d2059c2a98215033e1634a0181cd1dd24d849ef8a431d81073654281cd077a3ae20e6cd7b26c24fac7618eb3076e1afc3e990bd187a1e0c0e6854ca8070ef475e53eba7d6290a7e4d079094d130e7e484c3183950062678af2a7ff3a2c1408df8a7fb17fc3008c3ca7f73acc2188ec0a7f3106c2188f6689873f242618c2aa19b43341db53f780924da29fac71f0e4a14d41018562a7e7026c2ad81b884ff3acc13f8eb9091e37c213fcec31d6617741ed87df04fe3aea42dc5fd10b54fc66fc84811bed4fbe6f482811cd14fb65168ac907322a629f5c5fd148942f62ee802d217a1a029e7c093093a031a6eccdd915b51f261a88a208267195c099454da78a4f7c3e985fd0f9215326d1d3cf1b454f962f78256a7bf4fac9e253b797460cf4502538fa71e2faa9c2cacd15be0cec55e5335959a2b7c1a989c6a4b74edc9e24d858582362a6bdcaf3162b496c57149ed9b0a09846bd4217952a26fc1a98aa282674e74099821727b61c9461089ed27662f0c84193e5162a3bfe7a28db9087e3d3a099c717219e085c9ed872527be30844f6871f19c604cc5e182ad05320e349f28adb14aa36cc77f82631e4d2c569c18dd8842f1c5c867872518422bfc10b4133844e4ecc6718105033a4a4c0f480db266a4e140994217842e0a8c11989ed033a29768a1881a877b297458a4217a7be27b438f87170c5a1c949d98ce317860ab414c838d0c8a036c0828217045a0dc419582f50e064f549f491bd1e0a295452292cd0c02290c1de93eb907e4f029f4d2bd15b54f9e5688a2f073e2a7a9f2d3b3055a0ca406d883b045a04129f1cacd152e0e7c51550dfa76e437a9f0d1432651206e34e881aa76f20fc9db53df8c16113c2f083e50c5548a604592289d0b3a141408df2a7bb42cc5e051afa35e0c029edc233210d4f666bc93d7850236429eac49f27a7178499453d19c02098c6f453cf9df2098c73d4bc38bde2f0c14e823305594f269e48370a79b) (q (ReplayFast.packedGroup 6 0x13b44a847ed8b32255c9a1895a8aeb50c422c8575079e03f4672920908861fb44a58c0d09fe304c4088cbf1a7250cc6ad4c138e9e1ffc90a84e51a69303669e8c591acd252e07e859b0b2e16642b484910a2e25244a58c0f1826306499394050b4d25262cd859909e613b44a48c15181a169c68994048fdb03f4904844319ca143428387ed0922505c2728d351ab6316690a8bf1a84632fa2bad43108b233942cd85750a1a141c3f68491282e139462c8d5b01da32fc26c87fd10292fbe306860f0abd1fb66b38d5f197e504c2724575a86211642ba8ce50fda29de53b8cbf19a529de40887ff09ca333427f8cd88fdb0f3c07e85690922166c2cb85990a2e1fb453b8949182a303460985a507fe13cc8bc8b398c1e175253bc59b0b2e0ff42768c0e8fdb165c2cc942a8aeb03f42cb8599089a0fc48158007190e1fb42ba8569092250ac28b47ed994e139c66945758142165c2cc87ed17de2fcc5f884ed0aea357a3f6cc67199a3364242924119811166a18845919691eb6015941f0fda0f7a22ccce501fa1164247848d0902319c3d68cc094eb204c42147ad8bb2183c12e862b279e008c8478a750f5a336253ac57b1abd1f7632b873089af15ec23d445981fa33942cd859916721f7426c84d701d6192431593290c0e183c63980c508b202947cd8a7522ce29da639c59721de447460c44598bb2166c2cb8c7308b21f94a1447dd8bb21f729e7d3cf012640ec00e80c288c3166c2cb808b0c121182a1ac59b0b2e166461783fd184d50ce90a87eb100a1392a18c43101fa106421f843b1a4a482462e40fd8bc203f2a17c04b088601fa40bc817105d50b62cb856ea8572fbc2768bf0a82b00cc22192d2a533143464d4b398b36166459c8b2b28562cda66fc3fd202532fe2cc8cbe81fb03f465a4cbba82a2052625c093006a030a2ebc49d0126030a07ecce519be03f42eb848d19b1175e2eb9039285930fe3ef88230b2e15b46b340fd99be339481c85d701fa123ca1640fd99be339481c85d718ce50bc84784e5004600a40168801100a1f9c3ef921507b611fc24085bf0b7a16e42ca8c3f1896321c65d8cc10096078404992990042043c07e542f99ca40e466f8c670b72175c66687ad19821204a16ccd32497166435f83db249614faa0fc59b0b2e507aa15c3fd088950a63ec83daa84f0a24157508f87c2423c27254258b3613643eec7dd07b540e681c8431085e35b281ccd2b0876349207ec02f207212d40498557042a03f406044e58cba165c2cc84e489cf16640b9854109ce504e3ff8810a483183c93544db89ea13b4920859b0b32136c07580c1045630cc4ab9412a847205c3f55421811a024c7fa52158b36166490a541f8112116a273c5970b32042c273541d89460312a0dc11500415066355906aa82f165c4019415904215b2a09d149004150463ee84d8a81f01ac841504f8c72413c8ce47f781aa1fdaa06c4cd172135c66b88bf2a81715dc8e4468f8d061a3c689540987621ab43984b6f813a2dba9f6c05527d9478e8f185a6a80f08c42d3540583fa12fa9fec00b0032030a97cc0a925f14fb62fa8412a7ab1acc29953bfa25e0b3a335c66f0cd61cc29d7c6af0e6219bc29a4a0b8bc20fc24d0ca0b1342017456b47dd8ffa1f72332c6650cc61cc287ac223099643d29c2c135028a42aa85fc0d5217d4dee35486a70ba94dde3088c00a3f71d0c85a86a70d061b5a328c62f099a1942424c2231091436e350853b0d99343e1b091009a1716142d24d098d561b52683c73b0d22209c5fd86a721692e863558a8187fa371410584be9093436c07a452582a214ec292458b8e0a0efa2a3c71d258d13ee3a08365277904b61fe91a4803b189c11380dd0a8e404c27d804b003a0f4431c8ff50b4618747ea92930062162c03f872907620ebc0c7812d0276417c16681e90e023f2c6858b988b1700c403f818b239e17347ea454781fe13ee00e80dd0c723fd480985a3044e041454085470b4618e427d920726f5151e39485f10c1e3f5481c821526ee3f8a27dc73d10921cc43749038803b404c1ff83fd22920f4431c80dd1fea168c39e858b044e189c30e8623055213ec2a380ff088601dc00e85d501924e1439883b1103e0dc441d922716473424635848f1a0d207e3418bfa8ae30ec48fd401d8a8e01dc27d86270c7203747fa861d1faa404c1ff83fd2292168c39e858b044e006400e847b0dd2343c10a8b230e61151e31c8227054e404c7d6862701ba3fd430e8fd507fe10642d184a90b1606ec32480eb020a02c405b825d0a8e3f8c2c08d0f174215c446544fb8e7a18e411386230c3a189c80983ff07fa45241e880dd1fea168c40f85d501924ebc08280b1016e097401084fb1fc54ebe1138077270a334439853859faa1ca433586b1042a3f8c0b4801708f5207e39e8639044e0a9c8098fad0c4e03747fa861d1faa0ffc1fe91490b46162c00c801d08f616043748d0f042a1cc4465881f00ee39ec0b483191d55207e2e893830632209435c45719e0a368c2b884db0ff6207a591c16916461ab44b24d0fa0263f8c1ea85810b1606b41068d0f23b603fc2798fff216a48749c188caa6f7028400053778a52014c20a53538d5614ca64bc345192d4d0e3a285a48287050c05e81eaa6732c841a88b34a24317c43984139827204b41d990ab042a) (ReplayFast.packedGroup 6 0x116407e855509da144c2bc8c111a561eb4247923b190515562cd895512a616646118443006611ce2769143236614bc38e86b304063fa42ea84730acd103627780fd0b3616642068c2312a625545fe85550aea1fac40292090af213b427bc6b308d31bb427b85d508d2157a402c805084610f462a48059a72109c62e47eb8b3610342aa8599184646cc27744f789ee20522aac59b081a2ff44a98599184620142aa87eb102b1abc990480589de116407e86b31ada205421e8c61241200cc2bc919104062bfa3f5c59b081a2ff44aa89530b32308c27780fd08261bb42ea9291000a155440283f108d24d1a2aac4ed09dd1036277855509da10323f2cd13097212fc236820b27aa17522bac5751a4a106c69c4575884610bc68c440d8b322ffc40a84591ada13bc2ba84630b322ffc2aa843d081a13fc3f9440d89de15d4231859917fe255c2aa845901fa103420a804f0fd510361ea8641081a3fd463080e10066447a2bac59917fe255c2aa83d509de116407e856d182a252426784d10b82170c3208c330aea26b22aac4ef08b203f42cc855512b2255c5ff87e508c611b42b68c150966133c2688c33135a25242e185758aea35b440a91bb202a482482a494981fa1054908800507e220164028d2508663172402c43d085e31423f2c5990aaa2ffc27780fd0fca159c10287eb8fd63fd23f2c4ef0ac216642aa8bff0e3e3fd406e89ad09a21f922aac4ef17e21554392871f09664784298455597e210241e884ef01fa2fbc1058ff508c620142aa86ed00160fc4289480589de2fbc1058ff508de118c0b08bf108160f4422c80fd19ca358c6b684e5100a1f7c60683f12412002c630843d1291303622c8ce5102a34ac4a085dd07c2008c010494988c62fcc0ae8a0d129240549048fc3276629bc4d180a718fa318c0b98c4497df2fc420483d109de03f4298871d0d5e29dc7fa846d08c6175400583f1102a250253bc205096a159a277c45901fa166c2cb859909de210c4af8c2f184e25745f894350812300c5f78a77181a14c406e86af135e1754268862118312fbe421859709de1664617859b184e2fc4a1a84590e4a1c5c36a8bee981b210c2cb84ef0b3230bc2cd8c2717e210244ae895f08b203f47fa8a770a621abc59c4a778b2e257c4ae8599185e166c6138409286a300c2ca820d02ba14ac82e8a1b14ee30e25f8c52f0a5a082c39284be97df165c61c8c030b3230bc392906b143629de29e8d6c92b7089c0ce4949a05600e42338fe889df13bc421c73f1a15205622c8d6d085e34aa277c3d501fa166c2cb8599185e309c4ae88151806210c204894901ba26bc26884d5183230dc27789518c3e17524a4c9490b2e166461788430b36309c204895d07aa03f47fa8b3909df165c2cc84ef185d25262cb8599185e25742cd8c2707aa03f44a448438b2e2054601895d0b36309c2cc8c2f07aa03f442184bf129313bc68948438b2e25742cd8c270b3230bc07e820b01ba4f5429989af0e4a1abc26884b90baa119460c48158b2e25742cd8c270b3230bc1ea80fd286a4c9c25c84bf0416025c40a88218c1e11ea40ad3d51b8a1c9435784b9102311942ea47fd897212ec392820b0a691fce25c84bb0e3e45ba2b0c55f0ac21c7c8ba47ed836e44423f5c59912ae166c6118597185e256438f86391a2630cc27984cf0abe1f962bc8c148de31cfc37847ad9a9e120469546f18aee4e548d746ed8dda1bc42ea46738c723fd22bac7430baa1ba426d456f81ba12fa2b6c59b0b3230546118bff099e134461990131359136e2ca85f118861cc2230c725096614d222dcf6f1281116626d845908fe33942ec859b0b2e15d4252849d0a3a00d42308d251a92359c21883db284a1f643ef80eb0fca208c22d856f010a314a230c5d90b3610ec9258cbf1a3a34a440888150fca1ff4410846109b250b467880eb0ad915d626d845908fe33942ec87ad0aea19cc21d8bf08f5b136c22c847f19ca176424c87ad1a4a10c461f83da8f5b116424c84db08fe33942ec85970876492c65f8cbb1a5119ce23f85d90b2e129c2bc85830aea10ec9259215180650d468c45759a4a31f46a484310f59136e22c847f19ca165c26d84a3093e125463e8d671a92507c3f98805104615bc27281c51ab6141c64a44db89b611622b6c1bb0105136e21d847f19ca165c251849f092a32fc40888150fca1ffc41084e509b6507c6a68d450ade141c0e28c8e89b7165c2b68c8088b350c422c857519ca136c2b48a7689b70f3c07e8ce50fda00cc9048443181a19cc63e8d39242a1fac3f488050ffa1fc42728d5b108646948cf8cf708c23524307825d0126136a421c843090648ec6a448438b36165c4a48c0e8ce733943f680fd2412110c6068033079e166c2cb86bf197e2044409874f1826210c90a850718de322c6ba8cfd0486047c339895112b613b412e8c0f090634ba4a8cd13097212fc049894b81ca00823f6c3cf01fa339466986bf197e20443ff84e51296145c63c8c13007240ac4a88bef18b210041fe83ff0fda175437690370abe044404d802098b3256c81d855f0ac21c7410185309297339466986bf01fa319c1e78037202a11344a5895109ea13cc276895b0802344ca10802092b7166c2cc8c252686308a4a8c59b0b2e0974a1a85a50e2e1d148f18c289297166c2cb87ed07fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4a3a2adc7470ab51f960d6911d0b02079c0f487ad893a312a3a2c277012a4d5a387c26f1d051c361af86ad0db91c2612388568dfb17042e482d32679161e2c391c88ddb24ac49480208d8f05fc11091608d2b1a548408edc8d2b12142478ec68b671c949fb83288b373d7c7ac84251ea9165696782148af315e47068e110902383a2bcc5791e5e12147964579891e3cf22bac3f9094d15b62ed93cc8ac30d44503455994460d3c5f644f79eca3dd42558f6c89b7090499544b7a02e3f7a259d18b1f5a3fe2237c6ad064d0b0e1618322849344f40f1400380060922236c3af07620bcc16644698442088c4b744638b66144a230c4ab084614845fc445b8d5614b222cc6950d0a17521fbc3b30c861cc20d8c66720d503f6231915d08b20fdc2cd8597184e25544a985991846118423484030dda101407e84ed0362142c1f58563036b06d44a441b18b32166c1fb8c2308d2165c61384ed08c210144aa8953089e11b40da81b1004200c422d446d8b32166c1fb8c2308d2165c613846d240613b422c895512a6118420186ed01fa13942b3446d8b360fdc2cc8c2308d2165c61384ed08b225544a9846108061bb4101857b0ac511a62cd83f717fa40e41fb859b17fa11644aa89530b32308c2cb8c2701fa13b428584691f8e482480a93b319c644aa234c4ed07de11a457f86b304064642230c4590b360fdc4aa89530b32308c2cb8c2701fa11845fe9039100a1414904850b09ee46ca230c3f70b3611644aa89530b32308c2cb8c27088a0fac239445b8af61452206c22503290fde22c84610e7a1564230871508de4c7c25b83f7081a136c25980fd08b6175423686fd22f115662308559096d11be2cc84db08b2255c4ac84b709661184237917908da17543f2873d186511be22c859909b6255c4ac84b70966118438b871301fa142c280846f08da17543d683ff088915662bc917c896f118439f84b689df160ca0344b78b2e118425b84ef0ab2300c2cc8c2f0e2a03f42b08a1b20d6141481c45618b2e0d5457745598b2e16642068c2e89df11842cb859909b630bc277840d180513be25b84ef10a220cc26d84610e1e165c384873d1eba30da277c0fd0cee1c3438486c908761b1a26dc73f08c112de23084db0e9a156425b44db88c2136c25987170b2e257c4ae8c390e862e8461b8c0309de133c26a8c19135e037427388111fe9156619684db0e2a165c3a28be70ab228741a78af08ab305741189407032e140c83544b788c212dc26dc5970b3230bc3a28c30896f12dc230871701fa165c61c8ba10da6300c688843b1a1912de23085970e8a1d2461d840d180a133c26a8c1b223626c2259c68901f911be25c8a771fe9118623084638e0203f2230c4db108603f42cb859508c2257423184b7081212cc23784e489df03f42f19038896f136c07e84b70cce2fc225bc597108611844af895d09b612dc68984bf0416118c07e93d509c912de07e85970bc615d42228c0288c7210c2cb846112ba257c26d80fd08b2118c3fe84b90cce344a231c0fd0d12210c23084590b2e25744af8d1308c2210c2cb84db07fa300c204895d12be03f47fa80dd135e134426a8c19186e177c4a8446189b61184276856088c3136c421846308c2081425b918709dd118637484db08c20ff425f84ed27e911862ca80fd09b61184273846d07a615b42ea85e30ab115b6231800b0b7e0fc42ac44618cce158c101820708c219922acc4db01fa165427685630406081c23086650bbe136c25f83fd09ce11b41e988430baa40e44a044db908603f42cb85950b3230bc4ac89570ab21a2437486991a2645dc23685d50ada12fc1ff85f109b62ffc39884311ad631022b6c599108625644ab80fd0d321a242cb8c2f0ab21ba4689917708c6081425a85630ada141422247e58b2e166461786410fca118c60a84cf09a62ffc4d683ff0add1f962cb8599185e03f42b087f30a0a0ffc3d6d03917fd156e1af8a788ab3210c2cc85970af630ba2aac35720c5153e0db86f5071513ce1b48ff289df0374108820b0b2a1cc427983d108120ff407e84ef0bbe1bb2279c5350ab212e2277c94d1282134443c44e78c82102425f44e587a6177c59c446f8cca199c331820d0a6111662ef80fc881b1c5c38a8a8087ef170c2e384090fc903f642183f709de1fac1fb8555081a13bc07e85950b320f5422c844709da255c27a84f31a2612e425f846f0ab6153c0fe821122d2147222cc3d507ee155420684ef08b203f42cc83fd07fe255c37684f31a2617542368ff5040a15942bc87ad18290fde2aa840d09de03f42cc83cf07ee13941fe840112ae13d427983eb0042344c23780e11fe913961e7859909da255c27a84f307d613fc68987f3097e11bc4a543f78aaa1034277845901fa33941fb83cf083216646b6844d18c2358c27383fd08020ffc64d89570dda143401c85610ac611bc4a443f78832166c2cc8443234a34fc6b184e510021f9c1fb90270bca43fc6754555881a13bc22c80fd0b361664611895312aa155440a8bef083213b41f5847308061bb46b68c611ac6157c273929897df20542aa859b12aa254c2cc8c23081a1064277845901fa13b41f58473080a100c3768d6d18c2358c2738c9b0a1a158c04d89498362008240ac4ef0b36166461184ed0fd715ec28945558b361664611840d09de) (ReplayFast.packedGroup 6 0x159e1e883d307aa3d842908f6a861708c4185858512d10c2e68c931f0d3e0f441ea8a5b0462231c38a852f03f622440a68c9d06161ed43e587bd04160f4c39284c104061c742b3889712be255468e88b90432068c688921f11f934762e7801f07a6163c8d8894f05a2114474b4d19a63e1c541e883d5255614ba688c77301e932761e883d514b6161448b4891865a22425e2c39f11d5202620d88039bfa0a0474647af894a031a275c2090e610dd638085d3003e0f3c00683d506ea13ac3d7851505f232723d7c3cf07aa43bc28a82f9121513ae1ba85d3003e0f3c00683d505ae14540c7814b03760f3c1e983d51d963b7c77683071de50dd6755837505b23af21bacbc50036172c1e983d51dbe3bb47798487021a19842a484eb1012200c3d787f1057e483c1ba827d1d19343e356893291c31ab419247558eaa0f6a20dcbc507a223841e7841b079e0f447d2843126012f161e78eca91230f14448441b88364c0259cc3cf07a62ce45218f8d090a389a458cbc511623e342458e26927f164428948e18036007c00a800d19822382458c487092638c22e9c3cf07a2373c54488b10ba6368477a88c904c639e2458c8b11b4124f61108737222922c654483d107aa296c49f88b1079e343c49e835706b20d6c0608893128e08840a887370d420efc3e78779109a358499286c8927b2a2468788c907a20f4c79f8f391b7a42a465f90251279343e46482651de922c65448da11d7a232445880f52152343673c82631de922c61da88b121de250a49bc71d0e261b62499c73b277924be15a82af076a03d222fc54900520f74045860908bd23c61d483ab11e1249e00d85cb04f644e2060c0c1126d21d61e883d326f11bb62bd89328183453c07a82b1002a003400f801b0182189c37640c188fe21d42c4892f018224da2c4c3d107a632d207ac0f5054624dc8a780f48b0715dc49940f581ea249c2c482a50b0616f42e5858f0c55160e1528d0d0b0622e2686c5bd0b9618aa685c73501a6133431785fd205133f618b825a8b1303d449385890b0a0a9467e81bb0036003405f85cf0b7a172c2e288eb12c6233c65f8d0b06d233ac4aa80d3099a18bc8184d0ba12a342c02e88969a1702946bc4cfd8376006c00680bf0b0a1d042c485cf0b7a172c2e283c5045e42544758897119e029402e8d7899ef245c52d89588b1316f42e5887b054a16243154cf183f20f12493c0f5124e0f3c1ea8cf1027a1452678d09519b247241e783d10842250a675c9690e6a258a672c4a70c55336684a8a88999b08a4843492781ea006c00680bf124d24e600f83cf001a0f5428a85130d2e052a493c3d3079e129c493493387a60f54651492b898e2552493c5bd0b960a9431540f5926e21d465f892f01ea24ac060c4c7018122be0a3851a81eb189c07a46f18a26145434e814a818324ac43a801b001a0f4c87786f1115e030449980a71c5d231e1e883d50ff3057429740f581ea231a118c6ab263d03d607a8ccd126503d61188875079e0f4407a80610896249a3b4c73f20b103d649c8cbf125e133406989370e7e336487b87f90ed203d410d902f115d336639f801f002a006c006845121d61bb2118c93910ea32fc49784cd01a6016484a8ccd126624dc8778231239622bc495821b08a203d486190f699a71a449a74ccd87a60f54374855f0aee24da660c3cf07a2111265fc64507a20f4c07384c09977080c0fd81e6996b18e425c4ca781ce3fea64dc2250276079a64ac22903cd323e11293049917177c3154c87990e393c1708e42990f0b7c1758e9e99071bfc37c873099032e1c29e89f498fb31cc1944c7985820dca639c5f10d6e4842637c35d1b11319e0c581e498c7026c23e4c618be21aac9084c5d8c72154a55dc34506662aea530c60b0c1a1cc240dc81b14c212447134c59869a2aba62ac60f102a1a242724c5385f20dca628cf571eee312e7ac84931c3d311637b86f90a39310e35691d2902b205424c851c896f12f425b422b83c208aa08fc82d023e405a620c6ab26e130fe39287170db911c6070847098773bd43608ef68e1b1d1c3864c378766037c04d8214984f1aac35b836e983709ec13b8c138c320e2a607c5f10d56105a606c48f00560f7a602c49d24752fe672682df1d392f8e2638be297e30f4420193090ba92fbe1e884030d9e17525f6c4c715d12d9606e80d708f113e61e8840302c213e24cacb65132913e629884f90ba92f9e6f7848f1d512e8675786bf1d612ce65d08b389037123440d4ba18902122471b4b399f4e123c718447188e23fd2084c10925052bfe29d815120461492578c63926fd2a0635586dc94ef03743394a1d8d5614c23d3d21f0f4d286e19f8b70940f1164684498d82b64b124b5c98d140e25fc031896a940f018402f89be931b2a5c4c6805d13b520b635b92f2887310e46b9882c93630ff42b7403f807e26c225bc4b7214926c612f9216935f4be44c6461b813a186c13d495d8d5a343a4a8c14f248a460a4a5c74709e51c6e391871b0e0525262d0913290af44bc16a41cf8156073a40ac51d24d61462408c29b20792016295841683e7089c0f340f78062506a078c0f103e603da400ca1f1426131450a47fd83fe08340ca47f38d620ca419582c506e51fae12f82630d990b2637782c88dfb09dc13c80170df91f9e12b82550b82)) (q (ReplayFast.packedGroup 6 0xfd64688cc107ea233a260c7430da90f3e00683cf0462005466084c0879f007c356836112ba138482f83ce89c303d485443cf876a23d41e790f312890f3e00f836107a20e9411883cf1275130603f85d287eb08c400a800d21fa12b21d2c3f5074a0cb400f88cf06860cdc4858d0f122d0fd61fa8419003e00541e7800d07a2471449543a581ea0fd420c83a5065a005400690a9098201fc9c18880898303044a5801e87eb0fd41188015001a3304256c07d0ba50fd61d2832d07ea12b45448881111a0cdc3d844ad87ea0e9444988c912260cdc19880c1215e240a1fac3f5003e1ab419684ad11920d0c4998902895b2a2400f86ad074a0cb44408343126622221fac32d0f610f663a383a784660f121d2c8f502d600540068cc100fd0dd638f870285df1bac2c6882485db1a8c19d86c8846f1c7438141cf834615ac1cf81ce82530e9c39a812882ff08849e241298c5e1e2200fc129003e25a20bdc7ff23fd04a6094801f8b0a1da400f83cf001a0f5487786f0825304a411883d107aa21d44ac8a5b118e245c44b834102f608dc67589631a3a0bb445c817f0ef6214c36685fd119d05fe463889704320f441ea8a5b122e053c118817e85db245c376895f0b2e349443a85cf003e0bbc48582d12336248c37182b90e221efc8c14237846e0884462423787a629dc4aa8341029e1bb44af85971a4a08dc15388fd01aa1d440d181a51172249c4914237846208da0bdc8c7112e0f441ea8a5b122e0d040a786ed12be08c443d821f02f608de3ba817f85da06020bdc87b0f6e165c69287b50ea2216c8f681a5056e466c49141298dda08c41e9817b0ed204a44af887b02fe08dc3138589129e25542288fa6846f05ec3b489631a3a33ac094887b02fe3494376895f0d4216641e983d51982250c2fd8fa91f66152c42e417f8ed205fc4b184d519b105fe3138891129d04a60bd8a890ed2250c376817b0ed2257c1ba816b079e0f441e983d5046e0e94485869d028204cc28d817f0b1a25544a783f508a23e747cf8e5d1f0a1384271802d07b204a21d2c3470d4208c445c889b256908de1ba817b045a1bb411885cf003e16f42e583cf0b8a0f4407a80c10e8242bc82c88eb046e242c45c895f11fa0e84169892303461b8c137837d0f86213425683a50ba6063c49d44ad8696233a1d2c23111364d121bac17b079e0f5409e85910a2908de2e7801f0b964cec843835d05a105fe1e883d309e505ee0bd889702f605fc11b888882f71bb40bd858312be08de34e83cf07aa1614289417b8b061a740a883750d42166411883d107a60c2c2b3886902f60e9439b8353222e060457f87750ef21ed442d873f0b0a4e7438186e10dd61e1c11b8751019612b4260891f072622d211bc1a30eed05ee434869d02a208c41e783d5018208dc3ba876102f60604091832d0a36418c2c688b910f6253c3db80a701dd08de0608741075a03d4434869d02a2166428f86ed003e005400d83cf07aa1ed411b885b9172349443d81a30f6e1d422b3c30b06ea229c2b380c1055208cc89488b9119e258c675885a8acf0544118893c846f16742c2823720c6146c38183570dd623c40dc85670b2a06948a648a7865a0d4c3d8d3db01811dde0cf81a51156422496d82b72306229a2c1c17f06ea003400f814b1216147c00f83cf0b06161493a437582fe0bbc877890a85df16441e783d50d3a22ba0bfc17f112e43bc17782d7003e0f3c00683d502961452177c17f0b0a225a0bfc2d70462007c006841b02fe16442c6814b26460bbc09283a11cb50bbe1188b39116505fe11885d300b20d341e783d50a26145433b8375024605fc3bb87b105dd07461d081d090d3086410f88689013202475e492b80fe1082487c34906aa2e6247ac2310ba5231615480c09137180446748918b1224aa43ac3d107aa1a843518cf68f6f034c0688d188acf0ed407a88f506ae243c4628247237d0c2e11882ed80b2174a118c3d107aa159c29781fb06164c7c38a85ab029a231c1188a5b0b9e007c2de85cb079e1714006889712d2245c1a085130a2a19dc0918fd90d3a052c485919b12460ae48f687b70f620bb41ca88ea8acf0c2c1e783d50a261a442b3876919824d8a2b3c56712b243bc185801f079e00341ea86f08acf0c2c2b3893910ea14ec29c8cc1128d21d644d85371982224a2b3c87521de159a43ac30b19a5159e44b853b12d10c2e2c8830b0b1a4c8a279c0dd09810c2e2c283d5079e1c0428c8c9d09e625a429d88970282242c09e88b91a220c2c2b382e1178a380a279c3d5079e1c0428c8c9d1a22161418582b70dfe16442bd85671172257c43a814109e634a243ac8b907aa0f3c28c801f001a052c43a82fd12aa0d9444880c09a5303041ce890a9a4b0e941d580f511f9347631786311a33255465f88fc9a23161468c4c9d87a2344498f83d50a5e07ec38a900b1a22327466cc3cf07a211144a14c9d8462327429e8968993b231c44b48b38b221634459430b861616142c888b8861716141858d1919b22f162e785bd0b96171405588ea8acf159c5e28489193934662c6894e86170c2c688c58512b133661ea8cd90a4237ea66cc3d11be932761e783d107aa3d6c2908f5490eb225c29c887512852a2603b8a88978b0f441ea8e1d0a42388243ac87519b1224622885670b9e16f42e585c51789) (q (ReplayFast.packedGroup 6 0xa3e29d8151043e01748b941a1848609046c581a111520bc4147870f113d0a3e12182411b1616640d0828f0b7e17342aa911b0b9606f445645cb848609046c586c88aab090c1208d8b0342155436488ac8aab068443382430482362c454828f05e208fc2aa90af0b96229443f885b1139068614781a10f7a43f43c447bda23616f62df85cd037b0aa431541a18342090c1208d8b05e20064005886d10e602fc0de41a18032002c07581a10f7a02fc2de88bf037a0bc22dec5bd0b970a3c39f85ca8f7b068407582430482362c00c800b017e23740528df0837b09bc3e141a1834206f41c9839911bd06f612182411b160684364891c8343090c1208d8b0b320a3c831832d04360bc406880eb048609046c583ab002608fc00585550abe42bc03c81a1121a230c492888f0d46091c02e814f061a313c3de876703ee06f407741a181d6004c005828f215e01e42af855504360bc4121823f03420e64429891911a6226442dc24700ba21741bb8daa90a70a3c2aa88db01d6004c00590af00f2214c1bb885b117e2176178823f0482091c02e8da890b742bc2e885bf0b9a171c44248538ba216fc2e685c7110a0bc406883ab0486254407e8cfe907f1a441b9428f851e23a2404d42705e10a3e14782430482362c178826f12410a3e47482430482362c14789208f8b1444253428f851e0e643c3428f8f8a090c1208d8b05e2202445d86310f0e0e442cc88ad215e157c9ed835710fe22f4196889d114a091c0a786a3051d202612182411b160aa445686c91d051f1600c800b017e22dc3e1c2f1051209041cc8e09014a02ac43b87bf8c4e0aba3dbc7f124511ece178828905551ec611288e28f130bc414482ac8f0f0904741477b83f60f123bbc22922751d46121823f18dd1b8e2d682ae8ba739ec75545bd847e46f22afc24306ca157a2ccc5990b7a23741d088a88b7b0e541cb889e8b33236448083991145160e34886da8a9724c4228892885e30bc42cc88ca85e316642a58583048608fc12082f10c760a841528205041616f42e9895311d224d411186e30eca1f441c3892107220edc196833706462452371c23f13fa360a370c0a91bf1174e2a582f1054e166443c45bd8a960bc4153859910f2152c2c1859912a6131c4a6862705e1157e34b82fc85e316f42a582f10abe1b8c37085d30ea2004c11f800b1e0a01e41b1836906ba1ddc2fe8ee88eef174412185bf0b9a171c48c88ef173224941ca8f168ea3004c11f800b1e5601e4378c22f210d1b862cc88790b32152c2c184cd12a5173e1f284448abf0bc415a44db8c5e496a178c5cf0a96036c26d871f0e2e0a8c2cc81330afe157c3bb87030cee24d42a580db09b61c942cc8243047e2584178832d06860cdc19288fe85e3152c15186e101b6136c3168599047e1bc492385ff0f9e46f43d9875105e224223a8c54b0546166445b8909128204943a847778afe152c06d84db0e56160c1d980130b8e002c05d8227035a0414633807f21b2105c22246f1a78220fc923455f8b9e15fc2a580db09b61c7c38b84950abe141438145cf8a960a8c2cc89350a96036c15185cf0176089c08280190b06004c00586f10ad215d41f2807f027a07aa388c4fd0a2d1bc62a582a30b9e1b8c37887108ea343cc44a47118b32152c2c189530176036c11381050032173423e84db0c5a04cc2c989090aea0d0c8848ee1099212ac4a084431db11bc62cc854b0ba623a4376c39112411b8e2cc89608b9f152c2cc86e10b9e1b8c4b0821d0a96036c26d862d0e4a16649dd85fd258e2592371c599116d173e49a85998a9616642e780db09b61c5c87346e18ba61b2446f88ad07322472364c6c9113e0e4c46e46c987220e7c45445cf8d92152c3a685990b9e0ad2364d0eb0b31174e1218241070e0e24102871f09b5173e11f82410c761d2415081fd21c9172e009800b20b201e22ccc54b047e09042cc85bc8b8b4f446bc45bd8b7e173431545998c760a840fe85ac8b07039c32284da8a97006400585990a9602fc2de93ac8a971664450854b11ae160c47c80ab1be1160e2c18627055916f688d88fa8b3343bc47d454b91ae160c47b83910a9623ca2c4c6e90e05160e82b88fa8acf050417f454b848609046c54535826626c227bc63f054113ce39b884889c7130436d86ad06d513861ab8a78895b1c7438a8cf10715106e3488591028e0d6c41290ad06010fd60068ce3016e44f21eac00d01fe3cda0bec6a3029e1de43dc884d02fa460c364812323850df60d286e306fa0a143cf87c487a71c745fd43d187160e1c30c8304879f436c93f8524874b0a54156430ba0420f7a118d09718e64402093c02d024d053635485f6824f049c1f040f5806601f2060ce1f1eee071472c400d8462003420d401b8bba0f82006c00d0c92006c2e580c104fa24bc11880f50ba5030611885d3001a192400d85cb018209ec15780f581fe2022060c5bd001a19242e5862b04620f441e98cbf01ea0ed415a907f223622e44aa839f09ed007e1b48ccc802b096c782400d9982138c1fa830b002a0f3c00680c109c20f4480982a721fa245c47e824711fa0e9400f823107a20f544aa90bf0f461de43dc86a512b250643558535112e053411081808183030400a8231001a0aa425644e389c621f400f901912c5138e660800d002a03ac270c07d11e9) (ReplayFast.packedGroup 6 0x30741d081a30b9a307c22a8ce0834716742cf8c190346307459d8bdd250e0874464477f8e56084c091823d0b3a167c59d8c19183a284c0d182190efe2f74943839f11931f4c3c1806903951dfe11e859d0e562cec10981230ad21c8425784630b3a284c46483a10b421c843bf8825244d1dfe2d0859d182a05442cf8c19034601a43bf48c98b3a0d24571472b8e56084c09e8cd5047a16742d08727258e489a395c23d0b3a29ea2e6c36923a5084e2b482090402084c0f28c89047a167453d81c7038a31b2231c23d08c5084e2b487210e32084c38144638b3a2e3222ac5fd15c5114e2e485bb0c55084e2cf85a3209608f42b4872b0e42084c2d082010412177c31581e70b92184465c838d09fa322426e82450542114c68a8cf3038e295c51e826f148d114e11e859d0b3e306453d8549038e345a1e5c4630a39092e666941c847b484c4648483090e348490988c90916120c2e6872b0426083c2ce85a10e4e167c2d185e1047a311c1228c771a6649846aa8c9f19ea0a8431592c70b82172420b8011269a13f489c8fff1aa607bc2a4824b04de2f4a125c5a10b3e2da44f5853b16cd08f690988c90916120c1e58ce1078e1c64393859f0b4631dc90384191aaa092c6ac86d50bb21afc4678d530a0e494c6448d01047a197c6ba88410b6a114c22a8c28919f16842cf88ce8497137412585051aa61524085852116a2409a468c44d240d233e2a492229193232468f848d1a8523264648d43240e124463a48c9919e17246a1849118ea23442218d3101fe2322468c5cd18ae350c670859d0b4611341f98c4704c635ea467c5cd0bc218aa2e6c8cf0b9a168c2cf84751985233e2418cc88b9b17042e485cd0fc923262d0859f249248c427e8d470a42352a463c0051fe123162ec8ce68fbb197432f8d2324a633ea2bbc57721a11dee9f78e6e895b0d5c2569351064e1c4c3bd46258cb21f7230fc61f0c4a1752461c6210c5221fa460c36527b522fe003800f013201e40c88a5c917b00bc8b148bb855220ea45ccfad231522de2c69226916b0384072885a903343c416a47ed9032058429746f5836e1bd4878838b0c3607b43f648b3a5720caa457c82d082d22b6276852e91571ecc0ca476180a645ea383c1b7224d12be3a090b681e7220c0f240d381a6088c054910b08a203cc38384af0ec122a612284dd2115229e76182e31d29229639a87a0914708a43a081ad1fc6160485348a181ca00822a3c5471049227e1ac9150913b1634381489b816202dc3d948998afa06b43d8489789da46442bd933691273eb425e93ec912313344c248318122467c8488c9e903314b48c586af05a114fe2f3843b0c0620c440c853e892f024c01b84970186434c2f0860f003a18aa3d4c7a910a9223e0479354911b1c9438b86d6911702cc08248898bda4482006c00d140d03de00680f688b3003422c4473801a11ca0dac00d036909260068248910f00349c24885801a411a441c00d2279220600691fa90ff00349bd4139801a04e243ec00d22251a3e006868e90f700346834879801a4ed243bc00d275121d6006932690e700346894871801a2a1a437c00d22d521b600691e490d700348e64869801a473a433c00d23a1217600691c090b700348ca4853801a41ca40fc00d1fc120260069168900b003456147e5801a42d231ac00d0c691f0e006905c8193003406447bd801a3f9a3d9c00d1fc91e260068fe88043003401045d5801a17523c3d221173119be24c91f48aa319bc2a884fc8ea325044b2853712ad1bb62fe8eae8d932db46c845cb80ee48222dfc5630ae916f60128cdd04c232aa275c20709d5130e2dd84c28b333f1c6b8459781a643d20dec5d10379157e2f8880485870564a07415f82be0b0a2aac6a7103d11c631e847088db044c236454b81fa331a270c00d05120bc485544c38b864d2a165c4c3142d0a3e7628f8a837b1ac416541a1867247ba00cc7372631004e17880130b320a3c13787868027068412182411b1643bc14786ed0026068487789348027004c0d08019017616f200cc0130b7e173427081bd051e13840d090ef0026090c1208d8b003217343c4801d08f2447449085cd003211e4178824104de0e44744854b125913860d0823f051e09049f790ef0486362c17882890c4e0ab43a08555048e157c2708921072a24222afc1a1051e090c1208d8b121a0e549d288fe8aab068414782430482362c4618395274a2302147c1a121de23a20d2c0dd1fe9004e3d9859910121cf40d082f1047e0904009886b10da09bc1ca886f09c221c41238e688027068400990ef1195004e0d088090e7a08a43f28ccd0b320bc411f82410abe0a3c12385cb05e2091c121823f11da239c2cb81a500264b2c46c82b91cd5004e17880d10756004c00580790aaa220a147c2f101a20cb41d58243047e1b2447688e711b6165c0d2882d0ea2239414788828d930e5436492cb0ea223fa364c39505e209bc0098241001601e436484e1111601746c846c985e2034419683ab048608fc1b789071732221c4168597034a087c02e89050a7605448b9455f83421664009800b1296157c2ad80790d92236c1ca88fe8d930bc4121823f048e1b2446c8883057201746d546c985e209bc1ca885d110d172e9f7862727f916660d082430482362c87789208aab087c4a8837710b9)))) (q (q (ReplayFast.packedGroup 6 0x852086c0270cd64a82083c0311a0501a625e915e807f009c11f86f70df6188484585d4805b176433e92330c09009e01f802d020e336c0f0802701fe4182016c02d191100fe69d802d820e336c66a802d0e02339a016c03f005a338408683e30fbe20a4034872116b10436664803f0902041c16e8cda8217091c3fb403f804e041c66d87190b421c9c2cf85a3007e042c930866f093e13fc67086d5021a35646998d431aaa354c35f8521182e30c42288c24821b1c6401f87270216041c66d80270daa127c01985e107e201642ce85a10b3e33541008077244e043411d8c2f05c6114410442e3820e336c085849f19aa16842ce8719007e1c9c01386d5006617841f8820100ee489c086823b098a338446285a30b3e19bc255853f0d7e354211dc59d0b42168c611410d820e336c085849f19aa16842ce8719007e1c9c01386d5006617841f8820100ee489c11d84ff0b46167c3379261021a121463d852118e1080666a8719007e1c9c085810719b61b54670849f0b3a168c92482010d7e0afe8d58c1e8477042c0838cdb004e03fc2c8941c8403041c66d810b004e13fc930803f04023502107cc330992308a100c5211ac90436013805924da14846a3410b9a4e042c2d185a1004e10648db83dc821700fc69687dd00d2042c0b58ce10bb21afc33e8a750a89042e01f87190b3a168439385a30216308c50a853b0daa30b2085cd21007e34b43ee802700d2041c66d87190b3a167c0868ce91a3608e482d85e5104e33842ec86bf12ce19f461c88410b6a115c085410d820e336c255810ba4ce347a01fc23b196d009e0838cdb004e322428780271912313466a8541021a01a40838cdb19ce1c84361850d25a232da013cc4d19aa15040838cdb024600fc013850124a60b8c6734027989a043466a8177007e32dc01381230a8201a466783c70216431c214876b0b5e10e4274403f989a009c66a8541021a05dc0348437199e41dc3b68759102600fc26e410d99aa3134086841d04021a74673420180d2041c66d820f0b3a16841008b99244206542878ce6821b01a420e810d17321afc670410d8a920504656854905e6048c390854100d2041c66d859d0a1a051c2a18ca9196e32c40868029228240042ee87d90fbe1afc35e87ab0ffe20a415f878d23fe19fc1e789ba8a931c842a480691912009c0b983c70ee2211c5ac8ce08a9315040838cdb0a06494c27f82e39952322465b817305c5150e0838cdb199e140c644441d8a821c6439386d5083a05cc0838cdb0a023384034850b196e333c20e85db218d15062208ce0886f041c27f8cda85c71774171442984be01a40838cdb0b3e168c0bb803f23b21d6c3b79077192619bc2408c9085bb499c661423b820e142c66d4069886e339c658806908520bac65482dd196e338466a843504750f8601583e089bb10e42a042dd85d60b74644406980d232b2231c01704f910de083870119b510a665882e105be339c20ec10719b6143c644423d885208f21e5c00522fd0b76083850d19b501a61e5841d06960cb438c859d0b421c9c36c8c35086e0b5c0838cdb19aa140c16e80690873333c2908c46883b0f2c21b810719b6339c20e8c470a06333c19687190b421c9c66a86d90a421b0c57643cb865a041c66d850f07951076196841d079510de67382e91911107666a841d05ba0b5c034cce10d8a048c034810719b6140c1968727041e09141948201199e31a4654803503c2044c64c82d102d6066c92785c3196e416c21a9051197a205c2a1441d820e143c66d42e385c642ea1e5ccad19120b9465843c7999e493464442dd85ba339a11ec521115248948ff41a38062052a095d0bd1811041e0958cb7020e091462381a307ca12543978cc88257068c23f8107048a0f5c2b4812b0796311c66a841d19ce17741ed87df1052196c7f68ce08257041c12284dc824f0bcc187836e8213170487f410799420424095846319aa08f465b8ce10d22497465e841d034611fc2ed83db0fb21d3c4548ccf2512005c08385091912409c2b4859d20de049c0dd928d250108f6084812b24ba32f42318505199e14849428423199104ae0848463041e16742d0820119aa08f465b8511032a04aa11eccd5189a32840848ce1086e068c23f83c7047a10e483891d887bb346c2118d20841349e4936412b8d2246ea084c3dd1912082467081a307ca1064231847f0ad216842cf8cb724fa176c1ed87df1046042493d92190cd248dc2a485728213068c1f284190256494c08443dd88c610648fe4109834611fc2b48cb7195249f42ed83db005a0422095c1a307ca106423f8569191232dc667927d021600b4095906507b922a629090268eff0a84157472f8b3a168c6618cd50956108c5fe472b8c4e3f02390c65d0cbe333c9298ca88b9b17ec2ff8a32847b098c62641a38b3a08f40d18b8d041315a43908719216d068e11e81a308c61734104919b0d1216744a6872f0e562eba397c72f0e42083c38c8727065622a43f2472b8b3a2f3415c8ca884131734231859d047a253459d81a30e5e1c84107871904121c9c53d86890fca0e8467c838b11522f3419593888b9b167c2d092190b4647d42ce823d183215266618549199d118e39087190ad21c0a22ac0ff005e3fc403e4213801e01f20d1c23d04261cac3bf814108c6048c2ce87271676) (ReplayFast.packedGroup 6 0x32a6019942e8d5f1acc2fb461f8f124c349ea86af0c3d13e60b084f89943450c2ea8c9d8d662582649c35506a227c2648c69527e12f3e5e78f47091e3852644c6590cae081c275866b0fca1abc20b47558ada1d52641c5e12411320658e8cab158531ee1d7820086773f6c19d4c7980a6057420b44339ba231e421f84331e6931e66da84311b7531de11d81190a3104be9d9837106da08b40ca812f020931d62e0841698e30ca463c832a98df0e240dc4c6d9ce63672097c12f0072219a634c24100d6062410085a301322102215d16d0c0509fe13f8077107501960328ed31dca10ac6cf4c6787ca489a62bce791dae010c76f4c4f9d6e010c75a4753880a0082304c10111da009c2af408b86aa0d3c5ed40438c12022c255875300851d5e20e820103121d5a5d3c247174d31363d980210476065a032cdd5087a108c6cd40298052475c0324c478c3208223e4c7c91409042e228810a950f0ebc1bf8a86987302640104c3784ee25042d14c31905a4fb48c54c2fa3764db49f6882c985327044e28347139d309677a82651b41286e12b82550b6e48aa19dc33b17320d4450d4c1984f2170430c820904f2168c2e4815d0d71305e9c185bd07c6095a1c2c38509d515462a8851897a7151422b8300978b187431180c914652f0e502929717d5149e293851496d325541934b6792aa44325acc20b03fa065a5a8c09904f913e6278852e815f02bc27c8bc28d9b1cd43664b398a8a152428c488f806a223a58fc13700412bb643f86d49587012c52ec73d14ba0822555c4811c6522160588884951315ec8064a8784022a0e08b88ce851f0a3c96f92e31db519968ce86112606199253ac573018d2986314862112a92506007894094bb19ac20a8a478d5e1f92360c4671fe912d636084b5040128f63b58254946725541044a178d5a0d6c4994a078e7615024fec63b05120bc41d9874310fe08224f5c3e304b525e610483e312aa096a4b4c31704111fb60f687ec92cf252435985d492c7392c98a8ef692c3100c2fb48179746205c5f5495f8c760a2417883b30c460f3a4aec3b30cd641324acce130d7e385a4abc66b0825255635a86b10ba9254e80d896e92a306d42b2494f806e497a321c28905e2190c31f894d88b24bba30bc6170411251e39a8c06928b1b443698208928718442ea4941802e05a249cced10d7e3b3a498c4571fb924be1d987b30f85205e1a08a048d83014c40b459b925e166c7c186c31efd166e36086c51f01107e2cd93f91ef2107c7b1491580aa2452213d207093a06944984425884e371c2128dc0884f24e47b384271ef124e649c8425884a10fc6df493d90fe1b5a49dc0ab015225e249cc42d1ec524d67fa8931a7da1082497cf291e4e1afc791492d8e061c74495c5f7019124a635c85b4924f1c74499492581220f4413b4923811e02fa490c6b90bb9247e2f98cfc923b36cc7298f22923317742ea4917811e4c6a48ac6b702ce15cc42e49139e3a3c7c2438f24892f125c60249019eae24047ac490d84b6220c3de820092170814483c1fd03cd077e0ef81d90401236646c8e48920b4f241b9490382d20802480cf571eee121c7b443cf90fe0f3a47fc6fb0a89030e01b84a3018523f675b84ab1d6923ee0c881890ae523e60c88189040123de954903d08724d32174c2e91d850c2e185804291eb15cc06148f3a0be1b6c2ef887e91e3220c10048ef82260082476c10101f20802475c04525cd23a66f48df51bfa08f46fd48e7844e06ac0f24121840a082c09048e5875e0b1c2b9802091c732045cc48df836a158a46ed18910ad236e08b816891b30ba477548d79caa14447a548d38f1214ba444c88917311ffe35187fe919f115c16848c989922a0a462cb87172213245cb455d8aba185c23e48bf8dd2082245ed2430a8522a637481b8914f35fc871921891132e1c29b8b9290c7211c1004857a6222cc2423c1b3108306bc0104823930a132c57448178a56456a409c09b08f52026274934c8fff091c19f900e8fef219c08247dd8762056c10047c3845a036c10047ab914e391a3c6c56f25d91dc65798adb099226142b78ae8895b0b04256476f88061112235c5c10b6e11ac31586e90c491db627082a08ed7014402682008ec308148248fd50c7a12fa3adc10304011d661bf82008e8b13145a0473183aa0802397c0310c091c9e37587028e431d34867471981320802379c5fd06aa1b2a0e9c21d068a074a36fc47908ee185c2b146d98402220c302411f8d6e059c960811f0042219c0d982008d7b1c942f881a5082505c60b8867f8cfe05dc0b98e448cff36540ba8d8682e305c46d0433b9fb62aac5cc833b155d009e01387608cfb009c8b1466f804e22f2335c0271111199601388be8c4b009c312465b804e4efa302c027254517960138c368bbb009c53045b5804e320a2cac0270b29168e01387448b43009c42b43f7804e0fda2cfc027275d167601390528273009c09c4573804e4d7a2a4c0270cd5151601386648a87009c8644541804e50220c5c027031514fe01390c089d3009c6e544dd804e1b7a22bc027225d10e601391a88233009c08c4437804e2022214c02722c91076013903487c7009c84543dd804e218a1e7c0270f850f1e01386f285c7009c80442dd804e401a11dc0271ff908560138b1e8413009c3984201804e)) (q (ReplayFast.packedGroup 6 0x413f8659054e0aa4009904119c61e2c45d84331832305c38e8a4898332b3456b85790c3641f47508391158d2b0e4478300950f000413f82a9237a3c1452a801d21de3f149a44a4984fe0a9c32b84dd22464af400082a92082338c9d985b523ce2b6c52482551fbe003c2749013178229546288bf294934af43bd8ce716b90f3e903902b199d000613f83cf208208340009083079e0aa413f9041000232ac39486590dba20ea000c0a1243a00043fe8511028248d21e7c27f054e0f3c116930714920bec8418203276628f48cf938320fa066428891a302822ada524c623079e09fc32c86570552004c17d887b14921bdc37486f90192428c1b6822d025e03e408681410a2d2926009827f079e21ec154836d0cb21134335814119dd0f3e13f8435079e1132440c391073e29223c5c6230c3a196443f893d0cdb1bdc31243cf854e0aa40098fad0f1643f49c188bb079e100c65843cf8c46187432c865700260f3c06487e5041219b42a2894926763f2c65e8aad155e2a94434c39127711e2e311861d0cb2220449e86f70cd5159e1c681af119e0e2221ac2a9002621ec1b842fb889e09fe32c86570026040c07d84350c3a188c3c5827f07621f744aa8b6709ba189483a86f7253d09fe21a8077190603fc153827f19663314632427f8f161874649843501f6040c32c8657054e09fc60c933b06fe2a1c0c58abe84ff1e2c649843500ee320c07f82a905f60a3c13f8c6a85f7004c21a80710c3a01ac43480771906324c3c582fb1922080c07d81030cb2195c15486bd158613742da86f723ce065c11d91a30b42159c5cc83bd0b350bee03b80fb01fe040c32c86570552004c100907d1fde062c0ab90fd1006168417d88891f963f6c75086f7190229523c5c6230c3a10d403b8c8301f6040c1538013031e31a43c583b112aa31143124c6980e24814634478b886a01dc64182a70f1610d407f82a723e21dec009810301f601ac0388077190618740c48cad19b60a3c67fc69516b933be31186590cae004c06487e5041219b43dd4cdb8026063c03b8657188a2b0a656cc910f160802649c43500ee320c32c8657054e004c30e862310fe2fec37b854104121e2e6598cc5000110d643480fb0206196432b82a900261e2c21a83b1195a320c9588bb919b60dcc30e8623178a25542da85c30c4a13748f386f70dd206e4169847b040240747e58a7724ca2adc6498b1d170d336e6568bb9256210d41d8886901f6040c32c865700261ab42a085dd178a137437b86e903721b5c23d820114ee059c9328315029932b6081886901f610d41d880ff0cb2195c15382a90026328430e8623178a255431285b509ba1bdc37491e72246336a650c01310f511ae1d887bd0042080408d832a886b0a9c23592b1233a320c8f882a90f160dac07f8cef117610d2635cdef1d0215c61408ea088d71e2c07d81030cb2195c153846b233a448c04c8a87211111ae08180730f1603ec07f8cff18d622ec87e806d054e47c4154836b0cae004c401861d0c4611ac6549013194215c49138ea9195a37ba235c0ff10d21e2c67f810300e603ec63586050cb2195c009846b16721f9267fc2a90f160dac677c01311e71874479478b90d203ec081865700261874311878b0762255426e86250dee1ba467792b1177206e4100843706060c441804cef8f160ec430e86230026255431286e90dee195c2da91e7054e13748918659178a285c43480fb01fe040c1548cdb8762336c7d6918b19de200e4018ebc99df489c1de8cfc99b717dc4b08443021a144a3c5c6230c3a03fc32c80130f1633fc6354cc5998a0092635d205055222ec1b88c6b1a0a0a04677478b854e47c4311861d01fe1964154878b19064ac48ce8d0111760dc421acea311760aa41b88eaf054e340c21a877b1d52336c6f74d039e46384c1408f0e9a03004c67f478b85520f3c311861d0cb2195c153801300da095467f83710f1611aa2b8cbc119222504100446b85520dc445d8cf101f603fc08190fd08d61dbc2b8478b995217dc34e871d0f160c0a2b8c579244e3aaa235cbc123ea15c4359846a99ff1a4c57643cf8c46187432c865700260f3c06487e506e20824336866305f933f66f88eb909223afa648c1b5102521a607f8103002621a40358071027a0922434c6230c3a21a407f81030cb2195c15382a9002632441b98cfd006216440f4886f20f63f5c83a8fd51106320c2d8912316d2012c3bd88bb163a15e45ae4cfd81fe33ee2c881ea9923051c94981eb040e1c047d185b506020c4c1b846958d2a32446f94cf7890238d2434c0fb01fe040c32c86570552004c434861d0c4621fc67b91d306d6150467cc6f70da933de0098cf58c46187443f8c2090d3004c035807110d209240f4818f030a3f4c36e4cf3860246b416a4cf187fe404a675c409202533a64e58ad106722b02673cf051b463386248848d1be533762488483091a3892662ccdd198a10c466dc48f16b9240e20e890299b305742f0902b032933562f0844e99a708b4667d3b3032933262b58bf2998f2bbc2b58a2e998711349b64cc190f24eca65fcfad089932f6827919d196f003c20b4cb1a7be3aaa656c4851d4d2e9e4478ce296bb2b5c5d38b5c8b3f167c9ea85d48857176c2154a09921e324c1a1834b1411324e6498b988ae3026c4a085710401) (q (ReplayFast.packedGroup 6 0x4c44d44518a722d12149d0fd00020aa459390fd0526114417d82a9054e00042de86330a4a278c5a68afb16620ef452087370e120e7458692f5160d14962de8001055227642924633852616f400082a913b2114400e8b4d166218046358f488b7b11442de4293a1fa0aa40008b271942114400082a913b20a9c5a68afb13c6149439b822119be0efc5a087cb0c6603548218293048a091c7fc8b0c8fd72c1c1ce8a4088a30aa40008c9321fa328415483710fd61adc1b982fb08a204cc26e83bc88a3328450182a906e21fac35b83b106e6000439e81330c4e007410492fd0dd24b345a68b3b16922d04598860108a23ea2501cca10fd60aa41b8816707620dcc009873d026642745e248f1844e03ec036807311e11fae87e8ca1065a149650182a700022d3457d89e3168a32b439b82210d420efc3e787cb101a213482185250fd60fcc85f9013168132c639e8bc4995f34346d04cad969a278c5a287370442054488a4c93a1fa2c9a0a6c049029931e637b820898cb089c05d810498c3178424a83f10dd2001c4104c518d223422596c35b0a821bdc27146dd9b863dfc21f8f7485f731945968c7900e201dc36e82fb00020aa41538c611616056c99c8c511926107a630cc7900e201dc07f82fb00020a9c0758f211c163c9c6308f1d1927108c87f85b71903189c1f84c7981fe0bec00082a90dba27647058f21054e03ac7938c611e3a32a421191f12316280c7914c618862123c01585db181a1f8c3af80ad245e0224786861b1e3d2cb617d8a768dbb0bec36e8a779d423b041328d968dbb0bec3a182a7084643fc35486dc88473a8473782611d810bee53b82fb18c20cb415482a700022cb41228fad202610942114b2d85f646f257cc737077129de17d82a718f1128601b84a1122d047e1d8811e88472cd45908af9165a1cdc85f904507710bee17d800121fa29dc2114c6b8c4e4bf2211cb311d72108c75e4a7785f63184154807706e2462c5018ebc85f7012c1538fad020631840008013055243f417d837306da01dc03883b11d7a047c42b42fb85f643f407d810318c200040098caf1d723af48dc885706b2063c7f78a7725222cc42e185f1085e41ac75981190a0a21ac18081b305a929de53b8409013621ac08d811d060241ac33184e485f70aa4630807706e20ec422180730832012c1538fad01f603fc08180130c923af47598a0311721adc0b382f508d60804761809b1cde3b0434a85e905f5318687e8c61054e000463c91bd1f5a10945984c6198d601dc87e8001195e3af475c8c611662108e21d84231ecd318603b874318ba318463eccf9041106be0d7886a98f311347d691bc98d731ac1d886ad0e8619b436a4c6b8552004c67a836a8b2b080c46d8595060131960008c49a1fa2a7a594c0251956097c62445bd8b7a1e2e009878a96231f7404d886a96172c2c5948337162131467d68c7c983325542fb49d993b22ca41a789e693b30d441aa89d88f4b091c18687a5217d305e35b84dc974f091412b83e3804a0f8a5b6c0d701b2216a52dc82d1f5a296a1e3c5c10b921ae41e3489b9ffe226c9d9410b96762bec54f8b0d1682042c5a448b9917220b25b2c44d18f20652501c00121fa07ba045c08b14060d445084aa79f2a3e3c7144a8792aa4b6252bcced27950006313800090f30914012810111da21e451e49619bea0a04743487b846a04122d6c01303d207ac0188882885737fc1408e8e87eb080c04f87bc85f71afc215427f802e026c48140018cb2195c15382a9002609fc00083b105f617841fa8101240e16b430e8bc510f6255426e86250b6a1bdc3748cbf01f204041d880130bee2584203810d0a2e22ec5d387dd077a46f4219d3df1d790fd617d85e100020ec413f8657054e0aa40098ce3086640ac1f89293000e467430e90fd20fa25542da83bd19fa2fcc1fa8fad084910ce13f93b305f6178400083b10cb2195c15380130c3a2f144aa84dd0c4a16d489186f70dd2479c65f843290d30e6452544338b860f3c4b0832906564864260880327be0d64937851687eb0f3c57142fb80020ec413f86590cae0aa4009861d0c462f144aa84dd0c4a16d437491e7257a10cc12e82fb15b62fcc4808a55016202dc3de88ed07ea094c78288691b4529261c8839f14ad22ee05880b708d521a624684831d8d10ce13f82a70cae187400080130c46255426e9123257a0ec42da91e70c4a1ba41548ce308662b6c1e78fad202647d45f98c5123b62952219c27f054e195c30e80010026188c4aa84dd22460ec42da91e70c4a1ba432c8bc5089233c47d691f5079e1a5457143cfa37a01469ec8b6d05024f42000c27f0002188c219822d079e014221ad07d0b420c02028c8bb04fe0a9c21a8433048a0954012805110d2202245dc27f257a000445d90fd15b522ee13f82a7086a467c95e8433150e41f4434c88f20d110d6219822d0c3a000413f82a72082338c0828a3d21722d9495e8cff0ef510ce311861d000209fc15382a9002610d4219920714360fc482090fd2706001c3c58dd9233a22ec77f8868886710d430e800104fe196415382a9002610cc8cf8101257a4214655878b10d24e0c60b8255147a1bdc37c8011111e479c85690931f962e1a434d085157a2b3455389c715be088439b83bf0f9e1ee48c182b7267621a45634433886a) (ReplayFast.packedGroup 6 0xdc414482f114c204cc4e692d91f920a8225bc6f50ede0ab415a8073020603ec07f837306e232a40258315096e29f61878a7c896f0a24178823b004217942538503096d29f69e587bb007d24065b784bc91e327a49bf46f58ede0ab414482f1056a01cc08180fb06e60dc4654804b02661bd41508c9f0b6e1a6c4788301105a08ec9a08c4b004123c618881171872080237ac3710ede0ab415a80fb02060dcc099845305120bc403980ff1952012c48f8315052a15842da8ac9040223c46c2823b0a2606d401084fd01360ff437a8a7d077a240253ecb3b1d7229f471d82811e251bd615a80ff0dea35ec60f8c1d0bfa0ef4760428581560a12624c3ff08ca17523f9c20318911dbe1b9869d0002012c08385eb06e232a4482876f0632059c2a886248edf000465485190a3a17ac3f98a310ede308a678c5910a3933be25d856f0c7a31fa5bfc739180d2d1e5a39226896f12dc7d64b47a70220042628b7f185925260108117822e2522294c529088918de64e80c88bef18dc2fb4b33847e0c5436c49c58d5a1b52197c9c3065e2712597c355165d2786558834d138d14ee29d89e1168e279a4f0c5370a7a278255dca97166a17f4599434986922aea675c32b0366495a63dc61308e92fd69be8669177b046c08b8c7b059d2ae65cc8ab9156217f45c44ab98c022ae2572cbf5177a2b942fd8ae6958b184c23d49f7866227fa199c90f06662b121a1c34906860cc44fb4ce795464ab44df46d78e761b5a66fcb99156e0d544fa48bf8e8222fa30bd33f0a89184e3098616929b184c320894c8f0b1e1450f4cdda7ee15ba244cfab091238f2570cae115ca13344c14c59972e50344cc4c2985c23a62569cf9715a63ea256ad1b7242219040d24a09941230a456a835325b92b5662c8ad499b7281c1b54ccf8a8227aa662c55510a60bea65ec725034a303a53fc11314fd047e08f82431059224625e889099734abc1b54cb38c3218544a24b2f867e27ba596c3b10d5a17724edc6d31659195639d8ac90da9167e32a859e8a772cbc4ed853b166931a6634861a995b38dc7d3848b1f69324e2fe8c2c99131cec49e4c6b8e761c0a519c3b114652bde7bb8e390386397a569c4891c75284e71f81c31cc5273609985b48ac30ec448f8ac9279515662ac89cd15ee2b4a2acc5610ab11f963f28a1298d3469480247c38c321f0c13e4c11934e30442668c1c951f173c59d4a318af613f2464ca6f11922a2a0a6c01300f205342ea42fb8e760bea2e6c5cd151e1804518489195e622445744c5790e612fa5facad717ee17f45fa4af786a62bda045c08b26692f462f0849524112b262ef86fb0bba18aa10dc21b1a1529f65e88a7d0bfa2b22625c09d0979121e62584871d9a122c6f94487890e12246ff4c4b9bee3b1c2498ee0965b1b442ee84588e1b1d0c3868b2c989307ec0f1403f8c5200fa069c4c701a528de26290de8493004c1244139844a04e2440c881146d20ae2f8882a91030e6c440495f8c3a257a541c20d15050bb639b82ec8987172426147db8cd21f6a620c7410e4d15de39f857682c30584620455f80a6157a611c6230c3a004c2ea43e3848a0f8a11cc0010555000e11c8002912b22549d048158c1e2052329c7350ca52f9e35b92c090df004c437485da65a2172402c01310092f8625e8fac942b131c8d58a1516ff14ec6114b699e8a384c2428f3e96934074127931c93b3001c808421793b2085a576ce8d18ae3b924b3c0950132062a46cc8d91d51084e00382128f931f244b34acf96d208fc1914aab989612442468e1a8deb337437a4aa7954e2aac1a3863315cd2aae567834b17c12a9e559863316fd280e2e0800f20791f263e4834f06aa2faa4b3cad115ea0d4c4e5496597ce3a8a43ed32d10f9246e1a28a1091372f3c44d84911c1922564b293871129205e48d88169293046c100489f8026219a44dcbcf1e65206e6e68ebc8fd7206c71f8fb5091e3e623f2c53918291f0e1c083008f531e24298457d844e15f40f447098a2a046493a45518aa2147237acaa71f1e2aaa2dec6ab23a513a6311873d0fca03244a4445192ce082221ac87f258d0f564c6822d0ed61f0c81e438f90ae237438e896685f721fc63c8aec85531dac81e42a7816202dc010429380261162097c1651109042e586824715f50076598845113c500060008c4921fa0072063c1d519c500761548001164e0bec00080c70fd6031c0978293045a0bec1538001003a042c1d8815b160e0e3c58d9139035641fc21c84e925fa035c07d8b9b1e09031e099800105520bec65080c7025e0f5459883bd14822d3426e821d06a21cdc300869f1f990f5609780c719420a4c116800100260a9c00e813b07aa3fdc5988afb169a2c345a08601048e00643d490be825f031c14982a700ee11347d68cae818f328414980c70002215c09782fb0b7a1faa097c6cf02ba08b400982a70266050434e889f23be065c8f880fb00d6189c6348c830fca0c0462285190d6633ac2fb920b19120e32063cca10b7a0a4c17d8001054e01dc227844d1f5a4e0c3f5873d00260aa415381330c4e0d64097919f006e32e406381410d3a023c3fe84348b7b0a4c00085bd10ae057409e85911ffe03fc0f5463386860d445cc45bd8b7a0a4a085c01d05f60a9c0008b07071e2c6c83f86f525fa042a2dec0770a4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d4328412d8b06060c0968ab727be2bd44e58af315a22b0439a839b15f21f3c3e987b90f06460c15b82b915961bac8cd8a2f21aa2b8c0e781d115de15a427681b70ac504b60968ab70306272c6668699145e0e8486a8ae30c5624743078348825b0cd42c18ab727be060c4e58af315a20e6c110814d21aa2b8c51b812d15d10cd62c18ab715ea333451783a10b350cce19989cf066a270a199c34d06650d26287851112250cbe1a4832e8687183c4b8433786860d3c4f8833713dd0d3e1a7833d16e125c643981a4926f142480b48418a0a113a40acfdf258a4d4a336d15727051406288844e8307140455b866d0b0614046ec8183165919b62c18bcf0a03060c2c1850111c63aac5cc88e3187514062c18501150e3aaa280c1830b0619b48dd850110822824487834b066220544ff901709fe140c152834b14464dbc2ff82e705ca399a280c583030614045088937174114062c1866d237619fc9c18503189d060e2c181831bb22b6c6388efe8307160c33685010306238c6124183921e24dc1a5833113fe060c4f089711b41060e0c191ba8a03160c3368eab2376140462793828cdb19b46258c53141a31546128c71956e2f2e5e589ca98ab28248dd8dd911c620549c1890f069629dc1528c4f14460b9428485ff1c99314e50688411dfd28366258a0d126f24dc4878a11069627ca506c66d18963aac8dd8dd92706313c28481711419313e80b8fdf0a5a14bc2f992c485570eb41554c4b8d2219b261cc4b304aa3eb412b816527a9303e02e89a2908321046ca4be3a5c2018c2ff8dba979f37647554a8793c22a1a5e5c34d15e92a1e487834b1b4228444b8c06112e1274e673890f13ce0d2c4e949e1921e00041a58a11144617fc77a493793c22b7a420c43d1d511a5e06d93028cdb2f3c49b869710822f3c33689371f963aac54391bb1bb23ac475082eb07420e547228113179629f4152814b096600e40f68512979736541578eaf27062e842208295179644e45394bcf926e210466f8b2d1bb2243c1a58971142201846d382e71b2d27de08d838c9083000449b89f714863aac8dc93db10812cb675e82e71ded24de49b8c6a950f3aac5e1839b1d4129f63a58a7894af333415a4a4391c62ae47a74841908237624fbd3db1411226e08b82d2908329dc1cd8bc28fcb1f945f94815a376376447184b3121e0d2c4fb46c791362f3c797469791c63aaa336c96b1b29154e269899889c73ae472482df1d3111f643984b887bb0e241c5827310810ab61d292d881ef03dc155c3b3029b205415540f7829a020432592b1000203ec15683dd06e211f435b8167231614c40258ca909c603dc25e84e718a911f61ee837306e205340408001055a03ec07f92b10c960cb434e88430266154c52b82a1234a46ec02c8c8d0c220b0496c854f08fa0c04530812319061b1c1478a4317e5158683c84bc87bb0f7435692c687bb0534958836b0d2e02040998bb901f6040c00082ad07ba0c043258ced054200c4010804b234a406407f8c8d05de320c5e0828f0d2a2fca2a9c13318e62b5484b92d92615138e2718c730102000415680fb25624a449f685c118e24b5a271c9e90aa50f7639d90ad0b420f7410482a10d560dfc48144b78f0a049446442c5a15a1c0a0a6c2c5096e138c00082ab029a0dc42f580130bbe19b418b89550c2213dc222803309c1138e2718371058a0dcc2b082b50026177c30881331839158616284e318a60dcc1b882b500da03ec1568133054229f42b044e389c60ab250acc0f08d51a1e7418c4f1cdd138e16286d10da612dc22285e305120bc42ee8c38829b1b4422280330bc601e40a686870cd232e20a6c079009217ac270801310a62514150861902990b16162837309c6312a413c02f24a21db23a1c4d3273d13065f1899e86b728544a942c5858a0d6c62582ab0cae0dc42f589d900262cb401985e100f2138402482a10c222a1c13e435b86b60b142f58013096e312c3a18827088a130484685e1006621fc155861109c213da625c2c505691ce635581330e7631f2388c4c51721198677686611d35122e2e0908d09ed0b1607f82c50b2221ba162c4b700020b14009807300da040c07d80ff0916327c2cac5e10889122e1f28c770042163487642c5896e312c1b8918b0206312c1b982c52016452c38a89cc858b03ec25b8c4b06e6111409984bf00e601b400981030b2a00841b880ff00b236142458301058a0c44189884f0b6a1c42245c3e500020cb409185070a1a42cc8fa86c7077a3dd47b48e1f1eee122c63346c78d8e4d848f587391879312e00080fb00da2cb497783e5055a0004150891f0ca92cb625b8444902b0004156470d85e6130a2cac23b022e0c0225bc4b700261c34000859506d6205436985df165a30e666282ac981f005c6758200902b12dc2ca836b0d5a2fea2cac4b70d2e12dc1ad870d25de3f7c07d800100260ab41508611198a012c07d81031fbe4bbc00082ad0542184431483d30002195439d87030d5632f46078c7f0b2a35a23d5cc870f551dbe2478cf68e1b012c08389d9096e32a415a82ab0e86195c386836b0d2e20546848827097a105a25bc4b70ede0ad48678715229627341b942c5858a1eea363cb4726c21b1c4004c1d8df61bdc51946f58c8a4dfa25bc76f19520ad407f80fb0dea12dc15682b506e6) (ReplayFast.packedGroup 6 0x4f6c9d9883b092f2554194440f91220aba033c12d00ce09dc08081711005019e0b892bb00cd0cf67fc840f24ca17c4194425fa33a200a033c067025a05c40af8101092e097c19e813327b612c219ec33d0c220a8c13c844f095a0b22033c15f055e0a240b8810100cd19fe64f93290541140605580a912e5019e77a8dfd1b423b2c0338e78892f36e47a78e131e023cc4033828904970abc9ed814c80cf317c033878f01521f82080c15f02e23344096867f047e140401b85e1240e128c24b84531d56092c08093db12e2113441d89152149092e12582b48d03113c56d467f82be140401b85e109464ca441884b1199a4f6c062450182e24aec227832515b50cf6227808a84bf36f412f833d1b5d12ce322867a82bf05cc0af425f84c2097c6f0433d84ca097c78442c98592271a0afc171025a057c13b833d10050c966128eaa8583004c259415f82e204b40af833d0cfe1a040a6868d1dfe20ec7fc863b1f42140415087e70e2a0ca41929265058215823f3c63b0a020a847fc80130bc21844519895518c20ca425e92648d1b022c75546818e9629e434092b71dc91a066578001130228ac0528dfc8cff057c0b88caf27d119ee07382a0867b0cf40b887c91d550cf6000874b14f24512164cabd06822b7a0afc1711d561f24096815f089e05c422685e10cae0a943a5801310060f14891861103f20b242ea85f109b9057e2278171025a3aac0008037067a053441d863b02be1384150809101850cf6000874b14f20cf2280cff90416413435a8328867b0f940624175867a27b4132825f1c0d05c60b9817500260aac0b893df23764e0c32b8659096711342fa8bc51fbd09de14a85af029a12b413c8a0304ed05c60b884b3189e141c34644b3a70605cc6ec82ab02ea004c32b8c9d09d105c633f82ab02e605d4009867b189e05c425981730b5e3f7c2258dd90a12108410f862f181105c60ba81730cf60aac0098171096712cc127863b196105c633f81730cf63f7c2258dd908421a040b885008d0316bc10f467f82e605d433f8681189e141c0ba81730cfe1a04627868d825a14141814681806e000409693831bb20fa41f2894f018a4a54046808f028e0c0c0a380130d1a142c31a8c950542053233fc17302ea000433f8c4f0cae196422784ed04ba224c25c8cc30d0220ec75486270b311a060008a79054a495412a467f82e619ee9c1844f1bb10d6e1ad92268ca32b6c4e5853915d518be36186c51df516be14a87e68a0327e419f8a1089f3082433586b889b7003c0dc876a8963053415a80db054111a650785fd14210d268c58814867b385c6be82631c090cce11482b4843f29dc6f782811d01068608b82d482eb05cc0ba812d03421f2410f817114420cfc4fd84ad1402333453b83991375087e10f8a21067e27ec2568a0114ee0e640a389ba843f0d5419e8bb7095a2f5c6668bd514ed06860ba81a1143e05cc3768a2080bb017410f8d0a834305c4096817502e64e0c1998245028e113c8dd8be318124b845378c4f09da17f42818c031b763d446078cc927b618843148bc3029a2d241cf81a117510cce28685e10026051c2838c4f23764e041f2862b08a61b9c30784af271e0ad4542817f12e21f445a3883324b6193c3178c92850f4b1429941838d0216bc33d417797c242920bac17327be2bd44e581830d861b141a0817702ea363456089371bc5060e57989cb02e62bd49ef8dd9025a1a7486a8ae303064f6c0998ad1136208845748b1509b5060e4c282b501523334062833482e72864096414982922c7a096c58302e6274c755858302e607bc4e9812d0002060c227834907ca3aa40e8cb3b1322131c5a04173825a160c0c181d102e63aac504844d08d232ba0b9c173139507460968583050e28240e882a506660d2c59784b30f0d0cce9ef8ab709660cca234c2a51f590cd64ac8e18850f05cc09680010306074422689cb27063eb415289f512de28141cd873708d2365475480ed050d074619a81738b0605cc48781d1069a2ada0e8c58302e6243c57a41739d5604b42c184b103a213e40968583030600044c293df089e0d241f28ae915c6131c7a48db70d7e05cc46b44f989f2074609680010b06060c0e8938302e2454c62744f98b062bd2258ca09121e4f7c55b8333054a12ca1a4c013229218e41fe84bf09f2111c07083eb004107469ef90c512a504b609689e3025a2d2c2c1812d13a63aac2c1812d13a6060c0f78a9f2706313c5a685fd069236ea096c1d1025a27d21a7c1fb210e0ad2096c1d1172e160c0e88b99025a17f448781831e9e4e0c6dd8787189e0d260b991531cad0746096858303a20d24487834b14450d260e88583025a3aac9c081830692288c9c18ba11082313a1a4c1d10b0604b4755938102e20d249c18ba10a12313a1a4c1d10b0630f20e8c583025a07441a5890f1441074609686ed1d56074419ac583144107460e886ed0259085607c821483a319fc0c18501025a074466682b5029a036c6328ccd08a64e0c1d2913924de3f2a15cca37185907460968b290b06060c0e882b5029a036c10a8def151a02ac86a8c1e83a336542c193db213504b655b858317963aac2c18ab71796160c55b93df030604b42a684b323160fcc0e889cb15e62b44574839b044228dc86a8ae283a30a8c57a8af315d21cd44c284b10fea)) (q (ReplayFast.packedGroup 6 0x2a1e1d782cc8d83008407086c094ef17c489f440f881e40f2527c513149e13f22cdc1db0b35299616686710719297e0e381c91bc9293e9c9851c920f12fc3b089069443288460384d31345292631b8450945b0eb445f857b046d288e60e837081cb12ec25c80e526d11d0e3a18c10940708140fe81e29387025c5e044eb86220c4c170c38309d60802131c9c305c215b473582631d3917a675e86bf1d8500b62f4802c93673f640f6851493573f7c5f890a48e871d0c4d584c513652286501820881c303844504a219f0e2fca50fcec9092637e2508c8e124de25ca507c4bf01c22082506d3b3045a04145b6819486eb1c5c1ba4087810e3ad236cd1bb195d094e00981eb1fae3f3c0a291c704a61b6211bc715046d21de43b81948387070c72648b391660db2502d3dd23e914c64ae853092e725cc75c41dd83ba075c1004a0387c6191a4ebc73513ae1b32500d2a90ed927fe04f878884b33f7c12c8a3293f73e442428e2a93f3032438149f18ce2469a1c1c2010706226a4f7c7bd065518de38f863693db506480b836c93c31c544f0464f8bfa193a4f0c71d0e4a11424e9cfdd05a2055c0ca49cf83d641ec93749c7a54a2a0c0ca411d823a4fca4e1cda71df6098c73f456d9b4e0b846c9421b932e2acc5c78b8b0436293a1f0c56d07c126be35f8e00810f3b646fa80871d0d22b629988ad0e3a31ba4c5c36506ce03da4c0c51903da1eaa4b9cc291dd525be75e8ef705c23a6a4aec71d0e4a1ca422848138c1e204a4accbbd05a124de8d28fdf096524be1ac835701ed24762598fdf194d246e33585d48aa7154c5c649159d7e391c0e28df091c3238475c4913a5de233c3d545538aa62e5a470ceeb05d6392246dcbc1090d22a67ef84448c33076c47a446384ae0f8c37584628b4316dc2e085c324de2d9a231c245004a095c12a8a3d07c6003c00888a8870318641c084630b411386270814c91af292452f8a6491271e3c571417182e2264238ccc1f0a6e305204ac0950e31224605e80b50f6521ee2b991709083044c2ce4815902a3e6a419c861029920c62388cb6902b24ec4d745018a0228b4052898280af059402b47e78fce4d9c48d8b9880af039402b47f5a402311c60047e7a7222f6a3f0c63928411e3e26889848f17208c56d43f584160fd20f2c1fd110e07923acc097040118d647f86f70cd6308a319c6350eb218cc5024759869a0d145f5468d9472029c4c5466d91b61d6231acb9917020d4c4fa4633868e28822cdc13503aa009c010444b88962b8a29fcea51d023aa473680431d4d136e34486990ba91306470832e87f70bf41fd8302866f13045ee4287a3160a1a160c2c1159a2ac41a38ade865f0cdc19791f6895b2bd45688347156d112e5f68984881f004426d43d59e821afc7a1433d8bfe2d3a02ecb3d00ba2cda198d05705690c9606d887a825b4fb419e406780ce453c09641b1822e0b42096c06720c616148ac82b480cf160c0968067153d066e0ae84510b3e1c940d88dac80cf019c0cc8141027a0c94096906700260f54161908310b6056c0cd840f23460534139907c8337019c0cc8141064a0f54841815b0676057409e819b025a419c37d8fd9066242244228eff14aa3c8a1eac01300ce06640a08131027a0c940cd812d07aa103c7e582b5029a195c30e86230e7a233c5e28955049e44021eac01300ce06640a083250df61bdc2ef868907aa0cec15a861d0c6a28ca1eac325056a1a2403381990a221bdc37d812d03360c941ea8c230cd6112c4228eaa87ab0504098813d0d9e0f542078fcb056a195c1698c1705a1103e5cc8a27155e0e7c2cd43d58d9e142483586b30697308c15a433180024354229844f0bc218ac2e08920864b1bc4033421f965a3aaa0ffc22f0e960f120cdc1ff041a066a0e6c24d029904b609682ab00ce073461f906d27061e2c15a82c30e76333a0e6c12d0556019c833822f20661d1c836853f270505ce8d28fc0825b04b40a69383052a004c0b980670332073401c85e1240e40ac24a88772106451a0e6c12d029a4e0c14e80130556019c0e6815b049e420c65882b4839b0c94096938302e6019c0cc8fdf039a2c2c42b8b1d189e0504581850903da3f2a0e6c33102e604b40a693831fbe0a5414781cd043d0cc6033906703320aac096814d270604f40098035066200041ea892f016648fa198c12d228e0312160c63317b60d2c5be412d82e60aac0339067045e40cc81f819b02b204b49c18fdf147a0a8c0cc8325234a05047e088891d520d2c1988065175905ce9c182ab00ce419c0b983d504eb17d4226417382e605349c1829d05560ad432c82c0842f09d4150417587ca0fa491e417380ce40cc336412d854a09549c141019b3a010c6c8406782ea0c940968a19020205cc03391b903de2a7c5a582b521aa2cec0a68067042e4e0c14e89b10e8a3aa2080c12d1432019c54f810100ce07bc54f938318720a8c4c88173169646e422783e51676134c754417580ce2a7a0b9c17300ce0c9454f4173825a2864155806723722a7c0b9814d0c761964160938282e7019c8dc90d5167600044c88a9f03de1d2c1528a79187203140ba8171814e29020afd0a512ba13da080cb4d06aa278a033c17302e20404096806704ee200a033c17100ce0c942f0810102be004c4018eab0c22327c24a8ee5081e) (q (ReplayFast.packedGroup 6 0x177c37b86fb041a113c00982b505560abc0af818f00de0d7422285270b9215140cd86f48a4f214c104852709f1057e10682af05561f0c2ef86f70df6004c45c836f07ee11140af85c90a8a1ac4334866704b219145f8415f87ee177c42984e50baa250c10484bd0d6e057a45cc69d0f8708342278a9d031e2a4c28e420d8cae083415586590c6a1112106c657041a188c30e873d00262ef43e1836d188a28ca3e1c44f00261cf430e8623041a30e42228bbd0f860aac524835d15a51f0e15586270c46187400980f713b217ac1b782a520ae407c8ce8955117216d43e14c398556113c3118049123e18946ae844495e30aac228420d889e24bc4548bbd0c46187439e801306022bc432b820c95e32ef4227892f088a012c39e8af105562b4a45cc7ab11721e1c4018b06975f091c5d74921875a0d5c49040e9811a03a2614ce851d65309628c857b0e1a29fc27e4c17874224521fbc6b507ed2b4e59c8c4509f128a61d0839514511006002801108011dbe3b78ad282f71f6428f817a982b17744504c1188ea27fa2d0d0ff0b4247c2607c1c705be2942295cfcf0a552ef69788bbc97e3405c9894bc5975a2f145cc4a4b94962e624b3c96710b52fb61308ee893f73cec9db476f8ede27ea132cea91b3e09947744121854204843b64be3917e294c7e583af08ad025e04b8c5697c327fc2974bdb889a2c5420b4b29876232c2404c809118d1b0e3619396917f468c1744615800218aa2bec1ad0af9085e1d688be81bf037c10b429f8c2a0a7a2aec09b0ab923be12188ee928709044a1438f871e46e23aac6770ea905f61a0817c9177089c45d40af8b7602ba49ac4191269109e20c842691bb23748dc4b11845a2c4243cc23f10f11996902866491cb090c4724b1798ce46ea304c7290c112bde6418cd8896b1ca425a4a9d802a0f945498015177a4cca54dd12d03d206a46464a938b1a0052534cc412245294e17492a51f9510062008aae944f1d04496442b88563afa4ffc203041627fa4fbd3d71b2d273e8108c0c91af0e5c54947c3875a0dd462087410b391d7644181e88d3f0e84440839514a519ee0038d368a572d240a2c145026a0082167c2d113ee0b3a060c0c115ed12260f381a7035a13f210dc21b07420e74593421b94820e6c53440158436005485782b4802b48fc0098015177a12243a082b48703235c58b43318c224cec8914129814e2a6200ac3310eba086c2298301002a481464f85e1056a113c222874106ae276433283c105320a5c3e18c8d070213e41bf852b04010056229821b06021d7415a8357139e1d041d6923f00260abc33d874317aa289c2f0862b265203242ee87030d3e1ae42b48b3b16960fac51684ff189e19fc3b680e3058e17ac00a8a9b15462a740948a92944f273c5ea844f13b22f0434a8b3a903346d4679467b875a48fc22982af078224740738117103219ea4e7d231018a44e416a438187020822480c9010965229e4e78b3a8ebb0c0c10d454d8e7e4e8a10dc54d056a1bc410d818f002648fc3a08489089d1536009923f04360ad43a084890eba432c22744898bc214344fc434f8eb2250441042e1944e2a441cc8aac84370b843ae80c5247e114c009834f043617841f5862b193e032430782b5075a1d041ae822f0e06177443b84ff0d72110c3fc421b85c215345cc834f0ed2154c3ae80c50a3a15ec594836d075a08bc22782af00b206243ac84bd1dca3b2410d84890d7e2b4a1a7c34f114d2ca6170815b114e0d7415a48a7832e08bc15a454d85c21da422987ab05d22ca45ed85e10c564ca464f860f02360ec4189854d0b6a229a5edc7ab0a3214744c08a7f0af6153427e4b7997aa3c1454842e1856a415c17085530eba03145bc85e1193e2c025bcc2b505c22e643ae82af0aa603145838bd5053228b45b78b97156e2e342fe8ad296032f5458342e1856a1d0422987ab05d20dbc189831116520eb415783c10c8a039c1704a018c22448c98181b12675046e16882cf023641f2434c88116f221a45804975814a2c12486c0a912e90a7e14f93028eb3204c3ac88208ebb24343ae8035252a07841ba81db247e0ad491883ad199a23d450082ae8ebb243415a822919e2030c0d4875c939f26442698b4a921b33ec09e82b5199a0dbc11482ab055e33ec22980130b223f3c7eb8237139e07a419581a9049e09340a2890c97ab37e474582811d712f3e73b80431da919ee8fa88210c8a19ec007825a85d32f3c5ea82e91c8d2f5617382e51c9d2f3e7508eb105d639125e5c06f0041257638a895c978b3aa477582e71d712ef6222844f0096427a5d6d39927361b0e36186c51f7d0f561ea8f3e971f3d4c7a686bf1ea1292e5258353136d2e2e08b82cc96e33af498b8e4a93af17f44eb426384c646f236ecb710db908f67b08f711ed63c5411e8f02842308443968ff496e310ec21e8dc696db0ffc32084b8969306a404f4b2f965e0b3a5a3c60d075e400c2b38b2f87620c4c2ee420d949208349068530914f229c28b4b2d9fea12ec3208414951b2a345c34b298e86238207ac04901e92c7e7ba8f790d7e3dea58ecfbd0d7e3eea072c4bd1f5a039258ac0e110e63fd2510cf871441030652f80c0961722d425f4af9876247e2577cb531562091c5b94adf8062063c03d4abd845216b2557c0e1097d2a365cb84d51331) (ReplayFast.packedGroup 6 0x119403b82070586004c0e0822d0002055c0c5838b8bbe143c42d8185038208b400082ab029a259c2f2848b19c9062e00982070586000411681c108ca01dc0ab885b0b960aac0a6818b0d3e06bc45f86db109d055e0cb820302ae219428c855103da0e2c36d88b890cb055c101937d0d22422445c41b38366405a2d0c07700e2004c11683c505461c542d08864941b0b2c7e848b986763abc75084610679213e4628ab910d23de20d8c1b1267e155234fcb2d013a24da34cc0010d3d11961038066825704ac56d433d91722aec987833c840f119482b8013109e283403b846506d20d741b183ad00e206240c781c1045a03ec10081af040e1a62438cbf91d811a6634486990e02004c0008515023204742538487162a0b2c5728ee71cc23c6c6078f78909f2834232836300ee0da4000835d031e07044c08ab90026147428c83ad031208b407d82a3040247c40d7811d0b461dbc2c6870d960a2acc5aa8b75048e1dea232c4650b9708b48944465802628340c4818f08ca0d841ac85cb06b20ec45068189031e03ec438870107620704116851503661c222e5c3b1002601dc0e080010a3206cc427446588ca283434e801300e206240c781c1045a0c0428c870d14fe0b542e5920d10ce06bc7f74465941a0db40098189031e070496386910e4a1ca435584650a310e5e5898397147128360098a0c908b003c63a46b1a12e0a84259936a8d3f0674165456b8d3a0c04612851c898706540ad84c313a513c622986b0840f081c10281170fb5118634f8868857b23241d08b308383285403b81c1190504266c48109159d07062c68a1500ee0fb442281850a0e0704835871500260af20e0c84509de125450a806b00ee03ec5968ad509e2070400085070db62a1c2b58edb1dd23bbc2308ee2950f1b6c77293ab116730ec755484589de000450a807709e2070411681970a2e0c0c0ad81ed02ba1b6c42288891165211636d8844942b019c278ca1501fe2854038806b09e204f4116824894cb0aac1004a158a4a13c2388cb8d0e222e5a278c4f1031e004c09f8a1507ca28340c3822d14370aac53a4a1589e2063c009920714190eee9e383bb119127b65da84c989922ec24d7d40115b5073e5378bd9039e300a4b1d23f13f1222e08280db029913c6445822d002613c401b88ab0166434c0ca815902ae477c00085e1240e114c91f8bda91ab29944e948cf923e19fa45ccaa3261e2a5a445c4f119a521ae2f08c9e8e8b2cec3a28b4a89e301dc2788805893e320a3a8c0dd19dd172e906880489e3172c1ac83630382145c116888b09e223540998013055601c4433886b045a00043a88fee9117172c000835906c6070428b818902660aac2328241047e12c2232c46500e201ac11680fb029a0464100886b09fa02642e1825b0ed9172e0e0851700ee01c4035822d0002172c009888b075a0d748e481ed0f5622cc44484f110ce21ac7f7808f01320dd457b86c1118a03045ea8a349117004c2e581c10a2e06241b68af9111606ce03b8071045a13c4433886b1fde2c440d98d7f17ce12f461848b392c62ae477a488b845a44a40e0851700ee0004427c84f1572222477a484f900a01dc000884592c615ac97248058486119490c4751813212c22e5c1c10a630f4c4124465845a13d4427886a8383178c28881c10332172c348869d033208b40cb911b02b605740ab807700024df4378833b08ca3abc2b5881a88cb2ae44448f4e835f06cc0d742bda0d61fe459c85308383142c28881c103e606a483480ff1009070611691290d3a1a4445c850b0a0a00040e082bd13da3bcc2b58ef8857b07040008691117208b4894850b0a0a178c1d687411de60af49048ef90ad641ac3fc871d0e4a1acc94881a508ca004c0cd456b908a30642fe8bf0857b144428588b90d220704779835d045a44a48ef8751108a222c6d182a31435070634888b9045a44a4344869d0a0a14442f1856b06da27b40ad8195241201ac03881c10ea2233c3a8836d076200fc53088b283830db433b8001038226bc40d41c195722e645cb8ab714a22e0473281c1057915ae45c85050a22178c116856b20d61fe48ef804b150e48222b5c5e30a22141445c86910d3a08b48948a930e8200042858689142a2b4c2b5875110ae2ef49049207092a305c56a84e308fa232260ccc07186614dc61e4bf18bfe30225dec22d225222e400085110a0a142c348869d15261a2450a8ad30ea20d741d686b111171444116910307de222a2b5c22d121229445ca88890ad641ac3fc815d23be14c45c68b398d664a4402584650d792b4e40d8ab914a22e5473281c51f5e434c7204a938a1614142888d6b201a080c1029069002621c250ac35d045a28544e94a87892a1af250ac3ad045a03ec0d849af8486233e187831301f60ec450a488b911622aa10ec21d146d22e6348851100ee41a4344822d22061f748ef87fd07ca000435847eda05a0c4c2a7410b82162a7a3e1c01709e21ea237ad18b0fd91b4e311861d18322ca21edc5db07b51ac691f86b9159118664d78e028aab2a1c467420d818a00d430c415f82be004c10685df0da61b4437b8555088a149e155834b8bba246a106c15f041a0da42aa8bfb0d520d2a106c20d173e057c22785eb01ee2ef497787470a322ce46848a2d09f908360af836501ee113a0afc7c30e02)))) (q (q (ReplayFast.packedGroup 6 0x1434281817b003619847658ee51bfa123c3aa401b805205ec9ef851f15ea24e435f86190056006c74e8ba51ddd05ee77b8ed11c063bc474f93df02f60f82016c1d705f20d9416b810f042a140c6278ebb1d8639bc760865d0bd200b210ac0290865075e0058233075a00a442c81d706be0b840f080f90c09075e1d681d703c208520ebc50d046600a4151801310b2415c00583ad03ae181433d80fb10ca113c32841d7801608cc1d68029026a075c43389030db921660148503202e0dbc3a386ab0a1e1b52170c02920ae4f7c17085910cf50b86151905710c9043e20c802910b2143428891c905c2043c95880ff0546219612f8a9e821f216420c800b021e04d490386dd8466004c3fb42e18052376432887471a11043e42c8419001608cc0878013240e1fda087c8590a2208cc1d6823b021e04440898137054608cc1d680f905c20e1c0d984251f5a1b74177485980164af4093c419005201fc025828e8017415c00380350546216412f812700160f0c0148dd918a2194242cc00b0bdb415c54f416b875a17c42f6923f0b6a05aa093c0390062113a005c031006a0a8c00381271f5a223400580310546049c7d68039005232bc82b844f00390b7601490cf03dd002e0058007000a00a416e86ab0d6e216216ec0390062113c01882a3024e3eb40058007000a00a416e8859195e405c8dc850323910b761e182dd143a142436a40878fb21f8c3a7875f204e021a16ec03500624eca093c03500624ecc0188035046606744328031006a0a8c0058007000a00a416e885923162204093888da33a0f3a093c0350546001c0028233005200040938b9b207a200c61791cb247d22060148001067a14ec77a42dd90ca00c401a82a3000e0014014835f26a6095465791bd05ba415c00e4865806200e4223485982920dba427c35f01ed1ffe3638b230b6913062608a088ffb3fe416a44c980520b5c1748fcb1932163c8ee433980024f1c01480010f0a0ce49d884c917511ece04080668ed712e425f820b0eb11bbe1ab82c48d3f0024008807c8c870d8c04042c5858a0c022f2c04b15bd173627f8be08b970c5c12b45a193ee35e22b0c76b123d157613b8cae83630c5418b82010aba06c210ac029042915465ff8ba926b22f22292cec30d7e3b02278c5e124350516009814489df3f5c83d85a288c3118459841c5838a379c50941c59cb6388c0e28f7c899f004c4618bfa86870d0c31544c3971a133c5cb44b78052000425b422d971625640d586ef045a0e32245c09122bd11e605d8465844e1192230c4611675119667181e288c3133c5a54415806e245c4764169805200043a283fd03dd014e0298168877710b47164077862201dc10043b18d562fea0c5c18b076229641c88a6687630e641cf8bbe872f2204230839710d1077644f81dc8717114c91f8928860b2d4415042ef92e62de2170d3031826168a16ed19d00a1055e0ab8ab0858719ac20a42c1935e2b8a15ec5cd145629cc2fe8a708463158449b421d94562b6456e8acd27c6087456b422d860a24942e4895884371bdc37d84f8840f12744888ff4838308fc02a802083670b8451488d7144906c630988a0835f0a8c5344193813611e20c5cb25147e0e4c58c416b842e15d20accbd50182238451a4131853a25a203bc09906fe335c44d40718cd2046a035c117036100a603b807100d600a409e822d01fe092203bc525005301dc07f802880af29ec9ba8a8a8053004c014822d00ae04fc0ad8077076215cc42d8a75038240cc86a84ef0282053412692bd15b646f410d8b8680af00a4116815b032900a603b80ff00ce0704227807701f2004c0e0822d000205640a08187027e04c41558a1b0ae60b7488d885b03260da415183c3257a00a40b586cf1fba06bc02b818b15722dcc5588b53118a091c783418b82ae0af4782416b845a00040c5846302d5062e5cc8ab916e62e145588b531112062a0b5c157195e215c1d08a6e8053070495e81590026061c1168077055615cc42d803d027e286c23f816b01d600a20d7cfdf0b5e22b2014ceb30052365a0c9c1590026061c1168077055615cc42d803d01f204fc0a082dd033e286c88d847f065a07040a6836d257a06bc3218192835f0bbc52a419380ee0284091814115b6004c0e0816b000203ac0c991bd1fbe2c2c46293c716fe0eea0c9cf5900523702084c10914760e745904159838208b48ef819502b24af403b801303261ff400081af06c60da482b82a304aa2b6c657888909e226020d7c1c1045a477c2b581c1045a065495e80770026064c00084c306da406483481af15b646f491f898c835f422452a4193816602e43d9418b928e1ffa0abca97074228aa084c39b0742298a03bc207002601dc10580d701b2216c07d819280ef11940098207045a04240ae8197028201dc1d881b280ef081c1169087040e08b4084815d032e11941618013071604243678465040e08b40ae81970282294c42c80130586216c2e5807700020aac0a68fef12ce179448e82a1035e223442741098b9611940388077040e0b0c00981c1045a00040ab83b102b61f741188c4d032e06bc04d81410b42062c2ef82f716ce0c8c84c81090b92329c01f8a0d109d062e116815b032e004c3ee81af0b4201dc11886db051e0b0452a8ea082af081c1169087040e055c34e929e82af) (ReplayFast.packedGroup 6 0x142c644827686370bfc0ba8ea90486040c07d8001088a178418d86690a16315c2d3841d1af50c6e2f0802902ea040c00086db04ee169c20e8d7b27be21d44d842778a1a0c0c1748b98837b124417f80ff12ca3aac756850b082106d6389871f078a12c20bad1f3020601b40008175074a0a5413b8b9b012a16bc1e290ff06360c8438985c124721bf20bac89f02ea160c8f9823f05fe00a407f810301f601b4039800110b20a8c0da8ca90bc246948c583e50c56220430783f50402220c0de8b6903de4e047508bd5098a062a0decb1707023c8a0dac10310b2093c07f82a31ce247cc07d823f036a16b43638ea111020e043108629094e30742ea81bd2716026c2648868836b08fc38085b514c20c8418e820105fa3f2c0da88130af22e3244fc10322512206423907c82eb22a4036825b000205d2432c25b0b86068239ccc4918ad0bfe17f8693865a4f6a17fc02905fe453c3e442ff865a00a408180fb00da000400982ab0e76310c540832f126604cc353869305fe12c408b866d05a91a4e196873b1886333c493832e85ff00a4155810301f601b4039800102661a4c39c84b10fee008411d82fe90b3421c0a64839956e1d36014902f0e9a1d2415a47f79282025235ac6a90d6a0dba3e3c71d0e2a0f8c2e5479b8e2a0c4c2aa43518e6e0d447e6420d8416083447a802f220514ee42b87690a751d76289902b0a2d1d6e50791f489af183c24a902b07e2001c26b85168a5b27842964755857e0cdc1a8844a8e5b1784387c4950c551b7e0248fea8dbb1ab436b407d80fa00a403f469991f62762302c02901ee0b5c3d586050cf7433c063467581f61d6a330c451058518de3cd87c68c5f089c039806d049117a6483903a8a2b122428a45bf86e64b6c1b8457d844603ba29ac0010f65143e02f89828a0717fc584414583d206a40a2412f802604bc7eb44ef8e4a1cb4564837489d70f041004433900605820cbc031032d10767568bdf1df110463178ba087f346f42e283cf1b46072409343e194020f2e03b8330870f0eb4014800b0c090c160148373138a0daa170c39d0736049a09cc031027201e20c2c20503560c1209cc18502710856275895883af16ec2db8c5a82c307ac0e28126826f00040af413580520ad2093c843148104560148001278e1e149d588c9118a47ac64b41118c1e322a087c127001608cc1d68029022221bc0878604822320e406381350052002c0a58111075a08cc30280dd022a19ec80683f8826b006c41c800b04660eb40148001026a0f2c0a586050cf6326403f8111022a036c06e81610822306c0eb85a1026e231446487850742018c47e8bfc83af00a40058135029604541d682330c0a036c64c8161024e20e400e8b07094e14444b74127801608cc1d68029024e181409ad1c9018d049e07d80290016036406b88ef01b604d40938233075a472434c8137160e2cec4b9817b8a22121a09ac013001605ec10280d701ba04d20bdc00b0026049c0bd8233020905ee11983ad005203ec5dc92b100fe181421b804b0ec104d643381150dbd049e014800b10de052c08a82a31932058433d83ad0466181406e83cb002600041e180fb024e14440eb4127800205ec22440c78016004c11980c7001e16443ae40c7826a08541e182a30026002c11983ad0002049c063825f05c20e1c58383e10a2610741af833d1de91076014869106dd0f8609a801303ba143c3de8a8312dd0e1e010806d0fed0b8609a83ad0a1a1444896859d12de2c1a063c0c705c214342888531005221bc8dd42e1824e004c00581350042031c1e182a300360eb41708c7900521b441b781ef23760c5c036888c85c3085449f41278026002c09a8021042a0a8c1d687250e3e4d6c8d382e1024e1a2433a8513231a058c0ee4127818e049c170871f0e4a004c10a83c3075a00a449f86910bbe46ec1a58444824f0a8c009800b026a008412f812705c314342888374824f031c151801b0016049c65793e521620d7c440412780da049c5984215818e0f0c009800b04660eb408a850910ce140c2be83750219031e0a380c701fe08cc10a88590b59085606382a304660eb420e8047009606ac9a98214818f002c00981350466031c05887f6818f002c009813510ce08cc1d68789018e080210ac02917ce0dba0b0c16114b60dba09bcbd509de19ec8ce410f87ca002c0098867022a037406b82050b7e1bdc289401b826e006c00582a323922adc5548a9f021e081406b80d901f223bc7e78c1b070e28a43878aca821f04dc005810f0036472456d801304660eb4014860510de02c42cd80ff089904de1b2801b0052472417083e11bb214d4005835706ca04dc1708029003647241f08dd90786004c43382f905e608548e48a9f005237641518233000204148f880130e060cc431b8bd50c5235ea1f0c00b026e006c8e482a305f20bcc08783c315b62a7c1f0821581fe08521f0c33110050b861ab83650036472454f810f00524f7c56d800b002604dc43382a305f208cc1d683c3042a03fc48188650132200a10ac0130002113c36e84a303af0fa44b1401b83ae051c390801a82f705ac20b402d95e61cd457a401b83ae006c0058013026e00b436e820310ce08cc1d693c314e900b60eb802d05e628bc0bd9089159505ee1cc8a9e8037075c17c82f306ca0b5c087802901fe)) (q (ReplayFast.packedGroup 6 0x1b42f0827307d604144b8834b122e1822036c44f008700a400080fb0206021407b83ad0546010c04d80c7088a3eb4036811f18ee147428c81b5146101b602184450052021407b83ad0786026c0638c450cd60a8c7d68013020603ec03680730bbe276c344870105fe250c1b782dd115d026e014808501ee1a740998a2d054601b4497825506ca1c840ba804300260f0c07f83ad020603ec039800118ee0084185827f1362006c17983310ef60c6c2c6809a863747d434a8baf16c50c2e08685130b1a0e2a13fc0130a320c0429488632415080630c8dfc82eb02140ba80c705f200a407b892f00e6004c0368103075a03ec11d8021008603fc00087210616026c59d84ef095e121c51692cd069e0ff43b5409b894e09fc04d85cf194a0802185c001005203fc04280f7036a010c0ba84450e42031c4978365075a040c2c6857b139a2cec41587590d2906d62c68452818f00a404280f701fe040c07d83870e42031a0bac029010a03dc1e1800102ea06d422986e5113906d60ba81b50052021400980f7075a040c07d806d00e62204185892f03420c02185c175036a00a407f808501ee0f0c1d6810301f601b403982dd0c0a00a404280f70e422c1a16ec013022e0b4c10a88472249047e042802901ee0f0c151810300da01cc684811f06dd05d634e800100da021401480f7075a0a8c07f83c302ea18bc09380430026040c07d80730dee1c048e480c105ba008408c88df06160bfc2ba874485ff177c00980fb00020bfc39c81108617198c341846b06dd0bfe021801301fe0004253845312e10b76000802901fe021407b862f024e1c0406091c90bbe010c16e809b094e18ac238874485bb000401480ff010a03dc1d686f701f606d415183c30086004c04f811108ce185c272866b088906d6014808501ee0a8c1d6810301f60b74198866903690b760148103010a03dc1d682a3233a025402180fb00da01cc185831105ba0bfa185c02901ee0a8c19842dd8a52146202bcbf51035010e042802901ee03fc654804308fe015c82b800104e621ac9bc88030e8a3b920dec02901ee03fc08180fb018e0e1a02bc029010a03dc151806d00ae24bc12a8029010a03dc02b8365008611fc6548013078603fc0398001037a178413981330c5648fc22989210d3a173451341bd808611fc000886a80af010c23f8029010a03dc82b80ff19520f0c15183ad020603ec0398001037a0d7c8c582dd0f0e0fa418586050a22142c3178c17066200045ea827326f2015a185d329042906f6021847f0052021407b905701fe32a41e182a3075a040c07d806d00e600041b7831b05fe06f497784bf042a18143888b00837b00a404280f7075a010c23f836f00021b4432a40898182049a021c029010a03dc82b8ca9078601b40398419008602240de836f06160c6e355927708b50c2e014808501ee0a8c0368ca920ae10640398043011206f412a80ff07860eb408180fb00020bfc139937900d60c2c24f850b0c0a1c32185c029010a03dc6549057083201cc0368043011206f42a3836e837b0d7c8c58b16811300a407f80f719520f0c15183ad020603ec0448e71123e47c459982150b6a0cc42194089800209cc9bc8aed06620f2c03540438052021407b905719522a3c014808501ee32a40de83e9054601b44978255075a040c07d80730832010c576830b05fd010e014808501ee0d9465481bd07d20a8c036892f04aa415c20c8b170086022475c830b0d0d010e014808501ee32a40de83e9054601b4497825501fe10646fc8de91bea37dc021830b1bd50226014808501ee415c1b28b17195206f41f482a300da24bc12a80ff07860eb4039841905020224185c029010a03dc151806d125e095400983c3075a0c2a044c51f00263a1c5ea877b1d1227fc81384ab0112167c3f486070fe21172185c6110266292210ac45704290bfe0098c370fee211c3368c1a84ef00a46549379037b000413941b586620bd41f04175a1fe1bdc1f1408585fe00a40ba808519523a92042c2ff1d5e0bfc07f8def05fe03fc4b2808505fe01b403980eb08323a8c01585db07be3aac3f187df0ebe20a40da8e810ae248ba0dac0ff000209040da85df193e0cc438086f7094e0f7483c41b59d46176c7498eb10822197c33c417581fe0bfc6f7808505fe3a4c1f9817505fe03fc08180fb00da01cc0008419036a0aac18581bd07e615e47548ea3005609da185c6110482027430d907918d200848d284990232332a139c60f0e5906d617f8e8105fe3a841408377010a05d40818001229e06d41c48b1a810b0c2c042824302ea03fc08180fb00da01cc155811700420c6c423809f04e6216218dc243005203ec0818117004232a407f80010636184404a8279097a0a642af85b5094e48fc229831c86170214121817505fe040c07d806d00e60c2c65581170042026c00081b5071a0c6e843831a863b1ff420b431b822e000425888f11ff204cc166430b848648b404e894884ef3abc7528e6d1d4e176c1854085810a000422281bd8bc202b61f28c9e810b05d417f806d00e610640de80850bc2000429f860f0e1d021675180fb020603fc75480eb1956045c12180211bde02140158eaf1d02176c60687e30ebe15c405641bd81fe0bfc6f7824301fe0bfc7548491091e11fc0de831b1d4617845b48f4d0c1e) (q (ReplayFast.packedGroup 6 0x48140148241233e0cc413d91230c3619a41bf82f5000e005c83f84db05c60b44335847d1986113477281c51191035e82b8bf2807b08cc00083ad1656114c91f93db054605ac5c1803d233a035c1f0403d807a0e841ca8a6d22722f1a0b5c00105464f6c460835715ca2d7412b8e7c807b0eb491f803d02d608cc9ed82a301fe2b5c8de82a90b96095c4478ac906ae0c3c3d58b8282d703148778bf2807b00f47608ae5129602044d085a0807b48fc9ed82a31d822b9401e835f04ae1dea096c5e104e625c203fcc2908620d0201ecb5d06be2b92011c47f0056037401480432562457c01e8c29068210c425480eb00fe008c2ed941107bd021e3fd84d8807b11fc01580dd095200f4007804b22be0a3c614808702d60a0475a812d1d8105ae7438e91025b0f242ed89ce810f38046fa8087079100ae021802900020b2c23f81790a3e05fc09680ff01ee4ac415181d3166246740b5804b00921dec61481b100560a047008df5204e021e3a787d907b500ae23f86871d8237c424c85db0056021c60641b188fe37ac748802b0bb60ce41ef416b805204b407b82a300864ac400082cb02fe03fc0e98b31233a05e428f847f00fe05ac0118c29036243fc19c83df0bb60d067008e9105023b0219cc77b08fe1f64043874f0932409c4b08686844318a40648450841f182c32341b1805204b4021807f006200040bf80ff01ee4ac415182cb03a62cc40b583c3055603ec08181790d664cbc46481b10d5e04cc46284b7082906c69fb91f10b6a06c425341d38002010c07f8029025a03dc958817f051e012c0b5c16b082506069648b4a825b05e42de817900860604096918a8303010c00093ab02fe00a43c2805903020a8c8f881d313da0d041a741d395b60d547368eaf0bfa2eac1238b60830300049d580290f0a4f1c41d91eb04420efc3e7877903a6053c0c092e10dda37620e9c9ed175105fe0218179006600a40e9817902fe00a4654853282ff05e4021800105960fb4014864b02fd074e0b2807e82ff18844ae4115800223149e393ab00521e1446481150a7a2ea40a781d282f305e4021817f067200040148785278e0d4c9d58345142e23120bfc69302f30164000804300521e14107839d278e05e4110853921f61de43e7817f00b2000402180290f0a083c1ce93c702f2088429c90fb0ef21f3c3ba880b02a230ac2c592a682f300a41ce80f701fe010c01480010f0a0e749e38221041e0544165805908b62324113840f118a0f643e787790f720fd40bc81230db6163c47392630d0a463c169846f0aa1103e01480010f0a0884207820e88b7010c0148001073a4f1c02c87850442083c0a881d3118a103e20790fb0ef21f3c1ecc17f180d083e1078bfe873b03fc0008043073a231401483d91d56103e50c91ba87b30004021839d118a0a8c014836506ae4ac48dd91f104be0cf40858f08873b0e74014804307b24a6a1cec2d7037a0e74000804326620b2a1cec2d704660eb402180290002232425b82a301fe03ec958872f073a103c00e84158742391a207c0fb05461d1c16b8233075a00a400083d9109e01ac40d439da376399412f833c83a708841ce90cd03a50fd683790fa84230aac85c8295190a16bc0a68099062a13aa02fc05f0c8208442e385c10b6e0bea1f9cc090e6e2f6202fc1970c823fd40fe820b032a12e420485f5034a2db425e805f195e1b8c8dd405f87ea065c3208ff503fa082c0ca84b9081206945b684bd0dc60cb41f98adb15d62bd44e5840f00be2612207d2eb15fd0fd603381978c8212e42f881a516da084425e8197282a17940a683c3188a08220cbc6411fea082c0fe8205034a2db41088543032e02021eec73f0b6a16aa19fcb99067e2dda1ddc02f01fe175a1c9c2a506ba47c21c5cd81077638ea1c4c68d014e0e4c4c4434f9d463abc2188ea88697496404884a6868726642658b908643297c0f58126863b425c25991310d610c6e0f0906086170bfc53c8a7d0e2e1db415742ff856a053431d82a085bb2e5c0008998811f089400981e703d641a404781a7005e2f2a15cc29702990a7e25c829f097509fe0d582251936126c8d640c78086075c671807384fe009402190d50002004c0218cd512c61d042298073193e0dd406390a5096109fe0128375046e004c0eb8043000226c444b90d519aa47d464f806d07d627fc3e188670a66027c3a941d7810a05d6012871b0a620dd411b8029000205d43a0837106e606d491f81d72552241444788ec83af12c496c9376836b010c86a41758086009486a80130086000466a89628203363c6cd81011b3d05a61558548813700a4000880126c20d4c04d407380020d0a012c08500e61be42c8858d0af6010c01292ef140e455a012c245004a1be437f83e30052000408f85dd139a18ac1b981d704660a8c91c840e823f00a418b87c705460dc2039c073018f010c226409ba6c2307c15c8c3c80e701cc042c04300cd01ce03981330b1a0214036809b0266000443584b081372734099858d0b0a010c000823305460d5c1b2886b036a09cc41581a5082a041406b809b153e35ec5ea409b8086223465781691e09021600083ad240a12c2039c6ff00e608cc18240738df21bfc0148b9f0cd61634000807301b2037406d841727c2309c104407380522e7c2c686f90dfe00040da80130086) (ReplayFast.packedGroup 6 0x46f2089c4a521a2128c07f80f900023eb43e388790892305410188c50dee068c3d540b9821603e40e3403d86ae0f0c08584a501f208cc1d6803d05e60bd408a403d8786042c25290d1094603fc0a583570786042c25290d1094603fc04c82a3000202e418086f7174e4af4036803d166102e608584a501f208cc1d682f904760dd40598013017200841ab80bb094a02641e182a304660eb431484631b1628b40dc8027144d042e1e180010216044c34e90cf02e9044e000810b06ae0eb422980ff01f202641e182330226006c34e8301022e0684162907d09424af48a786808217000415193e101f20f0c11983ad042a095c089801b09c6042a12bc099000208cc1e180f9075a0a8c9f082151b161c8460280ff04ae1c446bd83a30e022b243e38c6d237a368c1ca84831799095e000817582ea0b2a085c0ff01f202641e182a3046600a400083ad0226042c54841c78786129486884a3022603fc0a5d2bd00da2b6a08ac1170589044e07f8f05180a03fc1e182a3046600041d68fad0f8e30542ee871f0dee3ae40898453247e23dc30a825707ba09042f08357126a11245c3411380020eb415183c30f8e305437b871f1f5a03fc11984a50176128c213844902260d5c231411384660f2c1c38ee71c92071c526410ba7c208542718d8b156a27045528aad04de36c478882911e1639440b7816d06f21e9a06ac32d05460004089836506ae04540a5905715f62d040858b4d01aa22920a5caa116862bf45a78b0f029e1a8c3d24115805204544f341138296044c2f6414b8002415c5a54113a0ae00a40a583c906de0cb41518b0715f62d045a6863101aa1cd432789d70f4220dc3508245109a2d14379882d0cee044a1e4c32d05460d7c82b8afb1682042c58680d5217e1e840a783c8879725cc089c11311c1052e014905713c5044e00983c3054608cc0148001075a044c005886702960ecc1d2806a87931e8c3828f88822b00a400080eb022a27944ef89d113aa194c41a90430f6a217a1d9c2330cf60e1a1d3c10f074d0ebe8dc86ab0039008e0118bd4874b02c40ea87bd11d90e8e3a2800103a109c61388637074502be2e480ae873b0264332438388da24c21bfc01311010096380802486ab1ca42b041a38e46068a1a9c7250f350d2e02688108673026494a40df8c7e037a04cc00101310c8e01a80bf03b60aac398430585ae244a129d3a704a50b8e16b8980855b0ecc662429384522a6a143c60b168d09ee01a859a84f308fc4d54259847e0962120c2d71421081e1d7856683a7089c44241b18026187a057c5d1015d06be2e48b2e834719c41c1417f99c2287a0bcc2ab10f505ae39e86348253177c60e4115937e00a44bf4103809216b2080c09504f502762808127025225fa04bc47b012e11d201ed2071e0a4e0c1e08d99013a472ca05803d04ba1204636409da40e46f46cc80f9013a3c143a082ab0026040c6d1848d01ae188431480b90166127463681150202310410388c902330e645e441019e0a00a43a0938307821b2437b8119020219ac14985d50cc61a2c334816593de0dba080c48d0202117c5e741198cce04642ea802109fa19ac0b29372822b1ba465185650e062544333820312364dca081d2072706366407c8f0507824f0c01e848118da15ec12e409d9e0a43bc02880bb240e02c401e8d99091a12046d18c6d0b022082028d1bd00a22cc204cd14f02d602640bf86db0086481408a802927b64ac45dc8103191a41fc04e817914120ba4521417f813200a40d1409d8086481401480f725622ee4081830302f2323204cc1150c5206c43088697022a05ac01482410266019c26780990df21bfc519817f06e1026608a816b046e0ab404c91dd022a4354308802902d604542678067046e0ab40d780990b7e09e41b881b1026602740d282e31bb246ec0e991bd049e4fb414342ad82d604542678067036200a415642e382d608dc0338115099e06c40148ebd03a60ab68ce8c8d05460ab41b841d382d604542678067005202640d785bf077906c60e982a30362019c140c02906d5074e3088697022a05ac0a68233278629a20d8d2050c2242e40d893db04660a8c1e541b1822a09043148a611982053490280290c22090414c8295092e0cac1b9873b140e1bac64680170b3905fe1518233233e041208ac17f005204540d1c0f70c22010c01482a3256504569ed816b02fe1b6c0218059005206c40d1820303560dfc0db814d074a0c8c17e84c1120204545e241b1808600a49588c8c834705ac0bf86db240a010c014824102060e949588bb9086e0c0c5048eab1bb2238c5e191b90736108a0bfc0670c2242e40bf81050466089c6718c9f0bc24af466a920502d605341d28299034641e40d282cb1e0a08720d1c0290b7e1cec32a83050d56068a0bfc16b0052467c9bb82a300ce06c41b9817f0b7d06c664f806726ee467c15185e1240a05ac39d8655060a1aac0bf81a3a1120bcc2b5417f86fe2b0a0bcc24103460bf41bf843682d705ac02185df005218441208c9f21724814348911b0e021bdc37d8179128619ac62b802b02fe0a6415183f701ee114441d938c82ff090413d91810696141429691bb1dc905e690288ff0cd20a64198416b8bbe00a430882410d22019c0b582990546288a0b5c6112172019c2ef86910df61bdc3808c9f2236))))) (q (q (q (ReplayFast.packedGroup 6 0x11144d988890b3246ec09e84e286174474451870720f220ca179c7010002189c009872502d61bec37b866318460f8c2ef861d029e025c2c4414f8a2207ac4858cbb118e48c40619207006e06a404882f3089a053c185458982d632d4313800121de11142cc8ee48b0303fc033457985120bc44294139827205322a5c36b049e12c20fbc54b03ed15ce345869b10e515c634784508ad71cac2cc456782620dc22a8c3d30aa1158638e8001246203141fa84dd26ee1db415080351215154620986a70d52308a2a7c2150f5515262ef86fb0c4210542ea417182e22cea2a3c0a9024d15160eb9206816702cc671809e83a703740e9895a8a87026425844c18872130229fcc8d17a914f611192fa881b0894014840d00de01d4264829e8a7300bc0ec88bc836b088c0da447b84121ba423d453191ba0582296ca330aa914a60928e468a3f147c754426184c237ba28fcbed1ce9098670082611bd101764ee8b3f00ba263a0e1c0ff0086000487393310046049c19e8e0103863b02155c487022216244104221855608821d2c2ab0749014615580508a330aac48c4501855623e20a7c2ab029d068615581a089fb0aac43243dd85560f7227cc2ab0d3102561558094841b0aac10644f185561982275c2ab0ce913a6155852c825f0aac09742c385560b0a03bc2ab00ed08561558214845b0aac11641dd8556077210dc2ab043504c6155813089b30aac5c5427b855609ea129c2ab04a50c161558304899f0aac52444cd855621020b5c2ab02d5077e15581de89930aac47a419b8556066a262c2ab09f11306155889a896f0aac56241d38556074a250c2ab1965126e1558612891b0aac4e6447b855631ea238c2ab159111be155870888db0aac274446b8556276a17dc2ab05f511961558bd2871f0aac1c7445f85561d5a22ec2ab14b9116e155895688af0aac4f544518556251221bc2ab11fd10c6155880888530aac476410d8556043201fc2ab007d009e1558026884f0aac3374415855619aa209c2ab0c49103e155865a87f30aac2ee43f5855616d21f6c2ab0b450f86155859c87bf0aac2b943db855615121ecc2ab1ad10f2e1558fee87930aac22b43b3855610a2104c2ab04110eb601885b1008642821d3c2ab12f10de66ae825886a32b6c4c284d515e50ce601482ae85f3093c0a642f3855608942b9829e85970b2c000859885cb1a2c34d85d485b3133459e407f806601fa154c4a306710a7e11282488523469430d829e84af1a7c168423b89ba1fd208ac2ab0229071e021844302bd04260848b0316fa0e7c5264101855604020dfc2d905ca390a0dac60106a1068e20888b2833b29bc40389ba80e71a74039417d9f5a3372083c04919da010c08341759f820f943a1414f81ee0f0433e406393420184031896c829708c40a6413584461a8c1a8411986c604d208bc22903c5045680f80ff0d3101e6021807882270ad401480f6821703dc0c8900a81ab0f040ce802c81732dbc2a7907880ff012c221807c80d708c41574051862a28f201ec07f17a900b604c803d01aa446c0858ce320fa0144997806b017200b40d9811317aa1684760843f15b5044e0358a9e821701ac01e8099005603f65ea8a9e80d7035402880b9007a02641e182a3046600041d680fd01f600b488d811700560d7c5ea806b020b138c58340fd81aa041407e84252236014401e8465017200b475c8e47096e2e1a082c0d5223600f405c809905463eb408540fd80ca035488d80b91662026401e8ce320fa035488d805108ca02e408c8a6e81ab000491f8051017200f404c823301fa0414671846506964d7483e80d50e42042c56d81b308490356000923f046600f407e8105069602e404c811306ca02e4000923f046600f407e810526ba0a8c9f080eb0e421dc406a40fd805202e49588bc1190603ec00082a327c200f404c83c304660eb407e8215022a43442438b3b05962f5208ac00100a202e401e809904661c043d5912905962c0207ec0b906ca453c08b4051817200f41e1805101fa03ec1d98365029503f6000923f046604144e1935d09e2036634a842101ad014600d80b9007a02641e182a3075a00b41d383b30a1a126407d80d902ea108486780510f8e39c42da40b9807a0f0c07e8115005a02e41d3411581fa006c119803d0086338c04c82a300020eb491f82a91e0a415c08a40fda0ae010c01e823319c602641518001075a03f40da8115a47e35ec1d182a9079d03f6021803d08ca02645ea8127004a030205cc49f00d900b601e8099078608cc1b28357022a068c86880b903d62a7c5ea842b0056041406581b50056168407e8001005a00a46ec88c90f0a4eac56d821913da10fc1d4814f02fa06fc76041a387860d5c1b2803d093e01b40d190e7022d068e24c849f01320a8c11983ad020a338c51e81750842068c8e5810a8347446c56d417581b21af48f485b4822b006c05c850d00da006c1ab8365007a0f0c08a814ba19e045e01580d4822b02641518233075a338c51e8113a0ae042a05cc35706ca00f404c83c3054608cc1d690d1017203540158ce3147a042a06ac03d013200a45ea91b901a9042e0008051079e060478240b9808621bc6718a3d07f100f608580bb01f208cc01e83870786129486884a301fe0a8c00083ad01724af4089806d119223145988adb0742) (ReplayFast.packedGroup 6 0xb9c5228d851731050e0128029039e4f6c38081430b6e18a48a78165091a18ca0b2c02900020cd435b91bb043e0c7c0b282fc863f1f9c2618bc482cb1adc18f806702ca48443a882cb1dc90cd6014883a828700a40e793db0026050c4aa883a82874f6c01481cf0e0212340a1409b81363dd20e7c58d080215e438086db0b22153c0e7881520c20cd44d28c0b17ee134c70841cf8a9e164438086db1d5615e401493db0b0a15ec1f991b9039e4bfa2a7c7010db610040128014880310042a7861d0c46004c37c841312ba255438088f30c4e1bfc2c5830305fa143453b84448b17195c000884317c626645c680a9160d1626183890d024d10062c8800120c2153c009865711e6210c31380011c221c0419a82bf0802187431186f90dfe0e9c1308af48a9f187431180130df2104c4ae88f30c4e00042bc86ff1d56210c42b82b10a9e164449d82cb20c238422bcc419069e127c2b9c5e12412019a2b0c4190052026401e91b88a9f004c31c8af1146646ec2bd86f1029a24042a4c295126d14ae35684710db9149e0e887e1114d143e64383011731018e4d080630a1e272228cc225027a477a213c0ff084d12e613993d30971050e0a18a088a2b0b344f882d085d30b5c2a782e88a2748242db921089d71e3c56d44ab8dee1bec1ed85488943336c1b944898a6611cc608440b9652257c1b843f78e0200521e6c04301a90f161b1929e868f06643d941e5840a07921a1c6f70df60822020c04109561edc3f44333a0ae05d20c0c18116610cbe04c8bd48653178413980c908250a9e24e87ad111e10a20ecc9fb19d1050e36e832e8207040c19686910dae164411b4103865a333419481031412164c666814301f2073442e80b5274d040e2c882a700260ca41968ccd029a0ad407c873d0c7608246668b290206093c2b08fd681f303e411b40b783b202dc05887bd08510a9e194832d017616446668237028a0736002800f039a21f20a2c227226a004c153814503d50ca61968ccd1075075e34881d6862718ec39e83f716510c2e10c834d25d10c1e4218a7a85ef1874311865702d321fc1fa415b845e056c94540e98a2605a4527404d809a03a217ac02f25a50bce25f820b0a650ac638c8bf28487004c360420f8b1a16142cc417b86862e1a08dc02902f60f04151811b06261d0433482430bbe1bdc01688730411046e17a8669079a046c1b784a1020105ee01482f5107d05962758066825f26f44dc8347136d04361f1903c82070be419440bb82061bdc37d80f904121c0405d801310da07ac11382090266053408783c482071bdc07c8413055e1bdc37d80f90412004c43640bb8dee1bec07c82090826177c99480130176128c08681650206057c09741658cd215e4157410d8dee1bec07c82090826177c99480bb00261c0433385090a4e14642bc8cbb056208a49ea848882071bdc37d80f90412104c2ef9329017a02d425180bb093a040c00987010d2243bc0dd81650d1615cc2bc810c82cb1bdc37d80f90412104c2ef9329017a02d405d810300261a4415a82af04520f1414e8164825f333443682b0821b08241078fc1082a225418341038dee1bec07c82090826004c436833881f3177c179812f193e1c0407c81eb02060432097c12f0e0203e47e781eb05e6198c392801314c200fc7ec919b02f641e43bf417b8e0203e40f585110e0203e4253412f8e0203e40f5817b0cc61c9400986f7044e07a409786210a9215bc63187c4825f03e438081eb0132040c179810da1de14440888701100622c459d40f985e6198c00987010d2204340ed81d5006a0bdc07c842901760e94097923f0d710bde086851102f6142412e810305e6198c39280130dee1c0487781bb05ee29842a48fd909720c1c2228fc085ef043401a851102f6142412e810305e6198c00985df0e0243bc0dd8c9f246244e458a82f70e860c1e7d88fb51f4e3e4c1838f18821b05ec12e87250df60c2c11381a5021a00b41e2410d86161c9401485df05e6043464f86f70df61a4419984058962159c0a643338b020c2e179810d0bbe1c0448586fb056a231c11483c5119e0aba086c701121605ec17986630e4a004c2ef86fb0c42298401f80bb017a2574086830b21d206846008121055d0c2e05d8229228d0436199810c82f7198c39280130e0244747f184e50c1e17c428481eb093a17a2081c6630026177c37b87010d2243bc08186210a92257418584a3088a46ec0bd82250a290c2e33186910026040c2ef862112ba1bdc2a4847f0e0243bc0f5817b027a2c5c222417b827a46ea081c2f30cc6004c2ef87010d2243bc64f9139020617c4272817b061607ac7e78b490a2214ac2c4840b080a0b2c29f83ae8b13121c913452b83d6004c295430b8d3a05ec00986630be213942ef82f3193e1c9437d87010d220c2c35b8c271fbe3334258430ba1de4f7c9138177096208a41e281151b463c142418c6c82f71c04047c029027a07ac65d808f118e3fac7ff41038d3a0bcc08885df0d220bcc64f87250e0205ec15a84b10052089c1b980670b02040a0bdc69105e61bec331923f0e0243bc11483c506161adc1ae92270b1205ec0f54589822a330a185c6b906de04f48ef811503d50bce33187250026177c37b86fb0e021a4487780010c4e1874611816b12aa25741f1869d029e0c2c04b82f3196a)) (q (ReplayFast.packedGroup 6 0x1ef40ee40bf9562055c95f8e46815f03fc04040459d72108c03d81c3023200bc07f84f91fd6045408582f5010202fc02284a5031e0644057845f036206b4237411980f6108c0e193fb1d6637c424781b90232042c025807d006216347238df11d7e07ac938411980f6042c0e18119093201ec0e18627015e03649bc80808387071c22241b99be201ec9fd842301ae210c07b82cb0052053440a88991201046608c807b083e070c2118b310a3a063c0dc41c380f6046420f81c3152e06e403d818f0a3906e604081b901ed070e08c8eb904720204075800106ea1dc208cc07b083e04640e1423980520d443c581ff234a08e20e1c42315b5046603d841f023237c475f8eb309262fca0dcc0990546008a08cc07b037246943df8291234a004c00080290ade008c08c87250d1e06f429841b983721cac75c41b98052060a089c30f0385042e82b810b0e92044a0c1c02d01ed022625d894d097d01ee0448bd1006601ec475807c80f7060c03d8089013e320c8aa81128307022404f818280f7022404f8033037201fc03e878d0092108c2c1884300f603647ba8bc5253e37620dcc0130112027c40285e10e2e0dd42d2868910e6060e06c8eb880f702245e880330a223ae406c88eb034a3fd45ac807a81b300ac7e0409f8112189c64140898bc200cc009804307ca110c4218ebd055609d40c1850b0a22141404f808901b23d8c7b98521037202eca0e41b983d6030470f8307024e02a44bd40d987ca1a4415f40898066178402183e50886004c15582750306142c2888505013e3af442186bb011206e41ad81ff0eaa3a8204fc01308e614bc46984e923ea080c1058cbb0c22031404f408987ca060c288850b002600cc2218043055609d475e88430832045432c865703d6036411e81d1011108f62828bd508560f6c009861d18461a7437b8a0502520b3c1f1823d09061a1a06cc6570c220e74094869d01b1060e00980330886010c15582751d7a210c1f28183058e149415f42c799420aaa13ac63904e9060e1558649088610647bc8f63163e3dec2f385d90c0620bc41482c711c2060a163c5071ee6197433c42ab8086210c22183e5097205d475c427587ca452465a8aaf0c1e1d6c64884f5151109c61b1806f0026211c16384e10a01070e037819104aa0a6c28081c309f9086e1b0884e83f7391c75082db1d2907e645a8b5883733c843628f7881b30a941b6407980f201f2059d08703fa1bc48318741002602cc15786450b062a742ef86f7086e03640948af10436469206cc6110c1e039427b40b3999a064c03680b30c521d0c062851f013a37e2059c6f103261ecc03690870326004c0fe82af0cfe18843788741016621b43a086f1210e07f4157867f0c4202cc00981fb092e07e41508437095644142f589d9191a42247ec8abf05a102ce009893d153901b60c9823f0e820abc14e80b3009203643108629074e01b406440d981660abc14a923f211a03642958ccd018a418c378874301020eb45ea83f7011103663a0813106be0d7437b80d881670abc3a08271037216e4306862107f2019c098891f01663f7c002844d07e109c603682ae837306e431585df0bc202cc1388fdf27da14ac00a427188923334062906308421d0c128c8151bf102ce0af80b2837308fc31480c90e820abc14e889d07b600fa0c9c02d27b501b62f785f307ea085c12782a3247e01b40c982130dbe03d42ba419387ca22a206cca9d010101b62f785f305460fd48e485f500da11347e0406d8e8217bc2f9834307c61bac12782a307ea47242e1806d09f642bc1fd8a9d078203640bbcdd91dc901b62f785f306861d041f186eb0b8609041fa91c9156e17cc2e085ef06860a8c13283c100da036691f825105360a5412785ef0be60fd48e48fc10e820f8c375834327da13f475c80d908422fec8e48c09217a3ba206cc973076a128c24a8bd501b20cf427d8503160503667898fa91e360ddc13840b3855e4fb43a080b30b721834307862107f204c448f908d000a231c1f880d881670a7414a83c125520d2c5328741002602cc31480c90baa08241d38437079208dc00780111b1615fc2c981b881670f04954834b14ca4fb431581930bbe17840598317123e423446380d88167114c14e834b27da0f043a083f507ba3104059824102ee423412d8421001e231c15580d682ef0d7c1ab817395723ba2059cfc1144212fc3108629228e1d041bc40af805205cc19c406d84ea0d2c0098cd501921754315806d055e057c8a3829d093e1d0411b820880db026403683e7093e125422680b3046e02bc0bb421f83d635dc18341c380de01d44234149810203ee497804302260a8c95880ff23e203ec016832f22be008c3bd82c11752091c5af4119823205240218b30829304640af8b308233106404080990832262c00980f701fe4ac408c802d0ac200f419e821f0932070c4758148843f11847db41c39316026407b82a30786070a08cd2bd0232262c040809901fe158404080ff0c964ac41478433009605220b2c3f9217202546468299070a2992076cee501da36820a1c2ef03a20f3c22540419d823a0c75a8eb70082365a081c0a70a8d026e32b8b28804b1c0436d85850286183c01286ff07f218842e485b90052073c9ed80990e020cd435b91bb0052040c542801312e20b2c04d8fb90d86) (q (ReplayFast.packedGroup 6 0x18e03985e107e2001480a920900ba19640008063054a035c82b8091021a037c06a859881bf2f547828a9881ab024403985e107e2001480a902b24120174009865701aa142c27f84d708ba32d206ac21f087a10ca048c5e1202a40ac02e80130cae000438e8c6101920fd40f583070182017c2cc406380e617841f88005202a40ac904805d0cae00040a680910e3a31841fa84bd03d6087c183806301821da42cc4091829a19640008413123e0bfc25982051406116c1c68381237a109456b40738bc20fc4003920900ba004c32c86570c22467464682a50dd60c4c57889fd06da0dc43b482b10aba2b8a02ec86b0bc2004c229923f2652032402e8029025a064c0a684b10122037c671832501aa0b2c03380730941035602e801308a604b40c985e1265221ac258809101be035403340df8086320a06ac0290306338c445907d044e0e0475c4091a40e15142c081d7023e11c202ec5e104e618ac43582af056a12f403680df0186017454c8ae117a901762f082af056a09cc25e806d0c56037c061886b00ba0f3c782898f05b22cda02ec5e10c560ad43a082af04e612f4036867f040a21ac83e81fd210e037c06180e300ba06bc99483b30066042c08b812102ea0c1c27f80c080bb42bc1b2805d079e00cc03c4017802e02443b640d381aa2e045c6864905ba2424311814d01d61bac37480c916f62e541c880d3172208c4127890081d72e3432b865901aa188c30e814d156e192416e8b81044602a40008909062627f45788b77067e2e641b68b930ee6073c3e787b90d4a091420e82612706147c24180c5077602ec1ea40d58cae2e340008909054a2adc07d810f01aa07fc53e88f30c4603ac4fa80c50e3a243c3ff410f8c36467c34a40fb8bc2192416e82a516ae034432b8ab70cb22e3405480011212187407580dd0dca1bac37486f701921be45bd8b9504de0df41cc8a510452333489a82d301f60d7412980c3022a481ca1086c904f2113207dc32d156e2ddc123828d0f461ee43528b931a120dbc8518af681d70a945ab89090cae196430e80dd01d62dec1378ab7082628cc43f8b77174e0cfc12386c90ef6045477e40eb8dd628cc10340dda246467419886eb002e14b206ac15f170e4af408a803c817f04f4112859101d61a9412280bf01760ad419c8741046e0dd465d890b02ca0a8205fd185056e02bc5bd86a5048a04f42c880eb002602fc1238b57054a0354583822307220edc3e987cb0f9a1f043ce80dd03ca323c17f8b9504da441a06ec24501d605541d480a101ba032c9bb82fe81bb07dc1bd8282817f43bc05f40d5a6ca2e0205fcacb26b22ada057c69d028e0c02043c69d152101f64de834514d501a6014800b01ed01162b7802a805b0304183402388ea211423b401d944232d42cc401b8c7618e497b400d83920c1a005d057003a00a400680af005a0374151801b23722a7c011800b0089008e00d801d153e00a48dc800d015e00b406e82a300460d5c022c10f195d008e01491b900020cf4057836f160e21c41878cae803b00a400680af005a0374151801b06be043c80c8a9f005232bc1d792c6801b011480c80d5008a262c10d802300522ee401680dd00260f0c00d8233160e06f418280690da2007424d84e7001901a64c5821b037a206c5fa8304808b00a400d8001067a415c8dc8ef48047035401683c3003600040d29379032e23ac31e807f242201f40188045067a008c3b7835720ae00a48dc8b3b160e129c3808b70808b004c0064023805a0694014813306dd006e014801b054600b430d80dd091601a495880d4803708cc0148001054600b400980dd008a043c04380ff0ef609dc01e801b20ae008c0a480d7247e114c5d481bd0d2a256412384e50f562d4a00dc08701fe00a40168277007a0114009801b0dee02fc2b8836e817f00a4000905701f5006e014808701fe00b413b803d008a006c5dc8001017e415c0a440bf956202fc28a87aa810f0354151802d01ba011408784a901d6046478286c9240e4af46cc811b02ae31b42409229010e1fba0abc2330002097424e90f108a604440d0940b0266098c5c3411b805a03741e18233000212fc0d2825d093a044410b86e90e06155c25a4119805a046400d811b01aa00a490392bd02ae1c7c8d38ac702660e54558411b81aa0a8c01680dd008a043c1198001237a006c08d87250e3e481c95e816d08f2469c2298471034204cc3d58ab082db00a400d8157826602fa08dc2a3005a0374022810f237a04660d280d5240e097495e857715b5043e7d693e5097d011601680dd054600a4000835706be011406a9207257a002c0878ab902320af405f83a10a5211a208cc013000211e405880b703e606b441084ef0349002e1ab80130466002c1d28386821f043c4388ec11c9a0bac08d8efa821f0004014832d17322d4c4f98b89156218c439a864d106e20f43c9884d21b62e140b38429033e0eac6d28e911c9a099c0b6816f051607da022c00106be0d5c01680dd054600a49588bb901fe043c0228ab90681011607f834101fe05f406e8233000204640028033007a011455e85870e02008c3d584530fe61302022c0290002011208cc0ff00522ee4958801300021ef401083d9009623ac139803d0232011615e80bf0742011208cc1eb09321d82087c357002608cc0058387021e) (ReplayFast.packedGroup 6 0x1646eb84d109aa2f745f4813b112202f465a84bd0ce6013c47283d080b32b440308601065a03c43b1879304d20914782401980060d8c00c82b922710066014874d065a0d9c1ac80a9000606ac09e822500b2006408b8061083207748d680130872224460f84d11bb50066111813d044a46b405081ab0e9a1dcc3e9876700322b0403081b501de1a8406583cb1765006611187730fa61d9c3e7884d0f721cdc17680190cee0c0415b91ed03ea15f421f853c80b326d44c2899b0e6e180400c884b10aa1ed43ea83bf03e24b54844400381520d64196874d005202fc06c8737000601643e7884d130a266c300801880b30ee41c8899c8007036405f80a908320d641b1832d0e9a00a411187730f96410c0018059173a2b046e981b504621c2c5ad80d121b9016635181b50296208a001c2230ee61f3c42687b9101a1cdc3a6805b02a61a8c00c81b50bf22b2c46680f500060164216910f0a322baa001c6a304461dcc3e987670f9e1ee427987d701e207d406680a300060c320a9c2230ee61f3c3c98ac10c02018413540d986b20d8c3a6802902a60364014874d133e1d340308ad082a710640a58dd681b302fc054835906c60cb409e874d044a00a4568899f1746180406c82690f2e1e443ca87670f6a214407883090d96028415b86770f76206206cc74d06c62b4406c824501521064308802904fa084c65740d98e9a0d8c5688359174600a412282ff040a02fc30080a90d460cb409e822501b2054c366929d0d962fa439986770b26195c0f18465060248c416a415390aa1e6413540d9840a326a05fc35906ce0d8c3a68029017e2faa067c0cf054102fe08b80bf00c226d205fc32d017e045c4da8bb717ae132c1118391185a0edc11887cb16d6355c821824704de0a3205fc117065a054c4da40a986b20d9c1b1832d03ee036405f80a882a72f5c1118391076e1f4c3b385970fae30b41188b6a81eb0aec0a991ec817f04f41128059005210640ee80bf0052089409e841903ba1a7c36781f2817f0b5c3a680291ade03d405f860103ae4fac3e740bf8e9a30d45f58bb717ae088c1c883b70f9e1ee405f40a9883204f43a682250052004c8ef81951ade207c15880f500c202a407887630eca1ee43e881d7186a2fac5db8223230a0edc15b869d0a1d075e29b8be504461dca06cc41906ce04f43a682250052004c06c91df032a207c15884d101eb26d429b89ac81b30d8c1ac8419027a089401481dd03fa053420c874d01b200a4109869f087610bc07a8ecf006632340eb40f5883203d47ef828e83fb0d641b1814a83ef106409e874d044a00a442b86cf0a321a7c0ee81f385aa02ba0f2ca9f0c022d320eed0e90a7246b20ebc63b0ed9074639e823a837b0f3400541bb8c72090a028c20300a106e63088210827704ec13f41558052055200bc007002d06be2218512834303fc27c41978016190a0c1c00b2585006e000801a82fb0dd4496417583760e220b7c6db178905b61e489c682b3188411041578ad20c820aac1fd0419053e16b8a52829318441434139847e170c12d85c90cd22d9a096c89315b504861bc8900823f25d44cb41198232162208dc103132602ac4be4119820602ac4c3411790862bd2076c6e90af612ba067c29904fa1b9c104405b80b6033c424409f8d56225a048c50d0f55018e016815e80bb1114016c05d194200b402e800100c6004c04880ed022e210c226803304ea112c15f85d30822018c421802d00ba0004009809101da113401982750896027c08b850b029e1074183941d0392098208bc05d0002018c04880ed005a004c421844d0066027c024827500f207440ff8337073e0e441838139044a2f3493490e881db5054033409180ba004c32c85e1012203b4087c5f51f5a04367ef80c9026103b603180911086017400094150026196432b85e10c3a05ac267810d1676043c657898315ce03b4100410fa44e44dc18389a7014a1714571410d80c6210c016805d0002195c0628037129e0aa429391392842005c22589950d9209bc5e64091805a017403180130bc21134019809f04ea0244009800101f61c7442181d10cb2195c30e86d3099e043438180f90d3a0c1c1d08b8c821b00040e881150b220c1c1cf83a1066e0a941ce870d100642bc45b40fb8cae24ac2094091822a01240838079123e0e4c14f84130dd60e02016c05d0c3a19642f080fb005a0964086402d80ba195c2f086590026187407d8a3305f60244031844d022a043c1b6836f054a063c1ce802c821f178402e8063089a027c01980910cae196430e801301f62bc417d88430d3a1c0c286859106023b9445b83c504e20e02086c05d0cae178432c80130c3a03ec5198af108260bec000941502d6131453b8f050e0625cc559850d08c903ee02e80130bc2210c000871d019203ec2fb94151e0a2b8a07dc6f70dca1be4374871d00ba187404880630026196432b85e104220de4226875b08fa045401981070a2e12240169219060103ae06081eb17aa049a071c8c7022a247c782409180ba004c4798843012214445d68c1e8123017400988f30002038c55f802d018a02ec5e2402d81221c0401640e380ba178400988f30c3a196432b8abf01ba0a945538ea881ab07ac0ac402d817600b2048cbd511c22c12031c0630bc240ac904805d00020d1a039c1eb0059)))) (q (q (ReplayFast.packedGroup 6 0x195c01e402f845e0da41ae8363003600249838087010600bc152874b0052084c45e92d304be081432b81b105d22222043c089160e1eac5b881ed10ae1fe403f91de81074c1c1b1800900360d7411780290106022458383f10f5616ec12b89d2810700bc983836300360a943a58369045e195c01d81952206477c028803d85d222246578ab68077006c1b1835d00520e4c34f8c83007900be983836300360a941ae8369045e00a40178455018a231c0aa91df04aa08b43d58889195e20e2017d30706c6002400d835d06d208bc014802f014649cc92a89230106477c0dd88d50f5622240bd8ee4805f00a40098891016a3ffc29c80c30a39002600d82a50e960d8c1ae80050012095401d818f005e00cc01e808720b202261718b06810f0da41ae836300360024152800504aa00ec0c7802f006600f43a580130cae177c0b5810b0c3a1c041c78160807b0a943a58087054a0e7401e86270e02035c0bf842a810f195c1ce8555007a1dec3d58aee809f4af46578a968077189c01d8029015e031201dc22f027e477c152835d000a0954004800700361d2c1b18369005200ec1f787690cae00b48ce8555009e13ac1e7853b195d013e1778f0509c62f54043401b826e0fa41f583e5017a0d8c98382a50e960d7411780290026013c0c7839300f6110c32b8063073a03ec13a871d040e006c044809107460412048c09127fd022628587ab011102461a087030856141424888e91bd9013e1f480bd06c64c1c152874b06ba0da411780130cae05b48ab844d009e0ffc1fe80c908261314331870301220222027c44d07d20fac00980bf009e22ac288885b080e027a027c3e50052013c0c38511012a050a027c44d07d20fac1f2801323be0654027855f01ba11ec43b40bf889a14341fa85f116c902f601480a1283a030c32b83e5027a103404781a1284211342af83f481630fb41e38100815f16447ff813d197502ae152874b06ba08bc1c980511ffe118a00dc01b081d02a65799057056a02a48a58af28153161457940a788fe236a00dc2cd00361362051c1a1232502860af8085810a031c37b87010df6010c04c802900021134227841504e602842778451034a064c20240a1802600a431084a308b20b940de8372813f004c4fc40938d3a1532044c58d0b0a034c58340618b12046408f405b80261cf4311861d0df2195c0a68a3313fa0cec1b681ce80b311fc062848680a715a423f805300b633343a0822901f201640308089003207a40d484b7090e08a4666801903d206a43a0813d01f2004c877851100721c0c14985070f52200c1e993de8113014c02d82290ad2079c0d3890b199a1d0405d837505d21bbc044406180a643bc54f405b80a6053402d82270052000423f8569028a13bc89a8061012609342a1409386d6106c1b8406180b616042b4805b00a6051407c81cd044e4e9c83d8089017622fa02dc053029a15a415a873d0c76018402d80f903d64e9c7eb820909ba1334372808901260dac05d814e8127024c195408980a643bc55b405b88fe48c40a682b50c7603e40e8882700b648c40a682b50c7603e426e873d03a202241f088271976242c17f809306d6019a049c63b05120bc4193824f081502260a682b50c761cf407c82090dca13740578147157e0b54485830f05fd01862b4805308fe023a02dc01900cd016611481ad0eee00640f3405380b6014c4218569198e01644c280a70dd2232c23f93e7018a0ad439e8703104a1a740a684ad06260db4705405b80a6210c66380ed156e016c1d08a9e80b715a40298843198e016c23f80590e821ba406287030a12245202dc47f0e821ba446590b31946158c102805b0d1204445e084e50c72105425f405b8dd21d0438140598dd200a44e5805b01da2a7c55b81250742018441289cb09da2bac0a8811700b24f7c407877d0615018654f80ab0052272c10c86e923aa158c565819f03961e043cf828504de0a8c554405b8052272c10c800115e62b4454f93e721c202ac51b87cf0fa61f34574880d0f721e0c3ce828504da016c0cf81b703962b2c091812504de2adc554869d026612cc1228061022e016428b40618dd21cec04f854115d607643528ac080b7000457990e10f9e203401489cb0dd2403402c8825022d016626f84ed0a462baa029c843145d00862f589d900660124010404f8b8220c201ac0f9258d006609e8147003200d41b9804d99420ad201ac01903c2051c00981d5027a00d48ee8145016210c43de836a8033076c0f09135028e08ac00981d5027a00d421380bb0032023444380e110ce09ec026844d009e3c1455b89731dca1bd4328404f8f1605ec7e08caf04c61d2c02783530da9013e1b7936d2316111c1f2835a803302ec0ed81d5027a109c0a3822b002600d4532801906de059c3de83150632058c18888bb016a024c027805304c64f7c4b740538f0e154c65786730895013e7828973156d00660ed81d514ca02ec09e842703c244d42ad87470032342402988d080331d1c2ad81db03aa299405d813d003234244a040198e8e076c0ea8a650176004c01a827b0f12078400992ef07a602240748c0521f1000e1ac836706c61d3401480a900062a7c0f28b2713222d3409a8b0c80070d8c3a680290032267c00c813d044a000c8d680a1005210640ee81ab06ce0d8c3a6801317d6) (ReplayFast.packedGroup 6 0x740e38033073a09d41d18803029a196400d80210c3a0bec267835a803b002c00880a10bc2005ca0e82af00c60074226814d0cb2006c01785c5195e040c009861d05f6133c4a9402f8022002c05085e1002e0abc0a6801b0cb2004c22583fd07fe0324104861d05f605ac04f8b2918460dbc53b850d0f7500760088cbf002f00bc32c801d0c76004405085e10016004c226804d129e005c2fa810c809b0074008844d00160104031802f0cb218ec05085e1002618741568379099e0134430907916de02e426e87ed14ed013625e844b0b8a12146364041802200f61f280a0803b00bc00e800b002202840e391a5007a127c1d18063066e03dc00581c7234a0284285818f00ea016c2c8807b06020e441cf82710316131c4bb403d8022071c8d2801d01ee01bc0c4818f00ea064401780a10bc2002c00983e50746132419b80f30e7a063c009807b07360e7c528869d02fa00e60898300805f00bc00ec00b002202841528273097a0cca008c01d0c4e004200ec00b1f82435c005801d002100be00582b4803b125401e40118016288416586390e7a188c30e8039005e004c17d804115e20074002800f00224bb4557800303821b62020c71d01921be437286e90dee293c20482f2803b002c51086230c3a1cf41658639002613c4209801d234a1d6c0a68a2d01da002435a84da8073002c51082cb0c7200bc00985e119060fc400180050e7a187401c82fb074e2bc436c40398bc240ac0648c6100bd002e042800b005200e402680410df2024c2504041809a00e41fa80010132021400580390962013402b814d005203dc38a871d123e0c5c2028451000a003c0088055050224dc35387af19c60e3416a83010a1a0a3c52a8b310a7e0b2c23f849900810136042800b005203dc01c8001013212c40388371062e0534127806b27da020c18a830f00260694194804c810708d41ee406b810a002c014807106e201ac02b8083229e4db4a01408381323612038c03900e231ac01c83d300e31bdc228406b80020264042800b00720534009802906e6152c23580290002021404c800b007212c41b5831717f60dca02bc0850016053406d802901ee319411380850016053406d8001013200e4258923f255202ec01480f71116481c00c81df0a3900e6042800b029a036c009802901ee000401c822718ca13bc099888b016e0daa027c0bb06e900e602780850016053414e802901ee00e48de89e900023c149e388c9073e060201cc085001627a438b862d029a036c01480f7013200041968057009e2a1403580390152060492d8a9480734af4251803917a901ae9e992bc809f021438f87170e4a002c0a680db005203dc000804f08e2153202bc001010a087456d804f846a4f0c868404d829a469404c84b300aa0a24178831d03a612f430789e9126e04a46c583bd009a0a9c214811d0a3501368d28bbb096617d418e8ebf15562cc41a08bf305120bc40ac8adb217a1cec604403d8142004c7e082af056a12f407391a50c8a0f0c24c860f08ce18a42558379046e3104067402f825a0004160401f807a295c01e82b5055e0d7c00f854900d9007e01e82b5003e060c0178f0521de1a441d886511dc900f600982f7006900be348873b009a33341af8ca1005d00ee311861d02d100be8778fc11442164c393806a80071cf401d8359005e00240a6865708ca308c00191a504621bac20a40038e7a189c01d802f00520024001865708ca308c1b380c50c3a188c01e81b906f20f8c2f986f90b5215ac5ea8530807b00a4062803d0b5215ac0608f05145d00f601480c50df2105401e8f05013a0e2c9f18e1e807b00a4107403b8c3a188c313873d0012004c0a6802700761ba409091a480771874311873d000600240148013029a009c37c86eb0b520e5c2b58eb8804f0c4c4fe836c8007009c01d803d005e1d341128009005202ec0a68657234a0b2c0278c9b00060fd40f180e315b5013e32b8009029a18743118013009e1b4c07d887f06d9013e14d83550fba2fec1b6403d805e41a201dc02f20d20894009803b103e299201dc02f2205009e0178009029a196432b86230c3a0de40c2803b044a009c22d86f90f6100ee11291031ffe19cc25f84b507ea32ea01cc5a1087e0d02017c02f257a00e42f08c80805f0634014813d030e05e40048627102a05040848df0801302ac017818f007a4af4004930706ba1d2c32b8383027a08bc014818702f20d8c00d82a506d200ec313833101ae2f541e784ea807b0024017801b0a0e14342f086270eb900ee583803b12de098c6d28973087a2a5a004c02f260e0d743a586570706061c0c7800900360a941b4822f0052004c28880ab0bbe01c4027816b0c3a0e3a01dc96f04c6045c54b86bf088215b46e4402f80360a941b1835d045e00bc02b8331260e00f4017801b0052004c01d91030cae177c21b80bb0c4e05ac62b82cb018a2f5201dc03d005e00a405d8627014600ea038c70101760cc431384630b56286c5ea83cf0259015e01487db17ea1a7c881403d807a1d2c82c403d86d20d741b1801b160e00bc117803d10ae01c4105805680e30da400d803d10ae0d741b18b07005e0a943a5822f016201c440d403d8052006c004822f02ba477c009821325a64c349ea8a46805f4c1c1b1801b054a1d2c1b4822f005e065488191df00a2)) (q (ReplayFast.packedGroup 6 0x9400986d2804f008c01285948047189c00b80230596009432b84bf0026000c0fc80030a69008e001865920b214d200bc0270046000431380bb018a094400180270dee1cf43138657086e308c1f1851f0e02009422280170059009e00186db175a00940178027088900be004802f0c4e1152017c0030db62eb40118025000200bc2228b35134a189c3708bf6805f000c36d8bad004f0f5c00a81168047009414784190045009601286570026000c39e88f302d6009c1ff8c2307920bf47e581a31731009e32b816b0e7a009c313800300ce012c0d784170be210541fa86e901d1009e01280130806195c23640258006000403392d30062317403f804b0026311422e40218026113401982748023034c1d1400f804e003c0128273010a008400184bd21261c0405d83311086507400880ea804f003c01280850042178400190930e0202eca0e884318b202b40754025801e0f9400180851086195c32c83db0042424c05d83431846018406285f304c22ada007c00f0047000c3138572801f003c28592070042000c84980bb10862a340608a50801f008400190930a16452c0149207000602ec34893db11c63aac0e2800e8043000c010802303f500862888020804706fc72282df1d2500860018fca803f17ec2ff8116803b00948a5401b84ee00aa00cc627010a000c0599146802b0054764800304ca147c1d68511028205ba00ac0191d920024001851f0036178c019804900f204e414a850b01d600a400a401b91b21b6c5d68303173100660048ec9000600cc28f8049003201e40ff814c803300cc8f8804900f200a40ad82b2802b02ec01f80c480230f942a9400f949604bc1a6807c800f003c0038078801711f462b9119012d00260018066800b02ec06240039086002c00180050022002405040118016000c15a83c1078600140dc8011002a020436f81070092060c0cb835d17aa021c37b8456802b0014001800b055e0a7414d82b507820f0c0dc8011002a00645ea801d06c61c04583821512e50066002800300160abc14d84a520c248fc95481de802b0054002800300160abc14d82b50782004400c92bd00360d5c18a830f07be0c8c2718b868037000c00281b900160ad400d82ae803b0014001800b055e0ad40dc801112d6377c19e835f003500660028003001606e40088bd51d7200744b58ddf00320cf400f8126803b00140dc800300160abc15a835d003724dc03640199b0207246ee4015801600140018009856a09cc072806c800b000c005800500120ad41578019014200f400a886b27a600cc1b485eb0ed90066001800b000a002415a80110102065c0c1818f11c205ca004c5df000a000c008800b056a0f0c7728eb90012045464f8df927fe02ec0b8400980061bdc0058011056a177c0028013007a020434f819703060d740c7937d0c42138c0cd8888800b000c008800b1e0a001400485df193e0abc08886f70cfe1c0405d8205018a02742b280df198e38e2004c01100063c14002801908a6002455b800b00060ad41e083c3002209044b981490dd631047ee9197063601dc07e40198022238455b80098016000c15a80a900220d8c1b28117153a2b6c2fd8ee8800b0044782803d000a019456d400580223c1454f803d00223c149f480030016004415782b50026178424f84a317aa184414c829305f612ac08b8b1f188206cc1b181768007189c00c80110006196400d8f05003a00847728005029a1f1c1e080510a66008a002c0110032006c77280210cb23c1400e80090cae000c00582a5234a009c10483e30ace04c422b80e30692001400787e51416029a013c0110032006c77280210cb23c1400e80030e3a008c8c5836b18420dc2011cca123750086008801b00323c140098fdf0bea026a00ec01319aa043c226401b8036004400480030cb2002c0098081038e070c07b89d900f604542f08021054a46749ff80fb02ae1c748d0401b801200447734019994200440048003001605dc05083e500c6005e0298ee68013000c00886590026189c30e86230df2195c209803b14662bc41b882a50f8e002408a839d17aa07bc77240099e0a4f7c77240038006005c86a80090b22023a004c0030016018c00b80110cae00240a680a10bc2196400980c50c3a006400d8435089a0de40b58bef1e0a24040118117198e2c74656401b8c3a178400986e9216e009a00cc003002e187432b8009029a02842f0801307ea1be401d87010a1a25544ae8027060229dc226401780060284008803d0016064403a81890992018c004814d031e01bc32b801300f6092430e80170a020a5c5ea837f024e05d46fc4017831e01bc03a8205108e2d441cb82a10d3a00e2001c6270006002c008801308aa320c00b83670cb2006438e861d0c46257400d828f1dca215c15886e11345006e02582c28033195c32c83590016000c0c7869f06860fd41624017801200440a6800308aa004c00b871d0c3a188c01340178cae196400181910312063c0b2834307ea0352008c01b0b22010400d8017001600440508013003a231c8cf894f006e0064441808d034211347d682ff0782079a00ec041003a006c00b80110142178439e80350176013c39381eb274e023c0a683c1013e1334129836e803b005c00582ae8037004405083e500160044050941d002e178400982af0cae) (q (ReplayFast.packedGroup 4 0x4e0008a20802300048cc400f80020312004c0011351001e15a80018006019c021806900021b6c3488001803a010c0038009000204ac75740078012001c1a7400980524f6c3e44007801208d400780170066010c0148007103a20ec43e87152015003e82b800980120f5c02180290036004c00a801f1bb23eda004c01700660f5c021802900120044003881d00fe01e4023905700560114392800f112a174c164401787ae453c00d80131e92007c004c0150012010c07f832f152d004e001858300260a8c00080030495004e00080290ab2000c7544011811600a401182b4801f19142d9400b806e00840118511001e002c32c86570bbe0094000861d0dee004c226869d0bd614b2005c023004a111401193070cb2195c01083db0bbe189c00b80250002004c001861d0e0202ec378850500160cdc226807b0d3a0b8400840218046189c00b80250002000c0139307088a1b6c0108030804f210c2a88035005a00bc01386570046189c00b80250002004c00180370066008475582bf06b611cc3ad83d50906073c5c740378046009422240358046189c012805c805b00bc32b80230c4e005c01280010026000c2a8802d20ae11142f58033155e00c60d182be805f008c012844c805b210c2a886570026205c01682f9165100b62a888170cae) (ReplayFast.packedGroup 3 0x210c00080190016001c00186f10029000600280010016000c36d80091bf2068c00840098002000c00586db000e33340d1801d060e2cfc0528008800b000c0078ccd0016001a000c00b0006177c00d80130d2202ec3808001000a40ac64180c1003e3b92002c70101761a44005801b0026001434e800b0036004c05d8701001a37e4348800300e60ac4284901713663f4400b400d9bf21fac7ba800d1f69007e0cc819c8037002c001801b000d001600780030d8e002c6fc801f003a044436140018002001200fc00100b10076000811a8037000405940178002018200ac0010f65)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34790 : (runProg 6 (evenMask 217) (s34790,get4 s34790 0) p34790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h104 h106 h108 h116 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34790 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4998 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,Z5777,Z1798,Z1798⟩,⟨Z2667,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R Z192 u84 84),(R Z4056 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1084,Z5167,Z1084,Z1084⟩,⟨Z1925,Z6087,Z1925,Z1925⟩,⟨(R (R Z2991 u42 42) u62 62),(R (R Z7190 u18 18) u82 82),(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u88 Z393 88),Z4374,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5329 u86 86),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u106 Z2168 106),(R Z6424 u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u126 (R u118 Z3220 118) 126),(R Z7338 u108 108),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z590,(R Z4774 u84 84),Z590,Z590⟩,⟨Z1491,(R Z5538 u48 48),Z1491,Z1491⟩,⟨(R u126 Z2384 126),(R Z6724 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,(R (R Z7726 u94 94) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z5052 u48 48),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,Z5814,Z1822,Z1822⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z6986 u94 94),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨Z247,Z4130,Z247,Z247⟩,⟨Z1181,(R (R Z5205 u84 84) u86 86),Z1181,Z1181⟩,⟨Z1968,(R (R Z6172 u18 18) u82 82),Z1968,Z1968⟩,⟨(R u63 Z3024 63),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4498 u48 48),Z455,Z455⟩,⟨Z1387,(R Z5363 u86 86),Z1387,Z1387⟩,⟨Z2191,(R Z6544 u104 104),Z2191,Z2191⟩,⟨(R u127 Z3255 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4859,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1517,Z5598,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3536,(R (R Z7777 u104 104) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5084 u48 48) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1838,Z5915,Z1838,Z1838⟩,⟨(R u127 Z2849 127),(R (R Z7028 u108 108) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z295,(R Z4198 u84 84),Z295,Z295⟩,⟨Z1262,(R (R Z5243 u48 48) u84 84),Z1262,Z1262⟩,⟨Z2029,(R (R Z6203 u18 18) u82 82),Z2029,Z2029⟩,⟨Z3086,(R (R (R (R Z7245 u18 18) u82 82) u94 94) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z501 106),(R Z4574 u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1404,(R (R Z5393 u48 48) u86 86),Z1404,Z1404⟩,⟨(R (R Z2264 u42 42) u48 48),Z6600,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7664 u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z684,(R Z4923 u84 84),Z684,Z684⟩,⟨(R u88 Z1649 88),Z5658,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2530 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,(R (R Z7834 u108 108) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨Z979,Z5136,Z979,Z979⟩,⟨Z1897,(R Z6019 u116 116),Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R (R Z7155 u104 104) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4274 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R Z5277 u84 84),Z1295,Z1295⟩,⟨Z2095,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2095,Z2095⟩,⟨Z3124,(R (R Z7268 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R Z4710 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,Z5470,Z1430,Z1430⟩,⟨Z2343,Z6660,Z2343,Z2343⟩,⟨Z3392,(R Z7697 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z715,(R Z4946 u86 86),Z715,Z715⟩,⟨(R Z1736 u42 42),Z5723,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6875 u108 108) u116 116),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z5010,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z5784 u48 48),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6935 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4068,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,Z5185,Z1129,Z1129⟩,⟨Z1931,(R (R Z6104 u18 18) u82 82),Z1931,Z1931⟩,⟨(R u126 (R u106 Z2997 106) 126),(R (R Z7194 u18 18) u82 82),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4406 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,(R Z5337 u86 86),Z1363,Z1363⟩,⟨(R u106 Z2172 106),(R Z6466 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3235 63),(R (R Z7389 u108 108) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z599,(R Z4787 u86 86),Z599,Z599⟩,⟨(R Z1495 u94 94),Z5548,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2388 126),(R Z6737 u94 94),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3465,(R Z7736 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R Z5061 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1826,Z5830,Z1826,Z1826⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6997,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨Z263,Z4142,Z263,Z263⟩,⟨(R u88 Z1228 88),(R (R Z5218 u48 48) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1977,(R (R Z6184 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4518,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1392,(R Z5371 u86 86),Z1392,Z1392⟩,⟨Z2230,Z6555,Z2230,Z2230⟩,⟨(R u127 Z3259 127),(R Z7642 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4874,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5613 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),Z6764,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3543,(R (R Z7800 u104 104) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z940,Z5103,Z940,Z940⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5962 u18 18) u82 82),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2859,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z299 u86 86),(R Z4216 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1268,(R Z5249 u84 84),Z1268,Z1268⟩,⟨Z2036,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2036,Z2036⟩,⟨Z3094,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z505 106),Z4598,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1408,(R (R Z5408 u48 48) u86 86),Z1408,Z1408⟩,⟨Z2300,(R Z6611 u108 108),Z2300,Z2300⟩,⟨(R u127 Z3298 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z691,(R Z4928 u84 84),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5668 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6838 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3613⟩⟩,⟨⟨⟨Z165,Z3980,Z165,Z165⟩,⟨(R Z995 u24 24),(R Z5144 u48 48),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1905,(R (R Z6036 u18 18) u82 82),Z1905,Z1905⟩,⟨(R u113 Z2947 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R (R Z4298 u48 48) u86 86),Z349,Z349⟩,⟨Z1304,(R (R Z5288 u48 48) u84 84),Z1304,Z1304⟩,⟨(R Z2107 u42 42),Z6256,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z562,(R Z4716 u48 48),Z562,Z562⟩,⟨Z1439,Z5501,Z1439,Z1439⟩,⟨Z2348,(R Z6676 u108 108),Z2348,Z2348⟩,⟨Z3399,(R (R Z7705 u94 94) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R Z721 u94 94),Z4955,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u106 Z1752 106),(R Z5747 u48 48),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2598 49),(R (R Z6901 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z5019,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z5792 u48 48),Z1813,Z1813⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6975 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4080,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z5194 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1939,Z6140,Z1939,Z1939⟩,⟨(R u126 (R u106 Z3003 106) 126),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4428,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R Z5350 u86 86),Z1370,Z1370⟩,⟨(R u106 Z2182 106),(R Z6483 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3247 63),(R (R Z7437 u94 94) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z608,(R (R Z4795 u48 48) u86 86),Z608,Z608⟩,⟨Z1502,(R Z5562 u48 48),Z1502,Z1502⟩,⟨(R u126 (R u106 Z2393 106) 126),(R (R Z6749 u18 18) u82 82),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3508,(R Z7745 u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),(R Z5070 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1830,Z5855,Z1830,Z1830⟩,⟨(R u63 Z2815 63),(R Z7011 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,Z4152,Z275,Z275⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5225 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2002,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2002,Z2002⟩,⟨(R u127 Z3057 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4534,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1396,(R (R Z5378 u48 48) u86 86),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6572,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7647 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4896,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5628 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6786 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3564,(R (R Z7818 u104 104) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z962,(R Z5111 u48 48),Z962,Z962⟩,⟨Z1873,Z5991,Z1873,Z1873⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7075 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4244 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1285,(R (R Z5264 u48 48) u84 84),Z1285,Z1285⟩,⟨Z2043,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2043,Z2043⟩,⟨Z3101,(R (R Z7256 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),Z4630,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1412,Z5419,Z1412,Z1412⟩,⟨Z2327,Z6628,Z2327,Z2327⟩,⟨Z3319,(R Z7682 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z696,(R Z4937 u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5678,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6845 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3617⟩⟩,⟨⟨⟨Z178,Z3998,Z178,Z178⟩,⟨Z1048,Z5154,Z1048,Z1048⟩,⟨Z1913,Z6068,Z1913,Z1913⟩,⟨(R u113 Z2956 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4320,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1314 u18 18),(R Z5305 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2113 106),Z6311,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3164 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,Z4749,Z579,Z579⟩,⟨(R Z1445 u84 84),Z5510,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R (R Z2371 u42 42) u48 48) u62 62),(R Z6686 u108 108),(R (R (R Z2371 u42 42) u48 48) u62 62),(R (R (R Z2371 u42 42) u48 48) u62 62)⟩,⟨Z3418,(R (R Z7709 u94 94) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),Z4968,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1761,Z5756,Z1761,Z1761⟩,⟨(R u113 Z2634 113),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3730,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z5043 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R Z5807 u48 48),Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z6981,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5199 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1958 118),Z6156,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u126 (R u106 Z3008 106) 126),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4462,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R Z5355 u86 86),Z1377,Z1377⟩,⟨(R (R u106 Z2186 106) u108 108),Z6535,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3251 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4822 u48 48),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1508,(R Z5582 u48 48),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6754 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3515,(R Z7759 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,(R Z5864 u48 48),Z1834,Z1834⟩,⟨(R u127 Z2840 127),(R Z7018 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z286,(R Z4176 u48 48),Z286,Z286⟩,⟨Z1236,(R Z5232 u84 84),Z1236,Z1236⟩,⟨(R Z2024 u104 104),(R (R Z6198 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3068,(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z496,Z4544,Z496,Z496⟩,⟨Z1400,(R Z5384 u86 86),Z1400,Z1400⟩,⟨Z2251,(R Z6583 u108 108),Z2251,Z2251⟩,⟨(R u63 Z3273 63),(R Z7655 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4910,Z669,Z669⟩,⟨(R Z1628 u24 24),Z5650,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2526 113),(R Z6824 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R (R Z7826 u104 104) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R Z966 u84 84),Z5130,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1892,Z6007,Z1892,Z1892⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z7121 u94 94) u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4258 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R Z5269 u84 84),Z1289,Z1289⟩,⟨(R Z2052 u48 48),(R (R Z6219 u18 18) u82 82),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3120 u108 108),(R (R Z7261 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4680 u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1423,Z5432,Z1423,Z1423⟩,⟨Z2338,(R Z6652 u104 104),Z2338,Z2338⟩,⟨Z3352,(R (R Z7690 u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z706,(R Z4941 u86 86),Z706,Z706⟩,⟨Z1724,(R Z5713 u48 48),Z1724,Z1724⟩,⟨(R u49 Z2543 49),(R Z6860 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3632⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4034 u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1071 u86 86),Z5160,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1920,Z6079,Z1920,Z1920⟩,⟨(R (R Z2986 u42 42) u62 62),(R (R (R Z7183 u18 18) u82 82) u108 108),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u88 Z382 88),Z4334,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1330,(R Z5317 u86 86),Z1330,Z1330⟩,⟨Z2125,(R Z6408 u94 94),Z2125,Z2125⟩,⟨(R u126 (R u118 Z3211 118) 126),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z586,Z4758,Z586,Z586⟩,⟨Z1453,Z5521,Z1453,Z1453⟩,⟨(R u106 Z2379 106),(R (R Z6714 u18 18) u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3434,(R (R (R Z7715 u94 94) u104 104) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),Z4981,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨Z2655,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2655,Z2655⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3701,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z5002,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,(R Z5779 u48 48),Z1799,Z1799⟩,⟨Z2668,(R (R Z6916 u18 18) u82 82),Z2668,Z2668⟩⟩,⟨⟨(R Z193 u84 84),(R Z4058 u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5168 u48 48),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1926,(R Z6091 u116 116),Z1926,Z1926⟩,⟨(R u126 Z2992 126),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u88 Z396 88),Z4384,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5330 u86 86),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u106 Z2169 106),Z6448,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u126 (R Z3226 u94 94) 126),(R Z7345 u94 94),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨Z591,(R Z4775 u84 84),Z591,Z591⟩,⟨Z1492,Z5542,Z1492,Z1492⟩,⟨(R u106 Z2385 106),Z6727,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3456,(R (R Z7731 u94 94) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨(R u15 Z766 15),Z5054,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1823,(R Z5824 u48 48),Z1823,Z1823⟩,⟨(R u126 (R u118 Z2790 118) 126),(R (R Z6987 u94 94) u108 108),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨Z259,Z4134,Z259,Z259⟩,⟨(R u88 Z1216 88),(R (R Z5206 u84 84) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u118 Z1969 118),(R (R Z6174 u18 18) u82 82),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u63 Z3025 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4500 u48 48),Z459,Z459⟩,⟨Z1388,(R Z5364 u86 86),Z1388,Z1388⟩,⟨Z2212,Z6548,Z2212,Z2212⟩,⟨(R u127 Z3256 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4864 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1522 u62 62),(R Z5604 u48 48),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6760 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3539,(R (R Z7779 u104 104) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1848,(R Z5943 u116 116),Z1848,Z1848⟩,⟨(R u127 Z2850 127),(R (R Z7040 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4206 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1264,(R Z5244 u84 84),Z1264,Z1264⟩,⟨Z2031,(R (R Z6204 u18 18) u82 82),Z2031,Z2031⟩,⟨Z3087,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z502,(R Z4576 u48 48),Z502,Z502⟩,⟨Z1405,(R Z5394 u86 86),Z1405,Z1405⟩,⟨(R Z2266 u42 42),(R Z6604 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3295 127),Z7666,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z688,(R Z4924 u84 84),Z688,Z688⟩,⟨(R u88 Z1650 88),(R Z5659 u48 48),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2531 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3593,(R (R Z7843 u108 108) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z980,Z5138,Z980,Z980⟩,⟨Z1899,Z6031,Z1899,Z1899⟩,⟨(R u113 Z2940 113),(R Z7163 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4276 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,(R (R Z5281 u48 48) u84 84),Z1298,Z1298⟩,⟨Z2096,(R (R Z6230 u18 18) u82 82),Z2096,Z2096⟩,⟨(R u63 Z3140 63),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4712 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1432,(R Z5477 u48 48),Z1432,Z1432⟩,⟨Z2344,(R Z6663 u116 116),Z2344,Z2344⟩,⟨Z3394,(R (R Z7698 u94 94) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4948 u48 48) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1737 u42 42),(R Z5728 u48 48),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2575 113),(R Z6882 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z5012,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5786,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6971 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z4070,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R Z5187 u48 48),Z1141,Z1141⟩,⟨Z1933,Z6135,Z1933,Z1933⟩,⟨(R u126 Z2998 126),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4408 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5341 u86 86),Z1364,Z1364⟩,⟨(R u106 Z2179 106),(R Z6474 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3241 63),(R Z7416 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z602,(R Z4788 u86 86),Z602,Z602⟩,⟨(R Z1496 u94 94),Z5551,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2390 126),Z6744,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,(R Z7738 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z5063 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1827,(R Z5832 u48 48),Z1827,Z1827⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6998 u116 116),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z267,Z4144,Z267,Z267⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5222 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1978,(R (R Z6186 u18 18) u82 82),Z1978,Z1978⟩,⟨(R u127 Z3050 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4520,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1393,(R Z5373 u86 86),Z1393,Z1393⟩,⟨Z2235,(R Z6559 u116 116),Z2235,Z2235⟩,⟨(R u127 Z3260 127),Z7643,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4879 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5614,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),Z6766,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3553,(R Z7802 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z943,Z5104,Z943,Z943⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5963 u18 18) u82 82),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2880 u54 54),(R (R (R Z7048 u18 18) u82 82) u108 108),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z300,(R (R Z4238 u48 48) u84 84),Z300,Z300⟩,⟨Z1277,(R (R Z5254 u48 48) u84 84),Z1277,Z1277⟩,⟨Z2037,(R (R Z6210 u18 18) u82 82),Z2037,Z2037⟩,⟨Z3095,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3095,Z3095⟩⟩,⟨⟨Z506,Z4602,Z506,Z506⟩,⟨Z1409,(R (R Z5412 u48 48) u86 86),Z1409,Z1409⟩,⟨Z2312,(R Z6612 u108 108),Z2312,Z2312⟩,⟨(R u127 Z3299 127),(R Z7672 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z692,(R (R Z4933 u48 48) u84 84),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6839,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3614⟩⟩,⟨⟨⟨Z172,(R Z3982 u84 84),Z172,Z172⟩,⟨(R (R Z996 u18 18) u24 24),Z5146,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1906,Z6054,Z1906,Z1906⟩,⟨(R u113 Z2952 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R (R Z4300 u48 48) u86 86),Z353,Z353⟩,⟨Z1307,(R (R Z5299 u48 48) u84 84),Z1307,Z1307⟩,⟨(R Z2108 u42 42),(R Z6283 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z565,(R Z4735 u86 86),Z565,Z565⟩,⟨(R Z1441 u84 84),(R Z5504 u48 48),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2357,(R (R Z6678 u108 108) u116 116),Z2357,Z2357⟩,⟨Z3412,(R Z7706 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u94 94),Z4961,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u106 Z1753 106),(R Z5748 u48 48),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2610 49),(R (R Z6902 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z755 79),(R Z5025 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1814,Z5802,Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R Z6977 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4084,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R Z5196 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1942,(R Z6144 u104 104),Z1942,Z1942⟩,⟨(R u126 Z3004 126),(R (R Z7215 u18 18) u82 82),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5352 u86 86),Z1371,Z1371⟩,⟨(R (R u106 Z2183 106) u108 108),Z6490,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7471 u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z612,(R Z4797 u86 86),Z612,Z612⟩,⟨Z1503,(R Z5573 u48 48),Z1503,Z1503⟩,⟨(R u126 Z2394 126),(R (R Z6751 u18 18) u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3510,(R (R Z7749 u104 104) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),(R Z5071 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1831,(R Z5857 u48 48),Z1831,Z1831⟩,⟨(R u63 Z2826 63),Z7012,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z277,Z4156,Z277,Z277⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5226 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2015,(R (R Z6194 u18 18) u82 82),Z2015,Z2015⟩,⟨(R u127 Z3061 127),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,Z4536,Z491,Z491⟩,⟨Z1397,(R Z5379 u86 86),Z1397,Z1397⟩,⟨(R Z2240 u108 108),(R Z6576 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3264,Z7648,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4898 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5639 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6818 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3566,(R (R Z7820 u104 104) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z963,Z5127,Z963,Z963⟩,⟨Z1874,Z5994,Z1874,Z1874⟩,⟨(R Z2884 u24 24),(R Z7107 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4246 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1286,(R Z5265 u84 84),Z1286,Z1286⟩,⟨Z2046,(R (R (R Z6215 u18 18) u82 82) u108 108),Z2046,Z2046⟩,⟨Z3110,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z524 15),(R Z4634 u48 48),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,Z5421,Z1413,Z1413⟩,⟨Z2328,(R Z6632 u104 104),Z2328,Z2328⟩,⟨Z3320,Z7684,Z3320,Z3320⟩⟩,⟨⟨Z697,(R Z4938 u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5698 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6849 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3618⟩⟩,⟨⟨⟨Z180,Z4002,Z180,Z180⟩,⟨Z1063,Z5155,Z1063,Z1063⟩,⟨Z1917,Z6071,Z1917,Z1917⟩,⟨(R u113 Z2958 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4322,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1317,(R (R Z5307 u48 48) u84 84),Z1317,Z1317⟩,⟨(R u106 Z2115 106),Z6320,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3165 127),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,(R Z4751 u84 84),Z580,Z580⟩,⟨(R Z1446 u84 84),Z5511,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R (R Z2373 u42 42) u62 62),(R Z6688 u108 108),(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3420,(R (R Z7712 u94 94) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),Z4969,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z5757 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z5047 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1819,Z5809,Z1819,Z1819⟩,⟨(R u113 Z2745 113),(R Z6982 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1959,(R Z6159 u116 116),Z1959,Z1959⟩,⟨(R u126 Z3009 126),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4464,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5359 u48 48) u86 86),Z1381,Z1381⟩,⟨(R u106 Z2187 106),Z6536,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3252 127),(R (R Z7615 u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4834 u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1511,Z5587,Z1511,Z1511⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6755 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,(R (R Z7760 u108 108) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3830,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5078 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1835,Z5866,Z1835,Z1835⟩,⟨(R u127 Z2841 127),(R (R Z7019 u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z288,Z4178,Z288,Z288⟩,⟨Z1247,(R Z5236 u84 84),Z1247,Z1247⟩,⟨(R Z2025 u104 104),(R (R Z6199 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3071,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3071,Z3071⟩⟩,⟨⟨Z497,Z4548,Z497,Z497⟩,⟨Z1401,(R (R Z5386 u48 48) u86 86),Z1401,Z1401⟩,⟨Z2252,(R Z6584 u108 108),Z2252,Z2252⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7657 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z671,(R Z4917 u48 48),Z671,Z671⟩,⟨Z1629,Z5653,Z1629,Z1629⟩,⟨(R u113 Z2527 113),(R Z6826 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3577,(R (R Z7827 u104 104) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z148,Z3875,Z148,Z148⟩,⟨(R Z967 u84 84),Z5133,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨Z2912,(R (R Z7123 u94 94) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R Z4262 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,(R (R Z5273 u48 48) u84 84),Z1291,Z1291⟩,⟨(R Z2055 u48 48),(R (R Z6220 u18 18) u82 82),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7262 u18 18) u82 82) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z544 79),Z4686,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1424,(R Z5439 u48 48),Z1424,Z1424⟩,⟨Z2339,(R Z6655 u108 108),Z2339,Z2339⟩,⟨Z3355,(R Z7691 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z708,(R Z4942 u86 86),Z708,Z708⟩,⟨(R Z1733 u42 42),Z5715,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2544 49),(R (R Z6864 u104 104) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3633⟩⟩,⟨⟨⟨Z189,(R Z4036 u48 48),Z189,Z189⟩,⟨(R Z1072 u86 86),(R Z5161 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1922,Z6080,Z1922,Z1922⟩,⟨(R (R Z2988 u42 42) u62 62),(R (R Z7184 u18 18) u82 82),(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4354 u48 48),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5323 u48 48) u86 86),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2128,Z6412,Z2128,Z2128⟩,⟨(R u126 (R u118 Z3214 118) 126),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z587,Z4762,Z587,Z587⟩,⟨Z1464,(R Z5528 u48 48),Z1464,Z1464⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6715,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3437,(R (R Z7717 u94 94) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z743 79),(R Z4987 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,Z5763,Z1789,Z1789⟩,⟨Z2664,(R (R Z6911 u18 18) u82 82),Z2664,Z2664⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z5008 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,Z5781,Z1800,Z1800⟩,⟨Z2671,Z6920,Z2671,Z2671⟩⟩,⟨⟨Z194,(R Z4060 u86 86),Z194,Z194⟩,⟨(R (R Z1100 u24 24) u54 54),Z5170,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1928,(R (R Z6102 u18 18) u82 82),Z1928,Z1928⟩,⟨(R u106 Z2994 106),(R (R Z7192 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4398,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R Z5331 u86 86),Z1341,Z1341⟩,⟨(R u106 Z2170 106),(R Z6450 u94 94),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3233 63),(R Z7359 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z593,(R (R Z4780 u48 48) u84 84),Z593,Z593⟩,⟨Z1493,Z5545,Z1493,Z1493⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6728 u116 116),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3460,Z7733,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R Z5057 u84 84) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1824,Z5826,Z1824,Z1824⟩,⟨(R u118 Z2791 118),Z6993,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z261,Z4138,Z261,Z261⟩,⟨(R u88 Z1217 88),(R Z5208 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u118 Z1970 118),(R (R Z6176 u18 18) u82 82),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u63 Z3037 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4506,Z471,Z471⟩,⟨Z1389,(R Z5365 u86 86),Z1389,Z1389⟩,⟨Z2214,(R Z6551 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3257 127),(R Z7639 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4866,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5606,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6761 u18 18) u82 82) u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3540,(R (R Z7788 u108 108) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z917,(R Z5086 u86 86),Z917,Z917⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5955,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),(R (R Z7041 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4208 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1265,(R Z5245 u84 84),Z1265,Z1265⟩,⟨Z2033,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2033,Z2033⟩,⟨Z3091,(R (R Z7248 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z503 106),Z4580,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1406,(R (R Z5404 u48 48) u86 86),Z1406,Z1406⟩,⟨(R (R Z2268 u42 42) u48 48),Z6607,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u127 Z3296 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,(R Z4926 u84 84),Z689,Z689⟩,⟨(R Z1655 u94 94),Z5661,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6835 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3594⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,⟨Z990,Z5139,Z990,Z990⟩,⟨Z1900,(R (R Z6034 u18 18) u82 82),Z1900,Z1900⟩,⟨(R u113 Z2943 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4290 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,(R Z5282 u84 84),Z1300,Z1300⟩,⟨(R Z2104 u42 42),(R (R Z6231 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4714 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1433,(R Z5484 u48 48),Z1433,Z1433⟩,⟨Z2345,Z6672,Z2345,Z2345⟩,⟨Z3395,(R (R Z7700 u94 94) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z719,(R Z4949 u86 86),Z719,Z719⟩,⟨(R u106 Z1749 106),(R Z5739 u48 48),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2594,(R Z6894 u104 104),Z2594,Z2594⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z5017 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1810,Z5790,Z1810,Z1810⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6972,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R Z5188 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1935,Z6136,Z1935,Z1935⟩,⟨(R u106 Z3001 106),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4422,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R (R Z5348 u48 48) u86 86),Z1366,Z1366⟩,⟨(R u106 Z2180 106),(R Z6475 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3242 63),(R Z7423 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z603,(R Z4789 u86 86),Z603,Z603⟩,⟨(R Z1497 u94 94),(R Z5555 u48 48),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6745 u116 116),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3500,(R Z7743 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),(R Z5064 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1828,(R Z5833 u48 48),Z1828,Z1828⟩,⟨Z2806,(R Z7002 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z270,Z4146,Z270,Z270⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5223 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1996,(R (R Z6188 u18 18) u82 82),Z1996,Z1996⟩,⟨(R u127 Z3051 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z486,Z4522,Z486,Z486⟩,⟨Z1394,(R Z5374 u86 86),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6568,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3261 127),Z7644,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4890 u48 48),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5615,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6769,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3560,(R Z7808 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,Z5105,Z960,Z960⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5964 u18 18) u82 82),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7050 u18 18) u82 82) u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4239 u48 48) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1282,(R Z5258 u84 84),Z1282,Z1282⟩,⟨Z2040,(R (R Z6211 u18 18) u82 82),Z2040,Z2040⟩,⟨Z3096,(R (R Z7253 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4606 u48 48),Z512,Z512⟩,⟨Z1410,(R (R Z5413 u48 48) u86 86),Z1410,Z1410⟩,⟨Z2319,Z6615,Z2319,Z2319⟩,⟨(R u127 Z3300 127),(R Z7678 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z694,(R Z4934 u84 84),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5676 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6841 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3615⟩⟩,⟨⟨⟨Z174,(R Z3986 u86 86),Z174,Z174⟩,⟨Z1023,Z5148,Z1023,Z1023⟩,⟨Z1911,(R Z6060 u94 94),Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,(R Z4306 u86 86),Z366,Z366⟩,⟨Z1311,(R Z5301 u84 84),Z1311,Z1311⟩,⟨(R u106 Z2110 106),Z6292,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z567,Z4742,Z567,Z567⟩,⟨(R Z1442 u84 84),Z5506,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R (R Z2369 u42 42) u48 48) u62 62),(R (R Z6679 u108 108) u116 116),(R (R (R Z2369 u42 42) u48 48) u62 62),(R (R (R Z2369 u42 42) u48 48) u62 62)⟩,⟨Z3413,(R (R Z7707 u94 94) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z723 u94 94),Z4963,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u106 Z1755 106),Z5750,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2632 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R Z5032 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,(R Z5803 u48 48),Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z6978,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4106 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R (R Z5197 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u118 Z1956 118),(R Z6151 u108 108),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u106 Z3005 106),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4454 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z5353 u86 86),Z1375,Z1375⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6504 u94 94),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3249 127),(R Z7580 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4809 u48 48),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1505,(R Z5577 u48 48),Z1505,Z1505⟩,⟨Z2401,(R (R Z6752 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3512,(R Z7750 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z793 79),(R Z5074 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1832,(R Z5858 u48 48),Z1832,Z1832⟩,⟨(R u127 Z2834 127),(R Z7013 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z282,Z4160,Z282,Z282⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5227 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2016,(R (R Z6195 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u127 Z3062 127),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4538 u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,(R Z5380 u86 86),Z1398,Z1398⟩,⟨Z2241,Z6579,Z2241,Z2241⟩,⟨(R u63 Z3269 63),(R Z7649 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4899 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5647 u48 48),Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6819,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R (R Z7823 u104 104) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z964 u84 84),Z5128,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z5995,Z1879,Z1879⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7111 u104 104),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4248 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R Z5266 u84 84),Z1287,Z1287⟩,⟨Z2049,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2049,Z2049⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7259 u18 18) u82 82),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4636 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,Z5422,Z1414,Z1414⟩,⟨Z2329,(R (R Z6636 u104 104) u108 108),Z2329,Z2329⟩,⟨Z3324,(R Z7688 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z702,(R Z4939 u86 86),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5702 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6851 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3619⟩⟩,⟨⟨⟨Z182,Z4008,Z182,Z182⟩,⟨Z1065,Z5157,Z1065,Z1065⟩,⟨Z1918,Z6072,Z1918,Z1918⟩,⟨Z2961,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z378 u24 24),Z4324,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1318,(R (R Z5308 u48 48) u84 84),Z1318,Z1318⟩,⟨(R u106 Z2116 106),(R Z6324 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3166 127),(R (R (R (R Z7284 u18 18) u82 82) u108 108) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,Z4754,Z581,Z581⟩,⟨Z1447,Z5512,Z1447,Z1447⟩,⟨(R u106 Z2375 106),(R Z6706 u116 116),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3432,(R (R (R Z7713 u94 94) u104 104) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),(R Z4975 u48 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,Z5758,Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),Z5049,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1820,(R Z5811 u48 48),Z1820,Z1820⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6983 u94 94),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4122 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R (R Z5203 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u118 Z1960 118),Z6168,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u126 (R u106 Z3010 106) 126),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4470,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5360 u86 86),Z1382,Z1382⟩,⟨(R (R u106 Z2188 106) u108 108),Z6539,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3253 127),(R Z7633 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4845 u48 48),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1512,(R Z5594 u48 48),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6756 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3528,Z7770,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5079 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1836,(R Z5869 u48 48),Z1836,Z1836⟩,⟨(R u127 Z2846 127),(R Z7021 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,Z4182,Z291,Z291⟩,⟨Z1259,(R Z5237 u84 84),Z1259,Z1259⟩,⟨(R Z2027 u104 104),(R (R Z6200 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3083,(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u106 Z498 106),Z4560,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1402,(R Z5387 u86 86),Z1402,Z1402⟩,⟨Z2262,Z6587,Z2262,Z2262⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7660 u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z679,Z4919,Z679,Z679⟩,⟨(R Z1630 u24 24),Z5654,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6829 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3578,(R Z7829 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨Z969,(R Z5134 u48 48),Z969,Z969⟩,⟨Z1894,(R Z6011 u108 108),Z1894,Z1894⟩,⟨(R u49 Z2920 49),Z7137,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4266 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,(R Z5274 u84 84),Z1292,Z1292⟩,⟨(R Z2056 u48 48),(R (R (R Z6222 u18 18) u82 82) u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z7265 u18 18) u82 82) u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4694 u48 48),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1426,Z5464,Z1426,Z1426⟩,⟨Z2341,(R Z6656 u108 108),Z2341,Z2341⟩,⟨Z3359,(R Z7693 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z710,(R Z4943 u86 86),Z710,Z710⟩,⟨(R Z1734 u42 42),(R Z5721 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2549 49),(R Z6865 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3635⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4040,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1074 u86 86),Z5162,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,(R Z6083 u108 108),Z1923,Z1923⟩,⟨(R Z2989 u42 42),(R (R (R Z7185 u18 18) u82 82) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z390,(R Z4356 u48 48),Z390,Z390⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5324 u86 86),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2135,Z6415,Z2135,Z2135⟩,⟨(R u126 Z3215 126),Z7295,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z588,Z4766,Z588,Z588⟩,⟨Z1471,Z5532,Z1471,Z1471⟩,⟨(R u106 Z2381 106),Z6719,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3439,(R (R Z7723 u94 94) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z744 79),Z4988,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R Z5764 u48 48),Z1796,Z1796⟩,⟨Z2665,(R (R (R Z6912 u18 18) u82 82) u108 108),Z2665,Z2665⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z5009,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1801,(R Z5783 u48 48),Z1801,Z1801⟩,⟨Z2700,(R Z6929 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z4066,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z5179 u48 48),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨Z1929,(R (R Z6103 u18 18) u82 82),Z1929,Z1929⟩,⟨Z2995,(R (R Z7193 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z406,Z4402,Z406,Z406⟩,⟨Z1343,(R (R Z5336 u48 48) u86 86),Z1343,Z1343⟩,⟨(R u106 Z2171 106),Z6454,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3234 63),(R (R Z7380 u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z594,(R Z4785 u86 86),Z594,Z594⟩,⟨(R Z1494 u94 94),(R Z5547 u48 48),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u106 Z2387 106),(R (R Z6731 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3463,(R Z7734 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z5059 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1825,(R Z5828 u48 48),Z1825,Z1825⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6996 u108 108),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨Z262,Z4140,Z262,Z262⟩,⟨(R u88 Z1218 88),(R Z5212 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1972 u104 104),(R (R Z6182 u18 18) u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4516,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1390,(R (R Z5369 u48 48) u86 86),Z1390,Z1390⟩,⟨Z2229,(R Z6552 u108 108),Z2229,Z2229⟩,⟨(R u127 Z3258 127),(R (R Z7640 u94 94) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4872 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5608,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6763 u18 18) u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3542,(R (R Z7798 u104 104) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,Z5093,Z922,Z922⟩,⟨(R (R Z1866 u104 104) u108 108),Z5960,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2855,(R (R (R Z7042 u18 18) u82 82) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u86 86),(R Z4212 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1267,(R Z5248 u84 84),Z1267,Z1267⟩,⟨Z2034,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2034,Z2034⟩,⟨Z3093,(R (R Z7249 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z504 106),Z4584,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1407,(R Z5406 u86 86),Z1407,Z1407⟩,⟨Z2295,Z6608,Z2295,Z2295⟩,⟨(R u127 Z3297 127),(R Z7669 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,(R Z4927 u84 84),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5663,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3598⟩⟩,⟨⟨⟨Z164,Z3978,Z164,Z164⟩,⟨(R (R Z992 u18 18) u24 24),Z5140,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1901,(R (R Z6035 u18 18) u82 82),Z1901,Z1901⟩,⟨(R u113 Z2946 113),(R Z7171 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4294 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,(R Z5283 u84 84),Z1301,Z1301⟩,⟨(R Z2105 u42 42),(R (R Z6232 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4715 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1436,Z5494,Z1436,Z1436⟩,⟨Z2347,(R Z6675 u108 108),Z2347,Z2347⟩,⟨Z3397,(R (R Z7702 u94 94) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u94 94),(R Z4950 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,⟨(R u49 Z2597 49),(R Z6896 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z5018,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,Z5791,Z1812,Z1812⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6974,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z4074,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1151 u24 24),Z5190,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1937,Z6139,Z1937,Z1937⟩,⟨(R u126 Z3002 126),(R (R Z7198 u18 18) u82 82),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4424,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5349 u86 86),Z1369,Z1369⟩,⟨(R u106 Z2181 106),(R Z6482 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3244 63),(R Z7429 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z605,(R Z4790 u86 86),Z605,Z605⟩,⟨Z1501,Z5556,Z1501,Z1501⟩,⟨(R u106 Z2392 106),(R (R Z6748 u18 18) u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3505,Z7744,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),(R (R Z5069 u48 48) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1829,(R Z5853 u48 48),Z1829,Z1829⟩,⟨(R u63 Z2814 63),(R Z7009 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z272,Z4148,Z272,Z272⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5224 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2001,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2001,Z2001⟩,⟨(R u127 Z3056 127),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z488,Z4524,Z488,Z488⟩,⟨Z1395,(R Z5376 u86 86),Z1395,Z1395⟩,⟨(R Z2237 u108 108),Z6571,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3262 127),(R Z7645 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4894 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5621 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6774 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3561,(R (R Z7809 u108 108) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z961,Z5106,Z961,Z961⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5967,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z7052 u18 18) u82 82),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4240 u48 48) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1283,(R Z5259 u84 84),Z1283,Z1283⟩,⟨Z2042,(R (R Z6212 u18 18) u82 82),Z2042,Z2042⟩,⟨Z3097,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z518 15),(R Z4608 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,(R Z5415 u86 86),Z1411,Z1411⟩,⟨Z2326,(R Z6619 u116 116),Z2326,Z2326⟩,⟨Z3318,(R (R Z7679 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4935 u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5677,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6843 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3616⟩⟩,⟨⟨⟨Z176,Z3994,Z176,Z176⟩,⟨Z1025,(R Z5153 u48 48),Z1025,Z1025⟩,⟨Z1912,Z6067,Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4308 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1312 u18 18),(R (R Z5303 u48 48) u84 84),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u106 Z2112 106),Z6302,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3163 127),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z576,(R Z4747 u48 48),Z576,Z576⟩,⟨(R Z1444 u84 84),Z5509,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z6680 u108 108) u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3417,(R Z7708 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),Z4966,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1756 106),Z5755,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2633 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,Z5042,Z758,Z758⟩,⟨Z1817,Z5805,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6979 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4108 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R (R Z5198 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1957,(R Z6152 u108 108),Z1957,Z1957⟩,⟨(R u106 Z3007 106),(R (R Z7219 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4456 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R Z5354 u86 86),Z1376,Z1376⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6512 u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3250 127),(R (R Z7581 u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4817,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1506,(R Z5581 u48 48),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3514,(R (R Z7751 u104 104) u116 116),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z794 79),(R Z5076 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1833,(R Z5863 u48 48),Z1833,Z1833⟩,⟨(R u127 Z2837 127),(R (R Z7017 u104 104) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,(R Z4174 u48 48),Z284,Z284⟩,⟨Z1235,(R (R Z5231 u48 48) u84 84),Z1235,Z1235⟩,⟨Z2019,(R (R Z6196 u18 18) u82 82),Z2019,Z2019⟩,⟨(R u127 Z3063 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4540 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1399,(R Z5382 u86 86),Z1399,Z1399⟩,⟨Z2250,Z6580,Z2250,Z2250⟩,⟨(R u63 Z3271 63),(R Z7653 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4907,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R Z5648 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2525 113),(R Z6822 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3574,(R (R (R Z7824 u104 104) u108 108) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R Z965 u84 84),Z5129,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7115 u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4254 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R Z5268 u84 84),Z1288,Z1288⟩,⟨(R Z2051 u48 48),(R (R Z6218 u18 18) u82 82),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3119 u116 116),(R (R (R Z7260 u18 18) u82 82) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4678 u48 48),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1421,(R Z5427 u48 48),Z1421,Z1421⟩,⟨Z2330,(R Z6640 u104 104),Z2330,Z2330⟩,⟨Z3351,(R Z7689 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z704,(R Z4940 u86 86),Z704,Z704⟩,⟨Z1712,(R Z5703 u48 48),Z1712,Z1712⟩,⟨Z2541,(R Z6853 u116 116),Z2541,Z2541⟩,Z3620⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,⟨(R Z1070 u86 86),Z5159,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,(R Z6076 u104 104),Z1919,Z1919⟩,⟨Z2965,(R (R Z7182 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z379 u24 24),Z4326,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1324,(R Z5310 u84 84),Z1324,Z1324⟩,⟨Z2121,(R Z6331 u108 108),Z2121,Z2121⟩,⟨(R u126 (R u118 Z3208 118) 126),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z585,Z4756,Z585,Z585⟩,⟨Z1452,(R Z5517 u48 48),Z1452,Z1452⟩,⟨(R u126 Z2377 126),Z6713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,(R (R Z7714 u94 94) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z741 15),Z4980,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1786,Z5759,Z1786,Z1786⟩,⟨(R Z2645 u116 116),(R (R Z6909 u18 18) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z5051 u48 48),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,(R Z5812 u48 48),Z1821,Z1821⟩,⟨(R u118 Z2782 118),(R (R Z6985 u94 94) u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z244,(R Z4126 u86 86),Z244,Z244⟩,⟨Z1171,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1171,Z1171⟩,⟨(R u118 Z1967 118),(R (R Z6170 u18 18) u82 82),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3018,(R (R Z7226 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4484,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R Z5361 u86 86),Z1383,Z1383⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨(R u127 Z3254 127),(R Z7635 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R Z4855 u48 48),Z618,Z618⟩,⟨Z1514,Z5596,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3531,Z7775,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1837,(R (R Z5887 u18 18) u82 82),Z1837,Z1837⟩,⟨(R u127 Z2847 127),(R Z7027 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4190 u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1260,(R Z5239 u84 84),Z1260,Z1260⟩,⟨(R Z2028 u104 104),(R (R Z6202 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3085,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z500 106),Z4568,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1403,(R Z5388 u86 86),Z1403,Z1403⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6591 u116 116),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7662 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z681,(R (R Z4921 u84 84) u86 86),Z681,Z681⟩,⟨(R Z1631 u24 24),Z5655,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2529 113),(R Z6830 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3579,(R (R Z7831 u104 104) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨Z978,Z5135,Z978,Z978⟩,⟨Z1896,(R Z6012 u108 108),Z1896,Z1896⟩,⟨(R u49 Z2921 49),(R Z7154 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4270 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R Z5275 u84 84),Z1294,Z1294⟩,⟨Z2083,(R (R (R Z6223 u18 18) u82 82) u116 116),Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7267 u18 18) u82 82) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4696 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,(R Z5469 u48 48),Z1427,Z1427⟩,⟨Z2342,Z6659,Z2342,Z2342⟩,⟨Z3380,(R (R Z7694 u94 94) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z712,(R Z4944 u86 86),Z712,Z712⟩,⟨Z1735,Z5722,Z1735,Z1735⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6866 u104 104) u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3637⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4050,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1075,Z5163,Z1075,Z1075⟩,⟨Z1924,(R Z6084 u108 108),Z1924,Z1924⟩,⟨(R (R Z2990 u42 42) u62 62),(R (R Z7187 u18 18) u82 82),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u88 Z391 88),Z4370,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1338 u82 82),(R Z5328 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2167 106),(R Z6423 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u126 (R u118 Z3217 118) 126),(R Z7332 u94 94),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z589,(R (R Z4768 u84 84) u86 86),Z589,Z589⟩,⟨Z1490,Z5533,Z1490,Z1490⟩,⟨(R u126 Z2382 126),(R Z6720 u94 94),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,(R (R (R Z7724 u94 94) u108 108) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),Z4989,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1797,(R Z5775 u48 48),Z1797,Z1797⟩,⟨Z2666,(R (R Z6913 u18 18) u82 82),Z2666,Z2666⟩,Z3697⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34790 ok34790)
