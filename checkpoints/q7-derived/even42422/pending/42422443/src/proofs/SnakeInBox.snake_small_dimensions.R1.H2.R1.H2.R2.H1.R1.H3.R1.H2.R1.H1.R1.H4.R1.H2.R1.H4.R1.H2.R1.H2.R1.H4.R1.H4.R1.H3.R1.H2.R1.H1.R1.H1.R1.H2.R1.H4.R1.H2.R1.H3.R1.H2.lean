import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s34134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393368) (lf 1098976173398310960) (lf 57349)) (node (lf 57727649128457) (lf 9150449847353957941294) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858267791) (lf 882810542271004722) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147479) (lf 936825695555420172) (lf 8121147479) (lf 8121147479))) (node (node (lf 11342520455) (lf 864770297587499024) (lf 7748515314347014651954) (lf 11342520455)) (node (lf 133603213631667) (lf 9298276008120105762874) (lf 133603213631667) (lf 133603213631667)) (node (lf 990909030104334484) (lf 115461539594322) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105583) (lf 909828289731313720) (lf 2105583) (lf 2105583))) (node (node (lf 5570224147) (lf 9298239956233342550032) (lf 1098979471933669432) (lf 5570224147)) (node (lf 136351858475176) (lf 105012488110088) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892581) (lf 909801896485978120) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 945846087204601892) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 9150368779262130241576) (lf 990906274210873424) (lf 1269911)) (node (lf 14295801989) (lf 801730900001177636) (lf 14295801989) (lf 14295801989)) (node (lf 7449731119) (lf 7453223273088327909388) (lf 7449731119) (lf 7449731119)) (node (lf 3277149) (lf 91266444820518) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1335431) (lf 1080959579020197934) (lf 990895278289027120) (lf 1335431)) (node (lf 11745452171) (lf 9298276001523035996206) (lf 11745452171) (lf 11745452171)) (node (lf 16174948559) (lf 882808887433527356) (lf 16174948559) (lf 16174948559)) (node (lf 8121032761) (lf 909817294615035940) (lf 8121032761) (lf 8121032761))) (node (node (lf 11476885643) (lf 8855193839290336739344) (lf 7748569357542543196210) (lf 11476885643)) (node (lf 64325255864357) (lf 9150666030031676768320) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120868889) (lf 6051162634893771505672) (lf 8120868889) (lf 8120868889)) (node (lf 17249050873) (lf 891820488291565636) (lf 17249050873) (lf 17249050873))) (node (node (lf 116558232961156) (lf 927837185984806936) (lf 936852083834486844) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 882782499154460684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 6936804508817045258248) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 7231952429390097743908) (lf 3424567) (lf 3424567))) (node (node (lf 1368227) (lf 7896071247040891846696) (lf 1368227) (lf 1368227)) (node (lf 14027382921) (lf 105014367158308) (lf 14027382921) (lf 14027382921)) (node (lf 111225898279995991998988336) (lf 828739301008605196) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3285391) (lf 882796793409601574) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 1080969474624847936) (lf 1098987168514752560) (lf 13221568645)) (node (lf 26941189349415) (lf 1116998268757737524) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361361107) (lf 107759119622212) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980598971) (lf 828755799857102890) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 864770297587728400) (lf 7748479288848530505784) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 9150548947436481200212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820175514) (lf 882786899952435208) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293443) (lf 111060607402058) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1080963973643681816) (lf 9002947964452679057476) (lf 1269787)) (node (lf 16980123837) (lf 91269397995558) (lf 16980123837) (lf 16980123837)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 7748515306650433257508) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120682653817520134) (lf 8855419032465845207080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 945860936248999974) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 7231952416195958210572) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 828755793683021866) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355786375) (lf 1080981571400237142) (lf 120953527566384) (lf 13355786375)) (node (lf 35737416622097) (lf 7822284278442500816950) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158341) (lf 936859779543466058) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792886373586534460) (lf 9932996656) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 44533509398537) (lf 7822284257551779889168) (lf 7674755362948341383224) (lf 44533509398537)) (node (lf 35737953542169) (lf 738665112055087112) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 738665112927502344) (lf 778331) (lf 778331)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159))) (node (node (lf 14832328845) (lf 1080980466318344216) (lf 990900776652734534) (lf 14832328845)) (node (lf 96718788228421268019740704) (lf 114359142178896) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 801722106928054284) (lf 7315742763) (lf 7315742763)) (node (lf 3539279) (lf 9002956954059747770404) (lf 3539279) (lf 3539279))) (node (node (lf 22542605918217) (lf 8855256906177794457646) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787917) (lf 105015708942384) (lf 6241787917) (lf 6241787917)) (node (lf 112434528969722038816768052) (lf 8117450174931155845132) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 864780748316999696) (lf 7748542331546732412970) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 548869) (lf 136352529055768) (lf 909828284765110320) (lf 548869)) (node (lf 92919941079177) (lf 9298086850338686091310) (lf 92919941079177) (lf 92919941079177)) (node (lf 936862535504150670) (lf 105015306682418) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712130791) (lf 990868890815528972) (lf 16712130791) (lf 16712130791))) (node (node (lf 11342585993) (lf 981863889643962384) (lf 9002893911361545863218) (lf 11342585993)) (node (lf 1089973376620322978) (lf 9150512907644345892928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761367) (lf 120959097700444) (lf 1761367) (lf 1761367)) (node (lf 2056383) (lf 101165002719288) (lf 2056383) (lf 2056383))) (node (node (lf 10134659219) (lf 819747494782369816) (lf 882808888037507132) (lf 10134659219)) (node (lf 33539064487979) (lf 1098983321566609416) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 74773770403848) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 1098968476816900132) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 927833887449972776) (lf 1098992666073170000) (lf 1564823)) (node (lf 12027736550504854511682) (lf 882810541331480612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943791) (lf 738667311950757900) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 801732000116785190) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335443) (lf 131952334995508) (lf 909834881834975280) (lf 1335443)) (node (lf 15771984011) (lf 1116992771199516724) (lf 15771984011) (lf 15771984011)) (node (lf 16174948497) (lf 105015977803836) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315284664) (lf 90169886441508) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1155085) (lf 6715398548333900709904) (lf 8117513246216660074546) (lf 1155085)) (node (lf 1499191) (lf 8043735292514105196622) (lf 1499191) (lf 1499191)) (node (lf 189124053745688) (lf 6789032397843495747592) (lf 189124053745688) (lf 189124053745688)) (node (lf 17249018097) (lf 990899680093896772) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838659603) (lf 1116988373152940056) (lf 103361341620284) (lf 5838659603)) (node (lf 35738222026805) (lf 936825694683004940) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 828737105206640648) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 828752498637864996) (lf 3440955) (lf 3440955))) (node (node (lf 10773132748219717271556) (lf 9298023796645367906344) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13960265864) (lf 1098983323445657636) (lf 13960265864) (lf 13960265864)) (node (lf 17181843694) (lf 909804095509233676) (lf 17181843694) (lf 17181843694)) (node (lf 3482023) (lf 7674755353052736733222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 954876383787122766) (lf 111057922768944) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 1117005965339246644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092909203) (lf 1098986069003329604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 93468421324842) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 981863889644191760) (lf 9002857885863061717048) (lf 13892706443)) (node (lf 1515577) (lf 9298239993616737894484) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 945837294735736840) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 1098992668220751952) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 1135009369000722456) (lf 990899677141106756) (lf 1269899)) (node (lf 516151) (lf 97866467500082) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 909801898499457032) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 9002893903664964468772) (lf 3162439) (lf 3162439))) (node (node (lf 100616656707719) (lf 9298275998224501112872) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315529803) (lf 1098983323579875366) (lf 7315529803) (lf 7315529803)) (node (lf 16309182643) (lf 7748461250260765179916) (lf 16309182643) (lf 16309182643)) (node (lf 3506557) (lf 936842186350526506) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13355901063) (lf 1080983770423492698) (lf 134148204101680) (lf 13355901063)) (node (lf 62126769446953) (lf 8855364996966898057270) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 111063493083210) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153060609606975708) (lf 882803393432158258) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 82209907429036952849072140) (lf 9150449830861283524624) (lf 9002920936257845018680) (lf 82209907429036952849072140)) (node (lf 66524279119897) (lf 801715506838388744) (lf 66524279119897) (lf 66524279119897)) (node (lf 17181671632) (lf 6936723444023752441864) (lf 17181671632) (lf 17181671632)) (node (lf 3178789) (lf 747687705076613156) (lf 3178789) (lf 3178789))) (node (node (lf 14832607381) (lf 1117010363385823256) (lf 936859780147445834) (lf 14832607381)) (node (lf 140750441922744) (lf 120956211945564) (lf 140750441922744) (lf 140750441922744)) (node (lf 16846250187) (lf 891794099475628044) (lf 16846250187) (lf 16846250187)) (node (lf 3293523) (lf 90167202086948) (lf 3293523) (lf 3293523))) (node (node (lf 57727649128487) (lf 7600896323561772761134) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315431437) (lf 108858027065392) (lf 7315431437) (lf 7315431437)) (node (lf 136905641320661) (lf 7674737324360576057356) (lf 136905641320661) (lf 136905641320661)) (node (lf 981874338628845584) (lf 936842188229836842) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 286739) (lf 1116985077504344104) (lf 101162049536048) (lf 286739)) (node (lf 101166412513444) (lf 9150539919346505515054) (lf 101166412513444) (lf 101166412513444)) (node (lf 1712209) (lf 1098983324385181746) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 1098955282677858316) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885902347) (lf 6420223621556246741008) (lf 8117459203021131530290) (lf 2885902347)) (node (lf 33538930286643) (lf 9150539929242110165056) (lf 33538930286643) (lf 33538930286643)) (node (lf 135254360342726) (lf 1098999263142862940) (lf 135254360342726) (lf 135254360342726)) (node (lf 1153058960071049406) (lf 891816090245054524) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12013723795) (lf 963862685005709336) (lf 891816087560699964) (lf 12013723795)) (node (lf 103916399648923) (lf 860277698176778252) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 7305712368694143107080) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 7305712384087305895972) (lf 3211569) (lf 3211569))) (node (node (lf 4362346521) (lf 7600878305864728363048) (lf 115455969525842) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 909832139095752740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 7674593209172499939340) (lf 1974385) (lf 1974385)) (node (lf 3178857) (lf 7674674288259443916838) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 864791194952532022) (lf 107759387836464) (lf 2483101701)) (node (lf 12684976269) (lf 1080966172666970164) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222141603906) (lf 909834889686761540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754200461496) (lf 828753600833847334) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 9731940485) (lf 7822203192758487072784) (lf 9003001997752602951730) (lf 9731940485)) (node (lf 101717107957927) (lf 8043744299713359953998) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 630578721601978376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248952513) (lf 936857584076980294) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159239) (lf 113254932578328) (lf 8117477227315245695044) (lf 12282159239)) (node (lf 1423205656265465908) (lf 105012756545548) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 6778560549) (lf 7305757404690416893960) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 7674692301558441803812) (lf 3408193) (lf 3408193))) (node (node (lf 10773348927598900822020) (lf 9298086847040151207976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7181295691) (lf 860285396503117862) (lf 7181295691) (lf 7181295691)) (node (lf 1990771) (lf 76972793659404) (lf 1990771) (lf 1990771)) (node (lf 3195253) (lf 936839988938145830) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1105927) (lf 1135020366734786638) (lf 114356189265968) (lf 1105927)) (node (lf 131403384938639) (lf 1135023662652096564) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206032956583854226) (lf 945864779774967878) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329366109) (lf 103364025614384) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 7084369458605781860368) (lf 7748515317645549535288) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 9150666042126304673878) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853205) (lf 1098959682066612232) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 1098993767732379730) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 981890277923356696) (lf 1098986069003403332) (lf 14698111123)) (node (lf 1564855) (lf 101165002645560) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 9002956938666584981512) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 909817291662245924) (lf 3342663) (lf 3342663))) (node (node (lf 6715398561535624495238) (lf 954858784151732270) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5033730061) (lf 860288695306485802) (lf 5033730061) (lf 5033730061)) (node (lf 64329148440629) (lf 9002839847275296391180) (lf 64329148440629) (lf 64329148440629)) (node (lf 3539327) (lf 9002812842170206535722) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13745036271623) (lf 1117024662070427760) (lf 9002839868166017318962) (lf 13745036271623)) (node (lf 11216124826914795094032) (lf 7822284280641524072506) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470319301) (lf 990906273606893648) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609204125884) (lf 945853788215459890) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 114908697059469) (lf 9150512881256066826256) (lf 936849884811231288) (lf 114908697059469)) (node (lf 66524279021593) (lf 891787499385962504) (lf 66524279021593) (lf 66524279021593)) (node (lf 2097360) (lf 747672312182259720) (lf 2097360) (lf 2097360)) (node (lf 3309861) (lf 765702103854563364) (lf 3309861) (lf 3309861))) (node (node (lf 120958896783508) (lf 1135039055815114776) (lf 945866979670638666) (lf 120958896783508)) (node (lf 680003) (lf 9932996703) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 990873291277959180) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227993) (lf 765703203097755686) (lf 3227993) (lf 3227993))) (node (node (lf 31339370061861) (lf 8855274920576303972398) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 120959097602096) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905641205973) (lf 7748542315054057996300) (lf 136905641205973) (lf 136905641205973)) (node (lf 92369915805720) (lf 846774590507466800) (lf 92369915805720) (lf 92369915805720))))) (node (node (node (node (lf 1204357) (lf 837765199141748782) (lf 891816085010481200) (lf 1204357)) (node (lf 1400875) (lf 8855419035764380090414) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 891817741928415288) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 828752501322219556) (lf 2039929) (lf 2039929))) (node (node (lf 11476770955) (lf 7084306408210998558736) (lf 7674755359649806499890) (lf 11476770955)) (node (lf 64325524299827) (lf 9298122889031309770816) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108003719927611542) (lf 134148204068959) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658067521) (lf 990895282047385660) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161436819) (lf 95661001654296) (lf 909830486070214716) (lf 14161436819)) (node (lf 138001260109995) (lf 105012756086796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 8117369107938839773192) (lf 1990819) (lf 1990819)) (node (lf 3227955) (lf 8117369123332002562084) (lf 3227955) (lf 3227955))) (node (node (lf 319523) (lf 7600896320263237877800) (lf 1098999263142969436) (lf 319523)) (node (lf 14430036103) (lf 945860936114782244) (lf 14430036103) (lf 14430036103)) (node (lf 62129722499121) (lf 7674611223571009454092) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309929) (lf 7453367402570055188518) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 1116999922186387510) (lf 945864778902454320) (lf 4630814725)) (node (lf 11409850508) (lf 954868679756480564) (lf 11409850508) (lf 11409850508)) (node (lf 102158438020456222074355730) (lf 945863680263340100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 91269398069286) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 9150368766067990708240) (lf 7231970454783723536440) (lf 3154255887)) (node (lf 135802102669479) (lf 9298239990318203011150) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 81372987654152) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 1098987170662613062) (lf 3219847) (lf 3219847))) (node (node (lf 1677910025) (lf 136347495333912) (lf 7748569367438147846212) (lf 1677910025)) (node (lf 1548475) (lf 1098955282677751820) (lf 1548475) (lf 1548475)) (node (lf 134155788124324) (lf 8117414143935113560072) (lf 134155788124324) (lf 134155788124324)) (node (lf 3522881) (lf 846766897147379748) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 882796792805621798) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 7231925394598193938444) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 990883184735125542) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 1080980471888609364) (lf 115455700910128) (lf 4765048839)) (node (lf 1071961176664227982) (lf 1117012562409111604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933445) (lf 108864469827654) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792889672658419804) (lf 114359142055984) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26939175837705) (lf 7822257235954015617040) (lf 9002893914660080746552) (lf 26939175837705)) (node (lf 31339772715033) (lf 630578720997998600) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 6936714436824497684488) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 9932996712) (lf 3490065) (lf 3490065))) (node (node (lf 10403094669) (lf 954876376337989656) (lf 9002920943954426413126) (lf 10403094669)) (node (lf 96716463925156082222497824) (lf 108864470155334) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282196222757368004648) (lf 1098953083654602760) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408207) (lf 936838889694953508) (lf 3408207) (lf 3408207))) (node (node (lf 8486322024707295297670) (lf 1135002771930906670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787973) (lf 105014769811498) (lf 6241787973) (lf 6241787973)) (node (lf 68727329169461) (lf 846753702739410956) (lf 68727329169461) (lf 68727329169461)) (node (lf 783715955024183312) (lf 7674728333653995716650) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 9740061028098481635332) (lf 783705503086870544) (lf 9002857882564526833714) (lf 9740061028098481635332)) (node (lf 92487031301390908245950482) (lf 8855392020763685584954) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 1098992666073096272) (lf 121510330671253) (lf 121510330671253)) (node (lf 974959) (lf 1098976175546335282) (lf 974959) (lf 974959))) (node (node (lf 114358941237384) (lf 9298113855443775946768) (lf 9002956965054864048184) (lf 114358941237384)) (node (lf 136902151184553) (lf 945860934235734024) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 828737101985349640) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 882795691481890852) (lf 3227943) (lf 3227943))) (node (node (lf 270351) (lf 7084333443002902364200) (lf 1098989367538286666) (lf 270351)) (node (lf 1728707) (lf 747687704472633380) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 6125057699778824273932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391835) (lf 882796790993518630) (lf 3391835) (lf 3391835))) (node (node (lf 57728185999397) (lf 7822284274044454305838) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858300615) (lf 134148203995184) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117027414004498644) (lf 9002920912068589207564) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 113262784528408) (lf 945853783786012720) (lf 113262784528408) (lf 113262784528408)))))) (node (node (node (node (node (lf 90117) (lf 131952334995480) (lf 846777889042399280) (lf 90117)) (node (lf 57728185999369) (lf 9298023799943902789678) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 882803389875388466) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 9002947933666353479692) (lf 8121147447) (lf 8121147447))) (node (node (lf 92918464454789) (lf 927820693310210064) (lf 8117450195821876772914) (lf 92918464454789)) (node (lf 133602945163411) (lf 7822347334334842257472) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269653364884) (lf 115455969452114) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105535) (lf 936849887495585848) (lf 2105535) (lf 2105535))) (node (node (lf 5570256915) (lf 9298275985030361579536) (lf 7453367414664683094076) (lf 5570256915)) (node (lf 1116998273120780456) (lf 74773770788872) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925349) (lf 936823494652854280) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 990882084149395492) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 9297942731852075089960) (lf 990906274479308880) (lf 1269903)) (node (lf 15369543813) (lf 860288694903832612) (lf 15369543813) (lf 15369543813)) (node (lf 16175194319) (lf 7674584201973245181964) (lf 16175194319) (lf 16175194319)) (node (lf 3342685) (lf 91266713255974) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1597575) (lf 1116988376039227438) (lf 103361072824368) (lf 1597575)) (node (lf 15772016811) (lf 864791188308672564) (lf 15772016811) (lf 15772016811)) (node (lf 14027448465) (lf 936852082962071612) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554745) (lf 936838892379308068) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624369291) (lf 9150341744470226436112) (lf 8117504239017405317170) (lf 13624369291)) (node (lf 64325524299813) (lf 9298239982621621616704) (lf 64325524299813) (lf 64325524299813)) (node (lf 189124053745748) (lf 6124949611188743929864) (lf 189124053745748) (lf 189124053745748)) (node (lf 17249050865) (lf 909834886801080388) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 954858784151683096) (lf 9002947960054632546364) (lf 1237015)) (node (lf 9224227824150619963546) (lf 891789698409218060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 7231952413996934955016) (lf 7047258181) (lf 7047258181)) (node (lf 3473719) (lf 7674674287159932289060) (lf 3473719) (lf 3473719))) (node (node (lf 1400995) (lf 8043645199630836695080) (lf 1400995) (lf 1400995)) (node (lf 14027366537) (lf 90166933577764) (lf 14027366537) (lf 14027366537)) (node (lf 111225898279995991730552880) (lf 846753699786522636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375473) (lf 882796793678037030) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000375941) (lf 1116998271643877440) (lf 936859778536783920) (lf 10000375941)) (node (lf 25841409253391) (lf 1135012667535654964) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410819158163) (lf 107764958199876) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315739) (lf 846770198366617642) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 927820693310439440) (lf 8117414170323392626744) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 9298122900026426048596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 891794099207192584) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326211) (lf 1098989369685868618) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 1116992771199516696) (lf 8117513256112264724548) (lf 3959644179)) (node (lf 2072765) (lf 105014770171946) (lf 2072765) (lf 2072765)) (node (lf 6912794663) (lf 882780300735184904) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 8117450188125295378468) (lf 3260741) (lf 3260741))) (node (node (lf 100617059377319) (lf 9298140890235679752232) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 990896932522786854) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 7305739392490930634764) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 846770192460939306) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208351879) (lf 1117010368419266646) (lf 1098999263142838320) (lf 11208351879)) (node (lf 62126769446959) (lf 8855301946572114755638) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820741) (lf 990902975072010314) (lf 6241820741) (lf 6241820741)) (node (lf 139105067245757) (lf 134150351650864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 82208726765350394861289480) (lf 7896071233846752313360) (lf 8117477220718175928376) (lf 82208726765350394861289480)) (node (lf 66524816023605) (lf 860278797419986952) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 9002749773083725561864) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 6936723459416915230756) (lf 3440927) (lf 3440927))) (node (node (lf 14832607387) (lf 1117009263874179096) (lf 1098987168515031110) (lf 14832607387)) (node (lf 141300197728441) (lf 115461539922002) (lf 141300197728441) (lf 141300197728441)) (node (lf 7181262891) (lf 828743704692326412) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 990882084955062308) (lf 3162451) (lf 3162451))) (node (node (lf 57727112241189) (lf 9150404811357684154414) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529741) (lf 107764957872176) (lf 7315529741) (lf 7315529741)) (node (lf 112434676543674628493180980) (lf 882782499758440460) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 927831143100301328) (lf 9002920928561263624234) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 90119) (lf 138551552344088) (lf 936849882931986480) (lf 90119)) (node (lf 101716168335497) (lf 7896161322331974303790) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071971074416656526) (lf 97863514972210) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712130775) (lf 990868891083964428) (lf 16712130775) (lf 16712130775))) (node (node (lf 756683911430455428) (lf 1080943082922508304) (lf 7453376416366379712562) (lf 756683911430455428)) (node (lf 1089971177395601554) (lf 9298086860234290741312) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5839151175) (lf 120953259155548) (lf 5839151175) (lf 5839151175)) (node (lf 2023663) (lf 101165002752056) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 864783491727163416) (lf 882808888305942588) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1098953083654496264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 74774038839304) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 6789203550022498926628) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 1080956277062271016) (lf 1098992666073202768) (lf 1564815)) (node (lf 12027664488512300269574) (lf 882795693293994020) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 747674507178983436) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 9002812839971183280166) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7158066364012550996100) (lf 136350381572148) (lf 936856480001851440) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 1135007169977434164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 103361341546556) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 90169886474276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1206973497100812292) (lf 6862972500923845558288) (lf 945853785262669874) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 8855392031758801862734) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 6936606350433440595976) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 107762072485956) (lf 2105593) (lf 2105593))) (node (node (lf 5838921751) (lf 1135002771930857496) (lf 1098981670956892220) (lf 5838921751)) (node (lf 68723839311931) (lf 945832893937762316) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 828737105475076104) (lf 7315693605) (lf 7315693605)) (node (lf 3277117) (lf 9002839860469435924516) (lf 3277117) (lf 3277117))) (node (node (lf 10773348927599102173218) (lf 7822347321140702724136) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13960249480) (lf 1098968476817285156) (lf 13960249480) (lf 13960249480)) (node (lf 16175186128) (lf 936825693676109836) (lf 16175186128) (lf 16175186128)) (node (lf 3506545) (lf 909818391442309158) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221666949) (lf 1080977171206242382) (lf 1098989367538040880) (lf 13221666949)) (node (lf 96218744414351) (lf 1135020364117164084) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056162730178) (lf 909835982755938374) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846119099) (lf 1098971777499824170) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 1080943082922737680) (lf 7305793459875714990136) (lf 11745222791)) (node (lf 35737953558581) (lf 9298276022413756923988) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369947) (lf 990873291009523720) (lf 8389369947) (lf 8389369947)) (node (lf 3260681) (lf 990907376675291218) (lf 3260681) (lf 3260681))) (node (node (lf 1532059) (lf 927847081589604376) (lf 990899677409542212) (lf 1532059)) (node (lf 516143) (lf 105015307042866) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 9002920909869565952008) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 891802893152731172) (lf 3211591) (lf 3211591))) (node (node (lf 127005875314855) (lf 819750793317351470) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432397) (lf 1098969576328912934) (lf 5436432397) (lf 5436432397)) (node (lf 9224480056519836713138) (lf 8117396131735627300876) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3383707) (lf 93465468076074) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 1117012567442522202) (lf 6936804531906789441586) (lf 13356032135)) (node (lf 62125695639569) (lf 8855392018564662329398) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785989) (lf 111057922941002) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153060609606975676) (lf 891810592686915634) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 82209907429036952849072136) (lf 9298023783451228373008) (lf 7748569360841078079544) (lf 82209907429036952849072136)) (node (lf 35737953443865) (lf 882810539452432392) (lf 35737953443865) (lf 35737953443865)) (node (lf 1802448) (lf 7231871349203642138632) (lf 1802448) (lf 1802448)) (node (lf 3195173) (lf 747687705345048612) (lf 3195173) (lf 3195173))) (node (node (lf 14832607373) (lf 1135024762163740696) (lf 936859780415881290) (lf 14832607373)) (node (lf 565315) (lf 12819005544) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 909808497985142796) (lf 16846250155) (lf 16846250155)) (node (lf 3342675) (lf 1098968476817358884) (lf 3342675) (lf 3342675))) (node (node (lf 31338833174537) (lf 7822257252446690033710) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628045) (lf 111063492804656) (lf 7315628045) (lf 7315628045)) (node (lf 139104664576213) (lf 891789699013197836) (lf 139104664576213) (lf 139104664576213)) (node (lf 1080953530431176720) (lf 9002947950159027896362) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134999476013858856) (lf 101162317971504) (lf 77978150488493595035746308)) (node (lf 92919873962120) (lf 9298113871936450363438) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965263) (lf 860290895269298232) (lf 7583965263) (lf 7583965263)) (node (lf 16577781975) (lf 747687708029403172) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 756683905725431824) (lf 891810589734125618) (lf 5033517067)) (node (lf 31339638579237) (lf 9298113881832055013440) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211594469526) (lf 12818677864) (lf 118211594469526) (lf 118211594469526)) (node (lf 2105473) (lf 909830488754569276) (lf 2105473) (lf 2105473))) (node (node (lf 14161207443) (lf 1080956277062172696) (lf 7674755365147364638780) (lf 14161207443)) (node (lf 138001394393267) (lf 738667311078342668) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 7453286321284087955464) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 7453286336677250744356) (lf 3244337) (lf 3244337))) (node (node (lf 4362346513) (lf 8855256902879259574312) (lf 1098993765584830546) (lf 4362346513)) (node (lf 14430101703) (lf 909817291058266148) (lf 14430101703) (lf 14430101703)) (node (lf 62129856946281) (lf 747674510937079820) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211625) (lf 828753597881057318) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 954870335600754742) (lf 1098986069003108400) (lf 4630585349)) (node (lf 12684927117) (lf 1116994970222805044) (lf 12684927117) (lf 12684927117)) (node (lf 102157552558725185994768402) (lf 909834883244310596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056315) (lf 846767999343362086) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 7895990169053459496976) (lf 97863783481394) (lf 1187981)) (node (lf 101717107957911) (lf 9150566958536455831630) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 9002641686692668473352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105537) (lf 990900779605524550) (lf 2105537) (lf 2105537))) (node (node (lf 14429642887) (lf 116553870114840) (lf 909834883848290372) (lf 14429642887)) (node (lf 12953559227) (lf 76972794044428) (lf 12953559227) (lf 12953559227)) (node (lf 16443547845) (lf 7453331357280361742344) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 7748479277853414228004) (lf 3440961) (lf 3440961))) (node (node (lf 11342749829) (lf 7896161319033439420456) (lf 11342749829) (lf 11342749829)) (node (lf 5302214667) (lf 860288695038050342) (lf 5302214667) (lf 5302214667)) (node (lf 7852679251) (lf 76973062094860) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 936839989206581286) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2617319431) (lf 1135020368882270286) (lf 114356457701424) (lf 2617319431)) (node (lf 855780147877691534) (lf 1080981565829988404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 990900776048754758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366077) (lf 107762072191024) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1187857) (lf 8855256889685120040976) (lf 8117450199120411656248) (lf 1187857)) (node (lf 35737953558569) (lf 9298276023513268551766) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 6125057697579801018376) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 120956212019292) (lf 3375377) (lf 3375377))) (node (node (lf 12550627467) (lf 1080969471201902616) (lf 1098986069003436100) (lf 12550627467)) (node (lf 1564847) (lf 105015978131516) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 990866691792273416) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162443) (lf 909817291930681380) (lf 3162443) (lf 3162443))) (node (node (lf 8486322024707362447522) (lf 963865983540690990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628107) (lf 882810541734133802) (lf 7315628107) (lf 7315628107)) (node (lf 68727597867093) (lf 7231970430594467725324) (lf 68727597867093) (lf 68727597867093)) (node (lf 89619861536784) (lf 7231952432688632627242) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 13745036271621) (lf 1135039058432458864) (lf 7231970451485188653106) (lf 13745036271621)) (node (lf 11216124835161333628944) (lf 8855301948771138011194) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 117112149942421) (lf 114362027933776) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056879) (lf 990889784489246770) (lf 1056879) (lf 1056879))) (node (node (lf 114908697043081) (lf 7896161305839299887120) (lf 9002947957855609290808) (lf 114908697043081)) (node (lf 106115288719529) (lf 909832137216704520) (lf 106115288719529) (lf 106115288719529)) (node (lf 843877) (lf 9002758780282980319240) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 801730896981262372) (lf 3326245) (lf 3326245))) (node (node (lf 120958896783500) (lf 1135043453861691416) (lf 990902975675990090) (lf 120958896783500)) (node (lf 1614019) (lf 134153237594228) (lf 1614019) (lf 1614019)) (node (lf 7584194667) (lf 81373256548364) (lf 7584194667) (lf 7584194667)) (node (lf 3277145) (lf 801731996492890150) (lf 3277145) (lf 3277145))) (node (node (lf 26940786647049) (lf 9150422825756193669166) (lf 26940786647049) (lf 26940786647049)) (node (lf 100948774286038799349235726) (lf 12818645040) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298276040563618513108) (lf 8117477196528920117260) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 95668450738200) (lf 882803388063301680) (lf 95668450738200) (lf 95668450738200))))) (node (node (node (node (lf 1335429) (lf 864786796906020910) (lf 909830483788398640) (lf 1335429)) (node (lf 10994736874783047434250) (lf 9298140893534214635566) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712335) (lf 936853738202202168) (lf 1712335) (lf 1712335)) (node (lf 8121131113) (lf 846766899831734308) (lf 8121131113) (lf 8121131113))) (node (node (lf 13624254603) (lf 7822176171160722800656) (lf 8117477217419641045042) (lf 13624254603)) (node (lf 64324987412517) (lf 8855419045659984740416) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120885333) (lf 134153237332076) (lf 8120885333) (lf 8120885333)) (node (lf 8658034801) (lf 103364025974844) (lf 8658034801) (lf 8658034801))) (node (node (lf 7748434236364146507923) (lf 819750793317302296) (lf 9002920938456868274236) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 801717705861644300) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 801715507442368520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 801730900605157412) (lf 3375413) (lf 3375413))) (node (node (lf 352291) (lf 8855274917277769089064) (lf 134148204101736) (lf 352291)) (node (lf 8486466157489704943750) (lf 945846088077295652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454063665) (lf 765688909446594572) (lf 62129454063665) (lf 62129454063665)) (node (lf 3342697) (lf 7674728331454972461094) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 1080966176089964602) (lf 990900775847247920) (lf 9463472261)) (node (lf 12617859212) (lf 963875879145439284) (lf 12617859212) (lf 12617859212)) (node (lf 120410953392339) (lf 990899682979577924) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599027) (lf 91269398102054) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 9297942718657935556624) (lf 7305757431078695960632) (lf 5301739535)) (node (lf 100617327796375) (lf 9298276019115222040654) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 801722106659618824) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 945866982354993226) (lf 3252619) (lf 3252619))) (node (node (lf 2214797321) (lf 138546787024920) (lf 8117504248913009967172) (lf 2214797321)) (node (lf 16980091067) (lf 105014367518756) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 846751503716155400) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 9002857874867945439268) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 9298113868637915480104) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768011) (lf 891817740720455718) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 801717706465624076) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 91266713714726) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 1117009268907638868) (lf 115455969345584) (lf 9597689991)) (node (lf 35737416622121) (lf 1117024657037197364) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433491) (lf 108858899685446) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658419772) (lf 115458653700144) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 44531361882121) (lf 8855274904083629555728) (lf 7674737348549831868472) (lf 44531361882121)) (node (lf 66524279136297) (lf 105013293678600) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353237) (lf 7305649318299359805448) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 134150351650920) (lf 3522833) (lf 3522833))) (node (node (lf 12684845205) (lf 1080977167783411736) (lf 936857581124190278) (lf 12684845205)) (node (lf 96718788228421268288241712) (lf 108861584040006) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196226605860044840) (lf 738671712144752652) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440975) (lf 9002947946860493013028) (lf 3440975) (lf 3440975))) (node (node (lf 1384489) (lf 7084369475098456277038) (lf 1384489) (lf 1384489)) (node (lf 7315529797) (lf 105014769844266) (lf 7315529797) (lf 7315529797)) (node (lf 112434676557187077582389332) (lf 846753703007846412) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 89619861766160) (lf 882798992432857130) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 9740061028098951421958) (lf 79168327057424) (lf 7305793456577180106802) (lf 9740061028098951421958)) (node (lf 92487031319405306755432466) (lf 9298113878533520130106) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206549) (lf 990907373118521426) (lf 134705007206549) (lf 134705007206549)) (node (lf 115457138689183988937637950) (lf 846777894948012088) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 114358941221000) (lf 8855401004873196158992) (lf 990893080339775544) (lf 114358941221000)) (node (lf 105565532897448) (lf 945830694914506760) (lf 105565532897448) (lf 105565532897448)) (node (lf 942183) (lf 846751500763267080) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 891802890870849572) (lf 3309863) (lf 3309863))) (node (node (lf 221207) (lf 7822203205952626606120) (lf 1098989367538319434) (lf 221207)) (node (lf 1613893) (lf 860280998322323492) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 738667307924226060) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 909818389160394790) (lf 3490139) (lf 3490139))) (node (node (lf 57727112224777) (lf 7896071250339426730030) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967755) (lf 860288695843356722) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135041812513980628) (lf 7748569336651822268428) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 116561319460888) (lf 990889780730806320) (lf 116561319460888) (lf 116561319460888)))))) (node (node (node (node (node (lf 155653) (lf 131954482479128) (lf 882806686598234160) (lf 155653)) (node (lf 89464347826477860678582280) (lf 7822347324439237607470) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 113813078204559) (lf 891817741525762098) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 945832894541742092) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731907717) (lf 954842291477086224) (lf 882803390479368242) (lf 9731907717)) (node (lf 133603213598867) (lf 8043708263219759530048) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098995421161226388) (lf 1098993770618060882) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056439) (lf 945857086750343224) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 783718697226534936) (lf 7674728343549600366652) (lf 5570453523)) (node (lf 136352328261800) (lf 105012488142856) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990885) (lf 945830694041813000) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 90166933192740) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 819747494782468136) (lf 9003002014245277368400) (lf 1564827)) (node (lf 1026937276495052932) (lf 828752497765449764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194287) (lf 8117306059743079727116) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 1098969576328527910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 1135002774548742190) (lf 103361341259824) (lf 1204363)) (node (lf 12550758539) (lf 954863182198259764) (lf 12550758539) (lf 12550758539)) (node (lf 1974481) (lf 990895278490615868) (lf 1974481) (lf 1974481)) (node (lf 141303956283577) (lf 945846091634065444) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624500363) (lf 9297915697060171284496) (lf 936846586007912498) (lf 13624500363)) (node (lf 11363716799950966136882) (lf 9298276011418640646208) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 189121772027928) (lf 630578717843881992) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105597) (lf 936856484565352516) (lf 2105597) (lf 2105597))) (node (node (lf 3691192343) (lf 981880382318559256) (lf 990895279094595644) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 909832137485139980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 7674674271766769500168) (lf 7047258149) (lf 7047258149)) (node (lf 3522871) (lf 8117396144929766834212) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 8855301938875533361192) (lf 1466531) (lf 1466531)) (node (lf 13960265924) (lf 105014367191076) (lf 13960265924) (lf 13960265924)) (node (lf 111225898279994892218925104) (lf 882782497342357516) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3408241) (lf 9002893904764476096550) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074117765) (lf 1135012670153392192) (lf 990902974870536240) (lf 11074117765)) (node (lf 61026049810471) (lf 981897974504865844) (lf 61026049810471) (lf 61026049810471)) (node (lf 133604958691475) (lf 107759388057668) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315707) (lf 882798995385647146) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892722831) (lf 954842291477315600) (lf 846777891995222072) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 8855419056655101018196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 909808497716707336) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 114359142252624) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 864793387331960856) (lf 945863681135755332) (lf 6107389979)) (node (lf 532543) (lf 12819005488) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 891787499989942280) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 882795693897973796) (lf 3293509) (lf 3293509))) (node (node (lf 96218610196615) (lf 9150666016837537234984) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 105014501376038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 7453313345080875483148) (lf 16846315731) (lf 16846315731)) (node (lf 3416479) (lf 882798990016774186) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 1135024766928781398) (lf 7248609328) (lf 13355835527)) (node (lf 62125695688721) (lf 9150449851752004452406) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852499029) (lf 111063493050442) (lf 7852499029) (lf 7852499029)) (node (lf 141304224719037) (lf 828760197903614002) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 82209907356971112272592904) (lf 8043645186436697161744) (lf 909828286778523704) (lf 82209907356971112272592904)) (node (lf 31339638497305) (lf 860280996443275272) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 747672308155727880) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 7231871364596804927524) (lf 3490079) (lf 3490079))) (node (node (lf 12684796045) (lf 1135023662652096536) (lf 1098987168515063878) (lf 12684796045)) (node (lf 1153027620231151800) (lf 115458653806674) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 846758103201841164) (lf 16040943819) (lf 16040943819)) (node (lf 3195219) (lf 990882085223497764) (lf 3195219) (lf 3195219))) (node (node (lf 31339370061863) (lf 9297978763947629002798) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315628101) (lf 107758515421232) (lf 7315628101) (lf 7315628101)) (node (lf 112434676557187076642734132) (lf 882782500026875916) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 954852740864573456) (lf 8117504234619358806058) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 155655) (lf 864783498371137576) (lf 945857082320945200) (lf 155655)) (node (lf 101716168319113) (lf 8043735274921919152174) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071971074416623758) (lf 105015306715186) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712130743) (lf 76973062553612) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 1116971880478343184) (lf 7674737345251296985138) (lf 1138699)) (node (lf 1089973376418857106) (lf 7896161332227578953792) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 120959097733212) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023615) (lf 1098979474081218616) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 927833887449874456) (lf 9002893916859104002108) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 105013293711372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1098953083654111240) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 6936777502612443775012) (lf 3506479) (lf 3506479))) (node (node (lf 104463940632718) (lf 1116985074618105896) (lf 990907373722501202) (lf 104463940632718)) (node (lf 12027736546106338197510) (lf 891817740586237988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 6789149493632830849036) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 6936804525309719674918) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1089541) (lf 136352529055796) (lf 990899676335603760) (lf 1089541)) (node (lf 12684976293) (lf 864793387331960884) (lf 12684976293) (lf 12684976293)) (node (lf 50033618231379) (lf 891820491177246788) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905708437688) (lf 1098968478964940836) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940491) (lf 7084333429808762830864) (lf 9002956961756329164850) (lf 9731940491)) (node (lf 93696104730989123407855638) (lf 9150539936938691559502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 7231754255613330292744) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018049) (lf 107762072518724) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 100059182432280) (lf 7674755369545411149892) (lf 12282159251)) (node (lf 68723570860085) (lf 990868890211549196) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 7305757420083579682852) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 8855364989270316662824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 860280998456541222) (lf 1663051) (lf 1663051)) (node (lf 140753663541456) (lf 945832893065068556) (lf 140753663541456) (lf 140753663541456)) (node (lf 3539313) (lf 7748569350945473429542) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221798021) (lf 1080977173353726030) (lf 945870276460675120) (lf 13221798021)) (node (lf 131403384971431) (lf 1080980466318344244) (lf 131403384971431) (lf 131403384971431)) (node (lf 8043744303020015894674) (lf 936857586962661446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298289549712696230074) (lf 97866467393584) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 1116971880478572560) (lf 7453367412465659838520) (lf 13892706439)) (node (lf 31339772813353) (lf 9150566962934502342742) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369941) (lf 81372988112904) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 115458653880402) (lf 3293449) (lf 3293449))) (node (node (lf 1794203) (lf 954868679756480536) (lf 9003002007648207601732) (lf 1794203)) (node (lf 1581247) (lf 97866467762226) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 936823496263729160) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 891802893421166628) (lf 3260743) (lf 3260743))) (node (node (lf 127004935774343) (lf 837765192095268910) (lf 127004935774343) (lf 127004935774343)) (node (lf 6241738821) (lf 105014769352746) (lf 6241738821) (lf 6241738821)) (node (lf 2007157) (lf 828739304229896204) (lf 2007157) (lf 2007157)) (node (lf 3473791) (lf 1098971775351783466) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7305658333200028598407) (lf 1135026965952036954) (lf 7231952437086679138354) (lf 7305658333200028598407)) (node (lf 62126769446929) (lf 9150539923744552026166) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206611) (lf 1098989367538212938) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153060609606779068) (lf 909824991196430386) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 82209907429036952849055752) (lf 7822347307946563190800) (lf 8117504242315940200504) (lf 82209907429036952849055752)) (node (lf 66524816023593) (lf 882780300131205128) (lf 66524816023593) (lf 66524816023593)) (node (lf 2097372) (lf 7674593206973476683784) (lf 2097372) (lf 2097372)) (node (lf 3227941) (lf 7231889378995314442276) (lf 3227941) (lf 3227941))) (node (node (lf 103364428988556) (lf 1117012562409111576) (lf 9002947967751213940810) (lf 103364428988556)) (node (lf 581699) (lf 9932963935) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 936830095749414924) (lf 15772246187) (lf 15772246187)) (node (lf 3178841) (lf 1098968476817391652) (lf 3178841) (lf 3178841))) (node (node (lf 57728185999399) (lf 7896044228741662457902) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285802479628) (lf 114355585286192) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104933028069) (lf 9002902897670079692812) (lf 139104933028069) (lf 139104933028069)) (node (lf 1116982327450206224) (lf 1098971775352274986) (lf 1116982327450206224) (lf 1116982327450206224))))) (node (node (node (node (lf 1106053) (lf 95668450787374) (lf 1098979471933243440) (lf 1106053)) (node (lf 101166412513416) (lf 8855401021365870575662) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436465169) (lf 882810542673657912) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 90169885982756) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 6715371526736136437776) (lf 891810590002561074) (lf 9597722763)) (node (lf 64325255864371) (lf 8855401031261475225664) (lf 64325255864371) (lf 64325255864371)) (node (lf 135254360342678) (lf 7248609375) (lf 135254360342678) (lf 135254360342678)) (node (lf 8658067577) (lf 936852086518841404) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013756563) (lf 1116985074618007576) (lf 8117477222917199183932) (lf 12013756563)) (node (lf 138001394393259) (lf 860278797688422412) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 7674647250169005228040) (lf 1925283) (lf 1925283)) (node (lf 3326257) (lf 7674647265562168016932) (lf 3326257) (lf 3326257))) (node (node (lf 1335331) (lf 9150404808059149271080) (lf 120953527664732) (lf 1335331)) (node (lf 13893165191) (lf 936853736860024868) (lf 13893165191) (lf 13893165191)) (node (lf 62129722695761) (lf 747674511205515276) (lf 62129722695761) (lf 62129722695761)) (node (lf 3228009) (lf 828753598149492774) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483134469) (lf 1080963977066709046) (lf 909835981346619440) (lf 2483134469)) (node (lf 103365502861452) (lf 1135009369000722484) (lf 103365502861452) (lf 103365502861452)) (node (lf 102158438002440724053245970) (lf 936856487451033668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 882796796362391590) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155205) (lf 8043564121643404345360) (lf 1098976173398753330) (lf 1155205)) (node (lf 135802102669491) (lf 9298140911126400680014) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 738671711876317192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 108861584113734) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 119852807651352) (lf 909834884116725828) (lf 14429905047)) (node (lf 12953559227) (lf 105012756578316) (lf 12953559227) (lf 12953559227)) (node (lf 16443547813) (lf 7674692286165279014920) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 8117414159328276348964) (lf 3473729) (lf 3473729))) (node (node (lf 15369314469) (lf 8043735271623384268840) (lf 15369314469) (lf 15369314469)) (node (lf 99740291233317385788735498) (lf 860290894061338662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 1098955282677366796) (lf 7852679219) (lf 7852679219)) (node (lf 3309941) (lf 9002947947960004640806) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4764803079) (lf 963886881576763476) (lf 1098992666072973360) (lf 4764803079)) (node (lf 1071961176664260774) (lf 1117010363385823284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 108864469794886) (lf 1744981) (lf 1744981)) (node (lf 68727329235005) (lf 108861583835184) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9346855575561) (lf 9150404794865009737744) (lf 882806689014251576) (lf 9346855575561)) (node (lf 35737953558553) (lf 9298276037806919712880) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810651) (lf 738665108900970504) (lf 1810651) (lf 1810651)) (node (lf 3440913) (lf 120956212052060) (lf 3440913) (lf 3440913))) (node (node (lf 14698111115) (lf 1116998268757737496) (lf 7674755370644922777670) (lf 14698111115)) (node (lf 1581121) (lf 107764958527556) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820840) (lf 74774039298056) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391821) (lf 8117504231320823922724) (lf 3391821) (lf 3391821))) (node (node (lf 8486285992611741450374) (lf 1080959575597154350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738765) (lf 882798991828877354) (lf 6241738765) (lf 6241738765)) (node (lf 68727597867061) (lf 7453331359479384997900) (lf 68727597867061) (lf 68727597867061)) (node (lf 107212047581200) (lf 7674674290458467172394) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 22541666230281) (lf 1135043458626453624) (lf 7748479285549995622450) (lf 22541666230281)) (node (lf 1466419) (lf 9150449853951027707962) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 114356189388880) (lf 134704470319253) (lf 134704470319253)) (node (lf 1007735) (lf 97866467835954) (lf 1007735) (lf 1007735))) (node (node (lf 79724123619464) (lf 8855391997673941401616) (lf 8117513249515194957880) (lf 79724123619464)) (node (lf 136902151184567) (lf 909801897895477256) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 6936741458422261956616) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 828752495148138532) (lf 3162407) (lf 3162407))) (node (node (lf 120958896734348) (lf 783718697629237288) (lf 990902975944425546) (lf 120958896734348)) (node (lf 1630403) (lf 134150351650911) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 81373256581132) (lf 8389501035) (lf 8389501035)) (node (lf 3293529) (lf 828753594659766310) (lf 3293529) (lf 3293529))) (node (node (lf 57727649128485) (lf 9297996778346138517550) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 12818677808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982863588) (lf 909804097522712588) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 107214597963800) (lf 891810587452260400) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 1138823) (lf 954858789453594670) (lf 936852081955274800) (lf 1138823)) (node (lf 10994736881380117200906) (lf 9150666020136072118318) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16174948559) (lf 945860937456959544) (lf 16174948559) (lf 16174948559)) (node (lf 66528306077753) (lf 882795696850763812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476787339) (lf 7895963147455695224848) (lf 909824988243640370) (lf 11476787339)) (node (lf 33538930286629) (lf 9150566950839874437184) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167513) (lf 134148204101727) (lf 5839167513) (lf 5839167513)) (node (lf 8658034753) (lf 103364026007612) (lf 8658034753) (lf 8658034753))) (node (node (lf 14295408787) (lf 837765192095219736) (lf 8117504244514963456060) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 860288693293219852) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 801715507710803976) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 9002812838871671652388) (lf 3424565) (lf 3424565))) (node (node (lf 417827) (lf 7600923341861002149928) (lf 417827) (lf 417827)) (node (lf 14027382981) (lf 990896932388569124) (lf 14027382981) (lf 14027382981)) (node (lf 111225898279995991999184976) (lf 765688909715030028) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195245) (lf 7748515307749944885286) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10000343173) (lf 927847087293972544) (lf 108858631045168) (lf 10000343173)) (node (lf 12617810060) (lf 981890277923356724) (lf 12617810060) (lf 12617810060)) (node (lf 133605092925651) (lf 990899676537126980) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599019) (lf 1098969578476568614) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 819734300642934800) (lf 7453331383668640809016) (lf 5301985295)) (node (lf 135801968418983) (lf 8043744303011894837332) (lf 135801968418983) (lf 135801968418983)) (node (lf 990912328639266970) (lf 828743704423890952) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260675) (lf 990902978628780106) (lf 3260675) (lf 3260675))) (node (node (lf 3825410057) (lf 864791188308672536) (lf 936856481612562500) (lf 3825410057)) (node (lf 1581245) (lf 90169886367780) (lf 1581245) (lf 1581245)) (node (lf 7047274567) (lf 846751503984590856) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 7453367401470543560740) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952419553314) (lf 8855401018067335692328) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053962173398212802) (lf 909832139229970470) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 801717706734059532) (lf 16443662547) (lf 16443662547)) (node (lf 3187075) (lf 1098969576328986662) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 1135023667417153620) (lf 1098993765584617520) (lf 10134560903)) (node (lf 26941189333009) (lf 1135039055815114804) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995625029) (lf 1098987173548294214) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658288700) (lf 120956211920944) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44533509398541) (lf 9297996761853464100880) (lf 891813888269008952) (lf 44533509398541)) (node (lf 66524279136281) (lf 81372988039176) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810645) (lf 7674584199774221926408) (lf 1810645) (lf 1810645)) (node (lf 3391763) (lf 134150351650924) (lf 3391763) (lf 3391763))) (node (node (lf 14832328853) (lf 1117005965339246616) (lf 9002947965552190685254) (lf 14832328853)) (node (lf 96718788228421268288241696) (lf 111063493410890) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028456) (lf 747678911399510028) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457359) (lf 8117513238520078680100) (lf 3457359) (lf 3457359))) (node (node (lf 26940786663461) (lf 7822239238048180518958) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436383245) (lf 1098983323848310826) (lf 5436383245) (lf 5436383245)) (node (lf 112434676557187077582389300) (lf 7453367388276404027404) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 819744752043212816) (lf 882798992701292586) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 9740061028098951421956) (lf 819734300642705424) (lf 7453367409167124955186) (lf 9740061028098951421956)) (node (lf 92487031319406406267060242) (lf 9150666026733141884986) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134704470204565) (lf 115461539561554) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105595) (lf 882806691967041592) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 9150548910053085855760) (lf 9003002001051137835064) (lf 1204243)) (node (lf 1116998273120780456) (lf 990896930509520904) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942187) (lf 882780298319101960) (lf 942187) (lf 942187)) (node (lf 3326247) (lf 909817289648767012) (lf 3326247) (lf 3326247))) (node (node (lf 221199) (lf 7895990182247599030312) (lf 945870277937086544) (lf 221199)) (node (lf 11953940565910645915652) (lf 105014366699556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 6789140486433576091660) (lf 7584211023) (lf 7584211023)) (node (lf 3178845) (lf 936839987327270950) (lf 3178845) (lf 3178845))) (node (node (lf 31339370061833) (lf 8043645202929371578414) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300559) (lf 846774592856358962) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982748884) (lf 8117504218126684389388) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 117658683621400) (lf 97863514603568) (lf 117658683621400) (lf 117658683621400)))))) (node (node (node (node (node (lf 286725) (lf 136350381572120) (lf 891813885987192880) (lf 286725)) (node (lf 101716168335525) (lf 9150512897748741242926) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071971074416656582) (lf 945860937054306354) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130803) (lf 945832894810177548) (lf 16712130803) (lf 16712130803))) (node (node (lf 11342520453) (lf 963849490866044944) (lf 882803390747803698) (lf 11342520453)) (node (lf 837769598262853778) (lf 8855365002464456196160) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653250196) (lf 1098993765584724050) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056431) (lf 990893083024130104) (lf 2056431) (lf 2056431))) (node (node (lf 10109185075051814371347) (lf 92362466721816) (lf 8117450201319434911804) (lf 10109185075051814371347)) (node (lf 1531963) (lf 74774039224328) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 990866690986606600) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 90167201628196) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 864783491727261736) (lf 114356457898064) (lf 1237135)) (node (lf 1630279) (lf 860290893927120932) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 738667311682322444) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 7231925408891845099558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 105564055535668) (lf 1098981670956531760) (lf 1335435)) (node (lf 15772115115) (lf 1080963973643681844) (lf 15772115115) (lf 15772115115)) (node (lf 1712273) (lf 103361073111100) (lf 1712273) (lf 1712273)) (node (lf 140754200477940) (lf 990882087907852324) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7453250302387237781643) (lf 783705503489703952) (lf 9002947954557074407474) (lf 7453250302387237781643)) (node (lf 11363716799950966136868) (lf 7896161339924160348238) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1549304248285167640) (lf 6567671468958578475016) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 17249050817) (lf 945863683820109892) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838675991) (lf 1080959575597105176) (lf 990895279363031100) (lf 5838675991)) (node (lf 1548349) (lf 909804096918732812) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 8117396129536604045320) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 828752498369429540) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 9150449844055423057960) (lf 1351717) (lf 1351717)) (node (lf 13289160840) (lf 90167202013220) (lf 13289160840) (lf 13289160840)) (node (lf 140753663541456) (lf 891789696731316236) (lf 140753663541456) (lf 140753663541456)) (node (lf 3457393) (lf 891803992664358950) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 954876381639639118) (lf 111057654333488) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 1080977167783411764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410953375891) (lf 1098986074036666436) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 936842190914191402) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 963849490866274320) (lf 846777892263657528) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 9150666041026793046100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 936830095480979464) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 114359142285392) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 1116994970222805016) (lf 9002956971651933814852) (lf 1269907)) (node (lf 516155) (lf 9932890160) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 9002902895471056437256) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 882795694166409252) (lf 3342661) (lf 3342661))) (node (node (lf 127005338443943) (lf 9298239969427482083368) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436432453) (lf 105014501408806) (lf 5436432453) (lf 5436432453)) (node (lf 16846315699) (lf 7674674273965792755724) (lf 16846315699) (lf 16846315699)) (node (lf 3441021) (lf 891806189405732906) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208417415) (lf 1080983768276009050) (lf 134148204068912) (lf 11208417415)) (node (lf 35737416572945) (lf 9298023804341949300790) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433477) (lf 111057654505546) (lf 7852433477) (lf 7852433477)) (node (lf 139104664395965) (lf 846774596413128754) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 82209907429028706310520840) (lf 8855301925681393827856) (lf 909828287046959160) (lf 82209907429028706310520840)) (node (lf 66524279119913) (lf 860285394489851912) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248788689) (lf 6789149491433807593480) (lf 17248788689) (lf 17248788689)) (node (lf 3522847) (lf 7674593222366639472676) (lf 3522847) (lf 3522847))) (node (node (lf 14832279693) (lf 1080981565829988376) (lf 7748569370736682729546) (lf 14832279693)) (node (lf 140750441922748) (lf 120959098060892) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040943787) (lf 882786900220870668) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 9003001990056021557284) (lf 3277139) (lf 3277139))) (node (node (lf 26940786663433) (lf 7084387489496965791790) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241689613) (lf 108864469516336) (lf 6241689613) (lf 6241689613)) (node (lf 139104933028083) (lf 9002893890470824935436) (lf 139104933028083) (lf 139104933028083)) (node (lf 963859940119330832) (lf 936842187961401386) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 155659) (lf 1080956280485314600) (lf 990893079265738800) (lf 155659)) (node (lf 828755251310133384) (lf 8855392014166615818286) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1071970524325265550) (lf 97863783407666) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880279) (lf 1098955282677825548) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885787659) (lf 1134986279256260624) (lf 7748524321546269409330) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 8855392024062220468288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 120953527591004) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958079) (lf 882808890990297148) (lf 1958079) (lf 1958079))) (node (node (lf 14161191059) (lf 954855485616750616) (lf 891816087292264508) (lf 14161191059)) (node (lf 103916399648939) (lf 81373256474636) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 7231925392399170682888) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 7231925407792333471780) (lf 3178801) (lf 3178801))) (node (node (lf 2214797329) (lf 7084369471799921393704) (lf 9003002015344788996178) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 891802892548751396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 7231871351402665394188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342691) (lf 7231952430489609371686) (lf 3342691) (lf 3342691)))) (node (node (node (lf 872488965) (lf 138549404860468) (lf 107759119401008) (lf 872488965)) (node (lf 11476967565) (lf 954865381221548084) (lf 11476967565) (lf 11476967565)) (node (lf 63227623530515) (lf 891820484734795844) (lf 63227623530515) (lf 63227623530515)) (node (lf 140754200477880) (lf 91269397610534) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1155211) (lf 7600842263873569800208) (lf 990889781536456754) (lf 1155211)) (node (lf 93696104730989123407757334) (lf 9298113889528636407886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 7674476113383164837896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105585) (lf 1098986071150985284) (lf 2105585) (lf 2105585))) (node (node (lf 14429642899) (lf 105557411659800) (lf 7748542345840383574084) (lf 14429642899)) (node (lf 68723839311925) (lf 76972793782284) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 7231970428395444469768) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 7453331372673524531236) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414891845003001860) (lf 9150512894450206359592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 105014500917286) (lf 6107553867) (lf 6107553867)) (node (lf 17181843664) (lf 990868890009862156) (lf 17181843664) (lf 17181843664)) (node (lf 3178869) (lf 8117504232420335550502) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7231862348606289805445) (lf 1117005970372755534) (lf 990906273405468720) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 1117009263874179124) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 945864786217418822) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 101165002326064) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 1134986279256490000) (lf 7674728341350577111096) (lf 13892968591)) (node (lf 31339772813337) (lf 9298140915524447191126) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846287716436) (lf 81372988145672) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3326217) (lf 115458653913170) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 963875879145439256) (lf 107759388131396) (lf 12550627475)) (node (lf 1564859) (lf 105015709696056) (lf 1564859) (lf 1564859)) (node (lf 1108016365720617126) (lf 9002947931467330224136) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293511) (lf 7674755351953225105444) (lf 3293511) (lf 3293511))) (node (node (lf 100617059360903) (lf 864786790262145070) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480645) (lf 860285396771553322) (lf 7315480645) (lf 7315480645)) (node (lf 66528306159701) (lf 828739304498331660) (lf 66528306159701) (lf 66528306159701)) (node (lf 3506559) (lf 7231925411090868355114) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 1117024659922944112) (lf 828760195219259442) (lf 1122313)) (node (lf 11216124835161333678120) (lf 9150666024534118629430) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785941) (lf 945870277333106768) (lf 121510330785941) (lf 121510330785941)) (node (lf 1139548161054572732) (lf 936846588960702514) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 79724190736521) (lf 8043708236831480463376) (lf 936849884542795832) (lf 79724190736521)) (node (lf 66524816023577) (lf 891817738707189768) (lf 66524816023577) (lf 66524816023577)) (node (lf 17181671632) (lf 747672311913824264) (lf 17181671632) (lf 17181671632)) (node (lf 3260709) (lf 7674611236765148987428) (lf 3260709) (lf 3260709))) (node (node (lf 120956615032972) (lf 1117024657037197336) (lf 945866979402203210) (lf 120956615032972)) (node (lf 614467) (lf 12819005548) (lf 614467) (lf 614467)) (node (lf 1126030764498567338) (lf 945837295004172300) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211609) (lf 765703199339659302) (lf 3211609) (lf 3211609))) (node (node (lf 57727112241161) (lf 8043618181331607306286) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 115461539381296) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 7674755338759085572108) (lf 139104933028053) (lf 139104933028053)) (node (lf 1134996725959720976) (lf 828760191729549360) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 1138821) (lf 819750800632234030) (lf 882808885621522480) (lf 1138821)) (node (lf 101166412497032) (lf 9298122879135705120814) (lf 101166412497032) (lf 101166412497032)) (node (lf 62127843434513) (lf 882806688410271800) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 801730903557947428) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 6862945479326081286160) (lf 9002902918560800620594) (lf 10403029131)) (node (lf 33538661834789) (lf 9150548936441364922432) (lf 33538661834789) (lf 33538661834789)) (node (lf 135254360244374) (lf 134153237332072) (lf 135254360244374) (lf 135254360244374)) (node (lf 8658067569) (lf 945859285773598780) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161240211) (lf 1134999473395925016) (lf 909830485801779260) (lf 14161240211)) (node (lf 102816351084699) (lf 860280996711710732) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 7748434226463977652232) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 7748434241857140441124) (lf 3162419) (lf 3162419))) (node (node (lf 303139) (lf 7084387486198430908456) (lf 1098999263142936668) (lf 303139)) (node (lf 15503909063) (lf 936838888822538276) (lf 15503909063) (lf 15503909063)) (node (lf 62129722695729) (lf 7231889365801174908940) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260777) (lf 846767996390572070) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4630618117) (lf 1116992774085738550) (lf 936857579513495600) (lf 4630618117)) (node (lf 12617859236) (lf 927847081589604404) (lf 12617859236) (lf 12617859236)) (node (lf 102158438020455122562727954) (lf 936856481008582724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 936839991890935846) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 8855220860888101011472) (lf 1098976173398786098) (lf 1171471)) (node (lf 101717107859607) (lf 9150666037728258162766) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 747678911131074568) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 108861584146502) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 131948911951896) (lf 9002920942854914785348) (lf 963870385950048390)) (node (lf 139101174472891) (lf 76973062479884) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369543845) (lf 7748479262460251439112) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 846766896878944292) (lf 3506497) (lf 3506497))) (node (node (lf 1026913085091496068) (lf 8855392010868080934952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410416439435) (lf 882810541465698342) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 6789203536828359393292) (lf 7718199347) (lf 7718199347)) (node (lf 3342709) (lf 945847188461338662) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4764852231) (lf 981901280086278228) (lf 990907372917112880) (lf 4764852231)) (node (lf 1071961176664260750) (lf 1080983764853276724) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820755) (lf 108858631249990) (lf 6241820755) (lf 6241820755)) (node (lf 68726792364093) (lf 111060607123504) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143082815497) (lf 7084387473004291375120) (lf 882806689282687032) (lf 18143082815497)) (node (lf 66524816023607) (lf 860264503768612872) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 6789140484234552836104) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 1098999265290518620) (lf 3457297) (lf 3457297))) (node (node (lf 14698373275) (lf 1135012667535654936) (lf 909835983628353606) (lf 14698373275)) (node (lf 35738222010417) (lf 107762072412228) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282160193960349040680) (lf 1098953083654569992) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359055) (lf 936838889426518052) (lf 3359055) (lf 3359055))) (node (node (lf 8486322021408760414342) (lf 1116988373152989230) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480589) (lf 891817740988891178) (lf 7315480589) (lf 7315480589)) (node (lf 66528305913909) (lf 7674692288364302270476) (lf 66528305913909) (lf 66528305913909)) (node (lf 756694357259911184) (lf 7453367404769078444074) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 9740061023700435124228) (lf 756683904919994384) (lf 846774593460338738) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 9298023806540972556346) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206597) (lf 114356457824336) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007727) (lf 97866467868722) (lf 1007727) (lf 1007727))) (node (node (lf 114358941237388) (lf 9150539902853831098384) (lf 945857084065988664) (lf 114358941237388)) (node (lf 136901614297257) (lf 936823495659749384) (lf 136901614297257) (lf 136901614297257)) (node (lf 942181) (lf 801715503818473480) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 846766893926055972) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 6862972514117985091624) (lf 111057923014730) (lf 270363)) (node (lf 1663171) (lf 860278799299035172) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 1098959682335047692) (lf 8389533805) (lf 8389533805)) (node (lf 3342681) (lf 846767993437683750) (lf 3342681) (lf 3342681))) (node (node (lf 31338833158153) (lf 7600923345159537033262) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 134153237332016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982863572) (lf 909804097791148044) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 105564055535640) (lf 936846584397054000) (lf 105564055535640) (lf 105564055535640))))) (node (node (node (node (lf 1204359) (lf 963865988708352046) (lf 945859281344233520) (lf 1204359)) (node (lf 12550791339) (lf 9298239972726016966702) (lf 12550791339) (lf 12550791339)) (node (lf 14027448465) (lf 105015709368376) (lf 14027448465) (lf 14027448465)) (node (lf 8121131065) (lf 891802896105521188) (lf 8121131065) (lf 8121131065))) (node (node (lf 13624270987) (lf 8043537100045640073232) (lf 9002920932959310135346) (lf 13624270987)) (node (lf 64325524332597) (lf 9298140903429819285568) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120885273) (lf 666609719791681544) (lf 8120885273) (lf 8120885273)) (node (lf 8657969217) (lf 1098981673104474172) (lf 8657969217) (lf 8657969217))) (node (node (lf 14295408773) (lf 864786790262095896) (lf 936852083566051388) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 882810539720867852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 9002812823478508863496) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 6936804524210208047140) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 7822284270745919422504) (lf 1351843) (lf 1351843)) (node (lf 13356277897) (lf 990882084351082532) (lf 13356277897) (lf 13356277897)) (node (lf 111225344864161882050265136) (lf 801717702841729036) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3244397) (lf 8117450189224807006246) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074084997) (lf 981890282822516800) (lf 108858899480624) (lf 11074084997)) (node (lf 1433647) (lf 1080969471201902644) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 107764958167108) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599003) (lf 801734202092830762) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 837748699420852240) (lf 7674692312553558081592) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 8855401042256591503444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241050) (lf 846758102933405704) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3285391) (lf 111060607369290) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598984) (lf 954863182198259736) (lf 936856481880997956) (lf 10330428900450345598984)) (node (lf 16980123837) (lf 105014501736486) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 9002857859474782650376) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 7674728330355460833316) (lf 3195205) (lf 3195205))) (node (node (lf 88859811084653856798556166) (lf 9150548923247225389096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 936853736994242598) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 9002812825677532119052) (lf 16443662515) (lf 16443662515)) (node (lf 3219847) (lf 1098969576329019430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 1080981569252753494) (lf 120953259130928) (lf 11208302727)) (node (lf 62125695688745) (lf 1135043453861691444) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045651) (lf 1098987168514957382) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672121417788) (lf 9932963888) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26940249612297) (lf 7600923328666862616592) (lf 891813888537444408) (lf 26940249612297)) (node (lf 35737953542185) (lf 860277697908342792) (lf 35737953542185) (lf 35737953542185)) (node (lf 2072797) (lf 738665112659066888) (lf 2072797) (lf 2072797)) (node (lf 3424537) (lf 747687701318516772) (lf 3424537) (lf 3424537))) (node (node (lf 12684845197) (lf 1135020364117164056) (lf 945864780378947654) (lf 12684845197)) (node (lf 96718788228421268288176160) (lf 111060607295562) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 81373256089612) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 945846088949710884) (lf 3490127) (lf 3490127))) (node (node (lf 31338833174565) (lf 7896026214343152943150) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315628113) (lf 105015306240048) (lf 7315628113) (lf 7315628113)) (node (lf 112434676557187077582258228) (lf 7674728317161321299980) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 837759150552727568) (lf 7674755355251759988778) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 92918464454791) (lf 837748699420622864) (lf 7674728338052042227762) (lf 92918464454791)) (node (lf 102816619585683) (lf 9298239979323086733370) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269653364932) (lf 115455701016658) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105591) (lf 891813891221798968) (lf 2105591) (lf 2105591))) (node (node (lf 3422740499) (lf 9150666003643397701648) (lf 101162318364728) (lf 3422740499)) (node (lf 136352328261814) (lf 990866691188293640) (lf 136352328261814) (lf 136352328261814)) (node (lf 106994141370981130044981282) (lf 891787497708060680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457321) (lf 936838887815643172) (lf 3457321) (lf 3457321))) (node (node (lf 86441664369572614215221262) (lf 8855220874082240544808) (lf 945870278205522000) (lf 86441664369572614215221262)) (node (lf 15369674949) (lf 860285396368900132) (lf 15369674949) (lf 15369674949)) (node (lf 7584210991) (lf 7231862344203410636812) (lf 7584210991) (lf 7584210991)) (node (lf 3244381) (lf 990883183661023270) (lf 3244381) (lf 3244381))) (node (node (lf 57728186064937) (lf 8855301942174068244526) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967751) (lf 882803388063408178) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 936825695286984716) (lf 2023543) (lf 2023543)) (node (lf 117660831105048) (lf 97863783039024) (lf 117660831105048) (lf 117660831105048)))))))
set_option maxRecDepth 524288 in
private def p34134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fa8f0c04b23c14b8601d808a8dbf1eec36f52df84a6032c061808a8dc31b840bf52dd8a1a17d2390c7bb0e414b6e2c285a8a5b3087c18e52d780be01ac1d352d58d2209440c652d380d615341cd52d18196031c015437d86d60df2967c4db09d946e60a991b8a59b116c2338ea6889f0de422752cb828a18e421684b085b70b6c965890b05ae2422965c2ef05ba263a16dc2f105b60bb449e52c980be00f404552b7879e0fa46fc444f8b92113a959d2b725654b1e0a480af02d94b16351866aa587184c24b444f8232113a960c3a707560fe41cd52bf86ee15b428d4321869e0c8295ec03f2577017c04552b98ac2023c27f821b0f1e1c263968708a56f4adc17582d513294ade4d382d914c94ad60268384a567250c48a82d312a94ac60878450a55f007c0454f4188ae118c7a052ad8d0219b2955c05f03ad4aa62a585470d2109e60ce8278a54f099450052a586f2043c22752a386f2113a950c53d00aa156403c929f8f321b363c286cca53b02e41244323869e0c8a94dc34f0c820c8a94cc14b02e54a5e05980f684b30d4c12c52958a461562949c2552523162c2c4851a894f122c253528f8336023c10e528d884a16aa945c3ab074e0ffc1cd5289827a358a1b4c6b306d14a0e52d8a5924d2297a940d281250637841e78e0aa5074a0494183cd1bc94a1e291837ca50b067c10382c303b14a0e1e992819bee37cc1f28ddc9453472c940928314460bbc514528385aa0b745205281a39624e449682d7125d49fe342867d0c5d49f610081e71b2533c66788d0b03d2355293dc6970cb949e67bc81ef205d49de1ea83d1229549d61a785bb0b7e0c7a3a2c7850e8906de29b804d036d49ce29a85f4a4e3140c282864ca3a315348e8526f869a1acc1b2526d8d4e19b2935c6b306cd091e2bf834b04ca02e412352698d2e18d42bb84cb0cbe16843e187c50f49499e06180f686830d04932c6a706cd498e34c835c8ce302bc33880630055498629380312409497e6d28233202d497638086e8a4b71acc27852598126086a38bc7bd0e2d495e0cf8049036d495612f826911593d267a4852f0a56454a7a4cf470a4e3d22929c11908a50ab61a482aca4a300cc0178ddea49f0dd403280cf0735493615891d0a49700ac8eb82830585492604d83bea48f05340a483bea48b4764015814703191c2e3e5870aa48738540f08e2ea483168c3a9c7530ead18f631e863b0a3548fe77f8f7d03c2340a91ec5650b1d07560d081d4a477026c1e051d18342474291cd053079e410a91bc34d0d5a0bd41b4522fa46a44fc917912ca46b48d41e883cf1c0148d68b583e91bdd48ce2b483c1077a009c321851aa4630d341b4522f87ae0f3c6ef51f7819e47da916c09b078548ae3218441097d48a6914913f07ce3802914c3e507d6377a913cfb307d236426fecdfd23060fa489d52258c720514185522389ba13b2910c34f0c961a4290fc5c902320a2a90ec0c301e9486e29281aea433150c02c838ea42f06b490ac0770dd61b263df86c8a42716142d652118d66483e21384f08c63065c374873d0f2206bc1be85d70ab118b6318867f0c5948360fd81aca4171adc39e520983ea06b2903c197006a06c2902c19724070a8c0d8479f8f721e7a900c2a30ca6178a8ffc617026a0b0a8fec5c70c960a323cec617026a12522c1c5830b5916be1bb879c8b5716ac34085ae8f3b15b405283c08d77192418f46b98b2e147c32982710e221c4c35c86bb0f3a1e542bc91fb89f2155a8fcc10b021206328f7c5590deb47bc37a51f78b1a102a8d4c3530b1a096212bc35304ad19c60ac80af031a04248d4466f8cde19f433851a9834200ac0ac91a8a38b06948e246fd8f221562362c6c50df947d637d874f8f0a1d3a3a9c7cb0f451d263de87528d6f1adc3a451f3833e06da003c007000214fc0df51f18e9247be3de8790a3c30dcc8f047018f7a1c028f6c0070006158410d51eb87a640b23b3c5610abe3f5a35fc6bf0ecd0026004800123d314f41c647938d721e4a8f3c55909f6176a3a5c6b90e9547966d5839d1b4d478e30d8db48def1efc37b51e18a6611f41c2425386a6094a8efc6f70f7e1c0a8edd1db1b0d1c663de86f48e0b1c643dc8704a3bb14fc2ac51db8a6e378a36bc7a90dad476609781330055475e098812d00550d9e1a68366a3ab053425f51d38172098407551d180d6075a1afc34506bd473e086828aa39b01fc041802a8bfb1a0c340822104ad17de2fe85050bed472e8e591cd05d20b4449e51cda39629941678954a3970b8c16582e11285472622b846321a1471e2cd859921fd471608685bf0515470e0c08172a38305240a683c2a37f46fc87383e9219946fe1eb83d121ad46f61f49102a37705740c640238342008c28781d8a363060c0b94f0d85620bfa0d6c19703590a060d0850d05020762785cf0b23623c3479d829320f146e6341867d044a0c8a785cf0b053e0a4414e8f1ca36f1a0c33e814b06413c3614a82a11e193bde77b829b1fe146c68d88f0ba36e0a641518f0aa36f3cac14b9070a36b098c8d9c26d115546c678f906b053643228d7d1af0b32165481151afa04a166c89451ad8d0646ae03191a980ce06328d3c26304da22e28d2c2070479468e33e8157097d46860238384a33f11642318ecaa33b467401780311ab5467665a8035193d) (ReplayFast.packedGroup 6 0x4b0696080e88d471a8c96d532d81720984074532b843e19f4340832303064c32994c21f261a1a1c191531fa43e0c82982c6af09dd12be34c8a4e8247048c35784af09e1293e1af89398cbe1ce63c78730895f1094091c4af14b64c1452d84af064e20b44158a4f119a1ce419e8a410d3e098c4eb8343067202cc1a980c314be28cc07a85770c6e24e498f806f03220d1439987310dbe1e3c32f84cb14b205340c68123027d1ce639c92eb8d4a4baa39cca5b067a290434f832714be15dc99487390b414ca652d8a4f119a15f452493278846031494b4a4f94b64c9c1a18a5b064e297c34b8577067a29040c98a4ea64f09b419e8a40a64b1bcc3a353238e161b4a990c639075e12ca98fc0c3059228a498f81c3010606cc107531f859228a40e1825304b20884345931da3ae0b121fbc0bd07ed4c6e05880ad00554c668eb82bea5b315f496c531784c202e498ac35f25da03a2989c645029e0a141925311884a496a987c0c3261b087c12b530ba5961682984c08901f54c1e20885aaa60b104420c8413119a292404480c501f10c360a2863906194c0e0a284b2a603086411c52ff84b6099c4eb88cd25fb030c94b52fb80be0752257c4af0d5e4bec27852f194824bc44c652fb884a12ba97cc4df09dd4bde208925aa50705342604a558afa0fd23c4c635096512be3c4869314b6263419386a50d66297c520857704d212bc46681930832293e1af87310e6a1e3c3d085a10cee15f432f8a49098a1eb620d84ea895f1e2434986810d4a1acc1938a4f095d1ce63d6873925de064449c44af94b626345208269084e13ac2138a5b14be15dc26a92830afa2924062840b081a0eb41c984af14a9293e52d87890d261a043528a5f0aee0c9c208841314920314205840d075a0e4c52a84eb095f131426a84dd14b2293c31a842d0cbe12bc97ac72d0f914bce2be8a48a5e324e418282eb201516960ab864b0981167e2d286730b3d1e269758788a5df1a7c1af478994b64bbc1938788a5df2634135920f11994bb636c8736a5d7137c27652e9807e47ca96cc0bb07e94b561ed8da4a5971ce43d645a38afa168a960c7570da54ae62c68256a5674b34731529d81d649542d152938d7e1d0a258c63509614a1e0f78f04a50b404c1f18da0a4ef404c80283e91b41498e0a68a58a413016c02e818c8f1313c4276841b251a104426a920882ff05fc3c4525981d2168492ac6db0f59492e00e808a86d30d341b452338726125a914c0bb01d5486e0638252a413292452d857d2505481608c85c9051919863c786608ce3010c33846318a5a18c2900c35325a947a61bb92c0a3cf066c95c51d3a50a07526fec35124951f4629091e68f9f0d4c94947cda59a3aba3e5c52f24011f169148dfc8f870d3c96c47bf89c24b2a3dec3d724ed1eee019928686970d2c94e42db85b64aca3dcc26b24a90d161a292628f67158c92c47a986da47a23d3c52f24091e1e0cb921a8f0b0ddc919477b8a4a48220d4c19703510d861a28360843b066c10e421b8336086a1dac36f07691cee0c991d287130db41c4438f86da0e3a157c349055d07060cc81c0837b06640de41bf833206fa124c34b049106be0cb81ae8357065c0d541b1832e06c213ec19d04f909ee0ce827a86bb0d141ae435b868a0d6a1acc34506b110d61b8843487170db41c5438d86da0e321c8c36d072110c61b8843088730dc421c443386e210ca259c4e109650fd627283f4895f138425746dd8e761b7239cc73b0e711c9639d87248db71cec36d417f8f0e05fa3afc7870ebd1cb63c3877a8db31e1c36c40138e5a004a38ac72d0e291bce39686f28d9f1cb436746c18f0a1b023bac7850ee91b463c286d08ed31e143b447a18f521e9a3aec7a90eb91bfe3d486fe8e3b1eec38e41078f8a041a3c7c7c50f851de63e287788eab1f143aa47578f961d5a393c7cb0e4d1c7e3e5871e8f1b1e843d947818f421e023b9c7a10ee51cae3d0872a8eff1ee43bf47138f721c4a3b7c7bf0edd1c463df87108dcf1ef437346b58f7a1ad23b1c7bd0ec519ee3e6867a8f171f4433d47898f9e19ea27fc78b09fd1b9e3c484fe8dcb1e3c27f46e38f1a13fa0bfc6e502fd1b76373817e8d871b8c0bf41078dba041a009c6c300251b0636080128d7b1af400946b58d6a004a901c1970a4e480a973c04b08f20e12185c34706150c361a3830c896b138425a44b189c212c21f9c4e507e50fde27283f6886f0dc421b52bd84124af2956c68725594aae0d092aaa3430dcc8d052b586e64ad295fc1a3257d4ac61bc92b0a49b1534926524786ee491a924c3772491494e2e49252a45b0ddc91652e58a56481a8fec1a523f948961a39224a4770ddc91d521986da486235dc34f0d7509561a98254870b0dcc1c243c586ee0f121dfc377077d0ef61bb83bca39f06948e742c186a20b02162c35105890b1e1a882c688970de42254325869e0c9218fc34f063d0c761a7831c83af06840eb41d38342074a0ecc1a103b10a1e0d2828685170694145445386f2114a226c379089907460d081d0857f0d4415f42c386a20b0a2fec0c70bf90a3e0d2828e85130694144428d834a0a32115c1a304550e6e1ba839a87830ddc1e043c386ee0f0a228c37908a10d961a68364a3830ddc8e052d386ea4b4a971c53524ad06de0cf81b6a43f069490f51ff86a2)) (q (ReplayFast.packedGroup 6 0x194c1848a34975f2f245718b770d121a3c3418353069a08b45d78bc70cd62ed414c86531486276413185a914b92ede5e391e1176e0fa41f28b1502ce2f0a5dec02502412eee2b0928e9767147c2cb855c95c74efc5d88ae3052e0a6c59f8bb5179205a40b28bc3162a0f9c8f08bb695c72ecc0ed8bc50a4a2b8c5db80390f0e1bc43a2837d08aa11642318467167e2f045e18bc90b7a4ac425b8bbd07a2059c58a4ae3978a4f1c5d9868f06a20d4c1a68bc717762b8c04482ff175e1aa42cb8a3f13aa09844654bbb978e2f1429293c71766076c1a8834d00621e1c375879327ce15642ae853d0b2a2efc5dd53e78c320bfa9f2c53d27c701541c753e18d061a3431753df8a7a4a529eec5b727b7041421a53cf807a4f2e23a93c9821e04829e3c1a704222eca9dec6830d1a18aa5d9c34f06a22ecc9de8bb0a78b1e343774bb397662ddc1a8834d278e0d449e5834d144626141a993c497674f2459f8bc9069e0d441a6935b279e2ec414a8bb3279b4f3417e53c5a78a272a9e5c351069a0bec9e553d980820e129ebc5b50bc14f562de92b0a7974f2c1a68bb327a74f4c16982d9125d4f4e48382d5130d4f461a8834d05f54f3e5e48351069a2f149e6812305fa18745d953cd8d061a3431353cb8d060d44346834d277e2ec49e58b7727922f2414a8bb30c4e0bf29e5d3bf17620d441a693c785264f1a5dfc39d177d4f269718b3ea78f0bec5d953c584b62eba9e1c03f278314d48f953bf869e0d449ded35b167d4eee1a8835300be07429b2c57f26c91816197834482570cac095860504ee0b2c156834527731c7c39753b78d3e064c1369314a76b4c940d653b3807239129d8c1a30342095224cc44909311aa635485a88b87171c2e1465f8c6e197a98fc02b25a24c7a9d7c25704b2088c0e3851aa67b02f499e53ad8cfe1a2c2d4441d883a16aa9d5c1570c9612fa060c0bf018200aa9d4c4dd274f1aac27652eda5da0d8294dc33b25354e9619e8366a35b1a048d68258a747181409582aea7430be49cc539fa0ca35540f98f68a73b07dc782539b8a620df29ccc6ad24614e5e9cb81ff03e23da29cbcf0703f241929cad395272e3c9c0f99010a72f08040fd8ef4a72b33e469481f519ad4e4e8ec8496a7230b74092938f8c060aba9c6d38d21fe187c8cd538d8c36188488045a38aa2168a9c5c135093144c694087bd22620fa48ba4113822e044c0c653898c6a132493d538583224e129c3c4dd09d54e16197869905c20d729c1c34f02960632277c4d509dd4e060a58322a66b0a0499a537f8b1a033c206537d873e084a9a7c12b269d4dee1cf8216a6f318e498153778b7e17e20e7c0cb039e09628d1c67d23454dd621d8494a6e71b7c09f5361a6c20544143537180a607029a9c58d26a54d8690f936105114dbe35984eca6db14dc973536b8d66488a9b4c33d24d54d9e31a865ea6cb09942d05363853634329b0c5c7097d4d7e09682be828f051c08e816ea6bb09dc912472582561c929adc10d050d1e2e09a84968e4b138c1a3860504ee0ab4392878aa6b309640e281cf06014d5e9688258a6ab0de41bb84bca6a7033c12c5351829605c29a7c60505591b7636e8760a69b05440c6534b85e648c49a4c67f0d024bfa98fc22104ad4c263c984fea573070c12a82530d164ae297fc1c304b24ae60c382c4a347055c98f91a294b710ec3ce4a4986664d2a466c0cf2571160e3c9873e82474a342c188cd0246296c2098a49018a104494b52c18c92089c1914a41807a4824015498da412022a2c1c1230822106420a8a5b1492091e35785828247048c059824725824d3452092ff131a4c24091532f829a13540b95329821a0482978c0bf01ed4b060918247016603ec9a6808925e148e691c902a99db140c28885f894bf08949a44a59a5820fd2519d1d70601275e6a68cdd03c633b2416c503245920ae05d80e88f874c941be4123a69a29044668123048e4d42091ca41048e048c416882b203a4d4c05a92f914be0cac519932f13ae1f0c99484d5019e29645249249269d4cbe12392f914be1a64054932f2662296c35784ef02ce39629a9ca41048e4d4c97cc6a525f14d4e1238123203a297c1958a33253213742fb90550ca6091c829535184da098452d89d70d5e484a9a7c3af20854d36091926aa6974cac1b3534984fe00aa9a3d1cd028e47e40b64247884e091a0a4c147029200aa9a2c14d02e54cd615d828aa5e7051c08e8170a5b719fc342866c848f2334091824724d6290413692daa4c71a94320866c848f109412347c382961f0c9948171021a4b42123c8cd024649ac5208a5b265e091c93193350d3e4cbc091857725e64ca4519832b20494bce05b80cf25e64962931c8cd265e091c52d812324d62904416882b01524d1451993350d3e048c2bb86370656293c26284cb24c54d160a587c3043e4ca40b6810d046a0124968534387a240c29a0c60f0d214cfe1d7933d8b020fd22e1c5c30d211ac63588366835314940d4933b8ab24ce63c986eaa66f0494157532982964ca2997c123032649ac520424794b6048c4eb926b14821a7c4668247265e15dc99a424793ae02a41239335a5d6297a123ca5b024649ac520869f0afe23342bb85a10f461c2c123821904754cce3248322a66315dc9975263a4c605ca997c0b90afe496296dc42514b5) (q (ReplayFast.packedGroup 6 0x2dec0cd93088b9f0d3c1a8835303a2074c00f8b588ae700e40cb853d06d606bc31886f10dd61d143c9837d27be155c2e785730dcd2b6e56d8b0115f9319637587930aae165c5f14593a7d20d441a98c01180a2dfc60680390b2607440ed8c650f0d2c069f4835106a62c045f88c5d16fe303401c8c898b2607440ed81ad18cb076c29e86eb0f26155c2cb8bde8b2700e402f8ae703f6164c0d64c5d869e0d441a98c5585120a1c2868c47803e0762580c34f06a22c025f8c34f06a2311c58a8c009603301458a8c5c95fb0d3c1a88c97162a302256dc27515b630fc011c02315fa2c025eec3430bf52f3604c822a95fb4fa462a8055174200e46498bf303e606b437886cd00ee03641f283cf166232246328bfb15df05ac11b418987de0e32011cc9306a20d4c01181a10312061402f81d90a160f941f483cf19122cc4632803b013648b401584b702ce046a56dcadb27d64fd45778aeb18864eec10581db17c630542cb8293254206aa577d3e900722bbc5828c592776082c0ed8c1f05261e1c375879315f318849ef4aef80724fd41e78af317f62bbc2b08ae52776082c5e68bd10b2e0a4c0ed92a103612bbe1e78af30dca16c42db8aee95e700e49fa8af32776076c5ee4aef86a20d4c57781db03a2074c9dd801d0a162be41e184b707ca2bf2577c03906a20d4c5778af9035a1bc43a2837d07ca0fa422a8afd19362b5a577c03927ea0d441a9805f03b2142c0d686eb0f26155c2cb8bef07ca0fa45f88bbf16311b961e7803906d64fd40ce84ff0dca1d2c3798aef03b606b2577d3e906a20d4c0e881d32776014400e850b15de2bcc1e083ef0f514fd69f4835106a614ec29e81d900be2bba9f5cadb27d20d441a98b8915be2e345d48ba52776017c29e81db16fa07642cb850d0aae1e449f583cf17214fae1b5819d17f62dec2b093eb0dcd2b6e0ce93e9069e0d441a98adb03b607ec0e881d317122e345d48ba500a20074285850d0a760dac1158b7b0ac20f3c5c883c107de1ea43a593eb09fd2b6e9f48adb27ea30b45c68c5927f300e49f481ad0de21bac36687450f260df49fc859717cd4fe61a883530aae157429d81d900a2128403c53f58ed22e245d283cf172214f41b6819d17f62dec2b08c850dc616c49f5c5b717320d441a983e507d22e74588846d193712dc04d84510786007c28581d8990b00cc29e80550e9e1b343a2838f00f212741be459380660f6c1f483cf0b251da629e805500621da252cc0312769164e29e80550dd21bc437586b70d9a1e4c3d4807900ee155c0c780bb0b2e164c52c4c07806214f402a8351069a1b1c374879100f21e1c2ac82e90c320bfc60f4bfb869e0d4c5f5c56d014a08aa5eec1ad0dd62fac3c98b098b2e155a56dcc4718ba2ea401c853d00aa1da60d686e90de21bac35b86cd0f260e3c03c849f0ab1178657193e9069e0d441a98adb0a02147428185050a6e14cc0e981d903b6014400e801f00be08ac1478b0906fe178462e8c9718222ea464d8bdd06da14f40ce80310ac206b437486b70dce0e3c2db8489254632122f0c34f06a20a3c1a9822b0bc230145bf8c09179e30341b6853d032e00c42b081ad0dd21adc373838f0b66301a2f0c34f06a20a3c0c486830d1a06742da84970c4e4a8c3b48bfb0bc2116c6274bfb8c360d3c1a9822b0a7a2fec2ac8b7b26121e423b4c5b518aa2e8463e80310536122c22d8105035e1da421a53db80620a6c3c353098a7a0db435b86e70f52158c2b083ef078231a2584cb09160a2bbc5808adf15ca2b9c2b0836d0a7a186c0cb85b526121562950d3390aad31362b086e697f714f42ac879b0de60d441a6803125421e1c09e829b17f5178662a8b8d180a317401885b50536186c2f093c50f0d30761039256983700641c24bfb85fe2fea5acc50d051d2b6e57193e9069e1a0c1a8868d06a60d349f58adb03a2074c9e88051003e143429d862f051e0b6c5fd8c19183630749fa85b716b1306e2398b4e96b311541c7874d0d7e2d3c23993db18392b6e5718c1b27f22d646268adaa7ff0d3c1a88b14989b4fac9fc81db0d0601546268b6b16e614f4290861b0ab21e4435b838f09162d8c23584ec989b1a0c62653fd886a4efe35f874c989b11dc2764b5995c64fa45ac4c1ba77e4fa434183510d1a0d349dd83a3041608240ed8c4d18e6306c3178b950a7a472c31093fb8a4a15643cd86f303554fe697393f78d0613b29facc19091630729f9c5210c364a829f3d3e70ab14fc63178a28a7df01e4364c6c927db1bac0d653eba7d20d3c1a88353256a0e1400a8017003200b40258041008e07440ec81db0a1614341158b0d0d1a062424b92a3069e0d441478b5906da2dac56d8b3b16862d2c5b1852500aa065c047810527d606b23b4c7690de1301e24492a3180d4fae36086f0a7d30d441a993c78a9a01ac0ec53bf88224a3e34184f097930d441a98bc7877a0efc285801d03b12f161fc85ae97871f0c0d84bc18a7a0e225dfc4b724592ede2998bb68bbb1bbc3c685dc976f11dc8d04bb5869e0d445d8c1190b920a3a5d7c79f0af11c160018005043a1c1413d4b3f95420b745314ae395c62cfa5d6ca3f04c227525bbc4dd14712c562df828895c72f1c1a8834f26b62ec45db8baf175a2b8c5bb8bb5046605a458a83eb17852ed65e48689069e1a0c5da866b0532) (ReplayFast.packedGroup 6 0x16f4229546b84d603aaa34c5bf1751519e2df85f4a8cb14d410391f2a8c700041be54618e9e1bc2a2fc53323411dee3a386f30ef5517610493c2a8b7081c0db545983f606ba3c3c0390f0d4f6e0fd93daa8af082c95554558e321b1aa29c19b04821ecaa28c6cf0ea1513e1588288973314940fa8b98a89b1e442a94ac18c36122c22d8ac0a897186c2ed53eb8f5e4faa626c19b0a3e3132a24c53f04820aac0de544785160c92a22c1db036d15c62b88552a887160c94a54418ca2176aa1fc5d715911be612086f8a87b0ac40e8543b806a1dea99dd33b03594ad629b92b4a8730fc4a12542fa85e1cfaa1bc03d255e0482a1ac53f00a607bc0df520d8a4a4832a18c52503591b7633385fa8d7b1b741fa436f86de50c408286bca8674b4c1d35431895a2d4aa17c7930aa550b62df942b821a0a32a14c2b12389509e10692e8972314c45c853098b7e4c22a12c0590a860e32553caad093e2a9a35ec6bf0d79306e2828c1a878b02942b683c4a84716fc1465403821a500aa10c61f12d1507e34f835aa83b1ce432e46c98d9201f2a0dc2a90601506612081bea82f083497154158f1a1e5a929c37924a52cee2ab8b3b00ed504e32581570645293e34c8635149d50460d0819f0421503e291940d8c4207b42ac540b84022c22140c2b105020a2aa04c059037d501e65d829b1969501618782b1050d169e34585a6a8070ce414654018c36128a9fcc6e903594fd628681d6a7d7176c2bb8552a7a715b41e153bb8a3e30549cdd33903594e2e1008f08a6e313f42bc5309861e0a32958c79d0515496629e8055071932b615881d6991314fc9b84bc38a7a15625d4c2b105152e9630b938a973b0e6c03083aa972300e40d84b11806a00c4656427b820a0a5c13d8b1103611be60df82710e261be25c4c531007206b25c3c1dd03592d9e25b92b096ab00e49cd4b0d961a2d52588c7170dd12c365888b6716192cd61e78b3496df14c401c8bc296cf2d9c5b74b7f8556307a5b3c3e502d62d9a5a9c1050b6e10da588cb5311b21f0c5888b5496bb003c13d4b3b84ca06fa588cb4b16222d0c5fd8b5d079e2dba588c29700460d3c1a98309139a09045a248d996761f0c5c48b1124b22e1c5bf86890d060d441a68b9105322ea45ce88d9065a09dc1948a6114ce11ec33648d997122e1c14c8ba9173a1a0c46c847b09d923661a78353069a27ac53880b311b209845be4b9d88c6059c5ce4b91869e49645c387c316fe2e245c88b7b0612008c1a98c8913992e465fd8b91079e2e9292ccb1102ca2cea64dc68306a21a341a6862705fd325e04d8c8d896e0efa642c6c50e8d1f0e3e18c85069e0d449ad8b3a991309045be4c8598ca4ffc5b9834f06a20a1c144851106a600941158c8527fe319401186890d1e1a0c5868b43046619ac5a98b4516d616a432982410b2e287a642cc6516dd2fc638c81be8f8709d43e185310a5e2fc2640c5b105111f0e63287c316d531f6012828698cb0d3c1a8935a989f07740ef8be0976b09041374b638aee49623e1c34f06a24d6c6278bb516c6116401c837d0e8e1bcc3bd8b448f0f1f0c3c34c598a220a22627c34f06a24d6c5aa4c158a7a301e2ca8556980b14f45cc4bd780ee2f2694f85569733166c2ab470586121c125accb59006600bc58f4b5995d600dc56b4b018a7a155a57ec26504da247a579c5bd0a352b8e01c87c30359178629682a10b2700e457e40238bc22b8c2c9802295cb1d3c3714adf869e0d4446588db04ee234a56dc6192529296601785ce8b27164c10493ba804717840118a590a4a148c5c44a59987e14c45d040238bc2008c57146c38e421b0a4c2c26d04ca27e2372d3d3130918c602a80788b9f036403b4593a7d20e9a2bac50d03a515ce28885f4876316f408784752545062600a801f0241008e56d802318ba06241d88ba1053630221d8cc5d0b9a4fa41a8834d07622e345d28b7f0b6a0a542c98b8315be173c0ed93cc876331749f4835106a60a6c01c8c05191230320c4cb8905363002011cadb27d2008c6168c3f1712310c29e818915d607ec0188c65035d06269f48c2d0a7a4eec10581db17c630542cb861d03564ce42aa402395b64fa42ba85b5004606245c68c59076207ec9fc43b1a7d231641e786e515e615845fd8bd68313008c0c48ba500720ec458293bb0416076c60f81af0c3a1bac3c993de876300e429e85b5033a0dac02a81fb180e296435b86e706fa0e34234846107de0ec46468c8118d212dc5e44189804614f42da819d06d60d3c1a883530ae6164c56f80550b9e076c0e881d3003a142c1158b7b0ac20f3c3718b910e9e06241e045cf8a7a06741b583cf17222fec5bd8561190a1b8a2c9c5cd0d1e1a0c3468353069a4eec10585a916fa2e0c31485970c3a2874550808904c223fa2b9c5b5069e0d441a9857303b607ec0e881d327761b9400e850b0ac208ac572402384ea008a2bacadb0aea2e846048039176a173c63e81db160115d61b593e90b262e346028c59032e00e45da85cf189e076c2d98461035e1ba437886ef0e8a1e343dd85e327ea15d437345938b262ed42e781db0c622e9464080391603118457ec7c3035d18c62e781db176a0d3c1a883530ae62e642d984610c620764286828f021a2cea318c36b069e0d441a98051003a007c02f828f15be14443dd822b0e7a)))) (q (q (ReplayFast.packedGroup 6 0x9b413289ceab47232c13188c0ab431284462559f9176098c480559d8aee280aacdd59d2b3622caaced59d04ca098454a559d93f609b450a559b91c6098c47d52a7ab364a9c550826114394a9e8d392a6ab37566c47f4afdab3a2bf4440826310f156764a9888b04c2249aacdd1a711d15666087847eab2f4814a168480ab2b1a3cac9c1112a09564611280a68847031421180f6aa5f508ca97558f8586082c163558d8d3a0d72ac5c681241d56262bb9198ab0f15141cd5585a242165c88f558387a23ab2ac0c5bf051555fe0628408aafb0a6c73b557b8a7a502aabcc055242f00c490b551592820b5c4a94b3faa2a2cfaabbc119092955d605980f4aad71404ab555738042007400a81c923ae01b26fed4831bf94e4eaa59392aae306d429c556f8346067c11c528ba51615141d3556d84760c84115556b8a06163aab3c68f0d0e1a04ab355698aca0f0204bc5bf24e5025604b809503194d3e13b934eaacf4aa40ec55658902121c2de85f4aac70ba44c3556185ba272aaafc6812445110626b8440973b2e741d2555da67e1d7c39b555b8342067c10755598a1a14442c75557830e03e2aaac18701ed10f621e8494aaa706840d282c0aaa348143ce52158062485490654a3a232528c885554f9d9e1164756444188824752aa6c1c305ee53baaa5c37906ea1242aa4c2cf0245551e0d181a1295d551670e8e21079e38aaaa1c5bd0bf1199e33385f6aa8310f42485497a92e07f49ca553f802a0762a9ec32b0c6e174c32e553b81a20632a9cc2e10245544e24b9513092154de2e985d5126554d62ec812299df07d40ee8cee8cc31a549c2832f0baa1982a99c3e307920f6c89b923b1bcd54c6a988f5703ba3ec2a98c1f503d23b9aa97d205090954b610081e703e63ba2a95c2c9042d54a6012801f01a1549e09a82c6aa4b07cc7145523a31207d47ad5521893e2272a8fc1c3042154764e284a1136d51f6a3e8e22a8a3514403b551b9bfe187470155198e9e5022a8bccdf0536346aa8ac2ef05aa29baa89c12f08a1543ea87820103ea3372a88c1250559543e7ab81f31a9951e6a3c8e28a8f751ec70f550d8426070c17f8216aa1714f40d45509a9722c02364c0310d91541e11f81d8aa0b04540c646618cc21cc2a81c5af2a0346fc6e78dc1079e3712a7fc6570ca643f2a7ec21329f7070c17f54f99aaa35241eb8cb0a9ef055c0a78450a9eb00c49068055242953ce20d925aa9e31e4438c9408a9df04d41624bf197e21ba25d7cbaf0dd950262a19408a9db45dc70683d1229d533e08a94cea7db1c449f65407a80e3342a75c68109d953a6262936ea9cf4b4c9278252a9cb07fc0f28ee891ab2354a72887b05a221f2a72c2dd05d222f246ac8d502460b3c44654e3938a0ba44c554e1a9c2048c51382dd126d5386a7082e905a22502a70ca6f059e25baa6fc95305d22a828e3d1c721e2165c87754dd85e2254aa6dc06703ad339ea6d8d2903d2339aa6dc20103ce3e4aa6cc913134a0b544c954d7a40a0b1aa6acf471b120f447a954d39226271424f89bca9a3529c7a383dd1b11532603581d499a7334c0f48cdea983019ca644d7f87ca35faa1ac0c729811bd629f94350dea155a9dcc69d03224ee2a1fc5d5287d533e188828ca99b165c89f54cba996166c2cc8ed8a9973b1c2cb8ec48c071a04345862e82ff180c092817ea3bf017c02e82c6837f477c0df474f8df61d3c90c54c9856e075aa62d4c90b325312a64cf690b363d62a63c3d707e953162cb8f56a7734e449dc835ca9871adc1c754c18132094aa5fc53f0aad486e1fd85af243552f638087b2a977061c07a54b9a53e01daa5bc41f01f152d6340868b0c4d33c61008cf0a9670fec2d754b19f7a079c6ab54af8186094aa55d4ab295e0b8c170896ea95f048ca56c2ef126d52ae5508a3f05d2254aa54c9a5138a0bbc4894dd59baa0f3c6e94d819b023cf41eb8d7e9b030fa41e78d80a94f0f6c1f18d7ea94b3cfc1f48d82a9470f446ed54a1830603d2a2ad15322f60f44708521b8b1e486c1e053af8066014ca1a945500ed2cee1fd923a8ce3014c39e87470e7e1c64367879316750dbe0d08670833b06741b7427b8b6e09ea98fd3b1263d4d6694893ae8197032c9ac531583264c526fec5171bf9523e307948ea89307a4a24549f806a4eeaa20c52728811e1e2918786980f147c603540b8a3e502a99ac06726694c5e0c99316a93b119ca4954598a4a5162a4dc0350359503e29f940e982b147c60a51ad819646b299fc0bd267d4c860a29320a65b064c99654838262520a906c031241932260f78c88962300e458844998c1e1262967c6a5259d1eee1b587ba8f67066c3d953d588ea4f527f3cfe704823ec2a4cc18301ed525e9ca81f103fe337aa4ac08f0ac2086aa49c52d06f9524625b83c2a91f146428b91d900560e6424b478b8c2e1e2aa43c4d7290d0ab630182aca91b0ce4a45c21f2825522626a9304a90f10ec8ea5485830205ba032c0650319520e0e482c4a9034e549cec1fd04064e72a3fc53f037d51f6764829b1cdd51ee735829b1d7151e673a829b1db5313e6278022a8ef170c14647ff818a06323fec7fd0ffe146a883d10707ca0f3c88a5107a20e0f4c88142a584ee0a9226cc56d014a13641e15475814612ec1e154738d42189aa38cc1b089951be24593dca8db) (ReplayFast.packedGroup 6 0x513635b944cacff1354275567da4c23082b3cd6792cfa31141f19671164159f6b3c8c3d07be3112b3cd67907b20f6c647567987ba59e41ed967b82ce2dc2b3cc3db166d59de03083a4aceb11bc5b3567389c2138c2d98430ace3059c5ab566f813600aab36c09900552dd63b1876c8287050c5ba566b8ee61d325e0c4e509c62f02b34c7730949599e087802aaccb01541c54143acca050c59c566587c632720a1c16719220f7c64e40918e02024410e81430d69598e310855c8d4f1a9c1b25661803e07241434b878a622e1ab2fc02f00ed5976374920cacb71d44b2cc6f32419595e32985270af1092605e8248acab4ba428092faaca70d443068690a7a702949e95651a3560762b27ce1d053639a2b26c5c30511592e76a8ead079a3b02a9ac5d32a6917062e285c10d2159268f88b00818f031c12b426fa87607d4376871304dd4fb69f6826e8b7716ec2dc8690ac8f14d42fd4649a45a19242b68322ac8b18d42648658a427047408f92d088531abc2149212ac871824303851a8b4315f420b85a0a5db064c97654d78c2e535ab20c4db09d158fe3058626a4670e4c919963d830e1032a39c19300ea099c976d2ed01d518f613695e88bdf18fc31d868528e617bc2f69513072e18f2334c6a10cd158ee20d839326fd571623883848e4b182c24b407d85961c9203dc07d000201ea448c89112fe228413089a49eeb418c2319032930b2614ae241df9eea077c0fc81ed1dbd568e2a4869092f308340db4899975a568a448c89904da098c448489992f2099444c5639a76200ac968805f04b1588e4d388a304da27127c9c1dd03e23e4aa36c19325dd29c6243946d09011606196832f14e10d7e0c9835e8493160499e9623049158de97680e899cb339472e5635882e4eda7bad0111eea3bd2b19c32f0d3250749c256318ad20ef2b17cd0707a63402b16d55123fd535e09a878b0f3a5324a6b562b834e08f2b14c67d0d0a189ab13d1af20395896343867d0b51588e3af870cac431aac278530b8d3e4c2c1ad550983e657922cec0550b2e147c100950889670ebc2be86970aee132c31a859d0f561cb43af84b32c3f05f41fa55fd83fe07a47c7533582224cd2aa6c5312bf910f6307843caa231834aa642dd85ba5442aa0c60f2a810fde2c083f6a93b00cca4e545980625162af2c52b2935190e355920e8883190c22054ef8c2e53baa64c54d29912cee2b28b3a893304bc24c46bd89ca1af2998c41926614a2eaf2928a83bf3e040ef8f049eeb078c7ba561d87c60f246e2522fa45e37de6fb83db07c60f246ee561bac3658741ed83e31b8158766e383e9219d586e87890d707ba373ab0cc3c92199585e07983a4ac2b187c3109066ac27123422956119ca6119c731560f81e608f2b06c86110d210b442c52cd8aca0ef26fbcdf707960f7489a4df79bca0f1c6fb47cd8f9a4b3422c8ed0ac17060425f56098b663a5a672ce6308d2394a669ccd319c9581e23592b4a5974b2caf4560599f240440f78f74ac07342c0fd8f06ac0315141ff858ea5df4bbc965d2cb2bcd54b66c381e11b2535e665181e3196133be6c381ef1af1334ea968cef19a53d863e692cd08b23d82affce7d1d1a11847424ee98a4a466a0f5d5ff040607ac0fb8ee8abff57fc77081ef1e4d57fe0fd81e11f2557f629485231ed157ee292852b0a62453aafcc3c71f5557de7ac83cf1e9d06a629f81e303514ebe0f793aea50f16cc2da8d1699cb4a1c6848ce519a94a1eafb92871dbd57de0fd81e11f0157d668481f919a933960fd81e319c957ce2d985e29dc73b8c69d8cd903c633a2771d5f31e6e07bc77155f383c207ec7cb49d793ae57cc0f781fb1dcd57ce7ab81e11f6148f6201923cabe357c48a9845b228957c622c8467232556de2e495b6abdf14a47a455ed87920f6c81455eb9b9e0f2c873444d82261132765cecb08c23aa2af4c69f06c1579e34f85a08f0f119c3c355e586ea0dcc1d355e3844202b411c55df82321212ae5c21f02960ce419155b18996577a940c5050519172e08785ca95030ca4540430b8e3a0a92156c56507f60ef20bdc2ad02f60c2a898d5cb04da56c23ded28122621ef41f583e72269578626a84ecabbf1a64195932125ea197aaeeca292a01573624f8a98ab174a34ac555c9a40a2e92ad4c0590381562eae6958b0d024e9457e92a72b52128491195c8ab531a049d292a72abe56a2ad6c32f2b595736ac586812b99576e1798368ab4b10ac3ce48a9ab4a22a2aecc49f147542f626a9282a17342e486383cf2179575e197832d14e9575610b82b70425574e87490d9079e4402ae8c59b0b32466aae6d3a515fa573495355cf82d613b2ae6c4a1244657124c2c9852b93572454755cbab62098450f55c984c2283aad4c26d04ca56a2ae2d5c511c1571e877861b21e5571647a82631161570e50189cf065a279aae0c3cf22d156fe0a583390641567eacf88eaab5b0cb453955a5ab5a09b4ad255bd85d22bf2addc3930f1556e624f959a9c83090472055b782321142adac4d30cd156cead995b511d20ba444055b585c20b8c44655b382462304177887aab5b56b453155b19546099450155af84825462454c8d11152234aad6c26513b55686ad0887aab57137498255a9894227e2ad3c7eb04c61f82ad2c26113c122a613188a8ab47568c4534bad975a)) (q (ReplayFast.packedGroup 6 0x186caf286ef0dd61e343c9855d0aee1f4422d8b6721415a66852839d21254fae2d9853d0a4e122c30d84350eca1d8c3c993ea9a3742941d18d1aad2f0e8c68f401386e2015424580130ed610d2b45c05509165a2c219568d8a6617ea78cd2a309125a34a7a96971e315a36789968d21155a5e848968dacb64f92b33d65b24b157262de94f5896e11429a3c29b0546399a361ce9f052e39e216ec1250d860b72987c2d504c64b2a932d5c923fd4876281969a96c709b4462496983f653d24a3c947114a09b44d4494784d209ac475494388ee199a351c2412929161623b92b489bf12dc9ea428f845e2c3203ec28f12de01f426f888d04da0d044aa44df89be0a3c4b7807d1012201c061858524ca2554134891526b206d4059823c8c7709dc8354585868601f226fc07d0d4a01f431d828f12de137c1a98585111a09b44aa833f0b7619aa2c2c35309be01f431d80c304ae109c2dd866b046203da147c6a300f9020e2e1828e80fb01f44468083251a25ba041c26d26d2255203ec4df06a6202440380c304ae10a44b7807d24d625541348915044202cc9a3957480fb25cc19e89550d32137c061825704b20d4c404880704d224540e281c3261e08841188943128e108c90e863712ba020c2be9245024601f44b444df8b0a255419e84de92db1a5c5b145858b0a25cc1a184de8b0b16144b7858d12ba15dc34386812b96251caf0896c996709b420b92ee89bf16344ae858512de49ac4aa84df12e61a1c2bd95cb128e15dc1958413196609b444680b3265e25b6ad8896c996749a4977896d032613540a68cb31119137e343868109be19b2b27c1350c2e47fc16381c3060958d623b94dd8a660e12a0dcfc11fde0c248014179967e25ba076c03d2ccd039e073817901d94bc62328e62a4db02ecb1a51eb879e47aa8b3c64124d91a9e19f86a6a2ab1ab49d24f4f8a0214342fd4df98c32506a0bdc32d02f537a6356969898871d4c99f4c35986a38446f383db1c0530fe1f083df1bc930ee29281aa986b30d41ee83e9231530d68a983e3228130c661883dd07d2461a618d14f07c644f2616c3db1c152f8e0b4823c97a7593c7574b598a62149486a496b816659fc27584dd09e219fc042896b17a62d649174bd3870a0e7c282951295870f741f48f5895830bb4a6e4aad92de0bac550496bacfe25ac0598b5892d725ac1cf80b3245d25ae044808509e21a0427584dd24b64a34b3f96212d1a4bf4059896b077a48bc95a83850a66140428292fb08962b045618bd317c62ab4600d187079645da5f1d171079645fa5e9d17b0796462a556c61b08b62a445088ac7155a258c4dc82690afe104c0c882eb25952b0e7068e111c0e36546c4861b08b6078c4dc4ac195862b041e48df11bea37e422d861b0b2a2b1a560ce031bd237ec5608dfe95870f8c1eb8fa922da459c8aa8f4f22d2078c245861b137d25ae281969692cb259424d84a112d52596561849f12c92d6621192f1077d2c7e3ce91d095d71e2ca6494ee8e0f183416145cf8b9e1f0c6008be3163e5ab4621834f0d1e1a0c1a88353187e16a42cb89f113c209dc4ea45cf97c6008cb578b1f17a6310c5f196ad292a1c1c36680a9004630b45758b5900a6173a616cb1f17a6310c5f196ad292a1c0c37b8023281230b43888c3f0b2e30d41384b1f98860d3c1a98beb186230ec1eb8b1ead5f07a461f4c3b845e02a46218b0d06a60d3c5f58c3107a6059c61d4c3581ba0e8461a56ad804609045e94e0b86f61f141ee83d91c155aae8fc96a9807a048213cc53f055607b42ac87910e321c5c0e0800d04f15a9e16788a8ad4b03642ce472989164f9221bc5b3086d13d604784f482a3054408d44f58e5213d427981bf837e086a394c1ad0e521ba427c870104352fc629281fb241a4ce45e1472997e206b20bdc2d104ee18dc2ea817b0e360a920bdc71f0e4e05ea185c30b0e515a8e0a684d502e11efe26487bead43010c994569f8c161242b3cc5f10bd2146a6fbc3530b161a42659c0b302e5192e6538cb3053632820a1d679028637dc8f0864a9bef10442754acd88220eac01d8df682ab0554566566f807659bab4ec6ad0c5d5a6e28885faad330bd41b2464b82862dc41f183db161e2edc5ab415782ae192c1905697874a4f641d456958a1214642f941438822050c27548ed883223b20a1c4d5028548ce340867f246558f634084f0a5f31a042034acf80960e12566c15100552af62328b68948b119c232845b187a12dc61c414389c2138c5228143159a2ace3558ab28287138c2709693148a2b3c0a185d32d222af2559c41109e12916b498411148a050c97c849109d6588426e8ab2927324e41ae4ab387262aca97cc411156b19fc2784a4589c2138c2088a45156a4be45674ab58822138c2708a45028613c43558acd0ba64e1c55e4a458822050c27284e12c7a0e4cb488aa92d262ad42ec8a44ad27104497c56418d4a5902b48c411270d58f6b1e84eb08d60e92b1ed62109e219fc34086a5092e58f4559c4e509c22aa427284e115655a3e297845f0caa0a8caf9568d818a1032b45d3bf07152ace55985d315695a2602291f2ad0f119461e568597822bc2b35c6ab09d150065e0966b28015a0e5ba96728ac71184b3987650ede5002049c4e509c2024c2b183b4ad031aacb1f567bacf6323aa00c4e32801) (q (ReplayFast.packedGroup 6 0xc0e92d8643241e0c0c33f82c69a2b12dc2424d0f9a1e3b940f48f449a1f07d40ee8fa081ab144406a47b98f72343c12e825b11cd343e45b826713fd11261ba8397025e1254224851a991b43bc1ee8dcc97ff2d7477081e91e4d2d760fa8f92969343fc0f48f9494b73c9c30d8f2a947708f404c8236929b4da44a645a78cfe169a391c30916ba087237fc1f10b2714c42c946e3a992474446691ff25a51b46828861b20a90b761d082dd0b5628fa16ec6d125d214d41d082dd007e018437186fd8c86022a371c98702461544833861f060a4042368c3a10da24e1c51c42dd85ba261a368c20d125e128424e812314761b1e35586c18c1618ba259d05508ce40aa16ec5ab147e09ac12f88c105ba273a214c60b09290b762148a3f0112261c259855105b912ce10280c3096646a451b44b3885228fc2098643125e02244c38123060a0bc421390ee840b24bc0448987085228fc102864302461544250849f147228ec213964114b658ec5218a3d146e107e20984b2840b06e4044842914460bec10282dd8c86048a102c92f0112261c16c806f147e15449c887230dfe109c8e3820484f310649b241038b6a0a5413c41018c2e549a06bc4b72b6d035611187ce8157040c06a83e905ba3c3c7f980d703b6579437886d10d9a03541f481011a1e00bc06c8077001602aa16ec0d701aa0fa420f906d040e0b7220fc0d507d2107c7f9442f8a7e503220fc3e901aa035c3cd81db210a090e28f85972cc5040e06a83e9210a0fa406a80d703b61bccaf28f0f0d9e04046878ff301b2323403d8f87027a081c836410181ae076c1f483e301aa41fc1d0907b210a14f4080879b0de6579478782090205040628f81db0aae165c7f940d787d20f8c06a907f0b9e0f5c83e908501ae343c1d0907b0a7a090c840848b083e1b0404f842f071e0e2400683ef077a12ac080876b08661154b558e68820303541f483e320fe035c68783a120f6421429e82432102122c217838902023e1c28f801121121c243798b4928765174787442f81aa0fa4080842f1f0d1b0606a83e905ba03541f483e320fe035c68783a120f6421429e82432102122c1eb907d083e0f041f78389085f3fcc35b87910ea21bcc06a83e907c641fc06b8d0f210a147c1d0907b0486420400890890b2e50ec5808f0f03fe00fc68d441f81aa0fa41f1907f01ae343c842851f074241ec1219081002242241eb907d0a1615b47e781011f0e4bec11f94950e021ba473492e31e1e50ec7f942dd9f0e04061f480d502024212121c3e901aa42141f1907f01ae343c1d0907b0a7a173c1f5908307ae41f425b857102263464844861b0486028ca3a83bf0a220fbc228845308aa12241c4874d048b1dcc251424381aa0fa41eb907d07d6420c2e783e320fe12dc06b8d0f2412090c1e183bd002e107c045424387d203542e780d71a1e0f5c83e83e320fe0fac84184b70ae2044c1d090850a161444229878b2556040e7c38101991a3fca06bc3e907c6035483f85cf07d6420c1eb907d00de035c84084b70ae2044c1d383f9077e0ef405185112c26063206bc3e901aa421468b80d507d21bf48448371085600bc8428bff07c641fc60183eb21060f5c83e8bc507f23f3c58f819b011e15847c381ef00a6040c16e870101221ad4a4a8101085e09141218e6925c611ec78789ab242a035c35e42dd8dd2483478792e31cd1040e02981ef0a7e1584047819b06e200bc28f8c4d23ce13fc37186c70f22090c37b86c100ee01e42ac8c890206035c16e46fd86e210ac1f480d5210a147c1f1907f07ae41f42d98d1520f62f141fc8fcf0c362c7c7c3853f03de313437e4b1f963e4b4a68ac3e901aa34548424c8d81aa0fa42cb851f07c641fc1f5908307ae41f40f4853f0aae1e4438086b70d463f3c0528bc520f64864a12848b07de32348404d1ba8ca41b268cc46d2b911c46381871104e1345e83d8d1596ce3fca689c1e90b2e14fc28f86a304821c0c37b87930e2206f42aa82d717692d9e01796a496930f5c1f480d520fa0f8c1f782490b5e52547e744b98ad212e41e146e1a7a623341df4571813e0ff41df4129897258c206acd1507c60f5c1f580d5214639bc84c92e708f2478428e8505214e42945b380112141035668a83d707d60e8c06a909b1cda427468992e723c214dc84f8f13020f186c5f840d5874634541f585711cea39cc65d851f01aa39c400887291cf258d4026965b1c2d035668a8055005e0fac7398b4d16920db4215846b096e4ad49e98e171c7e065c047856112d25974b2d86b501ae035404893e50252041c3704571874634541c383d707d647840258571216234648578527002242a4239810f256a0e142828f188ae3478468a83e325ce11e428e85030a0a14dc5b3857121563c6c68d90b5006a0154245845b0b66345c37487a702d241da68bc6b70ec60e2c21883ef09560ef22b8c3a31a2a345c0088f1d1a3e596c3944011891614f41b6861b08b616cc9f58011001a0e3c3a686b70e961e343c884ff0ae2176a68bcf171a2e2fc430d90ac9a2b0f8c1eb83eb2d32147c68a83a3073a3444735909121164b9c8f084790a0a14dc84b8f110c3607ec90686ef0dd61e343c9855d0aee1f4422d8b67211d34561f183eb07ae5a6428f90a31cde426484692e723c211e41cf85050a6e429c68a8f1503f6) (ReplayFast.packedGroup 6 0x1c0438c800b0c42186c6ce8e471fd6505c7ea4d9d87420e7c3b38ee09b2b0ee45ee859716921a8c291855d1b2a1e4438c870106ea01840cf803f00560e841cf845908c636746ee80991bca002c72381671fc9379671b81671f5d377691783e90f8a34646fd4d9d8d460ee45ee85971692148c2ae8d9508ce1e4438c870107420e7c7da800b1fd61d9c61a4d958f321d143c8871917ba0dd4030819f007e00ac1dc86a30a462d241d083e906fa0f3c6ca92271bde001c05282411b3136561ba8061033e00fc015966f01323ea47ef8241000d2f761ba8061033e00fc01583b90d46148c5a483a117ba3ecc29f8d9d1bba15643c887990e021d146ca8dbc9bbb188430d91c71b1e462a6cec3b907422f747d9853f0d46148c5a485570f321d146ce8dbd8a46380401b83d106fa45ac705845508b2119c8bf95c9231536761dc8b4907422f747d9853f0d46148c2ab87910e020dd4030819f007e00ac6cad66f013245aca298fe897bb0dd4030819f0d462f741ee8d952cde57e25eec3b90b360dd4030819f007e00ac35183a10b562d241cf83dd17ba59bc1e383d922ea059c7604bdd8a4614fc2ab87990e8a1e4438c922f1c16029404f8d9d04a609044bf8007041a0df46e7845508b2512470380d71b791a8e1dc83a1073e01841ba86a31f4644fc29f8bdd1fba068c3b38de51a1e3d1c01f8ee10055343e5cc933928752f761dc839f0d463e8c29f83a1227e2d241208bdd1e8e57ec5cc87910f361c64379800703592f761cf86a31f4609041dc83a1227e166c2d58b4900c20dd40cf803f00562f746f280dd1e2e25fc04488b697bb0dd4030819f007e00ac1cf8fa30a7e0e842d5966f286a44d44bf820d21ae18842ad94bd0f211d9e0d1806106ea00ecb3646a397ba0e841cf8d0f03461a8c79f87671b2f0f2479e4d0f96920ee42cb8bdd1bba147c29f85570f221c0438c800b073e1a8c776400b84821584a3f800b04351d9e1cf83a11e7e01841ba966f294d1a8e1dc8b490b2e147c5ee8ddd0a7e155c3c8870107420e7c0308375033e00fc015808d0d4659bc04c87671b2e0f247728d0e9b2f44b4a298fd88d47165c28f853f0aae1e443808d971bbe1a8c7708fd89b2f02346cb8ee1814a48ba6cbc5970a3e14fc2ab87910e023b841f18d971dcb090410d4ee18ac20f8c6cb4ddd87420e7c03083751f363b940cf83c91f3259bc7894d8f841a4f0a5eec3b90b2e147c5a483a1073e01841ba8bdd1b1e06b437486ed0dd61d8c3cf87930aba155c30c84f90a7e15e47cd83c907be193c30d8f991f3e3e94b37809b1a3214540d2969507863e747c3845509562d4a6c7c37500c20e7c1d08b4907722f7401d81a70b2e147c6ee8f9b1d4a14fc6c7855700561e4404c87011fb209048f64ddd86ea01841cf83a116920ee45ee803b034e377471a8d8f015e00aa6c7c1a31b1d37760d3839f0a7e2e643c88719000e0f241208d0f03464ecc6c7c165046d343e01d806106ea59bc01580991fad2f7628f8bdd287606b46c78ddf005a14fc5cc87910e32001c1e482411bba3b846cb4bdd8b2e147c37587930aae14fc7898f9a87730e841cf8c31073e0ee4afd8b49074201841ba803b1a1e00ac5ee8ae3034616ac89e914f1e321664aa388cd0fd6323620a884a97bb068c5ee963d04a92f7622a85190a12068c0d38f19191a3c6c1ed846717ba462278dc45508b2118c8c894f523293c660d185ab227a3e848a78fdb0b3209044104d0f81363234687913c991b3c6464683c722ed3c66ae091869a1f32348a74bdd97ba08da1dccd0f07720e849c343b987420ee401f812129953c5e968822104a530c66188f151c190ee61ba8061033e00fc01583a10b562d241cf8f1b07723c5c78acc311e2a37fa78bc099286a026c4bf8c8d1fcd0ee61cf83a106ea01840cf803f00563c6478d820d0772026c64695c1227932361ed8f16975b090472443b98772323486a43b98b563cac1dc8937175a048ca70849f29de294a5d6c3752742180c98f8bac877316ac79581b506ea067c0158f9327420ee4a778603263e41b6b538afc877349fc1dc8fcf8d5618ba1dcc3750d161524b21839b04520ee42b74f93a4b6537c13082e105c601f44944f2b9116232c16782e905c2234c47f88e70c1a5a7278dc0af1e353c661ba8061033e0e841cf8f1926363c6e6188e0c9e330dd401f819f0112018401583a10b562d241cf931b245e029496f897f1fce3c5661883db1bc5343e1d0839f1e8a3d5c1ed8f6896930e841cf83032a62343c1ed8b489dc3068c052802a98e7043cb544b49969207a40fa8eea96933da40ee8fba86070e840ed8b4903fe07a46398f91060638da639cb4903d207fc0ed8c731f2a0c0c71d4c7387b63c525a4cf1507422d247dd83db1f612d261d08b4918e6079487781db25d2140401f806101163b141ba8ee09693079478a8f1907b6076c9748501007e0e8403083751692324c0458ee19dc2043c0858109021a3c46788830102023c3a78ccf1507b63b6278ac1db073e3c540f281e921aa0c0c7554f17879244ca78ac39f03b63e84afe83031c693c4e1f18d8e860700fc1d0806106ea022c7708109021a0c0a788c4291e1f1ffc1cd4ee1833e030494b4e3f8c363e9268dc37504aa233412980d50d16561c22492d09a2f345c12e825b11c1345e4fc82671161))))) (q (q (q (ReplayFast.packedGroup 6 0x18408b808714fa00ac07b821103860e8451d8221064e08e4b3783930ef73c4c8e3439381ee045c10881b9011204ac1c98f171dde0e842d5839f14c65384534877b11a6222c9dc88e694d3256c53493b9150d298e55b817911fe1dee20a90cf21e215261e790e0822f03dc0958393022e2c7c8e891ff02325324030920505b6087c970823885b729f407b806106ea0214102d5e30055045e0958f171dde0e840308b49077253bc00c808b025e16ac16d91c7138a1dec250811682573c5c030812b2b0e1634ac5412b9e2e3bbc53e80f7074201841ba812b16920ee41088019004a081478a8351263a298c0968549022a3c3a102c205025603dc1088b491dde0e842d5889126a63cae2d78254840b04ac1dc8025003203dc1088b491e2e3bbc53e83a10b5601841ba82050736152498e8f158b563bc616d8a6fa38e534a102d35308160314448412b87424b4c09591f71de25322095d2d30256532446680a5073e03dc1d0820514de3c547948f2107b63c8a78ac1f521aa43bc1ed90fe94df03dc1d0839f272e07fc0f88f4507b63d5a102d1d100c23c5c53e83a10b560dd4a6982050056475ca65810d0586022c33f920e82574b4c2028f171dde0e842d580891de2070c78991c7025629bc4b3849b270e2582537c49f09424e1c55f412b80fa048c47f8aa114de2b44986818f093a04aa789cf171dde28a2778c0891e2e3bbc1d085ab1e353bb624f8abe9283250478982d5059e28fa3b3c7671e8537968c883db22f936f6445826712a5346e43b890b04da244a53ec1a100520ee24cac12f08511a8631786a10bf51b8e04e809f0add17b605282388bcf57ecaa68f470a3e3d12201c5e70bda146a181c2dd0606165c78a816723010c0e8bf91872306043c0b38dbc85bb0b742cd94cc85bb44f42cc914e840b00f41d094ca81ef0e8492d899505ba0e842d580f712a61dec12d92fd124d03de4ca82dd0112100c1d085ab040a4ba429a862d01ee2d241dc89c529a612840978117936e483c21f867f092903de04483a12992030c08b86e3045e03da08bc089074253248e8839f0576045cb0d420581124ba429a862d29c60c0c17582e5040a53224cac2dd0112100c1d091c714fa18b47768123132a346c17282e1134d26560918089007e067c1d0837524de48c4119867f01ee499c05f94c9263a2d244ca82cf1229346e4aa8269122929f616e808927850b76201819f074216ac1ba8de504120ee47778a7d238e3cac514862d0a6a0b7477888a901aa590c7e742dd807e100c1d08a7d238e3bbc6f28061033e08241dc8f2b145218b429a85ab06ea2bf468d80d5045a087cb218def0c5e0d5c35082dd128b255c19689449e570dd4531810d299529f67778de504120ee40128403007e067c1d085ab00c20dd478b8a7d29de4c742a4839b26a63c6e95395b915f929f66f283a10b563c5c77782090772100c01f839f00c229f478d867f074213c253ed4e1033e06d453e8f2b15f929f6a70819f1e7a4a9c47f8aa1024629bc5688d1b031e127410f812b958e29f4b20812b15a93cf60cf849f2b363cae68d822f2c353c6e0978495087e3c640cf8375036a03542244f19a54e2bf425089849e2f0e84b104f13926e0b2c4a94ef1859e0b5416e4eef8742496a4f1c2cf13c5379601f8de49ddb471c310938d0c3e16648c44eeb84ce262a773d6231dce09ac13488e89dcf23fc1338aa08807018401f820d0806022a723c8f51c8e26da772ce8f08ce3a7a770d3530b5d391e1338a8e946709ac136899e8807100c519820d07421534a609267022f01840618353007e067c1ba8095031a00ac08b8b1f045e23326f7d1af2b0928ce20180c31b1e0834a578259045a1a2c340862706ce0c12201c20d08064ba230bc43f0909100e106803f00c2022c10684030c860c12201c34d00c20834a6483b9004a363c01f819f07420e7c1ba8def080619fc356836314660c0411d82c701de5412201c3410a020d9c11983331c8e100c1cd860b0c2e0c02723cee101ed100e1a68029004a00642d583750c4e28cc7238ee1269a49c43488403245d3b86202922e9c8f14042828503073655ac24a8691088e19326f7c20d25d2140c28083b9004a0e84030822f045a37bcaaa949906ce499c07b80c50cfe19f41cd95772ad9382e00c808a9bdf0ee400c8de580c2022a6eec68704a9298e014802500324c62513d0d108b643624a0ca2712820b845314d959d5e11947544bdd88ce3b723bdc08912251d9e22c84631eba043c71346a38f2652fa1dcc6a31b2a0f6c1dc8d950b362f743518523169201841ba877b1dd614fc2ab87910f321c643a283dd1b121d9c7788241000e0f1c1ec837d1ea63d9422c966f01363d7c28a94908ef70ee46ca86a30a462d2401c877b06fa0f1c1ec845508b2119c6ee853f27362e626eecfab1f723edcae48fbe9b2b2f741dc86a30a462d241d08d951eb200e49da85231b7a0df42318ec702ce460a6cac52316920e841cf85971b2a3b9c29f85570f221c0438c800b1dde1d9ca524d958b2e148c01c81ad079e0f9437886eb0e8a1e4c1be855708aa1164233853f1f5a3ed47d495c91f5d2f765ee86a307b636526cec5490c160e6a6cac3b9074236546ce86210c363e446c78fb49b3b36541dc8bdd0b2e0dd4030819f007e00ac351852307422d2429f85570f22) (ReplayFast.packedGroup 6 0x379a3c4d1072232442c1e691268bff0bbc0c8863c8be747c45e14517866a3d72289c2e505e2048a1bbc75f0e5a104c1d7961f0f110dce1bb83732a96143e33f84ec8a0f15f4659437786e6145c28385130a1e0ddc3fe92eb274e379443184a110a90de68cf8ea908ae3a9a1bbc37306ee4bac6f283790ff6126c4044379893a3e4a1bbc373274d0dd6165860486e721641b985f310ae21921b9c4dd0be621941ba81671a364bacb108b6f08361fec1b983792a9e21341bb886d0aee21a21bbc37706f210b41d78eba8be70dd428b850706e60de46c0816709ba4bac94685f30f9a212470344c3944e119c22c90f8881f2dd421a437589ba20e41ba8d8110c10dd61ba885510b64a34975884886eb0dd440492eb10b237c21bac5170a0e144c287837506ee0de425087fd2a96124c3fa88590bfe19fc342868b0302061c1a4880509e2483c261840f0d3610443ea88010ff238dc1d780bb0afa29543ae867b0c6a4bac405484f847a08e4199822a909b214c2bb884c907320e426e8b6e907320e442784dd25d612245d2880a90730dcc1bb849b093e1fec26d84d11016200442c8805245e15dc20d8839075e1fe242cc37306ea2162427c37306ea202424e885b09b61344435884f10b310941d2484f90ea0dcc1bb8871245e15dc20d8839075e213a42bc8571012127470348578936127c7a9484986ea552c345837706f2124c0c3840f03021a142618d810a2e141c42b884910b221742f983af083e15dc30d917a9be3145c283837306f2115425085f310ea37c44384f5389ba1fea703c4dd10b5219626e8861a5d6145c28388550bf621941b98379251a21846f8c5772be12e96b108d1b06e60de4946841b174a37c442b88690aee3d4caf84df186e60de41d78849109a10b42bb8e0707a245125d2c37306ee0de441c85772c1a37c41f4912e90730dd41bb837910712dbe1ba837706f2127424f885b1a3658849758857251a106c42e8859109215dc1d78839a2e2122c8ab483385462dba3fac37506f2552c33f8d81174a1fd441c84a1244620ca32ec6350d3219727ccc60d1f9d3e4e24f885a9f2318341604f5f8c5a048a7aec14b06393d6e14e8b909eb3138c27084389eab1ab41b34f538a2e141c7a2c5f51e7b4ea42fd44f5806a13d2795c6ad06c93c5e905837c9e2b1a1433e862a9e27150cad441df92ea077a788d3a50d5a0c02361d3470d853c3e0c7807528d53bbe34d80bb082e15f4135855125393bae15c81d69c6f13943fc4e0b8d160952677ccef03f654b26f2c5170a0e0dcc1bc85f508fd346e26a8d1a81cf1b640734dbd830205c26c0c60b2a95346e0a69354992717142254c69884a5222618cd8129a92ffe17882ed12ad2d768798f5b053a448a5a4cb4905461b0a5a4ce2d0532385a579c6af09d92b8e0a9959094fb324c1f48b308cbf0cac32f4a6987d20f44634497596ba53945ff47ff8ffe261a480c2e1059e263a3ffc98b04c625d21cbc375072e2bcc21446fd812a54ea102c53115c504ae09582048607346c135826911010b6e2de85fa840b28fc77588ca825704ac460826b130d04ae134826d1125045e48082671545042e13488e081ef36f4489408580c20dd407b8a7d02560c0c0428205004a042c18180890256045c1d082db0a9a4934a6086fd02a22c7c37091f68dfb04ac18180c306a6044a1dcc24d04710b6e095830301860224042811700c24d4c12c95870ef61bf4180410b82560c0c061808906a6045c03082db021e0434084810b077209642a28f10877302241a987ff163d0b6e09582db06070e841cf83030772166ca658acd18610ee61d0811714d2018401e808b04160ee4086925b0212588427882ff0cfe563a566c16709d529a60308a6903b60c0c1cf8b49159a022a5a4cb4903b629f407b806106ea37949698b1f0b5e08e4b3784472491379609583a11bc929a6181812b022e0e842d58a690416228420a89ad23ee3796466967f27a529a6181812b073e29a41dc4d979b2e3d1c1e38f529b2f0f6c6cb4a69804a0e4c53483db07923a8a534cead078e3b021c9d3532ad23caa181c12b047e045c53e839f01ee179c1d0839303b6082c1dc830314d2388c7628ea5007206b437587930aae14fc71b4a69804a0e841cf806106ea03b42f38a691e7e3d64a52816707ca3d52534ca690f221e6c38c86f3035a000401c8f9b28fe44f2534ca691f3652fc89e4a6995c611646f294bf1f590c0e2f394c505ba532c571803908c611640d6932506050e4e0308e0b072604ac08b839f01ee0e841dc854d14d115ce281857294d353041a982390496063411e81630f890e4e03092e0825703dc1d08393298a0e7c16e8039022e04ac1dc8025169229f42f3806106ea2b8c0d6845908c61bc4a65874501da0c0c2cd8de487270e8492d811707263c5c17f4393822e04ac1dc83a10b561dec1c9808905e6298e17b8f1a8727045c09583b916920e842d5806107251dee08081190f390e4e0968019072604643ce86fd29a50e4e16381010c1a534a095c20b2991045e53e80f700c20dd40958117010e08441c993c723fe1e7408c920500560ce451d439381ee045c10883a103861dec0958a63025e00941d083930dc2111c55a8494872704ac531812f022e03dc10881c327d2021c53e806106ea0e4c19382370292092c0c64a6386ea)) (q (ReplayFast.packedGroup 6 0x1bc11a80b910c60c9c0c780eb0daa1b5c36f873506b220c4092813e832b067c0d080210036009c2778515146601cc0458211059221d40378863064e06540c78419106a2104092835926e61cca0cac419100501ce0cf81a10f8e217403882130fe101c643181a50052067c0ca81a10346006c0388e1502ca05a46bd8f0307d63c1a038c07300e20fbc3f290011f9a398c090816502d211546da906301b6023c82a8205206611cc82e8105033a16dc009904b07f241023f2c073053614bc7b98e4d0242059422a8d9f01b63fdc0d682050dd23fcc35b94250fc70e747fa47c7834a067c302451590c60cfc010801b0d62022c0138235033e068428a825d1566106c91f45158d6208d4407826515661452382c1a5033e405477a829b1fdd1ac617c94108a2b1f5c11a880f0afe218c193881328da0cf440644ef8a2e20821a1c5772595009e01384ef06861452302ccd526c633da2c8cf731dbe0a6c7c245158822105492d883c868713bc2c88027191a13bc11a8261004e104443185190052142400d83432b5652249828821070a145422881692565145620a884689df346c2c887eb0d5e1f6c3e387df0fc218143f787e30b221fac01384110a12145400d95ab09de20843f283850fd21764a9995b08c0b5a4c0134591902e009e68d85170c0a16440138235017209942bf8863064e2144422869f28da4edc1af83d70e09009e28a8605004e0f044318d1b046a1644132857f064e1ac4934881f107d209e11a82650afe218c193882f104e15dca3645918c0a218c2c883430fdd16462c88d1b14661f8411a857f0fb620ec39a87a10aee579a41dd3850fa51ac611a80b910c60c9c35848199cc6393414d8e148d631ac49db4631893e18c2302c8190d5e181240cc515004e218c1a1833d07820ce43f5884b107621cc519884110321cdc396881f103a219a7f3c443023a1202032c06900c91ce634b85d505c6196c39c941e9fcb445c1e991249fbf29040b7430b86164d72066c0cd00553f76248878b0c1e0a2a388c71129293f6e572838c86ef132c2be83769faf1a5c2bb93668c531a2c34086289fab0a740d54fb989a213b27dbc04b1f6b043c23981208e9f1d3c7894fb38b7a11c4951455d80664f9402a87510d6e1b3c3c8807909424f7a2adc59b01c201ec367879b02771574279855a81bf037c09d807a9f5f1514ad14403a3ea50221b9c37308053eb61b9935681ab0dcc06a40ed86e603b27d5c3732cf13ea61b9966e82ab0dcc0aa4fa386e658e27cfc373242505261b981488bdf0dcc2f74f9d86e6590a7c9c3732639297e1b98a5e9ea70dccab94ebb86e64c7a060c3730181391e1b993589c6f0dcc9484a4186e62902703c37326351f3e1b987ce86df0dcc1b74dfd86e649126f8c37323ad37961b991d89b030dcc8e6402b86e600aa28dc3730a3535e6265857d0aee1a5c31a83770f921962063c5af0dc24b340634d1b867a218a5d0c023174207b45c14185830a1a42621c697188525b60c9896c90331a6440c480b88ca202a32fc6990cbd2d261938b4899df008c2dd4c2d882230b25c3c039170d32ce03794809847146461147a7806a1e9a31ec1930c792d8610496548287050c5b04bed82862fb261bc143186d2bde0a18af698eb050c63a4c71828631c25cbc143172d2ca60a18b2898ef050c63b4c6182863182637c14318dd31e60a18c7899430dcc11f823525a105fe1a4817e988709949984c238c2237f25d2c1fb24292dd634c953c96df2334a734a33846a28cc1308265108128cead38234944f421c0558db88e17064c36986d70e161cd41a5867312db09841b0463b86520b2c31d48918d5e488a43ac1a503420bdc7c848718286308a382c7370ebe4cf213dc5b70e0a09ea434c1a5034221a2436c2f91e5521a617a8f9090cb1a041b3485d833e0684669482599de35e46504823a7520c12410c5190a123d1240fd0bd09aa19f4276481d8c6e132c1d79302903715dc283c1930a0d2066195835e902f104c20c87e2902b0baca3947f3883225b211ac2350fb34ec4340860589da55bc0cf81a315dd0a962628af2846b4a3428b8235102a0a9440d82e10fe508d641282a51036208440a82352ade059405987d90aee09b47304235854a206c0cf81a3102e08d430248178aee1f1c40c8637054a206c195869f0e621e3c32d85d50bb2208c9d4881c846b064c3ec80b304691f1e0d281a306723d72358c0a92add145e1a18862854b2194436881f102e21a442e8517103218dc19e86b110421a5c2bb865b0f8e1c74152881490db207c40b87f3059e205240fc7f3034a0684080881f10da0bd424f882290db06940d0886b858219fc91848698a2e206440a832d10cb0d044124863833e068c11b4861831e01d409f485d902a0d0441285d522aa208a28bc1a50346145a42dce8508b239f242cc4dd02dd215e2c6956890ab14fc29281e30ab1214e9788e5c9027203c2bb8812909b060c05a816e86b71a64a0e835a90933bdc8134839a50e347c2db8d509017119c22d9142901311942318457228d2016390934e8f731ee444843039b5240a41f490488217391c519810b113503de18180f69003106420988828ffb0dcc2f485f126b11fee2bf8c432bcd1cee39d932306951fe630682c486cb1ab419983648feb41848f590448fab515495b913707ae) (q (ReplayFast.packedGroup 6 0xfa469551c187ae438a673cce72c0946f60c8832f127146a619589398d3224e2142c227050a0c828cfd3c7042546466f28494a30f08bc93a9646a2ff0bbca9c46138c261a428bdd595050d45d62de811a86270c4c14440a381460efa8b8d1ab03a945ae1899476a2af44846eb83e922093c7e78f91571e6e07dc69d515783f2080c66c4f1fa18a3c7c0fd8d209ba70f6c1f18dd2a28f008c95451458a42210a0aac1550979029e0c080a71be1450e191814f0b860c7a08ac3511be200ac0c68115058d1f6e3ed93948a27144c8a182df05ce25528a1c12305e20bb449751379df240cc14d8ff2a26b142c1cd512f879237d2421c1ef1085441e1cc802aa1f30f04917401388b6004a84cd61d2bd5375687c8dd4862f0d3c18b9098a1f30f5c8de50f3920e242c1718914a15b408c67d81ef1eed42ae0368148826f182c09b50a9901e0f741e38da897932f2403d509d8a46147c81849e3827a32e241dc589058d126641d849905d2278a24cd09d12511126a4784490931429607791f91b0114b629685312bde3db2851d5570929426e342909aa1433e74313509d85a2246a84dc56f0b1142660c681110b85424629a862ca11f18240ec508d8a9e146a44ac895059e21da845d2d703b1420e2e092a2a103062c07a507d8b7649ca83dc2f3042d41de3ef87bc988f311c145505d884e13aa0ebc35304aa095c03181d69feb092c1634feb810a0e920ebd2a903ad3fa68fc8a40848f487c1234fdd823600aa309d3410c26146a7e6c8c110f60b5445e4eeb86a63ebc9274ecb81b201ea760c13d199d367e9448c9e9a37373c6e283d31b9533deac18ec0991b359c6ba83cf1ad51846547896105aa29aa2c5c4691d0d162630a86110a3508d611f82350b1616247d594b48ad315a43484c4f8c4618943484bd79b9a186c6e84ba18236328242ed1f902b62172519ca330c42187c8954b3faa36371a519d0c90c364312081c61d0a42040a4bec20d07551aa6288828a8c5318a435448758a963baa439c6a9145121be9e383a690d306e4011818d1be25942433c18302e1217e0b0818c90bb04dc0c64811a93a186c408873e850b0a1428d485183ea07cc69d40278c36119c013949c909716ec28d48478c363cea422c2b1278d210e029853f17ad2106086802a907f194432b902685b714cc23882da907b20f46c4851f1b0d20f6292852b1c1920ee0919561123120de0aa84be906b044409b4179967e54540bc48318cae19548c5482fa7562faa414cde509250dc61b683712071209e130897c8b87170c145431b863608aa410c25d04ce27ea40fc2a31cc5205e74182931cdd204e0a9814f005520463c9813a901f369481583cb2051203691c95ed20920f1c818412d825a046a403c2f72571200e3618e1a89634d9c97a84b08fef069c3f081f303ea355a3f8c30f24091fbe1fc92d28b0f060c92391c10b0e10323f6c1190b922ea23f5c52123b91fa629995c48ce3080429f86708fcf1254097812088bf1f9c22f8ed108d23a9a22fc45d08be3aba3f3cecb1dad1f96050818c8fc33c2483381fb1a191f7e1e083bf0ad212fa3eec14903191f6e164939d292e57d23ebc25b04ba238a008c52100211b9e2a186e68fa71bac3e8c79316011f1e19e83048e4707840d6470588b2081236bc2410b2e1c4236ac04908f64ca2358c87d05962202315c48b0bc64efc9ee427b861209ea2f1c48b2431145eb2c879a8a2b313c5d044efaafa38aa210c0172495107601d898c867f53243c542798b6a149c32985610bc61ebc38087170e45091e7ee812f0925009e3a1873f0f1a1e4c3e840218042009c28b882e804f00843ed8027004209e4123833f083220a219fc64f067e20a213cc027082209e421080211052193c010833f90c60cf4413427980421f6a0ddc3eb20610086013841d004103ae34b857704f101ce305862a80e31c643c98c8905524f9a010c021033e068400d807100e61b5c3eb407380e203ac03987ed037606940d082ff02021f9c24f87d28377218c17987dd067e0ccc3f7817b0fbd03ae03880730fda13bc3e982e90e0a0da4519407380e21fac2778235034a06843e980731f221f7416787051466097c35887d680e701c43f584ef046a00a4010819f0342006c03987d70116097c3e380eb03761f74921886910460482039c2c905f201c43f58a3310c60c9c3f0941f0e661b7c3e9819110ea1f74092819f0342084c037813e80e301cc28a86d5106e01c4aed8021033e068400d88110daf022c669407180e61b54403886f0dae08d405c84ef004e210c170869f0e0a0c140ed80710fe11b5636b807309de06940d08d1b0fd21b5408082fe8dab1f9427786d7004e1b5424f885e8dab106420d86d48fcb13bc36b8d1b0fd20b243f282350172067c0d088030fee1a6c109806f0fe3106497647e98e0a0b8c17487f68fcb346c36b807309de0c143f282e90e091f96010819f0342006c0458cd30fe11b5e28a82351466099412e88352bb6203a28acd1b0a291b560d2819f0b233fdc82a829b1dfd1456154807309de28cc8e582ff0e0906566bd8d9f053636d2075c1a5033e06842c840738a2a28cc11a80b909de009c010819f0342006c039806f01160844164819501d6200c3fb819d8d3e4bb2075c195033e0684010801b004e13bc28a8a3300e6022c10882c910ea) (ReplayFast.packedGroup 6 0x5644c646ad85be00ec045805f00ba1084162926925e9169e0c98c42881b0b7c01d868b0b4e4ada16fc2df081917b68fc812085bf0b7c35693a505bd1036206842705be17b401e802108424b24045805d00b60da49d2833d27060c0433f924b247e08f216fd2e1251a0b7c2f6803d286e557c95b45ed881a0e8c20684270bd933de35586a50bed242648482cb1215097e12f87fe9203159c7d54895847216bc3de45ed85be02149469297112a240467b83690c0649fc31687b901ee04ac08583530d5617b4b2985bb25460b9442d4cf79202225416f928d06d203dc77384a1021524069d4889506d224049e18895081a108416f928d0f7225ac11c822308360f04a804901912a0da42428455112a4a5c16f928d025625ac7738cf7252208f411c87f1120133de16f928d0256115444a92970842008404295410f160a2c480803f256e1a2c9c9490197a651e497e8a5a85cb0b944804895881a108498c9155112a32366468cf707ae0fa475153258a4a4cea991c5971d594c669b48304a5fb07d41025291a5d2141494842df85be1084970c42708194b7e2b483bca5b314441de52858b7e48c41445255a9221444a7a43fb87f6191a28ad3d10a2943ce4b58be0a12343cc72750439ca62b0e6af83e91cc1213e92a85a085bf4da416f41bb909e36940dd902c909f213c1f283e71b65213e83083e91b5d0b7e16f884f212210341d1841b047216bc181493d87d2357a427c2df081a213c44ac2fb06a2106c32392fc909f10341d183028d8313549d34303a5c20c0a16fc40d07460c144b59276859b0b9416f82cd127917b6355878b05f61b0224bc4631cb9108e22c8e5a881b125c9a181b70bda125c9a181b7081a4cc421183c0881b125c9a181b7251a10342108041047215b4045805f112a0e4c427440d881a414c9a1839f20a240dc6d58041092e0fac827963520aa0044826846b228e0e12486cf3f1586360a44ac421264a0f0212fd04304d2097c4e7440da51a125c9919343036e0104206889508464c6244ac4210116017c1c983690f711036991840d268e4a12206d34300820e7c0db93230116017c0ef836925b24d0c0db9323073e0104045805f03be016c02e928d12d64b7c30187f9081a2434372841711294d1e1b4864312d54d0e7f59238a68316fc2fd53318ada08e2848d09125d1213e11c856d109d345668a8486a64758849915325810a4dfc3dc5323a4b60c1298fd31b0bf54c761998beaa63755642dd45698aca15a298cc5af04714c3e223842885070a0c1635303808258d2968ce53006e357a900d2010832104c46152019196105452350f39c2a0a847315043947e096c4ea485590aa4026292939a94df37dca60920092d7144c879917f2ac6269a24bc96b092d203e08695de892f4a34804880f010a410c020808b00ba017c92d92b70d16125c987812b01ee3b9c18282e912ea29ba821cfeb101d402601f81b725a1203e946880f0082496c981904324b60c1480495b3155a106472c530fa4b6410e35584e92c6a58a4a5a90430c59159e2b58567189d4c369189422a60b1fc42425303a70e50da97ed4b50d5618b4b149043aca60bea6f9c2df05ca25326d4c3e3079237ca1e5d0431b520f2c6d94da987c60f246d450439b56410c1eb905287970f2c82452fb963a0fa460f499180722642257c677095d4bd634592b6a5e30e4c0ab52e1a5c24d0c6d952e1879e4b82976c41b077d191eab483c1077e191c627419d81720672970c3d71b494b7e02e805f0ff2077ca6c4ac18936259a556d4a915822ab296cd0131b42402c8089007293e3bd296ad0132016165480852d1acee022a957c0371ab5264601a8d6682af4f4c0ab8bea921b24344c882d513393dd69578f74a56f108494b8fa30f714ace112802aa55f119c232902ca5575854808861b20294aa671b8258a53b16247c9529780324aba948c487090a13442295289a99215345b752879d360a5c73a52718a4649c293ac52503ea4fb2938d42f06f949a69d68f9284f30a6413c455b8402156a3fec7d90ff91fee20987fa8d37064434d4fd789963f5a7f3c4d71fcd1c2e130870a9f5b4ec47d640d58a060352723c7d91c8d1f3e3ec87cea47f012491f43138b8e0c4a933c41725b1451e25b846b0a060f0c012850508a142a604380810112008401547258372451a1cbc3970e491fee13187fa8d3715fc9874091833602422d1c69b0b451cee130873a8deb07bc37a4a5f834a297a20ec16108394026804900a901f42a4407904307a236aa913c513244d15261518e8c850b0a141ed8548850b439c1e390f0829f053c14251f588c6499a876d0ed23e9499e2338ed69a2f345c4cf889b04c225ea8bac5bf22e9492e8ef8114a48b0f9482742c38586554c6f85243847248c4115523fa85614148f95239a47236cc96a8daaa47348e481583e920a548e61f183dd2061482e905900aa1db43b41ec83df21ad48c611c830f0479489e4dc899f05de243a176c2ed05d62572804d009079636827c9d5531f2548561748a90a4270b8c1708962a1db43c486783e521d9482e80983db20090c8e1e790e2850b218c1428322a3eb43ec86983db21d92fd65fa83e9163147762df9646a3b300940a99446a3af14f4687498fa18a400c1008d20930f269c4c78997135205ec4c346f980a614fc37c51cd9a46)))) (q (q (ReplayFast.packedGroup 6 0x12522eec5dd03550226044808aa7d7082c0454ee18d4a13b2229c47f1dc2114a898d1312b3d4c4e3e7931327b94fa656a841715754f9e47688f5082a2aaa568c4a115a14f8624d888690cb219412a538b888a2e82770d599090d39be7708bea99c73a5414b8e6e8fef1fdc7b5938b19c545ee62a964d04a245ea222c7cf088a4f766508252a77f093475d53b99efa41440f78d0299e707a41008cf2a33f0bcc8cf53b7a54e566c24d8984a76b2b54552826d12054ece57e84a1254d4ec633887baa1431aac850494992920eaa9d6ce6927ba3a9a656c033196921264248cad1de60a6478453a589120e3a9cec21305ee4f1a5b1ca4d16c628e29cdc1b90046068c12581c5044249a29cac0af272302d401553838562315215bd1ab056e54ea5b7d28916dd4dce0248c1d0b954d9e024932896df1f3c2868b6e88d311a474753638386084a642cc8519114d660ec82f703a920ee2b9883b05fd2e861298183030e2e82705c18302d90a0e7058282a6af0eac20083a6a6ab084c18245cb84aa1f3c129868b0d0e328408685caa69f543c77f905103f6340a9a3c2352687328412b533b977a04846f8810d058d0a0e3e78253030e0a0c6504fbda6760a8c6ab81e11f794cee15181fb03c633ca423c8471e6d252620d9432928b2514194832f12914cc68e2921f090103362e4847e819303240664083ab26020a24ac613092947f61518eae977b005c5de490d921a2b220d4c61b035138fe71f8fa0a31f4d6c8e785c7270145366f882c6992718fc6494cad852e0a8c68f81fb2169202e00f8cac901320244054a7ba3fa47522c0c58115260ca453d45c5a82656dc2e2480b9016453422c918e8b8b0c7c18e85c529ed167e2a8859ea63356dca099204a5eb15f43f952f1ab6e522c90252e1890a487c4015177806e360a309c6850d161a34309517187a20fa48bb4931824624c41778a3694db273c50082e9123d0bb61768a8905e245c216bc1610df90b4616882d705c60b2c53642d185ae29841688a90a2070f6c1e49102a5bb187c3108e0e85af048c51c82d71449399e74f82951ccd1f960198cbe813b02743f2496392c6253417189328d631ac47e652c9a9fe440432a90faa587409c81286512041444e8829113079e448295bcd5f01b63962948c0a525e14a0615190d8a4a7090437a4403880650922c5ce7d0b163a328e6d1cd1951029e0c380a6a47f3e7c0b749b3936648fc1f383e921f548fe6e783e51b9543369c094132c61399614c8e64864748fc86683e50645492e08e815900ca00aa91fd0d721f60f34873521188864752905c0b5015e3e4a8facd1524a5433686983d3219926ce86b90d307d63702482c90510ed209e41389a0921f26cc487849f1371477e2e0844aa2e30bb44a550e987fa0342482c90b04c22412169c9a704c22602166c2cd05a52ebe5d781ac850b0a1486b9619219d4396872861b21d1438621283aa9b3b0f5c87046e588363672169c2d30dc9278e4f18e4ea0930f34824514b862a15ac32650f38e4a45c285fc57d0d7924264848e7c9ddf165409d4d258a7e4a82575c5890581288e291852921fd24b60198cbc9213119c74645e580ea063c77742458e86186c12245df8bca13dc2ef454ba1de34940fd8f2285cb0a8c85f42d984ee41ba169c2e512110b3616682d9125e0b4c49642d985d60b6451144938f3a474424884930a96536a0e8caeb03a253240e9813325853786ac9828c85170a2c90f89949b2b0f748854b498c4a16ec5a44d7187d235c261fd1f51b2930b6245874e96eb13345ba47c58f8a30b461f48f391e6221424f88f6987f30fc8a583e31bc123b620988eca137116c712498d9db6116c766415d807a05744c650878536421a568c49d15a12a36546909b0936127c4a6509b92aa12745484a8d952e253c2508a8c922312844884ef1a2820a6c83f4b498c9a313a188c2b306220632486c32b14f1200e5a48802883b5344486416382c60632206d24b2021077e0b288628117077c321808a85bf1654730408b811645540ef408b83be022c9f0841d05bd022e16f808b247e0d4417d408b85be00ec77883a30116077c02e805b252e103484d90f31b1e08bcb14938105f61834163928125d143ce16f81df1de20e8c0548b0d083b10749d3509b815208cc58689749de358840ef497582be0632206c2df0076017c206808a8d5b4244955812283bf077c206c0b305bd077e0ef83a324b60b7c01d808b00b6017c210802103be0e8c1cf909b081a4e4c2d587b904a608bc18286ad12ea3bc284dc1df07460c1487982df083a13aa7d1c68b2135077e7d1830106d2077a31dc50125b9077e0ef82df01e63fac4b582df03be03cc7d183012415077e7d1830106d2477c16f803b03be4adc340868f083a13b20efcfa3060225ac8ef842505be00ec045805f00b64a5c2d5812b0f72094c10f822f04620a1c0ef91c71326269431d899aa3bf25ac7d1830105be2f849484fa385be477c042961723be0b7c01d802108424a5c0458df124223e8c8ef833d24230c1435651dfa3be0b7c0799211060a25ac90551dfa5920b7c01d808b004210846f8929725c23e8e02d803b274a4e0c33f868123be3e8c14685110a0a08ac9748236a5c30cf4964c351060a25ac16f9291a47e393a934d5930055492e2ca90129ecf195c7b3523f8076) (ReplayFast.packedGroup 6 0x55362cb8b01212d552e05590b6aa8f166c8534a59a962347c85b90b50a3e550484481b728b6076c8008f8b0b2e14fc02986f5281609043cc8fd10d9a08bc52c8dbeaa8342dc73c80ab07ca36fc0b390b0aa7f42dca9ec0ab1b7d535625b93d2a96308340455265841a48f27f1c5610abe3f8a679ccf32961207e728881f1c293f862b0855f1fc1485610383049ccb39947465213a9de53249324b5d874e0fe41d54a6d96ba29b417182e11251470e306920b23861fe24b1c96329aa484c90a54d582460bbc51c5393947642a2883d393087e441a8fed1fd1d1d2ebe2958bae9d7b592c75e8ea907a63a8a2c9cce50b25531e73683cf1cd14d8617f8f53060942ae108808a9ed7218c8554a5b94b6188430f8f6a8d5b18b4356480b8a0a14044058ba8a55f535470e5233a43e4eac9b04a858bca2a128e4d551020104deb2981368da71b4c3ab9266966b0ebc933496d883648cc27843438afa104c1a140e9a5961cdc36c875f298e03a207cd55d12d900a604580f88037006c014812088df11bc9e4421d8ac20872592c991255d29a65348b351649177629785dc837f150c0df50f5a392434c22c90f4aa7741b444c55398d220ad4b2653ef80624fbaa99c05b01a13dce0c18f72aa63397c0fd8cb89aab059c2764875a35621d2678ccf11aa901de03b929f178541de9e49076aa2f0cf411e54b99f460b1aa5bc0c5296d48f621380fb816603ea623c5010a0a311a2a2c5452479528e2358384a897165c13853cd8caa20fc8345397a0c2194c831501fa03e409480c90230022409a0dfc24100b206fa68ec53f0381329e65380ab1a394b6ea5c8558a50f29342bb8a509bdf37bcb13484b869a363c9e646a18d4218b235dc5330c4a159c425456babee3cfa18dc207045e094a0c2ce5f0d7632e2050c0a1030a15ac18d4575856215d45d4501b9daa165c7694f49a042405c1e6901a89df13bc76e452d8a5a3d220d0c1a100d600aa6aad0651aaa079c7dd4817902e388a921d397202643fc0fa8f28a32b4a1c71440f5818203d28b8c4bb0145453e8b883d7226544d600e91348cd719fc34292db08f619aa6eacdd5294542ce8598de31c1a0f9470450b3a166453c1f39194a1670fac1f491489ed31484a25406d856201b2688cd111ed2149c7b54d118a4a148428f8f6c99b7344466d50afa3360a6c859427b8ac209ea849d5171aad351e7a591630536424a688cd110536351a846cf63232e0a6c8574c59a462316492146878d0e4232671cce31c4554b645085771149549e8198fc51fe609e48184f73830e046c0644f6f9ee63e0c7c282791edd546e1138236aa2b535c180550f804237c415b82c69ba707bc83343d987b240c26cacdd31b2a376aa82ced907d235caa7fce3b07d2357275ec3e5079e3af28c8d3c9101110fe012843f2321091e3c58246a9ef0a5c726541783864d4a2c9c8190b25170ea0b85c28b27164c72954e58fbe12f2910d22127a53bae77582589b1732940f78d8a8b27164c70a54cda99a084a845c53d27f52446a72908a921f244448754f584ba28026a7cd4f1c06036482a54e780860482a72d53f0709538e39281d8a9bf3e747e754db859e299a0a7c025029e08aaa6cc1c70421535622c8e2481cb063c07254d1810e083a677c3a3042d1a5631281b9041633bc1d4824d2739196634a8658a99b15341d34fdd82923f7271bc5231c6d53063eb88b2a97b4aaca408122a95f297c73754ad823a0dba9d8c0d91ad946e60fa82011969337665f8e9b03f6386a2a5c54b237235340fc8cdca373080c0fb8f5684ff09fc8dc5281853a4a0237cc1e70df138de01993b0801707a400541ed83da38da866c5af219936a61ef8da8a5531f64954516b8cfa45aa908c4d724214c3e23d8666825f04bc98740d58fb20352420c1a51081004e2d98012889314142244fdb86da3f6a8c3c233230d1be62cb86f890d306844344739865e1ce213dc29704f546f617091bca2d71a1c8b55433a8660852a54ccaf03f637fa46ac11f023a00aa24cc49929c2099446a448f891e0632a53c20b0755331e09e8cc69de70a647795499908a084a855d1b1238642ac0b94e378c3a1faa650cca11c6e095aa3bc26511ad0dbe0dc802306dd2d76a3b81228a931524a4c8e1b053e38b22a4ce7b0a923862309c67f0c250b961728b5d053e0a84798549fa93e571aa52c5d31dcd0b965ae82e51e45527e30f8621231112568c88de509295206a408e4ea9330a741508e9ea92f048c733ce671cf5523e28782c0a9170e9c1d5841b07355226801901505323fbaa40ce63053e3942a3fd5bd254d51de53682ef123126fea568a3e922324444df849d1229244624d8910a8eb19dc9854ab98832105455c509ba13638b2a39c8cf14ba09b4521546d90ce095a478c2f704260934ab346bb83de38ba0a9c1530832105455b415391fe104c4784115a6661aec0c18153056a01b408a51b9a37200aa4a3ce23006a35b208bc947022e271aa35c39d0f15478e8f18db0a893512482f53bf838a4efaa2ac1c51d75514e14d8ffca893341c7818bf1207530b6616904ca88f0e8cb354befa046186c8134be780462f9c2f18beea79b0d449e654378c361faaa1ac169274d50be9c38984a83f40bc1028f04a83b137423f4ef19de23cfaa0bc34f050d504604390a9281b08849ee44958cfe)) (q (ReplayFast.packedGroup 6 0x8523c4c2330c9a3e344a28a2f14720cac3c48a50928b193408081b502ce46847ba478982ce19ba230c233045e339c230822f02ce53ac12a4461820208bc95c88cd0c9a06d4119804304124ca4a7393c9015e059c0ac92eb234204243ef8f490f1228a42fb846120291e2646683a708524b4a326c101045e4a3403492b9119a06d411980430c9a059c0ac80af1b2a4baca398ce72792468409887df0f120d5ca6d894499cf059c02194ad25e64f72098c0af02b2059c5e78043279217b48d081308c9b4a34034864d00864f2c11788cd02ce056405791e10fbe0c8c080822f257228a467392bd0c060952673c101042a040411792b91452478402193cb119a0dbc4ca94328c9b0404117928d00d206d411980430b964ae44668021179e059c0ac80af295a0dbc7d191f9279228a412887df1e2a15bca6f44619f82404c7f79005201a118413c4101a5c64a3411782332d12141408091cf02ce3654337864d05f60b347d181172912506c51a464d9e2249ba080c23324d606dc3268fe912d604045e7804302ce056405794ad0bda4f2409841019fd225ac32681b701164b8c946822f046602a4673920b0d160954034810119f240548099011200a194c0134fe98c9a4b8c316464d8c9a06dc0458021179e010c057924b074d1936182860d2d121414281850125c608bc1198021179e010c99494e7279202bc0c4933b02ce05647ae810923a619bc46694e50c9a1aac5374fcb9ffa41947e5827920cd3e36a448291053e0c7a080ccfb2006408c81382030c3a27144d388a3235e1a7c98b926d130223344d7406980d204043dc822f046600845e78043265202bc8c7924b05ee091c78d410180d2043444c822f04664bac0b3918f06de470c04b947f0cde3e8c89840698f7208cc0b380691f1a081c0808a63a74e0bfa080c7b90202298a7c6c187015e056444c804325d644c480093cb23c23fa4098c32321da0ff43ef4069845e08cc7ae80af02b2059c44c8021179e010c8fc818d00560dbc520813100d20624a9d845520da4bac8988fa327963e34ad6832f065a422446b4f8da0d63e34860862b217542262bb826d04ca570c863506da74e4d82800cfa31fd341b4383947e8a2b076c28a4c098d1e1a0c2d44bd98d060d44346834d27e12f3e3418d5495bf008c1a7835106a60d344548899181209045ed8bcf17b2165c13b8a7304c22b7a604c351069a0d4c45480231fa209dc5738c0d1812147c2cb86f49fa30d3c1a9834d13e246cc4f34fa3a59243248618651218d3e2e0f791ef19113c768a682c7016252ea3ffd28d0ffd39e61f7923a889f091c2274dbf88ee5a326cec4c50cba27026cac14b231e0c72247c48f0d2106a614d81a897f706945fd80a524d1347e01a8c1183c621522a4c5490245263e84c90f11b3a371a3a9cd9522ad168e1d792670ea6168a0fec98f03fe07f469d42c59a8a07dc86e40a7814e3e8c162455b827a18842ad4af983e6485a297c52f00620a840fb81ae8c632f0c31893e48b0f0d548cf838d847e49d218fc31f1e3a2be47c58fd1214e42d40f1853f071a347c0189000871b42dc18f8f1d216200d46df8e7900724224000907900422be47c590b50a7e078c2928fd1214e30442ca85570f221adc38c8007047e0e7c84b9439071a427c1f7809b2a66161c7f450b195f23e2c85a853f063e3c740f18fd12002429a83cc089247940068009009a0122e62838c0e1242d3f468008af91f160c7c78e81dd216e14ac7e886e90f222e1c844839d2a9a42d27e8d071213e41e418f8f1d216e2be47c581dd0e021c64a049097178a3f4400590b4a0f342dca9e8af91f1609047e89071213e08c49485071a16e42d42cb8af91f1614fc18f8f1d0a5607741e7908925420c7c78e920d2d2d2be680090b520e242dc57c831f1e3a400485a81f50a4a42c484b8a591a3e41e485380dd180a36fc3cd8e790de64fac0d581651e1541e683c831f1e3a42d4858909714b25a5a858d07915f240041ce90a701c20e7c68f5079863e3c7480090b503ea14948448b890dd61e4c1e78b01213e425c97e83e907b60f946df90a721620fe40b39249096e1f3257cc31f1e3a400485a81f520f242245c486ed0e262be49628d1f12d2425ca64823f289642da962c31f1e3a400485a81f520f242245c486eb0f2614940429097160241c62cb90b695f341e484492c51a3e082c8388af9214e0f6c85b4af9863e3c7480090b503ea2e24375879307422be484b52c5863e3c7480090b503ea41e48448b890dd61e4c37886cd25fa01ec85b8597094204ea83cc31f1e3a400485a81f520f24b1468f920d12d22e9491e86f10dda1bac84b80510d9a1c4c3c9854d073a01ec853859b1cf209c409d849f047e23ec0ec8fb70f394b169629079216a400404483a30416429c838862d0b36188447f52c5a0f20c7c78e9001216a07d49628d1f01120e8caa388a0a58b0c7c78e9001216a07d490689690dda425c389839d2992429c11f859b04e141e683c8d1f074616aa83cc31f1e3a42d44b49097073a16aa52cc52503f61f4c90646298a4a07ec02a93ee863f0c7c119953e863f42d418f954121110c7e52c90712a9636fc80090b70b2e49bc83c8357045e5544b1292c50c520c7c31081232bae2a92aa8c53714b241c4937907920020d5c85b8e7925ce42c433786571545) (q (ReplayFast.packedGroup 6 0x28d489983e5164928d65b991691d7e301c7a88a3508e645bc23c917308fa45e45d2803102ca445c90193c52d1d301e5b991691d7e2fbe2138068974b0e8c6a44a35808e4ad41c28f510a6628d48bc91730ca2119475f81650cde445c1518a5096e7104423083df164b45cc51ac1671d7d28ae24484a288c311841f1912e88c311846ff4875979e4292224c51108911a962918b008d1b1a3443a462f8d4a18ba4ecc2f701150cde19b9166939f0dec59246898d1245aa406c37b101920eea33883a91e323c410b42b786a20ada2b2c565243527368cf8216928b010c925401b80364cea42fd39d042d14661a791428893146422447d98fb23282334cc5d22f50dce1b986688c5f18fcada46098c1218ba41fc6ab0c5e3e64847415583464eac5f581548fa7128409146fb8be218b232bd27f0c0615ba309c6fb1d5e3b7430983e91aed184e76d8e631dba1bec7578b730cae33443098e2d25fa0f6c61f8ec9079e217c76146579dba398c76d85970fa61bec7578529251a2dcc037883f0402195c1ed83cf07ca38b47648ec31dae217c1be8e370e7e38f43c98207160226dc75c8b5d1a2a031ca64485f88aa20b43e6483f9cc63b7437d8eaf16e60f6c0f98ec907d208146bb83cf08aa1f3461f8ec3105b2efc25b85110ae2044c22847d38df63abc01c80331c5a184c668478987de0e2a37dc6c91aee3b6c2c38cd10c2638b41cf83a31d723b2476e83c91d861bec1ef8aef1dad1da69c3967f105a0e123a7d67f24911bee29e85af1cc60fbc0fa8b9927761bde3c886b700111b263648ec907c63b72364c587074633422c3c5871cc5195e76d928d1d1a18b4310813d12dd161e76d82010dee35dc76e851f0b2e161c0708ec9073a3ae45808a590f221e5471686b70f3e08bc3948e4b1da21584b0385791dae195c1198e9e8b0f3b6c37b8d771dba165c28f820100de4a343a788a10ed23ae41ce8ec90ab63a3437d8e2d0062483436485870dda1bac3898793289604ec11f84a1285d1bee11782070df51da6100928d0b2e147c2ce89691602000c71687910f3608bc11987010e2a392c74f88cb04e60ca410e474f80de48f237dce4b0df238f237bcedb1dba2d9c75c83e3073a3b22351c05515f11a1e01c852503ea1f4ca1846858a460804b2492588cd707ec3b4464d827a07dc9f746139cc6022c0ed82091c7a3b7476d853f0a3e165c2ab87910e021c640058e4b045e35dc1f183e91d920e8c75745c983b6022a202c40510bd169e292803103de014c5d294310dd6106435144ff85260c7a230c3d722d1019e0dc802300c6019c42f445d8f1a3da221fc18302dd0dc696193cd272d0a361f2904883333fc48138295200501a6119926b00d104c621f86850d1615bc309411585e649ba034c101036a2f3c098820d00d20454a73818902b2468408491f926ae1bf208ac069020204c410381b5045e08cc9b9825502ce4ab4038d3a70bed01a6946822f046601c4673806880e30404098820d040e06d40ed828d022a342c8328f8308aa01c4973847d08e64184834905b0caa186c29085b30fd650542ed40718a7e427481887bb0e7a01c439f4115820204c410381db00422f3c02181151f0206641548167015e492c82f903d0e9e0dc41f2902e86e311cc2459058833306640984115851a04040988021022a06669d482fe822b083410381b503b608bc1198bcf00860aa417b8167015e4bcc46a924b1ea603240288115033214fc0e083710dee341c67f83e508ba118208acdf108aa3dfc27f8115229a3dbc335883a89ff144422083c307a63dea1b8cbcf046608bc057804324960aa428f8455033214fc64486fb0dee1d143dd8461022a16c42e4837108ba13fc2b08fc688c311541178233179e010c0b38159015e37c48a694b90cfe1a2c33587df20fa11cca93445d86da0e1c11780430a3e08cc05781150b6214442e484410b7e13fc1e18fe100223f8a08ac2b3056a50ac08a868727010a360808131041a081c1178233015240948118f7719f6147c146845d0552463a22ed0230a7e115464486fb1f161d143dd925f08fa2fba146c101026208341198cfb040e076c7f8828d05fe08cc8118f770a7e409422a80a90552322437d87190e8a1e443dd8c0724be407423e8473073a407a146c233204604041038f770a7e40941178fc30042186414690270b6a11545e7804302ce02bc9259021203251041b68c4d0f5d0a360b3847d0f1104c6098883f015e0a34230864d251a08bc1198021008602a4975845d285a273c4a289cd146222fc2d38a34928b2514a0d49cf9486273c51f88c1125e063c6214945865624ec17782d5024628ac6f8870688bb0a34117823313b104c61198101036a0a3441f80af02b2059c3268021179e25149758043279647840b393290262461c14885811ff63fcc22e8ff893b33d746119186907f0a348f081670c9a08cc8128789a0420f9480b428d88c21934946823301521e248019025204e0a347f8829502ce19bc810883f119e297452189d908321a7c98b428d820206d411782330042010cb508cf9021a0404021828c8f13010c3c493290f12308e086810100863c44146d35b051a02bc6114f11820206d411782330042010c67cc159015e463ca56933325391e2611782331eba08cc0808021179e1e240b38159015e2516a5692f31482) (ReplayFast.packedGroup 6 0x15620d8c1b11ca6140c2338e6104361ed43a2949d29260f3c65c92d107ca0f6c72b8e5d1cb22efc1d08e5b0022395210dc21b062208cc10d827b0362394c233851d1cc2186c2e68e510ca6177c2ed948109f616cc12443119cc206c4162c93d1ca509ee0d88e5308ce147410d8e610c3639349eb82991ca208cc49e42499cb6487c3f682a91c5e3e2ca588cb8843706c42e68538836314dc70a81b103b607ec0458cb883630e0c29986130c36398429b8e150362086c72c839d074639545f88cb88437186c284850307be16541f183c91cba04ec6af8e570f222efc04d922d0ec6396c01584ab08b603f421b41b186fe14cc3098e610a0600740d88e55073a0e5472c83c10792395a0d8c01f00a2186c282851d0a7a00445e18e5b0f224a8c35b93a481ff082404540198216529408b4013861206c400c821b01fe03f40868012843706c4766804b049103fe07f801900f20e0c10d82490d91086e07f808d00f20c241c1821b049311e4994421b88b614ac02a864d1d120924a4d81db03c2202c71c40ff861206c40468055003201e429592e7043603f43648ecd131a193474480ff0493122c2d986e90d6e1d8c2f1838b086238e41f784ab05621aa41de421ba5ce0064009c08d00aa01e401a819706121b24766898d0b66004c245808f086a39243b285af0e961e220d8c46b01ad0066295808d070e0c2429991e12c6a11dc00b804109720064666805507522dac3268e8926ee0fec62741578b7e1b7200cd635008247846669635008202341c383a9011a01e423b83092c6a006468c80170972478476680ab0b6e041402a852b0612122c3268e8916d6055c21c84ab055a0f0c6278cec82af1dac37980ffaa12397a046c07907c603fc8f0808c81ff01e41f183eb061203fc046815700de06c41ce918125ce14dc8a38f5722fa16cc22d821b0dde1e343e58169223d086e29383e329364b940ed854b13ae0a6c40580aa83630c241f583e301fe02340ab806f0a4e45849738537228e3d2c8af845b0362526c97281db03c20b146a3880b1f4d06c62d983eb22c21bbc3c687cb02d2443a0abc157073a0e7c6a64157a2b60e8c6a240ffa3120e748b1408d9d8a0e7475a407986f602348ed8b73011a361c95a80791b760ecc07f8e0508aa0dec8ed8e0907be37fc1ce8deb28de18ac3b18d930f5e055c70784830362510203cc08d06f6476c03c8deb073a37fc1ef8b731c1101e6046837b23b62dcc07f808d1b0e0dec8ed83091c120f7c6ff807902af47846b940799c0a122c1d18cb1256a11547078483021a06dc0ed8079027a373453d945b27a6364c6d895af1b3501e62d9848b00aa055c03c8005086a1d943a5876f0bc6129c6c981b18c3e30746e64157acd21b2a07fc08d1b0e4ad42398d7281bf451c2358385002e006492a408d9ae601b46ff83df1c120c248f08e0f009611e42c392e7228e38149948169011902f6295876b0de606c2046cdbb0a563764329808d1b36055c2d7937f073e32c459293c524c10236295827a80db2cc4184839d1ae6012c8f08e0f011a0a6c15082a31b7637346ec81a5021a091c34480bd08f211cc06f8511074603fc9159233106e06040c1806c81ff06942b883c3003a217415987dc81bf043434491cf299e50ac25f8571062102f68f08e0f053636ec048c10d00960482046c39d1bd611848f08e0f0a5602441d1808d00aa32c2048c52b08aa11e42398e091c0a19442d98b250f5e1edc3b186f3086a00140d8408d873a37ac230836d0822069c0cb8b2f075a0e8c5678cb10a061414018864d0362373437486f10e021adc38c86cd071648641c7872b07de13e42a08dbb0b5e0f046cd808d01221ad410d80ff049202f40f980df0d791186244848b1c0a11cc9528505159d0ece2da85b71c1e11c47024309946a0f3c1eb83311bc611841d983090a56069c6b991e125ce0e8c1ce8e0f0a0a32c46f5803100aa19346e687090dd21c643958dbb0b6a012c65880310e121bbc3c6816908de3764702845b0f951cae08691cf17520aa44128f131b25161e15185868e13480c2c3c1691bb10cc651a83cf06623aac0b383b2866328d41e483b30662059c762433187662edc19883a31aae2edc0b3858686630e741d981670e120c241d981671d6a28d402a80310a56157c72f81f315f206b437786ed02d61cac3cf8e9b2cae0a8c329826d06610ece51a83d306120f248c083cf22920f5c70480470a560ecc8f091970746354c0b28fe524c20a8c32986ef0f1a2c947da918c974b043c1b743b3946a0f4c7694309861228d41e98f631da60f4c1e49181079e45241d183d71c1248f40344309946a0f5c1e783091bc6059c7554309946a0f241848f570a6e4b9c762430986120ecc23c8709874633321d9d2b50746337a184ca35079e0f5c5d28167146a0f3c1eb8ba5176e161c7149607073a3b3475a848b061239d4384824707651c26a2d8e5f1c72079c1178bad2a310ece3168e89027a5082184c39d1d6a0154b038ecd09164ad422a8a3528de1d943a5838b0766581c766839d1d6a4ad422a946f0ed61c241178e49046608741848e9a980f26549584ba5a3b62dce9738d72946b28d46fa83eb22e6453c5b991691d7e11e402591e125ce4ad41d1816922f214747a88d49222e194c93082a30dde1e3459293c922dd2c9622d95f2946b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386c7288e9d1d360fa46b283e51d320f3c74983db1d2a011459d809b24de39ec0b0822f0b2e019c05880bf01a6072c6f8886907fa0b5a069ce511d3a3a6c1f28e9907d2359403383cf1d26165c9e381d91d22142c73c8684817f070c439894081635a24280850308c2075203dc39321c21ee203bce5103e6008c74e8705040a0fa41f283cf07b63a5c22a8d651d323a4c4168e9480a7394402980771d1e3a7403d8cbf2c1e01fe1ed8e9480f7014c11b80771d1e386c74e852901a60f6c0f98e952af23a445e283cf1d25014e03b8e8f1d3a014c3098e9b1ca2165c03d8cbf0402204203dce9b1d3a39442cb80530c2601dc7478529251a218c01f808b03b655c493282091cf649bc719861d128214fc15485550f221c0438c800b037a0f3c721823f1d2613d45f540539d36008c03b8e8f01a63a744318053197e1f942048d65016202b41178e511c86167437c83cf07b63a447198e931d2a06843f783f9249203c46f2934c80a7014c9468e9d1b1e39ec9378e510b2e52aa029d28d1d3a18647aa85a70366394474d859700a632fc6c7945d00fe39ec4a0860d1f263e4401280ad017e508c11d8bfb15c5014e7288e9d0b2e076c03b8e8f01a6014c719813b040e1e6473d86cd027a01ea2d3c5352d123594204ce9d00ee0fa4747407780ee3a6a062c39d1d2101de0698e9d018a3a4c1e483d707a63a546b28e9901e62edc7288cbf0c26165c100861b02761e6c1ce86f31d22483403b40c581a63a740628d6507c60fac74a8e99073a037c7488e970812386cb078969197d102674e804d2c6a004430940c59d3a147c06980c5073a03cc7288e91197e165c10089690a7a2c0470d8bc90f2208bc09e87010e32390c73d800b28b638ca062c0ad01623a7474a83df1d3203141e092490a0613441c240c59d3a3a541ef8409018a3a6405685a7296d156e2ad8e7a8b4f008c5db8863011636041059593146618b4a4b4409881238cc72880d31d3a169c37c8e1b045e390a204c089197d01de03b92b51c3501de29e845508d611dc74b86130b66148430d80770916001420445a9a9e21a922d1c53d008e2edca5186131d2e14842d98ae50e51161614e82911c2d145610f931289eb089c112929c86d72a4c2bb8a8e86a723e42bb88f486a338ac70a85971c510d360e293dc81df03bc91e41999f1a066217ec52b0a4a4192147cc07251506a601881e110a9062e2458408805312745694023851e008c0dc82fd00524a3c1d1821327a100a617e802303720d4410881a90d1e062c3418353069a00a42d687b886a30bf40d4802303721a0c1a9834d0422483c21287b885fb4fdc147804d2c6a0a3c0db80230372326c10a828f0d060e8c27841a983520dac64d8be083530a3c0d4847d168906a60d492b5051d06a65a282fd03522fda17ecb7d0a2a2f3c27a8b19006a2fcca1886e90d6e0dac5f0828f004606e41a8834d0a6616d417e937d17cd06a65be8bcf17e62c6401a8c6517be06a401144f580462fcc5e78b190c32347a1b5c2c917b10d3e30d8d1e851f0d3c1478bf50b9d0d3e1478bcf16890a3e3478683069e02a45e7828f0f862c341b585eb0b522b7c059834e86d70d3c0548bcf161a1f0c14785b9251a08cc2d18351069a304c614859712810d3e1a9834f06d62fac53485ce86d7008c0dc8351069a0dac27a858504260bea2c2c36b0b72008c0f485cf0b0a23645bd82410d121e4438c940907ba2e341d08b948d13008c27a85b903d214fc2e78351069a2b6c17f458589ea0d441a682ff004616e429f85cf170e1bac3c981e915b513d62c2836b0b72008c0f4868917a22c745c18085048213d22c2c36b0592161227ac4f500b230622c2c023037242ac344436ba51a0dac2dc8351069a1aa44a08a290b2e4ef49ff802306a20d4c1a68bdb0b0a09044ed89cb05c2246a354c6a901a60dac2dc802303d22f4458e86d7183d1aa61b58c09069a173c1a883532a764bea344c02303720d4c1a6821521c242043dc436b8b9e0dac58b83e917b50dae1b585eb841a212a1b5c68f0d0616e42d48023048214fc2e7852306d60d3c1a88353069a420444c8fd1115209dc2f58ad7160a2b9c64091e68bd71a3c34185b90b52173c01193af01b21f0c56f45b98b9e29f45e78b6a8b47168c5a1428f81522f3c14745a3804609045a7802306a20d4c1a6835713b60aac5a5405380a600cc291853f25b516160118b7f181910269fe93e281eb102407a85eb256903d620485b90b7e161429b942728b6067c2d192b50bd203d40568f1d26de0bfa07ad2b508fa14dca13804d033e5284a5d917501e9168e20485a30bd24ad22d1c6a90d1216142d1853728b6067ca42883a8d5316149b74689846649ac95a8069081216142f482330a6e516c0cf8dbd1075102629b8f450b0a3b82064c0c90811036e6d980db20a5177e2df8dbe8bb708b493545b588e2550a2d1c47d0bed161e33e92228abf5a2411d4101816604022a5cb5d0b5d1506029861b2cbe4a7c237451181b20384700449389264a22284d28d122512fe94688a0894f30d45e287d488df07bc3f54461919a48ea21cc3f9247510de13585a2886b081c8e843fb940626a412e88ea876745b48c583d71c0501de02a8076872b195476a438381ba23fa188c36d0dcd09ee2af8fda849314f45e193250f220004a61421ba88a) (ReplayFast.packedGroup 6 0x1bf683c88b11246063c37e83590e621e3c1a086ab25d657849468a13141a3f5c50746fd93a20cbc373d2eb14251b768d083a686834a34491834113f2283c508907911620bbc20c80e9093e28144b68a0a8cdb0cec32091a30cd90d06507892320f222c450886b306d253cc50285e512f60d9c17989d113ba0d041998a1302f627aa16ac5d50c2507460e880f08187030c045957485970b5449f82cb12650b5617082d514491b5e526943f158d1aee92c805528a10c3e18786ba8d9736dc6e48dc30c563632364c2b10625008e011882c891f008c24745ed804617b2202c02308090276011809c8d77008ca9c46b580461aea354c02312011a96011950e8d23008c4a2468f804646ea041c02301051a2601191de8d0b008c879468380462d22323c02321050576011815c8c8b008cac941638046058a2b3c0230acd17ae01189748ad3008c2b445cf80464b7a2e0c023263516ee01186468b73008c62745ad804646aa032c02300c9169e0118fae8b47008c7ef459d80461bf2226c0230899025601180948ab7008c2e04555804616ea089c0230225145e0118a408a2b008c904450b804637f227ac02323f112fe0118690831b008c0c644ada6ea10ecb054461804655642e04409852639d21b6c2931cd10bf615086128533385472a8e5f19720bf433540e9832609b42be80bb01d218f2148d0251b460fa480b40d18046062406885ec84ff0a643094279802e00940c24199802e0662120c339043e08dc0f4c207036a06cc28a41b189ba4b1c979939102e90666012940c830b51547d640bd80464c7a036d5251999004e009830920c9004e7828185205e0e8c684803120ca0e7481e8e5f23c21f84036905f01be059c82c801308b63ff414d80bd28dd01b60c2902f074647843f090651e0a03c41f584650ca201b41b7816525d652b4086884914a1061683283e907ca36c482f81671cbd045608a8e5e829f066409141158362184a080c4670c2503c60ed808b01e2045408083e919e104060c2814f030a0454080845519a632c40298ccc830b0454080845501e2334c93e820103ce014c71c411581e2334c0ed81150402079c0db8fa0822b03c466981db022a07a40db8cea822b334c0ed81b71a85040666981db022a053c65881011999053e0788cd303b607a46518101196d045601180f119a6076c93e820103ce01141198f971f7647cc9e0822f0a0614146798f7104f23e241ed8fb1066248ec120922c81e3008c66981db029e06dc93c80f1022a06146d88233045e0114b449065215a4f0428185051f960cc41ed923b245a4ee4120c3fd282637820c2c11520ca053c0ed8cd3036e0fa493c4115829e076c66981b724f207bc7c1811519a6076c080818481e3061466981db25c6119c078414f830a076c6698d09036e33f46858101022b0fa46c540f19a1a374c7c240c583464aca05fd02b018a03c4116910505ba02fa078d0cf1fb20b7405f91050466377c89f83ab28ba44f46898f9a817f4b8c0248535064e218c06290cf017e0d5c2df942b238a043436a81152276034c7ec87d928264f5489c85ab0046218c4ff8a9b04823e6c25682bd03960724896851b04fe15a2069ca5f039213d2062c97d25c502fe83f8327219e0d5c14885ab147e045443694e080ff0a5c903407780462d242fb40538046010c03480ef0bd9002e74d800b00fe3a52005ce9d00160f7c74c400b9d3a01fc74a800b07c63592005c07f1d2a002c0298cdd1d3a165403b407f9d3a01fc05f4077997e386c03b8e8f176e184c30d8517027502fe0298cbf0016386c03b8e8f073a2964748405380ee3a3c1d1805280ff165c728405380ee3a3c1cf8e951d3a01dc74780410016386c0298e9100fe30540ed81e3257638ca03fc53d06da3a7403b8e8f0f2201fc72183e3189a0f241ef8d651d263a645db80df2c12184a03fc7910d6e002c70d807f03ea394203fc53d0016386c74e8e5120120f2405f800880173a6c72880771d1e3a742cb800b1d2a01fc65f820101a635945b380c481a73a7428f80771d1e14dc026839d070a08bc7488e4306da2c040cd85610f221e542d186b70f3e3a6439485791d2e1944238861280ff01dc1d18e8e801701dc747853701a64ba4069820d1cf6394403f8e3303d210442d58e9d0b2e147c03b8e8f0a6e013443194bf0f221e6c38087190e2a002c1e48e431d2602942b6929d00a608bc6b280dd04e6234c16588ca81a7394403f8e331d3a165c28f8cbf01c2494c4218e43005e03c203fce511d3a165c029807f197e080407084bf040e156a03fc0771d1e08240db40779d3a01fc03b8cbf01a6017c74e8409041211846b283cf029e02c4749446187d23a72204ce1b1ca23a6c03b8cbf1d3a165c34383a11d21034e7198e9d1ca23a6c29f80d31d22102470d8b87079e1ba43758e930e021c643c9800b1732390c5e28e948813394474e8e9b0b2e38cc0f48529029e390c16bd4bf04571e440dec7010e32002a0a7ce9d07d203c61178d6481a73a742cb81e900b216a435282410f22390c35b87a9079e02fe1f785af1d2501ee431851b045619140a7407780ee386c74e85291ca23a6c1f485971aca0f941e7822f1d323a4c721807b24a638cc0338207016101ee74e8e5107d235941e78e93013601bc1bd805324de02fc10a807a817f008c431805300ee)) (q (ReplayFast.packedGroup 6 0x24c239815d032e07542548b1304f60e8c56c44a9a56a024a13dc15d032e2ccc0fd815d032e024c0ea8b330a862cdc293839d0c362c8c5e191f10fb1065e04981d50a86139402384a9096e11541d192b5070a0e7428e8abd15ba2db4215861b16e22d9459e8b5b0046065c01881fb2a1614f402a8b5f0ba209ea25bc093096e12a40ea8543280214161ce8b5a896f2db4254c4b7012607541d184a90a861414215c42b08b61b3a282c093073a0752254c1d501260e8c28a86b7073a12a4b428b028953024c0ea85150d6e145c2398047070a1414952946b073a01a42a187d918b6315c2718bc1171e186c25486f10eea128c232816718a5145e0ea80930746138c57d8c7f27ca0e7462845158126075403483a30dd2145457d8c7f241a2e6a28ac7910dd2075404983a3008e150c2398385073a147428292a528d6145428b84a9192a316c30d81fb1785145e03485430efe186c2378ba516f114565818af1280211940b38afe895349840b28c27239e4f6c5fe40938a8612a40499687105a024e25b84a901261c0c28b80690a2a18bc1f2854309c2059461586550546133c3e18b908c5f12a40498703096e145c03485150a8605944198c248a2f12a412280928a2b2e7c1f28ba6848b2da41f28b70812712a42a184e1188a30f432880930efa133a049c543188a12a461e865109c2133c2a18c4502ba2c8404984b70f061bcc122806902ca1dc2122c5430d6e075462284a9187a0f4c61986510126139427087d9185e0fe42438aa90c5e2aba049c4b7004212a40ae8543048a2c846228c3d15da194428b8b5709c2056426785150efa1d243b180932ce603b461c4517848a12a43b542458a86119c3bb84b7004212a42a18245191e2bfc5b48069173e0f3c631809b02ca05643378c250a2e194c151811d14a1091625b87770a860f945b88069174e00e4122477f96da01a45d1477789521c0a3b8d67d17151daeb438542848b091464a470382ba1ae659b83e5165912de21381d48127026c04c8092895312a425b967089cf2dc41e78b5e896f12dc254816709ce158e0198adc89cf150c233824516d912de25481670a86119c0ea83a116b650045b644a982ba2c84587815d09522cac0ae85430ac62cca254c15d096e12a459344b783aa12dcb3a82ad09ce156a254c15d04370f3c59b41d582860574594816718e2075463b854318ea194427084e30c36128c3b8877f099d05760ae8c7704360fac638421b82ba150c63b821b07d230da10dc21b18de037c1eb8c6084370fa461b83eb18e2086c23c814284370fa461b83eb18e2116cb39876b0de64ad45cb87a7028605a443841d588ca150a0aec15d03aa311401b85430fca32520eac543073a0e8c62d8c95160e2f0429e85210c361adc5f8879104362e9a0aec54309c605741ce83a30d721b3c0ea861b09461db435b8bc107ae0fac25441d589ca138c62b8b0300aa0e2c3a886f316da0f5c23983eb03a91b3e27284e30d9e1d3438187cb18ad1c0e271861b1782128cb418c508d9f138c35f87732ce6128c30d8c7e8d73115422d86b918a22bec63f92b50c362fc45cd46b988ca1ae457f80df07ae2bd235cc46508aa0f5c27284e303aa1ba435b96650953312c06f8c5283ab0754645920d256a2e7a0eac0df2c0e319c9068b9282bb05741f48c4082bb150c0ae80370fc905762a1852709c6075457683a1011230bc5e0861b0e9a1adc3b9879109462f0c23281db02b907562a184a903aa48345c544a989c61ba437886b70eea2f041eb8c2f1866186c251845b08ca2d5c61c8837187907560ea8843185d07562a1884909c6186c0ea8c17027a12a43bb86cf1d962f920eac61b1092138c0ea8bb90fd62d5c3cc80490eea128c22a845b279230e20eac8490a9a01ac10381d5047e1c0c5ea822d17ca308406c86b88e07525438187930276165c5f2484984022f92421cb6717c920de1fc8a4525b259d20aecb5702ba30f2416c4670a851f9623382448f970e2c02a8b0281272f540498c32848b138c12294928f871bcc3c140738d5601ca2a1cc9d18f2150c1ce8c490f860fa459c47c398f2150c1ce87c31891150e62f87e50d6e1e443e58bcb0a8632645fc87e18a3e03c458447cb8f962eac3f080ff16151f965e08c988fc31394271805507161adc3c88c990a7a502c5fc47cb8f962ce43f087e48f971f2c5fc47d989ca138cb3247cb98f21f8462483cf18da1f6429581f30f96317c1fc924907ca324425b8705190d20960f981ac8fc31f64018852b193207ec9fc8c791932139435b9259073a317a3eccb0b0fb22ce43f087e587d231223f0c7d9167231e464c839d18be2fe4a1d86e90d6e2f023eec53d09ca138c0f18059035a51841c847d998f21f0c1d18c488f9700e427284e303e601540d6946107151a1e2cb86868f870f9464881670c251ed602a90708f5f3c841f48f288f130a1c60d8288889751c422545818b0228e4517832b14a112f625e83fd29c91dbe0c9963680ef487403b472b88b23b3238acaef04711c2626695888dfb41e4085434186821b9c37e91551a2d1bf637390790dfa4a344c246e792461b9c38489f905c22742384c6e70dfa25ec6f989d08dfb4e841a046e78dce1bf44fc870925ee41e445880bb12460d049468a0f0d2e15dc2d087ab27421b64787897a8e13281437e94f313f1) (q (ReplayFast.packedGroup 6 0x4ce2d383a6807746c401d886681fb03f482983d920c103f607e902b07be40b207ec3db248903be7298e57079e3982060c8cd018d02b69698eea813f027c2d68212813f5434aea818d013e43a2049c8190562424201dc0ef00d1005e2348e9e801f37fc2cb8e00800b00140078017028614145ab4017801e005c057803a80a30e74275403b8076005c049816502ce218c348842a8077001425b8092801f003c01d80ad002e010c04984750b7a4a940288021021e062401540ad802e024c23a85bd254a001404d8095091a059c62983cd18950146087804303be056470380c10266063201dc143001e024c5b88245098a11b41e78456801f0014007814316b60e840078b6d001e2b742b18b6508b202b401d813d16a100ee04984e109c61eec39e87190ec610cc0cb80fd169a560415482b10951003e028803b002e024c27284e109c631fc22c816716aa056439e87490ec610cc2188197001e03f427e8c0b02ca0ed4a168a7b0c92319a056c4e308b202b42524051807631d401d8051174502b627084e30eda1dcc3b18743086213dc1be403b8076069405681d5172d02b600b8093033e01a497180ad10e90756002805107422e3a0d2c03b034a31bc22c92fd17d9069600283a118a2116497e8be88077005c04984e109c600ec57b8afb08b201445708b550e7a1d8c219819701fa0694574405197de005a01dc523002e00cc01d837d0e7a1d8c02881d5048f02cc03441d5802e024c27084e3172e2e6c219819701fa2e040d2d4e7285a0694ac040518a4600cc1be96590e8d00ee00b8459099d001604984e3000a075401d827b0d6e1cf40288afb18fe1eec2ae8b6503b607ec9718b9a80a300ec13d86b70e7a075400b805118ea2bdc3dd814308c6091a028c05107160f441c881d487a300ec0ea856304f61adc39e8b6d0a460f441be438b807607542b1827b0d6e1cf422a837d0a462db2028c0930922005a01dc005002e1394271803b095a31fc63a8b6d01e6043c01084e707160144057802a89cf005c2568c7501e61dfc5b681d50d6e1cf45aa816708c6322a256c005012612b463793cf028512b60ea8bc10d6e1cf4002801701e612b45b2806917362d54267c46302ce31ea256c1d517821adc39e874d0ee6024c27184ad08aa11d45aa84a3167a18846c78b50895b005c07981d517821adc3c8874d0ee614f425684cf09ce2d44310929503fe2d1a273c01709c601a45c281670c422e7c23184a2899f005c01d80931b1e4f2459e44ad83aa2f0435b873d16aa118c6398457079e59ec00b41d583aa024c0028c39002e2d5c248c0432795115e00b8b5f00462da21c8c0170046059c273438980621c8a0eac0930a66001400b91e1234211c45b24005800a005c049838908aa115c0ea91e102ce30f21c4c00507121d943a5839107121d943a58491074609ea248c3890eca1d2c5e08c7487232f046204389800a139427084e3032e10cc218800d01fa13ec2d883910ea21d3436287730126138c251838909222d5c0a18b4d16da0e8c3108add16a256045d482a9095332245a04491812611f461b8c03238a0694a164389802e539c0eac0170126517c5ab400589ca13842718459071210cc218800503a90e2627284e30eca1afc3a5874307120e2c2799462848f059c63841d5801a13dc78b838a802f005c12381d507d22dc21e8c46316d1005e00b824703aa0f441f48c6a885733dc2764017802e12a2200cfb90cfe10020abc50f0921005e00b809309be091c0ea83e903aa091c01b8c83181e32540cb84592526057200bc42b01264714a1681a509524ca400b841b22e20f042d7850302ae4cca254c24703aa0fa41f38c8e834b024c27284e109c611ec23a93ab0f3a133a069d42d0b7e47140d2853525c60124b23814b26ee0bdc069929a8857075412383e918ed100633e84ac848f10041238b5682df13540a6816e848f1004215839d01260e8c12384770951091e1ce83a3048e12a695a8add16b62db459e85250cd5091e1ce809309ca1384271845508e22b745b28b5b09525a2c5a680fd2846091c9d584cf88362ac2254c4e509c20414b4585048857050c200c09309520754200842b073a30f426781d4885707541ce8515085630ca28acbc509b305a411d44cf87d63112200c093080212de8f08c2e8953478461b4401880212a46228c4117821adc3c887510de614f428f84b7171600d43ee949b177207e49f58c16896f3104049945d0fc22f92254c401074d10ae1eb8c4488034784049427b97821f6458141d581262c3c0ea91e1164107560ea86b884374bac2fb41d583aa09ec5918b0f1652024c27284e108f6086c5898049024213d420084d51551086e587809302d211ec10d8b2b03aa139427084e30a6200e41be873d0e861d243b1877316a610c421984a3163613f40078619285a0ed42fb864127021364593421b81262c3c23a81d509c2138c9e5802d00922c4c298837d0e861dcc3c0821b09462cb430c84cf0c9e17da0eacb0f03aa024a13dcb0f012609ec0eac46308b22cb40ea8b2a84f709ec35b873d0e9a1afc587809309c2138c5aa8b1300924f2c5958431086613dc002837c84f72f04599421b961e024c0eac5bd2cea086c59341978b6e04147ac415d8a460df2049c15d032e2c3c0cb815d04f62cac04981d50a860e741d1842a84f7) (ReplayFast.packedGroup 6 0x31c5e3448d89be203221ec5bd096d07b680585cd2056148c72c84b3011201a46d5803706fa1cfc3c981ed01fe3df221ac15d0c36510a217cc850f750fd66638e8283ef07c40fb8cfa87e710bc2c1815c86e7419430d9068828f13740a34359abb224ba198c5f72a6a184a0cfc29f0c25055e1b48f1a8263026c142410b82b60632051c42512c22a3c05182c90c220bbc7cc8ac68147106c2128aab084e23d405d83ad0822064c098810b157e028c399873725d61c843af896115924cf41fa83f30d3219e41c388150f16546499b8a6a82630c9c97590cd1219042e1aa841b084a2aac21388f5017616bc1d6841102621ccc39b87210ebe0fd4339857b02164cf498a86e70152491c4b08815136e031c13c823902de135495a81b320ed042e085898504aa06e40e193a314d504c6212842711ea064c1aa841b155602ec2d783ad08220d141ac958d06ba2b240858985158e19cc063880707ea134c3368a4d14d61d6c4028a7881470d542138021084a106c1a283592b1a0d745648985158e1a4c063860b0bde37dc269856906e5014692396a3249205b2019c40112da122422a815700a204c40cf8619274e1aac2f4962108da11ec05183a1180e179c25180ef006610e20cfc15700a2067c198847508da3af2198c4dd0869094e1988ed880671db4129876300664eb221ac79d26de0bfc0ab8051033e1e749b78a290645067e967840112da067a051c12901464b342b8848e873300e465642538eda1dcc3b1874306fa4eb2098c131084e483c04484eb0cfe11b48514131a59e055c028928d12da04c4359936f06d249ac23682330f3a10d41cc9273087a17040c3825287334dbc23d86b30802182c2e78c8c82634ea4967840112da04c40cfc573077904c629a819f02ae0e642bc822f008a01a4098802b012a12342b2457982ae01442bc846d0f3a0bfc236879d2bb915e60ab87bd00a311dc02845638f0a028c1df92cd0dc606320abc56309ba055a2b1c78b080225b4238846d26de4e9c2b1456589ba4e1c0ab839d0901158e51482ff13664924191455d9452150e17f80228803134420045298c1a180c97f45178d3a1a6456a451187c601e2287c2b102591416526849b14a513fe151861289270a8427f440f881e128a223c80112b6105444543958016194c1ca43f98ca244721d9c1a72316380c01a91892a4650c42cb86ed0e260ecc61a83f91a9e512c11f8239047a0ce45f543f99c0600d48c494310dd61e4c8c5852b073e2c048ae4151808652b42f640fb830648fa079c9170aee244a011ce8b01e6386429580231cfa03ec74183a30a1e32f2079ce8b0aba03ec74180231cfa4ad4b038e8908ee0e74282861280473a2c29480f3197a24b401187470de60fe40a88e1887f32094727415182a203cc4968cbd1d12008c39f87930aba03ec74183e91ac614a472786712af60f3c7188e7f045e3a041fc8c970925054607983e91ac6085c0a8809b0a21054628883e91ac60114079955b03b624b465e8e8900461d043cf873f0f2603ec74185291c9e08542cb957b281604ec73f84f90c320fe43f781a10af249246f2864f1022111c0a880970c2503ce74483e91ac603ec74180f3074239fc28b92bd0a8515762ae8d631d0e0fac745450f81f6143a2aece870aba39f41f28e8a8abb3a1c2ae8e8107a63a2a2aec0fb1d063a241ce809b1cfe158c1df8e8b07de0e8c65e855d24b1158e07d8e83073a39fc74483a3197a0154745856307de1ea42aec6b70ab9158e04d80fb1d0605341d18cbd073a39fc744923b0fbe140c8d084710c26186c5f88e1904665a8a07dce4f0ac639f420880fa8ac70f6c745455d8f2255ec727455b83320e4a28bc3a11cfe0e8c73e8e8b0a2e3a2c74485439c321a1c7274517874639f41d08e7f07d2358c7188e891c9e03c42cb85a9045e390207dce8301f632f40208e8b07920f8c74087691ac503ee2d58e8b1d060384744859b07be0f8c7438d63176e184c316861b11fe022407d4511879e3a02011c52900460df2282ce7f00223a12011c50508aa144473e83e9079e0f941ed8d631d023a1c741802310b5144630992b50a66537470c91a1008214ac6b18cbd07c6143e741839d1cfe19ac744450588aa173428292b51c32116c74284651d0e037c74083c91d060e8c1ce8e89197a041c73f450588aa39f4aff858b07d20f3c1ed8d631d02008c74144fd8be61ca227bc5d90c25079e1518ef283bb079c65a81dd196d01b68dc806c89e70ba454444e7a306194c8c244e597fe245c17789a889c740c48f5902881a711f406944e1821a5012267ccc108b233220c5c53d031512de9759646895b0ee4ac54253845a094a02ec3030aca48e202dc05d00b512a6b4f85bd2a25129692387de892f0e9c29986dc8923011ca6e862c88a711fc2ad845288d31a743b74457892e394a21ccccd19824bf465a44338ad210e2218c0d5253910ae11e8239067205a45f587bc87b3356c71583d71c410f46a638e76879b00c466040db8a22036a1dad2b701c24ec202dc05b0bd50b4e169826729e9079e0f981e71c250e463dc821f046d0e2e10f8898857b3c349aa42b5856a0af4107427b9d523ab41f58d66848b17e430682f70d41077e04483aa82ff178c6b74005800a05fa0eac0050cf506963328663097d065e70a80391ca5050e72894f71c29)))) (q (q (ReplayFast.packedGroup 6 0x2f0c3cd86f320d207e47ea86410121078e04480210cda078c7df820b056d078e1cf83a322ca466c2bc918b03c6184c8348c050f221adc7db86628cdb466c8a986710a3a19b2338d153233619b422a8c732be119b697e90688cc7178c8c94649a71a191e31680c28c830b24208862d2ba216ac19e94aa8af314ac774407980f23832272c4cb0cb9131e17b8f98833f067c73344518af211421e3d113220644641e3910a854b4bac2628641054a131ca748649099a229463489c7274e26a4061890f09ca25b43234649a9d2131c1528641098a267c44d93a7244e31a44db80e90f5a26aa0b8c17124dd131e15286491376131c4e14649899a132c4da42a5898a4dbc32484cb0c824ea4152865513461004061890b093e268232ac6552752030c331866d0ce2227c20095208ce306442bb93a901861064074826d259619dc39c85eb131119b62bb887701ee241c332c19308321ce433b92ca8cc7270420094d28cab4ea44b546498c8222949d480c326d626a427286491122271a324c0e90bd626c20b8c14d268a02cc0b8464781d226c2320c4c520b9108617780e8856f4a5c210804100be00aa0cdd603040207d46704159905e4f4a059c159159a16a405980690336082c32095d50386025420d82b68c83059c9d3862f05fd066e317819a8c7f048caeb812315022a92307d5ad0c1d066e0b384ed0cfe4e9c05780b300d216a402182ff0036066c109462f82ce4dba2d4c62f02ce16a2317c167274d184611b81650471183e51f832b14610c5e346831683cf079c77b40e9882603a21a6c0150699067e0cf8e648893183c224457b939e15ea28bc69f0a2d183601888248b8f4baca3343cd80720f322dac5330b6910f623a843c868341e41a0431da702052c2e3831c85871a9416145f388221d3a2f7c0470ed104de09b84be862f29bc3424083862e020a202c4052475068e0d186b48bdb2084a6045c183e61ed22a4c1a30d51141e4b3826d129d098e70680792165030e9b4928d018617042a488a3134e4a349758915032227144e4857704c6141c2e889af137217ae20d93868b834bac2e04549934e4a3497589150322272413189c5084e4e1c4dc85490ba315dc26684af895e4bba131d28d138a106420988a3264e26ba061c9c5134e3b9c13180c3130117064d38549139116c697c84f08b534dbc18245a7a2fe25cc171893a8a47402460283f10ded0fce29183f28b37064c0c789528b231fc423f458b912e265c136899a8b07061c7fa45598ada48ba2a9c049007a012c021823d04720eac1d38bc502d21ef228ecbdd1d5913a62748039006a377a274d1771e7d0326abf8021019112a6975921c805b273c2bd919d005a0e7c1d189470c3238ac27483c92cd60f0606f8e20805b0f040118035139e15ec8ce8001005a18641cf8d690c5a35cc29e81f90a4a15643c886b7071e122c3f48d6e8783273c2bd919d000218641e083a3073e251c27480351ade35cc6b48d75107a122c25444e9800238a47128e2b1c3e122c28f84a98b2a14f4a26838e878346744e7857b073e273c2bd919d0b0612a4b1483c10c1613a21e0c9cf0af646742c184a92c520f04274c6ab097d0f068ce8089005a46744e7857b0b0619fc2c586470746251c01289d90952487c9468619070a0f042749147080e48021e0c9cf0af600b41c285030a3a251ca3d947909de14f42ca83c90aa61e4435b800907de0f0471080351ad5162e4e7857b233a0e8c4e7857b08d659aa254c5b90c4611c416d839f0c7e12a46494583939e15ec01687e9296915ee4c88e1c88c318347c9445188c211422bcd52902250ef61de9135077d159622a94dd10a515261978122891b109c9c343118022369a155d387070907b60498e2e83370474854409181220e8c9c3409181220e8c56693d90a6e08f2048d2b503360104a6e80908337066c1d1962083370e8c020925b05fe4fac0058ab500350246519862d0a91014e72c809100a614dc02483850122014c29b925703b60aac0f68f7d20a6066c82a845508e611e4826904f0b6651043d887930fd64142155c19b0da107b604880530a6e066c82a9053183a402c30f862d02460a5414f8ff7203a08cc6d5936708f207b2029c0530755066e0cd91e12055066e029837b0755014e04890512962402c0cd92e303b608247be83112056503c3c8871900a6000468e82a9055647147fb4053812252c4805819b25c608247be9051062240aca0787990e8a414c1f4815d1b56115402943118122066c97182091efa076ca58900b01a611f41cf8ff7087a40dc1558c2c83db0fac827419b812252c4805848d20a2415414a8ff703da06dc1048f7d20a60a7c80e822d1f9215840cd81db0c36147c1cf87eb206e500c3c885b10621123682890550c360b247af40918aca12cc2468eff20a214942bc90550c3602447fb859127ae1edc3d886f30f2651645e18d03073e40da048d0510af2415430d90530aca12cc2468eff0a4a02442398479209a413c2d994410f621e4c5e190370af60e7c681457ba0a215e482a861b091a414c2b2809108f2413c239904d0b6651043db86f3241a3bfa048c0910ac915e68f085658966123477f8205205512ce0ed808b269d12362b2902b0966118c22c904f091a41322b2c56520aa119422d904f209a037c0b383ca8acb115402594dc891f) (ReplayFast.packedGroup 6 0x36540b643a5843e3774ae54089836606d40e18088868b30fc37e43158e720cbca3a42dd8aee2a92156cf651b0a0fa47a141ef88ca184a0cdc1ef0a8106360cd939e826f3d946c483e71e8d04a60949171077e0ab42b8818d003a009409b42d7861253b2137c577095d07fe28f91fb175d077e6f780728343077c003817903fe47840d083f9224507fe89091e10341077e003817908f24ad40b3823c834320c4273417982d213aa0a8c217018503b68f0862c817f165c28f82d6810b001ca2284b280c3154c42040078b56014c16e80bf227a001c6ef8061227a147c89f4061810a076c11f805300c23cfc07690cf02a208b489f8fd90e22344c06c8f9b041235020a8d0cf00a644141ab86cf147e4d2c79594e080c3076c11f943b04de1bb437583550e261e4c13894bf0aae04ec06c8f9b0a7618646a081c328ae05e48674007817e08fc89e8053227e0b74030808503b605441178f3f0342082c7cd853f0fc21e443cd87190de6001ca1841a182a208c4882822f1e7e02fc10f913d00a60b7404281db227e147c11f8d41006218349f686eb0f26155c1aa81db09f2183c5d74151a27a014c05f82dd010a018489f851f047e03b43598236810b0e94029808500e608046a040ed841a081c6a086f51f35018602982dd219e0184119910524de0d5c3678a3e80c33a9479f8053227a433c0ff80bf00c20a84149914120fe16fc8e782dd2a3e0d12030c5531e7e014c89e90cf03fe02fc1d281df004230ec37487010d720c5410b821100c2071c0d080ed021218840918429249e054218ac05303be0da409540bf83be014c05f8f3f0bb60c5488286b50d8a433a35acea5017e0c542a2c0b304790c562ed80bf1e7e0e940ef80530d661f1491782390a8a2fac918831520fe22641498ef11d4a433c2dc930e8d67059475245db817e1ad41d289cd0bb6082c1b445db8d6a0d5402982dd227e076c89e8f9b0d663f64935931d046248ba05fc05305ba44fc35a81db227a02fc1aa8369040e3e6c35985db1fb11ace5da81bd0e1d02fe35a805305ba44fc89e81df113202fc8828233045a377c7ec86b3219e1afc6a080d911ce0b8457e46b3841a081c6a086b31f3502fe35a805303be226436790cf041a081c7cd8ea51a82014c16e913d03be01a405f8ddf24a2450406c91448d9f0a7c8a080bf1d491b1614e88988d6b0e9402994c901e21ad235fc05316c208cc1168f9b227e44f46ef8d131fb11ae611f822101363f643d9912c8d6b0b7403946b381b21be2354c41510551a968e392d4809b14dc02682aa8d43025c91b8b148d3b11dc27546918d220f8c1f090fa8d23373c1ef8dca85c70b8c4ae468d922e0cbc483468782023872342ca3126f2295a279c4f3126119ee07f8f9081a311542a98bbd2766034433cc41b2c4119ce22a93a71e3119c62a993c88cdb2ec44ca8286886310c44f39477086229ca331c2931ced19560808ea484bf4a3412f464382022f4a2afc55f046d190630982a3196915e69f0888c8a3b14740ba45598f5e35f228ec11f1ed51406a3385730a010fd66cf83f507c63b0228bc49d094223f2176c2ed133914260518ad1158201f2280caeb1451138e05d857d248229521e3c3c724921d4a031c06302150cee19d92628957213c25540a392c24bac27186d726d22a3c5648a4d270a1cc43c7832f09ca2b1426a95e12cfe19f4051928289c741e49b48a8f25d62b2452693850e6e1d7c39684e300e6140435596212bc2106c5628aab267e20741a08a79048249fcae54501a0f210444b09621158e3bb44b693e689c70bac47a826703264bac564869906c21cdc36c88f50a02138c555450184ce064c03a84152451138e175826703264bac564869906c21ccc36f8861024e25b455f43318c9e0cc2255c41724511236063923b03750d9e07880c2861714d4b44428da84e27642809456818f1fd414684e280e7031c4db89130956262c25080c30d5601cc193832f06ce2692039c4ab1226031c4db83451326262c16784a101861aac2ec8073134a123426a89c10616266ca798335135a433400583af1aaa446c8f08dd4891b01cc9b789a480e7244c06389b7068a264c4c582cf0942030c1aa82fb00464e9c262816900e50d1606389b71226147435589130956262c24689a5270a1cc43c78345018e26dc2ec93a72bc23672246d237018e547448943458956031c4db898b12260c9c19789a51bd21472039c4ab1226031c4db848d1142063c1a287310f1e430c26a89c10cba1734039849d137912ae97589c6818f0a9424688a109ba4dbc4d292eb2752488c9c389c7155a145c33e8411083619544d684ab075e03e44bf95cb018e266c871832b0f8e4452246c509091a26da284c5090c86147625080c2886346d44f8826111b50f762ac90f88707154c99441e3811608341b44089a572088421840598112078c7b6861300d2384402c915312f20e8c9c6862d23164c1c83495d1070501660f18f6d0c2652c48809069011201a4708803706f6466c0ff83dd23160e849c6864922ca4f7c104853d0f223efc38c83f300b21f541f394192be24664a6a8fec87bb078c7b68613011201a41ee8e1083c714740f191008a3b147401e906903e215e48a9820508aa4f24af8451d85fa15e48a9851d0dfe41a22bcc1e322020e7c1d1938d22ca466c2bc918b03f2)) (q (ReplayFast.packedGroup 6 0x167683c859c8f0341e477340f7a0f203da095d07902551dfe0108faa8efb00847d4477780423e7a0a4c02102911dd60108f9c8ee341e43dc476ba0f222a23b4d07913091d9683c88988eb741e4ad94753a0f2566a3a8d07915f91d3e83c92a68a170084285474d804237c23a5d079234d1d2683c88848e8341e44454723a0f222aa389d07911891c4683c88be8e1f41e44674703a0f2230237fd07911791be683c88c68def41e443d402b804200aa37ad07911391bb683c88928dcf41e446d46e3a0f2235a36bd07911b91b4683c88968d9f41e443f451b8042146a362d07911691afe83c88a68d7341e445d46b5a0f222b2359d079115d198e83c88ee8c8f41e4441460da0f2237a2eed079111d176e83c88f88b8341e447b4585a0f223822abd07911f5150683c88e68a7741e44614527a0f2232a28bd0791165141e83c887889f741e445c44f9a0f2221a279d07910f913a683c888c89cf41e445244b3a0f2240a248d07911a111ae83c88fe88bb41e445b4427a0f22202212d07911c50f9e83c88e886cf41e447542f1a0f22322165d07911110a7e83c88e4804341e401042738b2a1442138c93105c213ca014c96512e600a45654219ab3a27fa0feca8d014603a4553895880fb2a3421381f1084a4edc13680a315a2141c24d807c83e323cc28b81f083ef346c1f591c083e315e444241e59d16198c71541c1846619bc119948106e22942081c0230206184a026c3a3009902fe955862d06cd019e69e80690a3e079469780671956070467d8597017e33640fa943b0dd61e4c1ce8b011a6102fe0f28d2f00ce32ac03481c107d64ad469c839d08ee11ac05f41e580ce32ac1f48d3c80cf019c0d78d3880cf01a467d806719b207d415281f1042d019e0338d3c817f34dc69880111a7d019e0338d2103ca01a467d83690b2e02c694694aa80cf019c1178cf480cf019c67480b11a7a01a405f8cfa80cf081ca2d822f1a5e019c67a40b1816203c20f2c1e503e302cc00541e58c5a07040f28cd9084e11720f2c00b1a4207dc8f08d2f040a118c0b38d3883bf16ac03941c19a7a34d41f18cab159a002a058c1c103b606dc69e8d2f00ce33d411783e91955019e69e821904760f9469c83cf00ce02c469941c180d233640fa8cfa820738bc72f81031c990386165894d14c20b3c51c40999e7208f40238099073a3cb40d78f3501c2537479d88470cde0f4c232865115963cbc0e0849081c301a400591e108e63cec0088f32813306bc79883df1e6901a6894806903be024469d8069015244a400591e12256149c1f5808d224a015423c92b51e6e408c06c8af880d301a48628dd901c202640e0c0b3037b106c02840e1861244a2034c00b01c244a40f280691bb206f41f59124837b07940348dd907d24db488440e181c206f4a9540e1837a0b240f88f1f047a03848f081c083e306f416481f103fa408a0f8d2e3059207020efc3e9221106f60489109037a0a7c6ec41bd812203860de91088133026404883e6813344a40f880990426077a04ccd3b03be076c27384b3013207c479b852b006206b4376871305e2011c2d5911f03ca218c81182171bde17040708273221e09c41aa806b0a9a08fc0ec935905723c6c8838f18896707c411b41df8b5612cc0ef44e7a23e0f8c6ec44b383e23cdc428902283e30f9c88f81f103ca1176034800a87cf44a4178d11f07b6442214fc3e92251079600581e5084e447c89483df02ce44920f2c1e5084e447c0f8c511225107968848427223e0f6c89441c19466191a0ded12907ca44940d7c167001506ae4ec921e83430404102415d8a66171a007c1ab03b606840078d8306f608143828467246a1f146fd8e0309be35b2007c1a106f60eac6ff81ab0412364429f820d1b8e00fc0ed805303420dec31092950f2216ac0ae8e01001e06f41f38d9882bb06ac1068dc70412014c0ae85ab001e52aca70896f0d4e21ac04b8b3e8357014c6ff81a106f607941008feb195d05766ff81c10942057430d86211c06371c0d592e31ad906ae0d0820d040e32bc6ff80531c6e36420aec1c103420dec6c184e90a6205746e382f105d206bc378874509422d520aecd8303e2076c0ae81ab1c0505760f881a106f613a46c181c10c3237fc11e829f0416014c6c88b870f8a1bc4333874508aa057214fc1f103420deca53821283e3360c04594a903cb014c2d5800f00e507060d0837b0382380c0f28dc70756363c0d0837b09d2360c6ff93eb01e221546c841e58382380c0d0837b1ada079421e8dfb00a611642d587c5001e11ec05141e58382380c0d08d8300a607c4102813d195e35b401e81a108b24f2c6fd41c1853e371c0e08d830542068402981f10f0e37fa0e0c29f1b8e04f465781a108ce173407f8d9100a607946ff862d0a7e503c1f9879100021c64aa481c0853f0a7c0ed808b195e37fc1008052853f06ac6c1829f296232ba14fc1a106f601bc1d541ab8342119c10241a19ada377c8f08ddf1c0601340bc8dd70356371c14f861f034202146c185dd09f64fec6ff41ab8342377c04281791c02149c6eb845d1b060a8c0d586ef0f1a2c947db8dfa88bb06840428ddf0a6e30746ff8d911f6e50dc6fd87970b66116c22e43f98016161401143e7845e08b49178dc71e5602942308940877f316411c822518f905b610f83390296) (q (ReplayFast.packedGroup 6 0x10dc51c93a906b20fbc9468123071610ec21b8a39125e488c33e842523a910ee5bb843786b20fbc946838b09aa4e9c3e9892e88530bdc2944359946e19e40918a3712da0d62212c43b2bb10fb646693d30b1a033c20d840a87171c0c51f8a3d146e2cd43ac87570ef21e3c3d183ed25d6290c34b8577103a3f5c2d08a2d064e0e2c11d43ed8e0628f451f8a37166a1d643aa83af083202a41f692eb14850fb62bb84cb07d9105e04d86e0882702ec97a43fb86523752113d653097e14641138774872f4fa4259433188aa0cc21c8c61b08dd05c626a8170869b007c1a64345826a1e0218bc0591ab10bd6103869480f7009403d42df830612f200cc13500310b4e20b8436859f15dc4a942cd8c36107a146c7650f7217543a74017802e3a620a7c62d2556053a133d2dd17ad09862a9812084bf1e1435882e1059e124212ed4cb05be397a12dcf091b6a41a4af2803507d21ba437886eb20661adc3668793073a0e8c82086311a1908064b595d283af53e41d182d683a30744935928d0ee107460e881d7067a1ffa0e8c1d7026a0804199812303a2097437b8261093e1be20e8c1d7040204d40918919093e07444e9420184be075e09a81d704024c44975833904ce096c12e83fb0dc60f9c0bd849129ae075c133825b04024c4409a825d07ce1e0c24f850e84cf08040eb833925d64c4409a86af04ce13ec28384a124460d02133c135060a099c16983fb13ce143c0bd89db093e484c2f641d18666535c18081d084c354541b441d783ae080619e877083af4bac19c813526221ebc1828261040218dc09a80c30baa0a94b1989872426127c0eb42619352260c13084e68403265c4bb82610da1075e41386f4826b4a3409a91550ee104d6946820122aa04d40eb828d044614e43da428d8c221c5416641d7851a08b40eb81352c5252d412a825703061aac18b428da51a4554975811705ea075c209828d047616a4005428da51a075c8aa92eb022e0bd420984cf035e0a3407842f5826a58a4ae54135a2aa4a3409a82f506720e4217ac135251a4554975811708260bd404581d704020e9c09a805b04720eac5e287bd02d2323209ac1d70c461894946915525d6045c100830b1b1e14d41d38345082610941168b6f05f604d41cb8569243a13743de4425835e08ea209c12b0c1e0cb4197858b04d61b8a1a2c21f0672157a17ac237011606ba166c487068902b63139629296a182c0564201859a075c10082f5251a03dc9d484130dfa127421242cd8d56075c10082f5251a03dc03993a9059a1bf2209c6ab0f160e7427842cd893a13c4a3582cc8737104c3064201a2aa0802166c9a104da1bd2100c2fb03af18b493f82010be2075a100c2010c5a0b34011855327964ca40c4812125d604247a7870723a24d4c214839a859b4e647cc82cc840349fc045862d074e14cc0ebc6030d563e647e781d704461dd20d7c201035d15961438289003e4fd2212c565084a09a42ab456584ce09ac54a450f884e097448f41af899e01cc0348597047a0a940d79126899f01cc0db822f045a37bc03485972216376c01b808b00ce03646ea8bc50b5e44441f786ba8403019c1008068890306643e7844903665342190c7f106410ff60b487c4879b07ec906933903fd0e666cb856a85bf0b7c0294065a91601941d342c38496391a0afd2af02be133a0fec399079a38720f0cccb0cd63aca0afc1fb03c238e2089c2971cd102d60fe81f080b705ac579816b274e1f1c19e805b25d6057c0b580b32b9e19fc089848107fa1ee43a78339016a02bc17f87650baa19cc3b4861305860574acb42c388360b0a1fec33d0226573c34083fc890305ac27543fd846253ec12a41138d56573a038c4310f721d943a7817b0ed5016e94680710166143c0b5848709024bac06380fd0136044c02d8b5d0b7615cc24641139fce15c4089407182d64bac038816b0a1e02cc22b80c70136057c1fe87df091a140c2b2805b0dba01943fa405b80b61df22b2d2eb023208cc7308819250d0ff6287816b01fa031c05983fd16ba52c402d808b0efa076c32285928a1f08cc0b5850f074613aa287c16b0166057c41482130b5a0cf43fa856528be11c42878a628acb0cf40b58a63016620a4730815f042616b40b5928d0372011c2b292eb26c657540f6859d0bd64a1a414c16b274e1f1a140c2812705209630c813a9043082ca0842d58f721d9416a874e902758bc685480d8b2e02269468072804300840444579a0f215e2403c0211fb91ac683c86b08a03008428040d1a0f20342218d0790861055e83c81568ce741e43394451a0f2114215bd07900420ada2c5d0790b15201683c9528900341e478c40fb804203ea1c8d07907210e2e83c838a8feb00849ca409fa0f2027a223d079088d06c601081b086a741e41a943fba0f20fea00cd0790031125601084948fe300844094117a0f2045a3f4c0212299029e01080a68fcb41e4a9d47dd80423dca161d07905851f6683c952c8faf008446a47d580422baa2f6d0790bd9126683c84988f9741e478d4153a0f2054a3e1d0792b411eee83c947e8f7341e489847b7804220ea3dac02121411ece83c8b628f6341e49da47afa0f224120f8d07903e11eb683c88ec8f4f00844144787a0f248023c2d0791f99162601085888f0741e43eb45a38042168a1cbc021072d) (ReplayFast.packedGroup 6 0x468403f84f0815b086c00bd2b5002e091cb08928d256a4bac00b800d0466091c05183530832014c03fc1bd01dd00ee514802280332194103926e802f4a3400b813527424bac123801900fe1da200cc017026a06d411788cd0d5618b410680ad0db9005e94692b525d600ec1178233048e4da4b5180b7003206d400b880102c2233402a83c70caa160200cd28d048e006430940b7a51a08cc12396a326d24ad497580b703a20c1400c8417040102de9468233048e5a8c9b492b5015e4bac1178045036a005c4008161082e015405b87cf089201f205bc207038628a485c89090b01015618e83a52666071c28d403b846649ac975928d007608bc1238055119a01fe3dc84f70ec9015694684112c42054c250844680774a34051822f046649ac01d8768802f01fc00b80b6807723343d64017a51a01fc02a82330cde08bc123845f002e4c642e2863f037e02bc01d876506b251b418d835710ae0c8a05bd28d00aa08cc33780a30ed202dc01082d11f462a4c13685da816f4a343b48233048e219c18d407fa51a0154119866f048e02a467281c106e2028c1648a930bb62b2c0c995e90e6e1b6403f8469265a02dc069407f8822097202ad28d046619bc12380a900aa4ad403f8ce503820dc405182c91526176c34f876f016e02e4069c31b068101fe95a8233045e091c057928d0cde3af430983950f72215ca364055882259aa017c297063d00360178d0b00fe40c4006839f207d003603f903120ca034c834861b1cc214f402a845508e6416c2d9848b081e128c00694c30ed9015603f9031005e342c1d184eb005e342c832853d01a641a430d80551e0e398401e808b02d24ca40ed81e727f5034e03f818d206101fe03f906900aa3c1c0178d0b1cc2022c9e781db0e0a416a03fc0551e0e00e40178d0b08ce01fc7c1808b03b6419429f843480ff119c02a8f07005e342c9f590132486178202ac02f1a1603fc7c1802f1a16013473082471b6640c401b94b1202601fc0178d0b009a40c4730845908ce416c21e9068805f398401791e100a900be1b981070316398408382471b664194017901328b603d47c19069033604c406d402f820e39841238db3005e419410181f701a64d9c8348479027a41849f9903f073a0f8402941f79cc23ffc8f082c920d20a547af418da3c23982083c06f031a398402a91e1020e02cc10b8648820f398402a91e120d23c1c8328db303ee41841f08053073a041c81f41f79cc201548f090691e0e419430d81f7073a2fc481f41f79cc2478483490650c3611e41e580db01be416c22d96210b8106de6fc8c8881fb14cc9bb964128cd01fe1f9906480ab39840c58f0700fe015481f80fd02ce031a07ec1670c222f1407e407f83ee41a4818818b1e0e14c46d98303037606dc5aa87470de605a4812807f07123d6c7ff8f832852404a0fbd03103163c1ca4e84670e7a1d1c3a1873f0d6e1bcc3b987930a5e404c0599239060606ec11581f720b508aea6a8238831740c4730824724720c0c0dd81b7031641a4a4e873d0e861cfc35b87730f2607dc82d94d509b107de832861b07221ca47c1903f14561fba0c5c1b7048e137c36a905b1ffe04142db90650316145481f41b788ce116483484df20b50156818853100aa02cc3269012826301bc0db8215073a04c481f401d803a16b43f441d78aaa12da071c0e303ee43ea0dfc5d704fe0c7a098c1db256a03d483485210c3613f4730847320b5038e26281f71a360f54873408f84e224c4171894a80f30b5c18481d7180201e2042c6630c6a46f429d407380ae10dc0429005011e0a1486a8f2103ea435c2cb808f0b5601cc108805f000e0f8c6e0877d000e435c1f18dc10262165c876871502ce12e49e994d52422216c051408f9e4243540fa90d70b2e2d6486a83a1219614f458087910f361e5c3ca80230d6e1bcc3c6879f2bca50c46e08001071e122424590d102ce0ec486990d908ca19449b88f68810b015c21b80851fd64012042c43700ae021411790d721aa0e84865853d1fa6401407f8f8f04561f82042c057086e435c1d090cb1b8203fc04280ff0742432c86a90051f1e435c29e87e12a0226cc3c894d50d6e178c86840859fa615840478f8f200a03c40df4057886e013421b82b70876021402b82490bde010407196350d2109264c783df0792438c5db90e481c70f8c1334057886e022c21b82b708760f2402b83e31b8a16ac071862d176e59aa071c39f0b62054a02bc2b708760b9412481db086e01041cf928d24b6100c2358153154210542cd937f143a1d3c2888eef07c61e446e186b7284a1ea4385805701c5100e31696352cd50b9621d85ee849316542cc9010810b02148778f230a3e008c0bc839f21b614f4201824927f6122424582e5076243aa201d1e1293d0ade21b83a3086e43c487f82b721ce3ca41cf90df0a7a404c68785ef1b9d0ade87f843b21e20adc0ed8f290a4a404c9bd90df0a7a148a15bc4370876490c878839f21be0fc415b8f95080608fc0e8901288770e8c21bcd2b004610ec691846f19ae14dc12392e7086d11be0d387db0876348c23791e1004511be69481a71a5a18b430d815083bf085c3ed81de887734ac21d846f02ce008a237c37b239910ee1f28d26886f32a41f58d26884b3d3414d9094871702ec85f427b84f6118c6b88ed486b3))))) (q (q (q (ReplayFast.packedGroup 6 0x1262172d28d0f950b8e94689be85af4a343dd42d1a51a1ee2167d28d0f650afe94687b0856f4a343c342aba51a2ab214ad28d0df90a16946894084ff4a341a240f7a51a03da095d28d025509ce946960084e34a343b54263a51a1da2127d28d0ec90926946956a84674a343a9422fa51a1d42115d28d0e9d0836946858e84074a343a04201a51a1b9a0fcd28d146107de94689fe83cf4a344ea41dfa51a249a0ebd28d148d07069468a86837f4a3450a41bda51a155a0dbd28d0a81066e9468526831b4a3449b418ba51a294a0c0d28d1541056e9468a1c82a74a342354151a51a117209ed28d13e104c69468a5c822b4a344f04107a51a254a05bd28d12e1027e9468aa281374a3450f4095a51a2b5203dd28d14ad01969468a188093179c07881ad0dd21c641028213283e33f47bc81b7182100d60248035023e11d423d847d25d652c4a32853527524dbc31d82ff0f6e1e740c08064809300d423d847d016601240dd847d026a10ac3bb87fc809302cc11e815b0c22545c01a811d08f611f417f87c70f8a1ef405285a3013d00d601a92eb0bee188c31281892962591c024855523c24a2a024c049087a1f9a01ac07b016600d203dd2eb0bee50d42a9812125d617dc09a862509523d3c059823d036a08ec03d81d7049e13d201acbe323c206ea009c00d251a025404d80b7006a36d40098053079609cc06f8dad08b6028c23c8d5e802702dc04a809b006a36d400981071af6581c1ce83111b59041e04d91e3020e0e8c6524107834e07ec0188d5f009611e4994839d032a542c6d34035816e025404d80130a3e0f8c1eb8053022a00d408381fb241a1ba437886ef0dd61adc366878d0f2618c409880df073a40e4820861b0b66116c09d85771ed104c61ce9034820f0f8c02983d7012a041c09883a301be3402083c3e300a6041c1d1839d19fd041e08a81a707c6014c05b80950136004c28f8011020d04c61d18d04822b02541eb813d07c6014c098811502a214dc973839d1ca905461ce8efa827b037cb038efc82633c0429b92e71cb5045605b80950136004c0088f0926da184a05bc09508ee4ad498191e10136004c70a8d5f19720f8c1eb920d00a6395c374839d01be1adc72a87291cb5026e5db80568027025404d80130a6e066a04dd1e11cbd004e6d88f050a22014c00995e50dd21d8c04a808d0612037c82c906708b6397ca37804b08f24ca47fe4095812a026c02983df079217bc822409b812a015c8f08e5f012a005c02b839d23c2395404a805723c2385404a8057008e0e8c8f094dd08e2026c40980a9016e25a43148a592cce0f4c0c786d30d51026e04d84a507de599c65c4095822a02548f08d5e812b04546d783df00a60e746d3809504c60e8c65291e317e235ea08ac09507c60fac029905f073a02dc098861b0746512205bd1e11cb9025604a91e11f6e062a04ac095002e357a04ac3eb1cb9015e02b80b700b602cc1ce83a3008e49ac08a93a909ba219c6de92f3012a4d84015411580ae011c05981150709032694680a3155e0dac07485da816f4a3402b800d00a602dc02d9621270e4bac223813d02a203248d7865320cd054694681530942028a09ed28d001a0e5c55c84a106a502de02b801700b602cc02385ef24d658849c3896d2d4613c48fb844b0d02102c20387dd073e5264182405782a20e8c029839f027a4aac006837b00de015c05b83c90bde412c8239035054207e4845416187c6357a09ec1510746014c1cf800d07c60f2c1ef8db51b5e037c09e4151816e069c31692ab02a103262ca800c816f032402680b700a606f400685950c5a4aac0b0818d2569058694689e312dd032605b8053037a00342ca81df00823bd4784861d0c5a0e7c06483df1e0503269468efb1e12014c70a84790146116c78080df021e3bf406483f1156d02de0de80b71dea3c2430e862d074605463ed8150816f4a340b086210c5a005c95a800d009a06fc0c58473016d06fe946862d001a013423c80b793c625bc2bb92eb016d0586006901502c2581c806839d0022401a0b0c00d002e05820decf050a6e003400b8db107d6417c0cdd2e71cbd063623e847908e6091c0c5c00d0262062c6d78dad1b620f7c00891e4831700341f583e320ae417c029839d002240ea0b0cda107d6403a09ecdad062236c2098cdb507d6418a083d06704b60e8c3fb40f5a462036e158856481a708dc00bd2eb002d02b6136870e808b135c22194e480334a3453b86d704da29fa00bc019015a06d400b824709ba4ea4ab2403ba51a0b3c4ab40198032013405680170466091c935803b073a034c43381b1274e3d4c9b08a291c9d00ee9c38016803308cc00b80ad045e091c00c834d03610066946823324d6005c00c8bb7274e00cc3e54019a51a013405681b5002e011411982470032034c93587650556219c0d893a7073a1eec9b08022803308cc11780ad003206d400b8045048e036c2228207038618b401d40db802e091c24180d389ba005a056c0ad0616091c30940ad815a08cc06d928d24d6034a06dd28d24d604aa069c3450baa045a05bc9e3255618b44b940ad8616091c08a968880ff1d3415f4017845e01141198247002e01fc97591dd1eba14d425485f70eea45547e7928d2c8e16f48ee946517421ee42188765065a002a03fc233015a005c3558535048e) (ReplayFast.packedGroup 6 0x16f42fc846d136500de03780711b1e009403980171b9e00dc87f945d1f2a025c8378a232786076c22c862b06fa437c39f83a10f261a94a5f402180e2025c0108d8f004a013401f93c328ba020493f80b5045a0c8401f804d00e2363c0128021012e4f0ca2e8081016a005c7379500816b005c93b80b724fe02d4301825501aa03141b4824e81ab180c12a83690689031613b836904e102de6db80ab20dd02d63f88324812f008401280711b1e4714011402180e2363c01280170a6a013401f80970b7e4f0ca2e824501020084a7780b502ae49da05ac017016e08eca018022812f01c46c7867b00e2363c29a80ff0faa33b49678572804b01c405a802525d6025a012c0711b1e4f0c040945d0b7e005c29a804d007e4bac301927f23ba009411d80b7162a1aac11340b78ff2297c088942b2a5d00960388d8f25d64774a2e85bf009a00fca0180b7162a54bc0128460816f08b405b80711b1e3e6205bc07128ba363c301825525d6477493f80c50b7e005c026831b2662476426880b725da0c0a062c5350d4e171c1b286a0816b01c401f93c100e214d46c7820903c602d4514860325d61aac2aa8f3c816b3e443ea948f0a02136c67640a78046187c309407183c603140538071009a01bc07f808b296206d431680d5119a00842408a29121202d206ac3232c224aac051896306822a442e0840d03390316062822d296249ba062c22d014e01c404594b10c5a52f419180210ab9029e05380ff00e2005c026803f047652c40458169036a18b433888090b960da44b1826324ed029e07f807126ce013401f822d2962022c3388bbd036a18b41b4807f029e28a4261832301460354352849500f901c602680a701de022c040807100c20894902941c80e3029c07780ff296218b4116814f00e20094087935f24de03fc00b804d145203149a99502818b013401f81570f4e25b41d083dc80e3022c0da808101fe52c401f90a9018a504411492eb06d21f5403840ef814e08b4077804d090a005c07f94b10c5a067c0a7812304ce03ec30b935f0886055c937935314520f148df40fb845a52c40a7819f011603fca0881e3049d03be053804d007e203c0458081018a54ba053d4b101f6013400b803f01de121490f808b01fe06d4a7791f5014d03be07780fb009a500c0b480cc81f752c407d81030c5a04c40c28369045506ee1d0961a826303bc08194b10c5a005c026803f01fe02fc0da8131002e0da451492768263029c8ff82c100fe1f5433f868b077605a42294103a96204c407f8102826303eca58803f011608240da862d2716078c11540fb81f6184c07d81e300de0c5c30c94b1002e4aac1338185049e0b5c0984185807e022c10481b50b9503ee04594b1002e03ec133938d2556186401f8209036a172c0c292eb05190616104803f036a172ca58806f10d60c2c098c3e900e503eea58804d007e121c242808b041206d422284db255618641b4828c81df005c11d40cb838210540db40c7977e15b40b580d2816f004c91c40958026031a014c33f01e10016002801301964bac04a841b12da4e1c0144095800a025426e80c7037612342d78503016e091c30840b7a5d613740659564812b0254065936925d603ec05b89570bba03bc4af40fb800a00349b492eb01f6128406440fba6d20ba41778358812b032c9b492eb096602545528abb01df169c07440cb8d565784b1084ed083604a40028013060603060b380ee815b05bc02d96a28033004c0dd4005a6d2001497582d1022e02b406580fb00320ce409893a90d564e9cb1095e102d6030464692b50f120e8c11c83d9005a084c10b8223049a1a0ca3c84ef280e165c1e641318b4e150a00cc2d1022e002c1ab83290046090400c40fb81964bac16881170aa604c40b480fa82634e9c276867f0d02061408e810f0fce00a207dd2eb000a02b416884dd09aa059c060816d047a006495a83fa81974bac168811703860e948e4805509ba10a401440ad815a04c202ac19909da19fc34081cf04aa09642c1806110ce08c421f4005a5d60b4408b8005119a4d4c07d8221038a2a4c1a487d7036208c40b74005a5d60d9c04f82d1022e2a2c00284c509ba13545498a9f00aa2cd4533875903861de41d293210031001697582d1022e13b433f867d0d021aac15f95cb00320014549805514ce070c9a4825504b2160c2fb80cb0706184a002c3470d264bac1b38a8b0176027c2be8957031e011454f8b35075e18e40a287590eba075400287790c02299c25a95a51531011633e85fd0d0205349418045235a16bc0c287d7109a095a07dd2eb12ae08dc07d434987da0b4211bd2eb05a213541f64055a5d6255c0928349013e0d9c20c818f05a2045c545857d01760e1426a8a9f075e1af40a0814500320ce410f8055036a08da1c2d2eb12ae03ee27686ab09420afa065c35925d60b4408b82bf05fe175c0e18a93033213749118681019609643eb80fb06e7016c0d843718aee0032060d3d3018106be94681ae86d74a34339428da51a0a32038d28d00e10b5694682d484334a3410c40b5a51a02d21a9d28d0d090d36946850881a34a340684345a51a10c20abd28d02ad028e94680a2865b4a342284323a51a200218ed28d0a0903ce94680f280bb4a3402e40bda51a02f208bd28d022d0c6e94687e486234a343ec430ba51a)) (q (ReplayFast.packedGroup 6 0xb348cc411f823e4bac4d4411f84fe0dc4044410f934210044cf410387f2010a07fc6570efd03ee0ad809b027a05ec08a40f99ec2035627f800a8177063c209407b8b420ddc3d5407180e24554975807b0bee1d2402185dd09d217541018577099a466426a82cb1af2191c4b6857880f74dac038c0f925d617740218203084e01c403d8749275213a42bb873880f701c497585dd0086109c19780f900f602ec2ec80d5059613241ad82c92c5a097a038d2eb0bba010c213832f045e03dc03882cb01f61d2403d80bb09921764367865d0f821c9c9ae922509e609d4a88964e81f74bac2ee804309ba4ea427492230cfa572c367817b024e13ca038c0f7045e03543a4858700e1035626a92eb0bba010c2ec93a701a901c685e948d0d9e4bac2ee8043275213a40bd807109e503e697585dd0c6618d431b82cb0d9e03e407d95cb045d03ee97585dd040618dc3678635059603e403d87490aee4ea43ad8043084e0cbc33b9691261503e619a817081ab080c22a864f0bee135438440bb840615dc05d80c58bb2010a05dc4f9018a1aac03d86cf0c6e02ec10186970cb61f2439687bf2bc20b2a062c49b09d101ee06a80bb084e080c283822f0aee133406282cb0ff601ec323842d12da13e2062c33909aa408205dc42701070cbc021407b84061a5c2138635096205dc0a28a4f12721b3c11780f70592087c07d404380864da41ac404380f6106cb1081230bd625b40218355010609b4167849b0315020e03d841b2c42048c2f5896d018a0c7203dc00500f6075c2bb810280f703e4021881b01f21a64021819306aa02ec09182e306ba1cc43c787370e5a020c0fc881d00f62dd4051818d0802127c0c540bb8d3203e4021819306aa1aacb1095e1274e1044262810f017603fc0c6807b102a0ebc04484c7050a0d7439b872d06a6020e19c808281ff010c0c980fe821f010c0c981d701ff09b413740f980864bac07f81d701f2292a081c04303ae09b400640ff800a0cac0218327010607e407cc26d06e1020e34c8043017603fc35596212bc2104404182c90206063403d881501f2022412081e68107052c960927f2b9656fc9c08609041a594c2e188050105040e074804281ff010c05d80ff0afa040c074804304da048c0c9917f2a6e104c6bc80a9265e24d2081c04304da064c26e929901521fca07fc123219a1a64021835505c60adc07f922309ba4cac2d281e701f201ea07fc18d024612840514043820645541ac86f70336043c37682eb026a03fc0c8804325d61c3c2bb834321e2106c29d410f83364bac3878577001a4bac387810327521c4c266915506b2093c36082f1023e040c8aa824f03364bac387857706b21bdc0c886351fae24e43e4825f06ee505c29d40ff8206455407f812b2752043a07fc2c9020645541ac86f703224bac387819b2c42106c07f410f82060bdc37f8713059245541ac86f70322066c02192eb0e1e13342bb869b0d7e090438886372351040e37b8103098a13b433e8123093e1be409882f1290e043a098c10325d6132c387411f864e0cac03f821f0e21040e091810326d61f0a081d2eb0e1e066c3ad81030256093c08f84dd02620bfc2bb90fa82631374093c1c300a9047e37b810f0245040e3ad86f706b2048c081810f89421c4a081c6f703224bac387819b0bd603fe1a1853a81f74ae412f40ef83a20dc2075c2650afe1c341a581b901bb0844010821481ab0ce4069c21f00fd03160218052816f009421b404380862acc09140438832010c37c849f0ded02d6344832d089a094407840afad02522a056c0130605029e75687051d9d025e09a801280ff034c11d404d86d6098a022c2ad07d635fa021c96d056d007602683e703024bac26a814d12aa2a9416e818f012e48ac1ac863f0086007442c80ad0152005c1188c4303ca39845008289257209fa00ec04d03024bac16e809712aa100454b8127029a135491583e7031e011420c8a75068e047ca15807f09da19fc33e801d09820eb43eb83b707162a2203fc35914ca28a417f82d88087053426a922b02e65a8c97980b3008602bc1b7942b218e01fc514409783024bac16e8aa509aa025a022c18125d6135455282dd008a025e54884cd0bee54d48cc4045808a17ac544404583024bac552895509aa05040be83e708320fbc911867d09820eb493387610eae1b6c3d18f0f01d6030c0228a00809b0134a46822a80e3070c2ad404d809a134c19d404d83020b74006403f80421ab4010803f06a2025c1d08071009a008401f8a5b014612142438e1d1c5238ac70f83cf0a7a388493880c70af5025e0388021007e388c70e83db1c5501c6010803f14b618b41d194c502a6388c71583c901ba38842f78d5a809b008401f868721360e8c0f78e231c4e38ac1e483c0807f029c01282fd1ebd00de0378243062d0096011808b00de01cc01281db040a01bc039803700420dec2ac83e502ce3c9201bc02500de01cc0108f290116076c102402580de01cc011846708c6009488090fd00de01cc0b383e91ba10096037802300e611641bd93cf21ee43d49e7806f00e6059c1f48dc8804301c4010802508aa086a012c03f006e01c4a2e80971b1e00940378073002e01341f481bb0d9500fe0388d8f004a14d40108017009a00fa01bc0711b1e009429a8021002e013401b90f7007f) (q (ReplayFast.packedGroup 6 0x342e48e53040a0fa422b816b1abd03ee0d3923104723234737820b01e903ce0cb8e532c220df2077c04300de0db403940e98086393c1498e4c816b069c05a40e78e0a41d2062c081021a1fd2061d0851b72347c7c340bd8c423aaa05dc04300de01cc14e829320e502d6321820517a5026e14e800a810b10247444083951a07c4136834c80e3044c005406581e200ee9b48065003a0644038813500760014042801d01060012042c089054a1064137403b80e24bac09a803a80e301c497584e700ca00740618311054a19840214071810a137403880c300ca0074044826d05de10642bb8315008502160448065003a030c2ff87350f424bac27684eb0cfa104420d80852b96026c21089b08137007404485ff0e621e3c15284210aee197c4cc4085803a1a7c01493650aee0012038c0c300ca4bac25089ba80cb01c493592eb01ee0074346806480e34bac193833d003a03dc032c0710326245c04480f3054a10642574029a6d200a404d8a0100ca0d04250808480cb00a404d8a0125d6280c02185d503ee247c24f89fb080225b4032409b81361d6401481f70d6a58849d384d5083627f459a89f68137010c3c7802925d608640fb8a030d2e4e9c9d484d5068227f42ec9644810b00a448f406593fa35e44fb402981760d54014809b25d60b4402180650e964e1424f87310f1e09b405a84a11fae02141a040bb817a4bac014809b22fe064403280bb09f6288420c80e90ba2281c2f5834081774bac014809b22fe01940c880bb0d720d0c06286b2817700a404d917f00ca010c05d80e706824e1c20885770629039e250809a818b026c2f584a1068102ee9758029013645fc05d8064817b4bac014809b22fe010c0328355065e02d405dc0e9141217ac4b68341093a285a04dc043005201941aa8a6d00e208bc49492eb125615dc33240858a2e10043624029a7520d049758065005224ac06286ab2c42578420d89251af22482014c08500ca010c170863d0e661c8438e86df068212740c9809b25d600a40838619098e02f450b89df065e176405d812500d20a9c33a813f03520aba05ec6ab010a019402182e125d61b1c4b69681017a173412485b90c6602ec0748a088177010c05d9632810b4bac35c8043010a17649d48340810b1aac97586b900ca58849d395e100e2106c26286c50aee35e4042409b8672010c9d4834101364bac35c80c501ce18dc9d38071098a58ca04dd2eb27520d0419380650d3e09b41af87310f1e026c19c80e7008618dc2ec927b017713149d3409b80ca1a7c193826d06be1cbc3938029020e1aac26389e5064e0ce4af080e700864d7450d406580ca4bac04d406583be02ec19c80e7008618dc9c2872f0e4e01941a085d9099a58ca032c64f00860ce4073832703be00a408393a902b603ec24f81bf080258b48e4806500b6081c980830c8177077c327835501de4ea40ad804301764e142ea87310f1e127c0df8401021d03be0ef80ef068212840ad40ef8682193c0a8819306aa00a408386ab01de0bdc08a804306ea02ec2ec87310f1e5784087c4e500c903be0ef864f06aa010c05d82e1004602a480140e7a6d2039c4f9891d027a1c8c4f3842113d225b424f89ec81cf455402189e7027a4bac35593a913ea24741a0832f270a1764398878f271257844f7402983b6039c8aa80ef0052076c07381d102b624a403a818f25d6288434b8577095653cc50340ef8052076c073915509f500a6014811703b60744006857725d6043a014c61903b6010c17380ef03be127c0df80b700520c02077c1db01de4bac49592eb01361ae424f85e5142e25b4504411782a201d40ef410f8d7201d449540e781ce07441b8800481cf4bac00e810f0326041c0e8809b00261a64006808b03be0bac03a836119fa1cdc1ed83e901cd043e0e88151001a15dc97586b8820f4bac4c180ef011103462c487e8819750ac059923081830a8488640bb81360cbc0fb40b58d720cbc35a40ada33619ac8b240a981a2098a04fc4ff1c5102561dc821280f7004c93b403b8622003200ec095003a25b42f58a8c803b0254087801d036e041c1558075060a02da00ec095003a4bac08780a900f600ec04f895680774bac00e8095015201ec01d810f0aee167c3d580ad0c1a0ddc14f40ada5d6007404a80a900f6043c0568a8512a102b601d92eb003a0254054807b021e15dc2cf87a50f1e0b4c31a84cb12960bb432c80750ba602dc4118a8280f72a9416e8a9d07ce2a2434b807a8153043c13f811704d61544306841f053d00ee01d80ca812b04d4355801d2c424e9c20d8129015a588420d93a9003a043c355809525d64e9c05a81350152005c0b3808b0176004c4a4815e8177028c2c28a93150602ec4a64095826a1aac00e896d0c16173c056860b003a1aac4b685cf026a025400980c0813f027c1b385e5151500ee20c839a803b135408793a72bc259fc00e86930cfa104420d9283075a00ec08f807101ee041c4a5855109c5047e25080a30b0a1794541403b89aa578433e91d5274e007497584410802484401d95cd12ad00ee0878513060a02dc975811f0aee00ec03a81b6823f010c2ea8513060a009405b92eb22023ecc939894903d5043e08f890b0246268c250849f021d048e48582a525d626a408f80890aee128424f899f134213742f58033133a) (ReplayFast.packedGroup 6 0x1c00181a726c6034c58a40398012001c0d3854501aa010a00ac0390012069c0038049002a0192024c043007200240038049021a00d42ba806300c1012601c81d1008600240038003034e07f440f8049287a007ca34406380063ef401d40618006069c771803a8073002400381a7007200540d380030425005622a80430fda0ac4623803f01f204349948015050100fe97593408073002400381a70a8a069c00181fd03b6002410985e7108a06b437582050f26394c21c8ea11d5a55ec7554007807e001c01c935b02ca05b202cd1cf0a1a4d6c0ec933500c500fe01f8039034e016c1df403f800e00e48e791c50006069c10b850d03a6074405f4039800e043401f82b30072042c3bb82608073001c01c81d102ca00660b48018807f00dc01cc00702d2069c01c8035021a032c06682608073001c0d38003056a083ca4182bb00c202743084007800e002401c803f0b8e202c032403f8072001c00485bf000600f4ac083130516007c94585b8807b0ac40324039800e069c00485bf0006084c364944f00720ccc15e4039834e000c1099469003e1fb42df828f0b71002600480378006069c016c7db007500260d38003042d001e004805b000d00260d38007001206840ed8ac303e603d400181a703ba32e2004c0071ca63aac00487ed090a1f3499180a2801300240d38e5303e6000c109803a8013000c660400780860bf4011400380de010c0018007001200b401a8037017601cc14e8090806f002401693cf006a001c00180430b9201bc05b829d0526039a016c009005a001c0018043034e02cc7854009805a001c0018043034e002401b809107462edc14b8ce31cee0f7c73940378006001c0218009005a172403882050e0a002c22a8463052e39cc1e88e7109522efa003c0030086172403781a7006e001c01e9329006a115423e80b7040a0a7480b910b047a01a42cb80c50111001e00380370006069c1d1823d176e59ac07e40078b9200b40038eab00b208141f2872b0612031c7694007807e172402c8597000e00e45c482050dd61e4c09d81ff0c320cc2003c03f006e010c001809b00de02dc02c81a70b92165c044939302320444105802d0bce38d475394bf0f221e6c35b87190de6178c0d68ea100020e8468e800705520f2458a8ea32a36101499883790145016601b80430006026c03780b70b923ab40538205243e11544ec821a807f00dc0218003013601bc05b85c91ca6081422a92eb0bee06ac21140378006010c2e4806f034e002401e932908aa081401b8091053a08f405980b6806f002401680b30006010c037807325020302016c0032c55002600180430b9213fc04891fd1dca0812001c00300120e8c0bc400fa8a6419a004c00900b6003a008d2eb05b5003e0018009002217241d1839f006e0974044820b001e3b642888ec4801f09742e48525007e003ca1d83e30dd61f44758400f8a4a09742e481a7001e35746b494bf27761e4401686b70b6a05fa01fcd751d8e475c75b40118012010c0d3801109de184c14d803f00b6358201fc043053602aa008c0090006016c1cf83a30b9201bc0d3803f2996022410592310472481473780790c26186c02c813b0f361bccaf28d6f002235a202ccd751c76347c76c403f874600de006816100a50026001837b0086172403781a700e60a4c01b808503ca03a4310859707460e7c09d88171cd61e441f183c927761adc6b08e6d00120fbc2f940378006010c037837b00e60bf40ae92eb0bbe511a001c5c9006e00f401f80350006081422a81692321000e0018037007e02d40d380350a5a4fac02c805b0086172405e8e3f01860a6c6f391512936165c69240c3863e186c84240598086421c02c40bd8086030c14d8de722a2347c7d240b5806a010c0d3800d016644dc1f48194807f00dc00180430b9201bc05b8493007e081422a8165279e00f40b48121177a12a41fe87bd09ea0b7c1e1403f806e0594001804300de02dc1498a26806f00dc02d81a7006e000c01f85e7020e17242bd81ad0dd61e4c05a820508aa02f40448135054a199c80d40bd8b92000c01b8107007e069c2bd85e7035a1bac3c980b5040a115410580bd0c32199c13d40bd834e15eca828c1129fd02d60d385e70b923ab47558597011252fc1058e34807f010c2e480b4806f000c021806f034e02dc0f280ef05260fa41f28d6102d639ca001c1a7000600f49948165006e00d40b48591047100de001810d02ca00f4994810f00de069c05b930d034e14b402182a10b9211541028de729361bac3c9803722a1000e2e481a70006081422a803f00b6040497581150bed00fe2e4800317121bac3c9820508aa043c01f92eb0bee186409a8081017a035c09d872b04a604643be40d78b92081422a825d07421c142278ecf0b2e1caa05ec455191a09eca8280d70276165caa7400381f6016c021806f016e3ab417e80fb021e172405e8eab0b2e04ec11887910f36391438086f32862000c8f6821d047e0c1c1b4816b2b2e013207dc0fb022504564ec92848227043c2e4806f016e3ab46b3852b29361bac3c98eab017a2eca087c0430b9201bc0d38107007a4ca422a8205021e40cc15080b727d602cc7bc941f069e3692087c5c9020e00f49948455040a0434006942d26120c1c7e2810f02ca3692087c52b0b92526c92e8bba820f)))) (q (q (ReplayFast.packedGroup 6 0x13611f804c80ab0154014400380060e620a7c2c30051053611f828c829720840144147847e0b520a2c0032a89026600180988283000c343413f8006426a09ec23f064504ee00183d8826f5434014413184f200a2095c00306a104a60f48028824f06640144125847e20fa091c23f02a9048611f831a814308fc050411f8006344208cd4170051045e9a18028822b53640144113847e0b92088c23f1221043e11f82d6821b08fc168410ba6e600a2083d2f1005104169cd802882030a0c01440fd847e217a07dc0031c4103e6001841c81eb4aa401440f180064aba077c7fd005103a6001876681cf000c61840db872600a206cc6e10051035e11f8c5481ab1ddc01440cf847e09ca066c23f04e1032e11f8262819308fc11940c5847e08ba061c23f1799030611f822a817f000ca6240bd9d7600a205dc0031e8102d612c8028815b095401440ab80063c12053c0031e4d02760e280288137071c0144091849600a2046c223005102261108028810b000c77c40798006388a039c0031e5101c60018e1480db000c66a406b80063bd2034c003054d019e0018f0880c7000c6bd406180063b7a02cc0031df5012e10f80288093033c0144045838600a201fc0031c4d00e63728fce806f000c022813680674ea426e922305fe4bcc6de93510cfe54bc1634031828e1374243816f006629c2017d387073a1472016c0031c4a13f470f400f8006194c7b3400b800e0f8c004c0031c55001e6ad80038012002c01d8043001e001c00181a703e607d401680352125003e01780070006069c021802d006a18140fd800e805f002c01d402d805a07cc0fa8036805b000ca98401f847e21ba005c003034e085c021800b005a001c0d3919500d200d400f402d80b600b401780350016010c0ed81a70a5a000c58881ad0de21d140039093006200e4a4e83e91c1d00e6003908505364542017c02d00b6002ca828eaa805b016c021800b005a00d40178031800e42ba017c02d006a05a4021800b034e001c8468043005e0a6c1f58e0e805f001c0558dba801f001c007402d80b6002c76c852b006e397c6b980d90d460232005c1db005a00e40258355034e002c317823c8017010c00381a7028600bc0058031009208f403f803f0b2e0e3201cc02d00b6069ca8b402d83b600b401c804bac5602cc02180070006069c0a186c300e200bc0fe800b1712012437582050b2e1e4c22a83cd0276193c30c85f6807300e40598043005a00bc0d380070072076c90686eb0f26050c00580490b2e04ec30c800300fe53f401f400b852e002a024c0071ced00fe021802f241a1bac3c981a7000e050c01886c30a66165c09d83cd0c32193cac585f50ae615548db8bcc807300b40d38003234a084a016c05b007200b42a98003034e084c01e842a8073016c0d38003042600b40219043074e01ac1d5804f009208e401c824b0442142c3f78c8c8073069c00183a704264f1c42f82b9045e08ac25681a50bee127c119879d2b7611b444a402d80b600b47db804b006a069c00182130a4a010c0ed800700720a6c01f8d0d0c9620e418b8d512876165c08286e90dd608e401e87170f260f5c6a58beb060e09f415493c71602336a01fc02d0a4a010c01c829b0cd63edc0258035034e000c10981db047200f401f806102d20162030c1a70006084c29280ad278e217c3ce82e480b305646d483b3073a37b41eb9158807f14940d3825b02f100e6016803f0096069c0018213007a00e201fc0070006329a01ec239049613d49df403983b6010c01680350072483437587930de21b3437486b70062001c18f81a70006149430d8631045604ec42f8597084900e690686eb0f261bc436686e90d6e00c400385250c621f8c0bc402d80b6010c02481a70006084c11c802d26c6071c12681a305fd00b60ed8003034e4674a1886eb0f261ba438b8043009200441098525007e016401c8cb9193e00f42cb83d70b6e04146628beb060e09f415493c7160200b202cc1db0006069c8ce94310dd61e4c021804900221494335805900c63adc0308597104a250a031c1a70006084c9e3839d10be1e74a6583b5045e08ac24f81bc80c3149433580031ad23adc1f581e080b3000c0d3800d0532357c1ce83e300a500fe003803f1ced012602d81a7000e13bc309829b007f02ac6b0403d8006332201cc003199d00de0018ccc805f001c0018067052e32ea016c0031985007e00382a3005d001e01b8003034e00b401b803d000e00e401f801f00ad00fe0e88a4901b6019201cc049006f00f40038003034e085c109907b008600e401f80370166035201fc1a70006085c10991a5007a069c001821720f6084c01bc363066619a200fc03700b6007c032403d807e00dc01e82fa8093069c07a8064807f00fc0d38003042e084c02180490166035400fd469003e0ac458a807f01a60c64ab381d90b724bac31d4049ac5600fe00381a70006085c109804900b2016c01f40598d920ac42df853325d60574a3485fb0c4a16e400f823529c5012600381a70006085c10982b100960434270932900b24d1c15e403f800e069c001821704261fb415883bf047248c412582870222058c2418788807314cc17c82f3007e519c58a8477066d005605185770191001e00181a7001200e401a800703b603c4926806d0531001e01d8039002a) (ReplayFast.packedGroup 6 0x1400080710042005c006862525d63d3cb2383a7075616f42aa83ff00ba081c58f400d80e2008400282c9002258441d5800d25d6106c00a4011800a00441d58021011602041b980f8802300040088625244500460088001000a008400b83a7191a34545ae86ab2c7e0ef2008c001001e04d400280430022004c02d807f0a920184a6640138002188c00282390a92039ca59854b178a4fac2a74011826a0bdc24292e100b6487c013400f80e2005c00682c5000b000400280ed000258840028001001202cc00980a9026a0e8c95a85530052084a002c00500024bac3168533002200640008013002200143168477001e005c0ba4019a6824ad4081401180020014316853325d600442fd86071f9d00460008013026a001431680110c0649fc017847723aa003c0108017045a006401183a907ea153406280ff0262036200cc62d0a6600bc301927f1f9e3e6420d8775091e15ba007c001026a33bcb35400b9c1602d406584f70219001ea5a80ad019613dc0184005800a002495a40058002010c04b82f7000a08f400383a30012517c0054009a7520002003c005047a026400092eb00fe010c04b8213000e006400485330bf6125c1ce82f48013002404f88030b2e1fb4007401980ae050c2999340800f000404b8213000a08f40238099147601fc00386250c4600442a484770ace151c04d81cd0e4a36f406180a100560c6408d4007842601fc0ed80430002186408f8641013e200c3f6810501fa00b2002c0010086025c17b8007000a0e8c02094dd001701c405f80a3027e487c277947d03de0f2407d80df007d0016003800500b6000431292eb0a6617ec2aa8f4f012e084c17b81110129001602d80430002025c038800705ee00149188788800f0004021800b07461a7402d82392c5252d400386ab061d001e277800707c651f2005c05b04720e0400080970426002c31292eb002215242f484770136073439281232295002e00980010086025c109805b04720bdc19c80050fda035cb30866d0906024441a8162800b51e42779407000e002c5b3947d073a51ea000c001000a006408780428033000400282c9005e06e400c8021016215fc3ad834b0e1a1d7c00983a707560e1c20883f70836023a00cc00d00020014164802f037225ac10b80ab00de18843ad80b1017215fc2ca805301d61cec1d186d912aa02141f480e4800b0004164802f008625ac02291ca8003000400280b7007a005c00d802f0372006406280c1027a044c021813912da1004975814d003a01fc1e2950108f2038a00ec32700d21c6c38f938f019a0ce4b164019800a006c2a9803d0002006400e81b527922ef4012807f011a12540414025800a00f400d801702d226cc00292b50079007613f80f709420a5200cc005004a02dc0008043003a034c00c8005005e007403f8089003602743eb402f81ba019200ec01b0aa6001401e822d023a557c08b401b800a008a00cc03b003a03dc039826900ea0ca4100400580020bfc1828005242a06d40d98019006a006c9b38bbd01520344046810a8037006401a8005002e008417f8001006601fc017801b074e4bac0a684a6805f01fc01a8305036606d490a801700420bfc094808d011203443a6920501aa1a3c017847e8067006401a8305000a06d490a82ff000208b408580c501820ce48e4849f0191006e7db879d022500660008019027a000417f8005242a0c140da81b30032006c00b81290232472470580f50a1a4ad403e8b9c803708b409e81008033006c0029215003200ca018d2eb0219006600280170031006e18280050366485417f81b5045a040400b800100620bfc089879d25d600440a34005860a0bfc00080050036154c05480b3047a00a40b480548037006c002830505fe000497585f7027a050409b80450146052c3bd807d017d006e0028043060a0bfc000801b047a4baca2f813d1006002408c8107027e005200dc05b04720024003813b07c616bc20d8078800b00142a2805b000a006c02cc169006d006e002830505fe00047db879d023a044c03140058036001403f830500b2018604081b080b3152c0a2400594760c1417f838106fe4bac3a680050022519c3db81c9100d001604c80050011006e02d8043003608e402c830500c20bfa031c14b026d018611c803701ce11b4052854b27a612ec8548081010e4faca57812c80b34c14013cbd3000e0fa4277401b80b600661c08859270e060c0a483a3073a4d82007c13f0145001600284dd001d000600c800100260bfc1828059004248540d980272792062400d879d0c2a522a013c02700b3010c18282ff0026000400680850bce0184059805880c3086c049405987d2018a000c001003301ac00b807a8003115417f82a90002008400b921500b200d400980610032003414886530009018668690671f0a10bc8194019802e006202cc001004f005c00680130589000618281db05fe0aa422a800d015601c401a80670c36009c9f580610fd61e443cc87190e8a3c4c68e805900024df4a498084804f00d403380ab060a076c0368013010a009c2bb8810812702ac0ed82a9012607b403382130c361fac3c887990e321d1478980f3073e3952039c1af00fd00f605b802500d601cc0538cb3042e2032014c03d0051034e0698028812b02540144083810600a2054c23f0151)) (q (ReplayFast.packedGroup 4 0xd400481890166001c01096290d5604cc057400780b208f2001c001000600bc0078135000e005c10b805f024a000c000800f026a001c00b803d005e01140958284800f00040078003000e008c7cc8120800f000c000800b25d6001c90e800d0a6a1dd47e7400d8002003c09a8003005e011400592eb000e4874002803d0472323401b80e10112524407840078002000c002802f25ae0494000800f026a000c0038017042e021c002802f25ae180c00585e90df603bc08a80bd029e061c024877f1fce158c07f4007800600140008007001600042f480030df6003c09a802f000a00f411c814f0242072c95f8c8c80170004001862c800f008401783ab074e4b5c01c4003800a0004008800d026a000c0108017040e001c31292eb243a591c4be83a70aaa033c09380db1919001e000800d026a000c10380110086005ca5a8007045a4bac0054003801a004c00a8011000a016c51d801b01b60064001401b819601340a280c701e1006600a805b000a106c02881448027005400080130c4618940068135000a4faca5383a70866051200ac0010026188c31280050472005407c80e7296648847374015800a08e4008800100264bac7a7800d026a0bdc9f592d7003e013c47880bd009601dc09791e901cd004e0088005028204ac051400d8022) (q (ReplayFast.packedGroup 1 0x2c010948a8017000400180070c5a4bac0048f4f005e001496b85532652098408487072a0e4f2c01e861101c2024405d868f01d1001e00180050002) (ReplayFast.packedGroup 0 0x9b48001000a000c2a98007005e4bac31692d7279600241308f4f132a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34134 : (runProg 6 (evenMask 217) (s34134,get4 s34134 0) p34134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h38 h44 h76 h78 h86 h88 h90 h100 h102 h108 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u76 76),(R Z7500 u88 88),(R u1 Z3 1)⟩,⟨Z989,Z5462,Z989,Z989⟩,⟨Z2010,Z6410,Z2010,Z2010⟩,⟨(R u63 Z3024 63),(R Z7020 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4740 u76 76),Z7591,(R u100 Z177 100)⟩,⟨Z1274,Z5707,Z1274,Z1274⟩,⟨(R Z2184 u108 108),(R Z6666 u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7110 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4902,(R Z7687 u118 118),(R u1 Z421 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6018 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6798 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,(R Z7209 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),Z5220,(R Z7827 u116 116),(R u79 Z747 79)⟩,⟨(R u100 Z1753 100),Z6183,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2826 63),Z6909,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3746,(R (R Z7317 u88 88) u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4358,(R Z7518 u88 88),(R u65 Z26 65)⟩,⟨(R u86 Z1052 86),Z5508,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u112 Z2064 112),Z6495,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u44 Z3091 44),(R Z7045 u10 10),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z237 65),Z4781,Z7612,(R u65 Z237 65)⟩,⟨Z1303,Z5750,Z1303,Z1303⟩,⟨(R u44 Z2258 44),Z6714,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3291 127),(R Z7128 u10 10),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4958 u76 76),(R Z7716 u118 118),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,Z6063,Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6818,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,Z7228,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5262,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1851 100),(R Z6222 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2883,(R Z6947 u88 88),Z2883,Z2883⟩,⟨Z3823,(R Z7359 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4542,(R Z7538 u88 88),(R u65 Z65 65)⟩,⟨Z1130,(R Z5540 u90 90),Z1130,Z1130⟩,⟨Z2115,(R Z6559 u116 116),Z2115,Z2115⟩,⟨(R u127 Z3154 127),(R Z7070 u10 10),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4815 u90 90),Z7637,(R u79 Z331 79)⟩,⟨Z1389,Z5841,Z1389,Z1389⟩,⟨(R Z2345 u111 111),(R Z6738 u10 10),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3325,(R (R Z7150 u10 10) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z4988 u76 76),Z7753,Z618⟩,⟨(R u78 Z1542 78),(R Z6107 u10 10),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2606 49),Z6841,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3635,Z7251,Z3635,Z3635⟩⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨(R Z1920 u102 102),Z6270,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),Z6972,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3873,(R Z7399 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4684,(R (R Z7562 u88 88) u118 118),(R u65 Z118 65)⟩,⟨Z1190,Z5601,Z1190,Z1190⟩,⟨Z2144,Z6603,Z2144,Z2144⟩,⟨Z3203,(R (R (R Z7093 u10 10) u88 88) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z372,Z4852,Z7660,Z372⟩,⟨Z1406,Z5963,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6762 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3462,Z7176,Z3462,Z3462⟩⟩,⟨⟨(R u78 Z706 78),(R Z5039 u76 76),(R Z7791 u116 116),(R u78 Z706 78)⟩,⟨Z1631,(R Z6143 u10 10),Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R Z6888 u10 10),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3688,Z7282,Z3688,Z3688⟩⟩,⟨⟨Z973,Z5440,Z973,Z973⟩,⟨(R u38 Z1939 38),(R Z6354 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2989,Z6997,Z2989,Z2989⟩,⟨Z4006,Z7462,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4116 u76 76),(R Z7504 u88 88),(R u1 Z7 1)⟩,⟨Z999,Z5487,Z999,Z999⟩,⟨(R Z2025 u111 111),(R Z6438 u116 116),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z3049 127),(R Z7031 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4746 u76 76),Z7596,(R u100 Z186 100)⟩,⟨(R Z1283 u90 90),Z5730,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2189,(R Z6690 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3256 127),(R (R Z7115 u10 10) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4924 u76 76),(R Z7694 u116 116),(R u65 Z434 65)⟩,⟨Z1452,Z6026,Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3525,(R Z7214 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),(R Z5227 u90 90),(R Z7831 u116 116),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z6194,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6915 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,(R Z7329 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4410 u90 90),(R Z7523 u88 88),(R u65 Z31 65)⟩,⟨(R u86 Z1059 86),(R Z5519 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u112 Z2076 112),(R Z6526 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3119 u116 116),(R (R Z7050 u10 10) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z247,Z4800,Z7619,Z247⟩,⟨Z1341,Z5818,Z1341,Z1341⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6719,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3295 127),(R Z7133 u10 10),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4964 u76 76),(R (R Z7730 u116 116) u118 118),(R u15 Z525 15)⟩,⟨Z1501,Z6075,Z1501,Z1501⟩,⟨(R u49 Z2547 49),(R Z6826 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,(R Z7236 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R Z885 u22 22),Z5267,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6230,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6951 u88 88),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3830,Z7370,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4624,(R (R Z7544 u88 88) u118 118),(R u65 Z69 65)⟩,⟨Z1154,(R Z5564 u90 90),Z1154,Z1154⟩,⟨Z2125,Z6567,Z2125,Z2125⟩,⟨(R u127 Z3165 127),(R (R Z7079 u10 10) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4821 u90 90),Z7642,(R u79 Z341 79)⟩,⟨Z1394,Z5851,Z1394,Z1394⟩,⟨Z2354,(R Z6742 u10 10),Z2354,Z2354⟩,⟨Z3352,(R Z7157 u10 10),Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z5001 u76 76),(R Z7763 u116 116),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6117 u10 10),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6860 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,Z7256,Z3642,Z3642⟩⟩,⟨⟨Z951,Z5312,Z951,Z951⟩,⟨(R u38 Z1927 38),Z6290,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2958 113),Z6976,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3878,(R Z7404 u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4700,(R (R Z7566 u88 88) u118 118),(R u65 Z129 65)⟩,⟨Z1200,Z5629,Z1200,Z1200⟩,⟨Z2153,(R Z6622 u118 118),Z2153,Z2153⟩,⟨(R Z3224 u118 118),(R Z7097 u10 10),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z377,Z4857,Z7666,Z377⟩,⟨Z1410,Z5979,Z1410,Z1410⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6768,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3488,(R Z7185 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z716 78),(R Z5045 u76 76),(R Z7800 u116 116),(R u78 Z716 78)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6155 u10 10),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2743 113),(R Z6892 u10 10),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3704,(R (R Z7290 u116 116) u118 118),Z3704,Z3704⟩⟩,⟨⟨Z977,Z5446,Z977,Z977⟩,⟨(R u38 Z1943 38),(R Z6367 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2994,Z7002,Z2994,Z2994⟩,⟨Z4030,(R Z7472 u118 118),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R (R Z7509 u88 88) u116 116),(R u1 Z15 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5492,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2030,Z6446,Z2030,Z2030⟩,⟨(R u127 Z3057 127),(R Z7036 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4769,Z7601,(R u1 Z211 1)⟩,⟨Z1289,Z5736,Z1289,Z1289⟩,⟨(R (R Z2236 u108 108) u111 111),Z6699,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7119 u10 10),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4931 u76 76),(R Z7703 u118 118),(R u65 Z446 65)⟩,⟨Z1479,Z6034,Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6809,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3546,Z7218,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z764 15),Z5239,(R (R Z7840 u116 116) u118 118),(R u15 Z764 15)⟩,⟨Z1791,Z6202,Z1791,Z1791⟩,⟨Z2859,Z6925,Z2859,Z2859⟩,⟨Z3793,Z7336,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,(R (R Z7529 u88 88) u118 118),(R u1 Z38 1)⟩,⟨(R u86 Z1110 86),(R Z5529 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2104,Z6538,Z2104,Z2104⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7056 u10 10),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u86 Z285 86),Z4806,Z7629,(R u86 Z285 86)⟩,⟨Z1369,Z5823,Z1369,Z1369⟩,⟨Z2318,(R Z6728 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3299 127),(R Z7138 u10 10),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4971 u76 76) u90 90),Z7744,(R u79 Z555 79)⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z6090 u116 116),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u49 Z2551 49),Z6830,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,Z7241,Z3615,Z3615⟩⟩,⟨⟨(R Z889 u22 22),Z5291,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1874 38),Z6242,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2912,(R (R Z6956 u88 88) u116 116),Z2912,Z2912⟩,⟨Z3843,(R Z7380 u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z88,Z4646,(R (R Z7549 u88 88) u116 116),Z88⟩,⟨Z1174,(R Z5571 u90 90),Z1174,Z1174⟩,⟨Z2134,Z6579,Z2134,Z2134⟩,⟨Z3194,(R (R Z7084 u10 10) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z349,Z4827,Z7646,Z349⟩,⟨Z1398,Z5860,Z1398,Z1398⟩,⟨(R u112 Z2375 112),(R Z6747 u10 10),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,(R Z7162 u10 10),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z5007 u76 76),(R Z7767 u116 116),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6123 u10 10),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z6873,Z2665,Z2665⟩,⟨Z3651,(R Z7269 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z964,(R Z5424 u90 90),Z964,Z964⟩,⟨(R u38 Z1931 38),Z6302,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2975,Z6981,Z2975,Z2975⟩,⟨Z3886,Z7422,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z146,Z4724,Z7577,Z146⟩,⟨(R Z1205 u22 22),Z5656,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2170,Z6639,Z2170,Z2170⟩,⟨(R Z3229 u118 118),(R Z7101 u10 10),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z383,Z4881,(R Z7671 u118 118),Z383⟩,⟨Z1414,Z5995,Z1414,Z1414⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R Z6777 u118 118),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨Z3495,(R Z7200 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5055 u76 76),(R Z7806 u118 118),(R (R u78 Z720 78) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6163 u10 10) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,(R Z6897 u10 10),Z2755,Z2755⟩,⟨Z3727,(R Z7304 u116 116),Z3727,Z3727⟩⟩,⟨⟨Z981,Z5451,Z981,Z981⟩,⟨Z1978,(R Z6386 u88 88),Z1978,Z1978⟩,⟨Z3005,Z7010,Z3005,Z3005⟩,⟨(R Z4054 u76 76),(R Z7490 u88 88),(R Z4054 u76 76),(R Z4054 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R Z7513 u88 88),(R u65 Z21 65)⟩,⟨Z1023,Z5500,Z1023,Z1023⟩,⟨(R u38 Z2046 38),Z6458,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3071,(R Z7041 u10 10),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z226 65),Z4773,Z7605,(R u65 Z226 65)⟩,⟨Z1295,Z5742,Z1295,Z1295⟩,⟨(R Z2241 u111 111),(R Z6707 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3268 63),(R Z7124 u10 10),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4952 u76 76) u90 90),(R Z7710 u118 118),(R u65 Z452 65)⟩,⟨Z1491,(R Z6046 u88 88),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6814,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3557,Z7223,Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5250,(R Z7851 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1800 100),Z6210,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2875,Z6939,Z2875,Z2875⟩,⟨Z3799,Z7354,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4464,(R Z7533 u88 88),(R u1 Z45 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5535 u90 90),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2109,Z6547,Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R (R Z7065 u10 10) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4811,Z7633,(R u15 Z308 15)⟩,⟨Z1376,Z5836,Z1376,Z1376⟩,⟨Z2329,(R (R Z6734 u10 10) u88 88),Z2329,Z2329⟩,⟨Z3320,(R Z7144 u10 10),Z3320,Z3320⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4977 u76 76) u90 90),Z7748,(R u44 Z574 44)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6099,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6835,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3619,(R Z7246 u118 118),Z3619,Z3619⟩⟩,⟨⟨Z917,Z5296,Z917,Z917⟩,⟨Z1913,Z6255,Z1913,Z1913⟩,⟨(R u113 Z2940 113),Z6961,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3854,(R Z7393 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4664,(R (R Z7554 u88 88) u116 116),(R u1 Z104 1)⟩,⟨(R Z1180 u88 88),(R Z5579 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2138 44),(R Z6594 u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3198,(R (R Z7088 u10 10) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z365,Z4842,Z7651,Z365⟩,⟨Z1402,Z5955,Z1402,Z1402⟩,⟨(R u78 Z2384 78),Z6753,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3397,(R (R (R Z7170 u10 10) u116 116) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z702 78),(R Z5029 u76 76),Z7775,(R u78 Z702 78)⟩,⟨Z1627,(R Z6134 u10 10),Z1627,Z1627⟩,⟨(R Z2671 u36 36),(R Z6883 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3682,(R Z7276 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z969,(R Z5430 u90 90),Z969,Z969⟩,⟨(R u38 Z1935 38),(R Z6338 u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2984,(R Z6989 u116 116),Z2984,Z2984⟩,⟨Z3990,Z7446,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4736 u76 76),Z7587,(R Z165 u36 36)⟩,⟨Z1259,Z5690,Z1259,Z1259⟩,⟨Z2180,Z6651,Z2180,Z2180⟩,⟨(R u63 Z3241 63),(R Z7106 u10 10),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4888,Z7677,(R (R Z404 u80 80) u88 88)⟩,⟨Z1438,Z6006,Z1438,Z1438⟩,⟨(R u49 Z2514 49),(R Z6794 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3501,(R Z7205 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z728 15),Z5211,(R Z7816 u116 116),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),Z6901,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3735,(R Z7310 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z985,Z5457,Z985,Z985⟩,⟨Z2004,(R Z6399 u88 88),Z2004,Z2004⟩,⟨(R Z3015 u90 90),Z7015,(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z4092 u76 76),(R Z7495 u88 88),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4110 u76 76),(R Z7501 u88 88),(R u1 Z4 1)⟩,⟨Z990,Z5463,Z990,Z990⟩,⟨Z2015,Z6411,Z2015,Z2015⟩,⟨(R u63 Z3025 63),Z7021,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z179,(R Z4743 u76 76),Z7593,Z179⟩,⟨Z1277,Z5725,Z1277,Z1277⟩,⟨(R Z2185 u108 108),(R Z6667 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3252 127),(R Z7111 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4903,Z7689,(R u1 Z424 1)⟩,⟨(R Z1445 u76 76),(R Z6019 u116 116),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2526 113),(R Z6799 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,(R Z7211 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),Z5221,(R Z7828 u118 118),(R u79 Z748 79)⟩,⟨(R u100 Z1754 100),Z6186,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 Z2840 127),Z6910,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3749,(R (R Z7318 u88 88) u118 118),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4362,(R (R Z7519 u88 88) u116 116),(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R Z5510 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u112 Z2065 112),Z6507,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3101,(R Z7046 u10 10),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z238 65),Z4782,Z7614,(R u65 Z238 65)⟩,⟨Z1306,Z5751,Z1306,Z1306⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6715,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3292 127),(R Z7129 u10 10),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z512,(R Z4959 u76 76),Z7717,Z512⟩,⟨Z1497,Z6067,Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z6819,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3577,Z7231,Z3577,Z3577⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5263,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1857 100),(R Z6223 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2884,(R Z6948 u88 88),Z2884,Z2884⟩,⟨Z3826,(R Z7360 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4546,(R Z7539 u88 88),(R u65 Z66 65)⟩,⟨Z1141,(R Z5541 u90 90),Z1141,Z1141⟩,⟨Z2116,(R Z6562 u118 118),Z2116,Z2116⟩,⟨(R u127 Z3162 127),(R Z7071 u10 10),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4818 u90 90),Z7639,(R u79 Z334 79)⟩,⟨Z1390,Z5842,Z1390,Z1390⟩,⟨(R Z2347 u111 111),(R Z6739 u10 10),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3327,(R Z7151 u10 10),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z630 15),(R Z4989 u76 76),Z7755,(R u15 Z630 15)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6110 u10 10),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u49 Z2610 49),(R Z6845 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3637,Z7253,Z3637,Z3637⟩⟩,⟨⟨Z948,Z5306,Z948,Z948⟩,⟨(R Z1922 u102 102),Z6278,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),Z6973,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3874,(R Z7400 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R Z7563 u88 88),(R u65 Z126 65)⟩,⟨Z1191,Z5605,Z1191,Z1191⟩,⟨(R u44 Z2147 44),Z6615,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3210,(R (R Z7094 u10 10) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z374,Z4853,Z7663,Z374⟩,⟨Z1407,Z5966,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6763,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,Z7177,Z3463,Z3463⟩⟩,⟨⟨(R u78 Z707 78),(R Z5040 u76 76),(R Z7795 u116 116),(R u78 Z707 78)⟩,⟨Z1645,(R Z6146 u10 10),Z1645,Z1645⟩,⟨(R u49 Z2719 49),(R Z6889 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,(R Z7287 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z974,Z5441,Z974,Z974⟩,⟨(R u38 Z1940 38),(R Z6362 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2990,(R Z6998 u116 116),Z2990,Z2990⟩,⟨Z4018,Z7467,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4120 u76 76),(R Z7505 u88 88),(R u1 Z8 1)⟩,⟨Z1004,Z5488,Z1004,Z1004⟩,⟨(R Z2027 u111 111),(R Z6439 u116 116),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3050 127),(R Z7032 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4748 u76 76),Z7597,(R Z188 u76 76)⟩,⟨(R Z1285 u90 90),Z5731,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2191 44),(R Z6691 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3257 127),(R (R Z7116 u10 10) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4926 u76 76),(R Z7695 u118 118),(R u65 Z437 65)⟩,⟨Z1470,Z6027,Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,Z7215,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),(R Z5232 u90 90),(R Z7832 u118 118),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),Z6195,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6918 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,Z7331,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4414 u90 90),(R Z7524 u88 88),(R u65 Z34 65)⟩,⟨Z1075,(R Z5520 u90 90),Z1075,Z1075⟩,⟨Z2083,(R Z6527 u118 118),Z2083,Z2083⟩,⟨(R Z3120 u108 108),(R (R Z7051 u10 10) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4801,(R Z7620 u116 116),(R (R Z268 u14 14) u22 22)⟩,⟨Z1343,Z5820,Z1343,Z1343⟩,⟨Z2295,Z6720,Z2295,Z2295⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7134 u10 10) u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4965 u76 76),(R Z7731 u116 116),(R u15 Z531 15)⟩,⟨Z1504,Z6079,Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R Z6827 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3602,Z7237,Z3602,Z3602⟩⟩,⟨⟨(R Z886 u22 22),Z5285,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6231,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6952 u88 88),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3831,(R Z7375 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4638,(R Z7545 u88 88),(R u65 Z70 65)⟩,⟨Z1167,(R Z5565 u90 90),Z1167,Z1167⟩,⟨Z2130,Z6571,Z2130,Z2130⟩,⟨(R u127 Z3166 127),(R Z7081 u10 10),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4823 u90 90),Z7643,(R u79 Z343 79)⟩,⟨Z1395,Z5852,Z1395,Z1395⟩,⟨(R u38 Z2356 38),(R Z6744 u10 10),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3355,(R Z7159 u10 10),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z5004 u76 76),(R Z7764 u118 118),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6118 u10 10),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6862,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,(R Z7262 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z952,(R Z5418 u90 90),Z952,Z952⟩,⟨(R u38 Z1928 38),Z6291,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2961,Z6978,Z2961,Z2961⟩,⟨Z3881,(R (R Z7408 u88 88) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4704,Z7567,(R u65 Z130 65)⟩,⟨Z1201,Z5635,Z1201,Z1201⟩,⟨Z2167,(R Z6623 u118 118),Z2167,Z2167⟩,⟨(R Z3225 u118 118),(R Z7098 u10 10),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z378,Z4858,Z7667,Z378⟩,⟨Z1411,Z5990,Z1411,Z1411⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),Z6769,(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨Z3489,(R Z7186 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z717 78),(R Z5046 u76 76),(R Z7801 u118 118),(R u78 Z717 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6158 u10 10) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6893 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3706,(R Z7291 u116 116),Z3706,Z3706⟩⟩,⟨⟨Z978,Z5447,Z978,Z978⟩,⟨(R u38 Z1944 38),(R Z6370 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2997,(R Z7006 u116 116),Z2997,Z2997⟩,⟨Z4038,Z7473,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4250,(R (R Z7510 u88 88) u118 118),(R u1 Z18 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5493,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z2033 38),Z6450,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3061 127),(R Z7037 u10 10),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4770 u90 90),(R Z7602 u116 116),(R u1 Z213 1)⟩,⟨Z1290,Z5737,Z1290,Z1290⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6702 u116 116) u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3264,(R Z7120 u10 10),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z447 65),(R Z4934 u76 76),Z7705,(R u65 Z447 65)⟩,⟨Z1480,Z6035,Z1480,Z1480⟩,⟨(R u113 Z2535 113),Z6810,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3547,Z7219,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z766 15),Z5244,(R Z7842 u118 118),(R u15 Z766 15)⟩,⟨(R u100 Z1796 100),Z6203,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2860,(R Z6929 u116 116),Z2860,Z2860⟩,⟨Z3794,(R Z7340 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R Z7530 u88 88),(R u1 Z39 1)⟩,⟨(R u86 Z1119 86),(R Z5530 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2105,Z6539,Z2105,Z2105⟩,⟨Z3124,(R Z7057 u10 10),Z3124,Z3124⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4807,(R (R Z7630 u116 116) u118 118),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1370,Z5830,Z1370,Z1370⟩,⟨Z2319,Z6730,Z2319,Z2319⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7141 u10 10),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4972 u76 76) u90 90),(R Z7745 u116 116),(R u79 Z556 79)⟩,⟨(R u86 Z1528 86),(R Z6091 u116 116),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2575 113),Z6831,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3616,Z7242,Z3616,Z3616⟩⟩,⟨⟨(R u86 Z902 86),Z5292,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u38 Z1875 38),Z6246,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2920 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,(R Z7381 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4648,(R (R Z7550 u88 88) u118 118),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R Z5574 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z6587,Z2135,Z2135⟩,⟨Z3195,(R (R Z7085 u10 10) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z353,Z4835,Z7648,Z353⟩,⟨Z1399,Z5862,Z1399,Z1399⟩,⟨(R u112 Z2377 112),Z6748,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7167 u10 10) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z658 79),(R Z5009 u76 76),(R Z7768 u118 118),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6126 u10 10),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6878 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3661,(R Z7270 u118 118),Z3661,Z3661⟩⟩,⟨⟨Z965,(R Z5425 u90 90),Z965,Z965⟩,⟨(R u38 Z1932 38),Z6310,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2977,Z6982,Z2977,Z2977⟩,⟨(R Z3974 u76 76),Z7424,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z152,Z4726,Z7578,Z152⟩,⟨(R Z1208 u22 22),Z5660,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2171,(R Z6642 u116 116),Z2171,Z2171⟩,⟨(R u63 Z3234 63),(R Z7103 u10 10),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z392,Z4883,Z7672,Z392⟩,⟨Z1425,Z5998,Z1425,Z1425⟩,⟨(R u49 Z2509 49),Z6778,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R Z7202 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z5056 u76 76),(R Z7812 u116 116),(R (R u78 Z721 78) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6166 u10 10),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2756 38),(R (R Z6898 u10 10) u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3729,(R Z7307 u88 88),Z3729,Z3729⟩⟩,⟨⟨Z982,Z5452,Z982,Z982⟩,⟨Z1999,(R (R Z6390 u88 88) u116 116),Z1999,Z1999⟩,⟨Z3012,Z7012,Z3012,Z3012⟩,⟨(R Z4062 u76 76),(R Z7491 u88 88),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R Z7514 u88 88),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),Z5502,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6466,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u44 Z3085 44),(R Z7042 u10 10),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4777,Z7608,(R u65 Z227 65)⟩,⟨Z1297,Z5744,Z1297,Z1297⟩,⟨(R u44 Z2245 44),(R Z6710 u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3269 63),(R (R Z7125 u10 10) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z455,(R Z4953 u76 76),Z7711,Z455⟩,⟨Z1493,Z6051,Z1493,Z1493⟩,⟨(R u113 Z2540 113),(R Z6815 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3563,(R Z7224 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5255,(R (R Z7852 u116 116) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z6211,Z1817,Z1817⟩,⟨Z2878,(R Z6943 u116 116),Z2878,Z2878⟩,⟨Z3800,Z7355,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4502,(R Z7535 u88 88),(R u65 Z62 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5536 u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2110,Z6554,Z2110,Z2110⟩,⟨(R u127 Z3151 127),(R (R Z7066 u10 10) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4812,Z7634,(R u15 Z309 15)⟩,⟨Z1381,Z5837,Z1381,Z1381⟩,⟨Z2330,(R Z6735 u10 10),Z2330,Z2330⟩,⟨Z3322,(R Z7146 u10 10),Z3322,Z3322⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4978 u76 76) u90 90),Z7750,(R u44 Z583 44)⟩,⟨(R u86 Z1535 86),(R Z6102 u10 10),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2594,(R Z6836 u116 116),Z2594,Z2594⟩,⟨Z3620,Z7247,Z3620,Z3620⟩⟩,⟨⟨Z922,Z5297,Z922,Z922⟩,⟨Z1917,Z6258,Z1917,Z1917⟩,⟨(R u113 Z2943 113),(R Z6968 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3861,(R (R Z7395 u116 116) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4668,(R (R Z7555 u88 88) u118 118),(R u65 Z115 65)⟩,⟨Z1187,(R Z5584 u90 90),Z1187,Z1187⟩,⟨(R u44 Z2139 44),(R Z6595 u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3199,(R (R Z7089 u10 10) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z366,Z4846,Z7653,Z366⟩,⟨Z1403,(R Z5958 u10 10),Z1403,Z1403⟩,⟨(R u112 Z2386 112),Z6755,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R (R Z7171 u10 10) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z703 78),(R Z5033 u76 76),(R Z7779 u116 116),(R u78 Z703 78)⟩,⟨Z1628,(R Z6135 u10 10),Z1628,Z1628⟩,⟨(R Z2672 u36 36),(R Z6884 u10 10),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3683,Z7277,Z3683,Z3683⟩⟩,⟨⟨Z970,Z5432,Z970,Z970⟩,⟨(R u38 Z1936 38),(R Z6342 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2986,(R Z6990 u118 118),Z2986,Z2986⟩,⟨(R Z3994 u90 90),(R Z7450 u116 116),(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4737 u76 76) u90 90),Z7588,(R Z166 u36 36)⟩,⟨Z1260,Z5692,Z1260,Z1260⟩,⟨Z2181,Z6659,Z2181,Z2181⟩,⟨(R u63 Z3247 63),(R Z7107 u10 10),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4891,(R Z7683 u118 118),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6007,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),(R Z6795 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3505,(R Z7206 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z731 15),Z5215,(R Z7817 u118 118),(R u15 Z731 15)⟩,⟨Z1712,Z6174,Z1712,Z1712⟩,⟨Z2806,(R Z6903 u88 88),Z2806,Z2806⟩,⟨Z3739,(R Z7312 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z986,Z5458,Z986,Z986⟩,⟨Z2006,Z6402,Z2006,Z2006⟩,⟨(R Z3016 u90 90),Z7016,(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z4096 u76 76),(R Z7497 u88 88),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4112 u76 76),(R Z7502 u88 88),(R u1 Z5 1)⟩,⟨Z995,Z5481,Z995,Z995⟩,⟨Z2016,Z6414,Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R Z7024 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4744 u76 76),(R Z7594 u116 116),(R u100 Z180 100)⟩,⟨Z1280,Z5727,Z1280,Z1280⟩,⟨(R Z2186 u108 108),Z6670,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7112 u10 10),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4922 u76 76),Z7690,(R u1 Z426 1)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6022 u118 118),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),(R Z6800 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R (R Z7212 u88 88) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R Z5222 u90 90),Z7829,(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),Z6187,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2841 127),Z6913,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3756,(R Z7319 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4366,(R (R Z7520 u88 88) u118 118),(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R Z5514 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6519,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3110,(R Z7047 u10 10),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z239 65),Z4783,(R Z7615 u116 116),(R u65 Z239 65)⟩,⟨(R Z1311 u10 10),Z5752,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6717 u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7130 u10 10),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4961 u76 76),(R Z7727 u116 116),(R u15 Z518 15)⟩,⟨Z1499,Z6070,Z1499,Z1499⟩,⟨(R u49 Z2545 49),Z6822,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3579,Z7234,Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5265,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z6226 u118 118),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2885,(R Z6949 u88 88),Z2885,Z2885⟩,⟨Z3827,Z7361,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4550,(R Z7542 u88 88),(R u65 Z67 65)⟩,⟨Z1142,(R Z5561 u90 90),Z1142,Z1142⟩,⟨Z2119,(R Z6563 u118 118),Z2119,Z2119⟩,⟨(R u127 Z3163 127),(R Z7072 u10 10),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4819 u90 90),(R Z7640 u116 116),(R u79 Z335 79)⟩,⟨Z1392,Z5844,Z1392,Z1392⟩,⟨Z2348,(R Z6740 u10 10),Z2348,Z2348⟩,⟨Z3328,(R (R Z7155 u10 10) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),(R Z4991 u76 76),(R Z7757 u118 118),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6114 u10 10) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6853 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,(R Z7254 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z949,Z5310,Z949,Z949⟩,⟨Z1923,(R Z6282 u116 116),Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6974,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3875,(R Z7401 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4692,(R (R (R Z7564 u88 88) u116 116) u118 118),(R u65 Z127 65)⟩,⟨Z1192,Z5606,Z1192,Z1192⟩,⟨(R u44 Z2148 44),(R Z6618 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3216,(R Z7095 u10 10),Z3216,Z3216⟩⟩,⟨⟨Z375,Z4854,(R Z7664 u116 116),Z375⟩,⟨Z1408,Z5970,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6765 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,Z7178,Z3465,Z3465⟩⟩,⟨⟨(R u78 Z714 78),(R Z5041 u76 76),(R Z7796 u118 118),(R u78 Z714 78)⟩,⟨(R Z1655 u80 80),(R Z6147 u10 10),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2738 113),(R Z6890 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3699,(R Z7288 u118 118),Z3699,Z3699⟩⟩,⟨⟨Z975,Z5442,Z975,Z975⟩,⟨(R u38 Z1941 38),(R Z6363 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2991,(R Z6999 u118 118),Z2991,Z2991⟩,⟨Z4022,Z7470,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4210,(R Z7506 u88 88),(R u1 Z9 1)⟩,⟨Z1010,Z5489,Z1010,Z1010⟩,⟨(R Z2028 u111 111),(R Z6442 u118 118),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z3051 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z194,(R Z4749 u76 76),Z7598,Z194⟩,⟨(R Z1286 u90 90),Z5732,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,(R Z6694 u118 118),Z2230,Z2230⟩,⟨(R u127 Z3259 127),(R Z7117 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4929 u76 76),Z7696,(R u65 Z440 65)⟩,⟨Z1471,(R Z6030 u10 10),Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6805 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3542,Z7216,Z3542,Z3542⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5233 u90 90),(R Z7837 u116 116),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1788 u36 36),Z6198,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),Z6920,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,Z7332,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z35,(R Z4416 u90 90),(R Z7527 u88 88),Z35⟩,⟨(R u86 Z1107 86),(R Z5521 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2084,Z6534,Z2084,Z2084⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7052 u10 10),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u86 Z276 86),Z4802,Z7622,(R u86 Z276 86)⟩,⟨Z1364,Z5821,Z1364,Z1364⟩,⟨Z2300,Z6721,Z2300,Z2300⟩,⟨(R u127 Z3297 127),(R (R Z7135 u10 10) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4966 u76 76) u90 90),Z7741,(R u79 Z550 79)⟩,⟨Z1507,Z6087,Z1507,Z1507⟩,⟨(R u49 Z2549 49),Z6828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,Z7239,Z3613,Z3613⟩⟩,⟨⟨(R Z887 u22 22),Z5289,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1871,Z6234,Z1871,Z1871⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6953 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3832,Z7377,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4640,(R Z7546 u88 88),(R u65 Z71 65)⟩,⟨Z1168,(R Z5569 u90 90),Z1168,Z1168⟩,⟨Z2131,Z6574,Z2131,Z2131⟩,⟨Z3175,(R (R Z7082 u10 10) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),(R Z4824 u90 90),Z7644,(R u79 Z344 79)⟩,⟨Z1396,Z5855,Z1396,Z1396⟩,⟨(R u38 Z2365 38),(R (R Z6745 u10 10) u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3357,(R (R Z7160 u10 10) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z5005 u76 76),Z7765,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6119 u10 10),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6866 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,(R Z7263 u118 118),Z3647,Z3647⟩⟩,⟨⟨Z953,(R Z5419 u90 90),Z953,Z953⟩,⟨(R u38 Z1929 38),(R Z6294 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2965,(R Z6979 u116 116),Z2965,Z2965⟩,⟨Z3884,(R Z7410 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z139,Z4708,Z7568,Z139⟩,⟨Z1202,Z5636,Z1202,Z1202⟩,⟨Z2168,Z6627,Z2168,Z2168⟩,⟨(R Z3227 u118 118),(R Z7099 u10 10),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z379,Z4876,Z7669,Z379⟩,⟨Z1412,Z5991,Z1412,Z1412⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z6772,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨Z3491,Z7192,Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z5049 u76 76),Z7802,(R (R u78 Z718 78) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6159 u10 10) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6894 u10 10),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3725,(R Z7292 u118 118),Z3725,Z3725⟩⟩,⟨⟨Z979,Z5448,Z979,Z979⟩,⟨(R u38 Z1948 38),(R Z6375 u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z3002,Z7008,Z3002,Z3002⟩,⟨Z4042,(R Z7488 u118 118),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4314 u90 90),(R Z7511 u88 88),(R u65 Z19 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5496,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z2034 38),Z6454,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3062 127),(R (R Z7039 u10 10) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4771,(R Z7603 u118 118),(R u65 Z221 65)⟩,⟨Z1292,Z5740,Z1292,Z1292⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6703 u116 116) u118 118),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3265 63),(R Z7121 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4935 u76 76),Z7708,(R u65 Z449 65)⟩,⟨Z1482,Z6038,Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6811,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3551,Z7220,Z3551,Z3551⟩⟩,⟨⟨Z811,Z5245,(R (R Z7849 u116 116) u118 118),Z811⟩,⟨(R u100 Z1798 100),Z6206,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2871,(R Z6930 u118 118),Z2871,Z2871⟩,⟨Z3795,(R Z7341 u118 118),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4458,(R Z7531 u88 88),(R u1 Z41 1)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5531 u90 90),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2107,Z6542,Z2107,Z2107⟩,⟨(R u63 Z3127 63),(R Z7058 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4808,(R Z7631 u116 116),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1371,Z5831,Z1371,Z1371⟩,⟨Z2321,(R Z6731 u10 10),Z2321,Z2321⟩,⟨Z3317,(R (R Z7142 u10 10) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4974 u76 76) u90 90),(R Z7746 u118 118),(R u79 Z557 79)⟩,⟨(R u78 Z1529 78),(R Z6094 u118 118),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2576 113),Z6832,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3617,Z7244,Z3617,Z3617⟩⟩,⟨⟨(R u86 Z903 86),Z5293,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1897,Z6250,Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z6958 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3848,Z7382,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4652,(R Z7551 u88 88),(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R Z5575 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,(R Z6590 u116 116),Z2136,Z2136⟩,⟨Z3196,(R (R Z7086 u10 10) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z354,Z4836,(R Z7649 u116 116),Z354⟩,⟨Z1400,Z5872,Z1400,Z1400⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6750 u88 88),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3394,(R (R Z7168 u10 10) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z659 79),(R Z5010 u76 76),Z7769,(R u79 Z659 79)⟩,⟨Z1606,(R Z6130 u10 10),Z1606,Z1606⟩,⟨Z2669,(R (R Z6881 u116 116) u118 118),Z2669,Z2669⟩,⟨Z3672,Z7274,Z3672,Z3672⟩⟩,⟨⟨Z966,(R Z5428 u90 90),Z966,Z966⟩,⟨(R u38 Z1933 38),Z6311,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2978,Z6984,Z2978,Z2978⟩,⟨(R Z3976 u76 76),Z7427,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z158,Z4732,Z7582,Z158⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨Z2172,(R Z6643 u116 116),Z2172,Z2172⟩,⟨(R u63 Z3237 63),(R (R Z7104 u10 10) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4886,Z7674,(R (R Z400 u80 80) u88 88)⟩,⟨Z1427,Z5999,Z1427,Z1427⟩,⟨(R u49 Z2510 49),Z6782,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R Z7203 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z5208 u90 90),(R Z7813 u118 118),(R (R u78 Z723 78) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6167 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2761 38),(R (R Z6899 u10 10) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3730,(R Z7308 u88 88),Z3730,Z3730⟩⟩,⟨⟨Z983,Z5453,Z983,Z983⟩,⟨Z2001,(R (R Z6394 u88 88) u118 118),Z2001,Z2001⟩,⟨(R Z3013 u90 90),(R Z7013 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z4072 u76 76),(R Z7492 u88 88),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4342,(R Z7515 u88 88),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),Z5506,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u100 Z2062 100),Z6470,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3086,(R Z7043 u10 10),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z232 65),Z4778,(R Z7609 u116 116),(R u65 Z232 65)⟩,⟨Z1299,Z5745,Z1299,Z1299⟩,⟨(R u44 Z2246 44),(R Z6711 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3271 63),(R (R Z7126 u10 10) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4954 u76 76),Z7714,(R u78 Z492 78)⟩,⟨Z1494,Z6054,Z1494,Z1494⟩,⟨Z2541,(R Z6816 u118 118),Z2541,Z2541⟩,⟨Z3566,Z7226,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5260,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1845 100),Z6218,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2880,(R Z6944 u118 118),Z2880,Z2880⟩,⟨Z3811,Z7356,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4522,(R (R Z7536 u88 88) u116 116),(R u65 Z63 65)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5537 u90 90),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2112,Z6555,Z2112,Z2112⟩,⟨(R u127 Z3152 127),(R Z7067 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4813 u90 90),Z7635,(R u15 Z320 15)⟩,⟨Z1382,Z5838,Z1382,Z1382⟩,⟨(R Z2343 u111 111),(R Z6736 u10 10),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3323,(R Z7148 u10 10),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z585 44),(R Z4980 u76 76),(R Z7751 u116 116),(R u44 Z585 44)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z6103 u10 10),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R u49 Z2597 49),(R Z6837 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3632,Z7249,Z3632,Z3632⟩⟩,⟨⟨Z939,Z5300,Z939,Z939⟩,⟨(R Z1918 u102 102),Z6262,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6969 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3866,(R Z7396 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4672,(R Z7556 u88 88),(R u65 Z116 65)⟩,⟨Z1188,(R Z5585 u90 90),Z1188,Z1188⟩,⟨Z2141,Z6598,Z2141,Z2141⟩,⟨Z3200,(R (R Z7091 u10 10) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z369,Z4848,(R Z7657 u116 116),Z369⟩,⟨Z1404,(R Z5959 u10 10),Z1404,Z1404⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6757,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3403,(R (R Z7172 u10 10) u118 118),Z3403,Z3403⟩⟩,⟨⟨(R u78 Z704 78),(R Z5034 u76 76),Z7781,(R u78 Z704 78)⟩,⟨Z1629,(R Z6138 u10 10),Z1629,Z1629⟩,⟨(R Z2673 u36 36),(R Z6885 u10 10),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3684,Z7279,Z3684,Z3684⟩⟩,⟨⟨Z971,Z5436,Z971,Z971⟩,⟨(R u38 Z1937 38),Z6346,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2987,Z6993,Z2987,Z2987⟩,⟨Z3998,(R Z7451 u118 118),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4738 u76 76),Z7589,(R Z167 u36 36)⟩,⟨Z1261,Z5705,Z1261,Z1261⟩,⟨Z2182,(R Z6662 u116 116),Z2182,Z2182⟩,⟨(R u127 Z3248 127),(R Z7108 u10 10),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,Z4892,Z7684,Z406⟩,⟨(R Z1442 u90 90),Z6014,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2518 49),(R Z6796 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3506,(R Z7207 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z732 15),Z5216,(R Z7820 u116 116),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),(R Z6178 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2814 63),Z6905,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3742,(R Z7313 u88 88),Z3742,Z3742⟩⟩,⟨⟨Z987,Z5459,Z987,Z987⟩,⟨Z2007,Z6407,Z2007,Z2007⟩,⟨(R Z3017 u90 90),Z7018,(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R Z4098 u76 76),(R (R Z7498 u88 88) u116 116),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4114 u76 76),(R Z7503 u88 88),(R u1 Z6 1)⟩,⟨Z998,Z5486,Z998,Z998⟩,⟨(R Z2024 u111 111),Z6426,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3045 127),(R Z7025 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4745 u76 76),(R Z7595 u118 118),(R u100 Z183 100)⟩,⟨(R Z1282 u90 90),Z5729,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2188 u108 108),Z6671,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7114 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4923 u76 76) u90 90),Z7693,(R Z429 u10 10)⟩,⟨Z1447,(R Z6023 u118 118),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6802 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,(R (R Z7213 u88 88) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R Z5224 u90 90),(R (R Z7830 u116 116) u118 118),(R u79 Z751 79)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R Z6914 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,Z7322,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4378 u90 90),(R Z7521 u88 88),(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),(R Z5518 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6523 u116 116),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7049 u10 10),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z244,(R Z4799 u90 90),Z7617,Z244⟩,⟨(R Z1314 u10 10),Z5817,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6718,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3294 127),(R Z7131 u10 10),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4963 u76 76),(R Z7728 u118 118),(R u15 Z519 15)⟩,⟨Z1500,Z6071,Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6825,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,(R Z7235 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6227 u118 118),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6950 u88 88),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3829,(R Z7367 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4622,(R (R Z7543 u88 88) u116 116),(R u65 Z68 65)⟩,⟨Z1153,(R Z5563 u90 90),Z1153,Z1153⟩,⟨Z2122,Z6566,Z2122,Z2122⟩,⟨(R u127 Z3164 127),(R Z7075 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4820 u90 90),(R Z7641 u118 118),(R u79 Z340 79)⟩,⟨Z1393,Z5850,Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R Z6741 u10 10),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3351,(R (R Z7156 u10 10) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5000 u76 76),Z7758,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6115 u10 10) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6855,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R Z7255 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z950,Z5311,Z950,Z950⟩,⟨(R u38 Z1925 38),(R Z6286 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2956 113),Z6975,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3876,(R Z7402 u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4698,(R (R Z7565 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z1199,Z5607,Z1199,Z1199⟩,⟨(R u44 Z2150 44),(R Z6619 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3222,(R Z7096 u10 10),Z3222,Z3222⟩⟩,⟨⟨Z376,Z4856,(R Z7665 u118 118),Z376⟩,⟨Z1409,Z5978,Z1409,Z1409⟩,⟨(R u112 Z2494 112),Z6767,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3467,Z7181,Z3467,Z3467⟩⟩,⟨⟨(R u78 Z715 78),(R Z5044 u76 76),Z7797,(R u78 Z715 78)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6154 u10 10),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2739 113),(R Z6891 u10 10),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,Z7289,Z3703,Z3703⟩⟩,⟨⟨Z976,Z5443,Z976,Z976⟩,⟨(R u38 Z1942 38),(R Z6366 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2992,Z7000,Z2992,Z2992⟩,⟨Z4026,(R Z7471 u116 116),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4242,(R Z7508 u88 88),(R u1 Z12 1)⟩,⟨(R Z1017 u88 88),Z5491,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2029 u111 111),(R Z6443 u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3056 127),(R Z7035 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4750 u76 76),Z7599,(R u1 Z200 1)⟩,⟨Z1287,Z5735,Z1287,Z1287⟩,⟨Z2235,(R Z6695 u118 118),Z2235,Z2235⟩,⟨(R u127 Z3261 127),(R Z7118 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4930 u76 76),(R Z7702 u116 116),(R u65 Z441 65)⟩,⟨Z1478,(R Z6031 u10 10),Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z6808,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3545,Z7217,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z763 15),Z5236,Z7839,(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),Z6199,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,Z6922,Z2855,Z2855⟩,⟨Z3774,Z7333,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4418 u90 90),(R (R Z7528 u88 88) u116 116),(R u1 Z36 1)⟩,⟨(R u86 Z1108 86),(R Z5525 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2093,Z6535,Z2093,Z2093⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7054 u10 10) u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4805,(R Z7627 u116 116),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1366,Z5822,Z1366,Z1366⟩,⟨Z2316,Z6724,Z2316,Z2316⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7136 u10 10),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4968 u76 76) u90 90),Z7742,(R u79 Z551 79)⟩,⟨Z1513,(R Z6089 u116 116),Z1513,Z1513⟩,⟨(R u49 Z2550 49),Z6829,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3614,Z7240,Z3614,Z3614⟩⟩,⟨⟨Z888,Z5290,Z888,Z888⟩,⟨(R u38 Z1873 38),(R Z6238 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6955 u88 88),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3842,Z7379,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z87,Z4644,(R Z7548 u88 88),Z87⟩,⟨Z1171,(R Z5570 u90 90),Z1171,Z1171⟩,⟨Z2133,Z6578,Z2133,Z2133⟩,⟨Z3177,(R (R Z7083 u10 10) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),(R Z4825 u90 90),Z7645,(R u79 Z346 79)⟩,⟨Z1397,Z5856,Z1397,Z1397⟩,⟨(R (R Z2371 u14 14) u48 48),(R (R Z6746 u10 10) u118 118),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3359,(R (R Z7161 u10 10) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),(R Z5006 u76 76),(R (R Z7766 u116 116) u118 118),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6122 u10 10),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2645 u116 116),Z6868,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3649,Z7265,Z3649,Z3649⟩⟩,⟨⟨Z960,(R Z5420 u90 90),Z960,Z960⟩,⟨(R u38 Z1930 38),Z6298,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2968,(R Z6980 u118 118),Z2968,Z2968⟩,⟨Z3885,Z7413,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4722,(R Z7576 u118 118),Z141⟩,⟨(R Z1204 u22 22),Z5650,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2169,Z6631,Z2169,Z2169⟩,⟨(R Z3228 u118 118),(R Z7100 u10 10),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z380,Z4878,(R Z7670 u116 116),Z380⟩,⟨Z1413,Z5994,Z1413,Z1413⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R Z6776 u116 116),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3493,Z7195,Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z5054 u76 76),(R Z7805 u116 116),(R (R u78 Z719 78) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6162 u10 10) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2750 u118 118),(R Z6895 u10 10),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3726,(R Z7293 u88 88),Z3726,Z3726⟩⟩,⟨⟨Z980,Z5449,Z980,Z980⟩,⟨Z1977,(R Z6378 u88 88),Z1977,Z1977⟩,⟨Z3003,Z7009,Z3003,Z3003⟩,⟨Z4046,(R Z7489 u88 88),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4318,(R Z7512 u88 88),(R u65 Z20 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5498,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2040,Z6455,Z2040,Z2040⟩,⟨(R u127 Z3063 127),(R Z7040 u10 10),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4772,Z7604,(R u65 Z225 65)⟩,⟨Z1293,Z5741,Z1293,Z1293⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6706 u116 116),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3266 63),(R Z7122 u10 10),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4936 u76 76),(R Z7709 u116 116),(R u65 Z450 65)⟩,⟨Z1490,Z6042,Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6812,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,Z7221,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5247,(R Z7850 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1799 100),Z6207,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2872,Z6936,Z2872,Z2872⟩,⟨Z3797,(R Z7350 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4462,(R Z7532 u88 88),(R u1 Z42 1)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z5534 u90 90),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2108,Z6543,Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R Z7061 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,Z4810,(R Z7632 u118 118),Z300⟩,⟨Z1375,Z5835,Z1375,Z1375⟩,⟨Z2326,(R Z6732 u10 10),Z2326,Z2326⟩,⟨Z3318,(R (R Z7143 u10 10) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4976 u76 76) u90 90),Z7747,(R Z562 u76 76)⟩,⟨Z1530,(R Z6095 u118 118),Z1530,Z1530⟩,⟨(R u113 Z2577 113),Z6833,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3618,(R Z7245 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z914 u90 90),Z5295,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1912,Z6254,Z1912,Z1912⟩,⟨(R u49 Z2932 49),Z6959,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3849,(R Z7386 u118 118),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4656,(R Z7553 u88 88),(R u1 Z101 1)⟩,⟨(R Z1179 u88 88),(R Z5578 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2137 44),(R Z6591 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3197,(R (R Z7087 u10 10) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z364,Z4838,(R Z7650 u118 118),Z364⟩,⟨Z1401,Z5954,Z1401,Z1401⟩,⟨(R u78 Z2381 78),Z6752,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3395,(R Z7169 u10 10),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z660 79),(R Z5011 u76 76),(R Z7774 u118 118),(R u79 Z660 79)⟩,⟨Z1617,(R Z6131 u10 10),Z1617,Z1617⟩,⟨(R Z2670 u36 36),(R Z6882 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3680,(R Z7275 u116 116),Z3680,Z3680⟩⟩,⟨⟨Z967,(R Z5429 u90 90),Z967,Z967⟩,⟨(R u38 Z1934 38),Z6314,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2981,Z6985,Z2981,Z2981⟩,⟨Z3982,Z7445,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4734 u76 76),(R Z7585 u116 116),(R Z164 u36 36)⟩,⟨Z1236,Z5662,Z1236,Z1236⟩,⟨Z2179,(R Z6647 u118 118),Z2179,Z2179⟩,⟨(R u63 Z3238 63),(R (R Z7105 u10 10) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4887,(R Z7676 u118 118),(R (R Z403 u80 80) u88 88)⟩,⟨Z1429,Z6003,Z1429,Z1429⟩,⟨(R u49 Z2511 49),(R Z6793 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R Z7204 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),Z5210,(R (R Z7815 u116 116) u118 118),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6170,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R Z6900 u10 10),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3732,(R Z7309 u88 88),Z3732,Z3732⟩⟩,⟨⟨Z984,Z5456,Z984,Z984⟩,⟨Z2002,(R Z6398 u88 88),Z2002,Z2002⟩,⟨(R Z3014 u90 90),(R Z7014 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨(R Z4078 u76 76),(R Z7494 u88 88),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4346,(R Z7516 u88 88),(R u65 Z25 65)⟩,⟨(R u86 Z1051 86),Z5507,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u100 Z2063 100),(R Z6486 u118 118),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u44 Z3087 44),(R Z7044 u10 10),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z233 65),Z4779,Z7611,(R u65 Z233 65)⟩,⟨Z1301,Z5746,Z1301,Z1301⟩,⟨(R u44 Z2252 44),(R Z6713 u10 10),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3273 63),(R Z7127 u10 10),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4955 u76 76),(R Z7715 u116 116),(R u78 Z503 78)⟩,⟨Z1495,Z6062,Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6817,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,Z7227,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5261,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1848 100),Z6219,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2882,(R Z6946 u88 88),Z2882,Z2882⟩,⟨Z3813,Z7358,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4534,(R (R Z7537 u88 88) u118 118),(R u65 Z64 65)⟩,⟨Z1129,(R Z5539 u90 90),Z1129,Z1129⟩,⟨Z2113,(R Z6558 u116 116),Z2113,Z2113⟩,⟨(R u127 Z3153 127),(R Z7069 u10 10),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4814 u90 90),Z7636,(R u79 Z328 79)⟩,⟨Z1388,Z5840,Z1388,Z1388⟩,⟨(R Z2344 u111 111),(R Z6737 u10 10),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3324,(R (R Z7149 u10 10) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z586 u10 10),(R Z4984 u76 76),(R Z7752 u118 118),(R Z586 u10 10)⟩,⟨(R u86 Z1541 86),(R Z6106 u10 10),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2598 49),Z6838,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3633,Z7250,Z3633,Z3633⟩⟩,⟨⟨Z940,Z5301,Z940,Z940⟩,⟨(R Z1919 u102 102),Z6266,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),Z6970,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3868,(R Z7397 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4682,(R (R Z7561 u88 88) u116 116),(R u65 Z117 65)⟩,⟨Z1189,(R Z5586 u90 90),Z1189,Z1189⟩,⟨Z2142,Z6599,Z2142,Z2142⟩,⟨Z3201,(R (R (R Z7092 u10 10) u88 88) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z370,Z4851,(R Z7658 u118 118),Z370⟩,⟨Z1405,Z5962,Z1405,Z1405⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6761 u116 116),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3434,(R Z7174 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z705 78),(R Z5035 u76 76),(R Z7784 u116 116),(R u78 Z705 78)⟩,⟨Z1630,(R Z6139 u10 10),Z1630,Z1630⟩,⟨(R u49 Z2706 49),(R (R Z6887 u10 10) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,(R Z7281 u118 118),Z3686,Z3686⟩⟩,⟨⟨Z972,Z5437,Z972,Z972⟩,⟨(R u38 Z1938 38),(R Z6350 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2988,Z6994,Z2988,Z2988⟩,⟨Z4002,Z7461,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z173,(R Z4739 u76 76),Z7590,Z173⟩,⟨Z1273,Z5706,Z1273,Z1273⟩,⟨(R Z2183 u108 108),(R Z6663 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7109 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4901,(R (R Z7685 u116 116) u118 118),(R u1 Z420 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6015,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),(R Z6797 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3512,(R Z7208 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z741 15),Z5219,(R Z7821 u118 118),(R u15 Z741 15)⟩,⟨(R u100 Z1752 100),Z6182,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u63 Z2815 63),Z6907,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3745,(R Z7316 u88 88),Z3745,Z3745⟩⟩,⟨⟨Z988,Z5461,Z988,Z988⟩,⟨Z2009,Z6409,Z2009,Z2009⟩,⟨Z3018,(R Z7019 u116 116),Z3018,Z3018⟩,⟨(R Z4100 u76 76),(R (R Z7499 u88 88) u118 118),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34134 ok34134)
